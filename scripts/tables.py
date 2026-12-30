#!/usr/bin/env python3
"""The table program: the rows of a formalisation, from the Lean files and the source of a paper.

A row has a declaration of Lean, the sentences of the paper that it formalises, the difference
between the two, and the number of the decision.  A declaration is a row if its comment has the
line of its difference.  The comment has a quotation of each of its sentences, between double
quotes, and the lines

    Difference: none | representation | widening | narrowing | reading.
    Decision 12.            (or: Decisions 12, 15.)
    Implies: the argument that the Lean theorem implies the theorem of the paper.

The program finds each quotation in the source of the paper at a named commit, and prints the
sentences from that source.  It fails if a quotation of any comment is not in the paper, if a
sentence of a formalised definition or theorem is in no row, if a row has no sentence, and if a
difference is of no kind.

The words of a quotation do not show a change of a formula.  So the program also compares each
sentence of a definition or theorem, with its formulas, with scripts/sentences/NAME.txt, the
sentences as they were when the formalisation was last compared with them.  It fails if one is
not there.  With --accept it writes that file: only after each new sentence that the report lists
is compared with its Lean declaration.

A quotation is found by its words: the words of two letters or more, outside mathematics in the
paper and outside backticks in the comment.  An ellipsis in a quotation parts it into pieces, each
found by its words.

Use:  python3 scripts/tables.py [--repo NAME=PATH ...] [--out DIR] [--paper NAME] [--accept]
It reads scripts/tables.json, writes DIR/NAME.tex and DIR/NAME-report.md for each paper, and
exits with 1 if any paper has a failure.
"""
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KINDS = ("none", "representation", "widening", "narrowing", "reading")
THEOREM_ENVS = ("theorem", "lemma", "proposition", "corollary", "observation")
ENVS = THEOREM_ENVS + ("definition",)
SKIP_ARG = ("label", "ref", "cite", "citet", "citep", "begin", "end", "refstepcounter", "input",
            "pragmas", "vspace", "hspace", "includegraphics", "bibliography", "bibliographystyle",
            "eqref", "pageref", "url")
MATH_ENVS = ("equation", "equation*", "align", "align*", "tikzpicture", "displaymath", "eqnarray")
MIN_WORDS = 3


def git_show(repo, commit, path):
    text = subprocess.run(["git", "-C", repo, "show", f"{commit}:{path}"], check=True,
                          capture_output=True, text=True).stdout
    return re.sub(r"\\(?:nimrod|udi)\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\}",
                  lambda m: re.sub(r"[^\n]", " ", m.group()), text)     # a comment of an author, not the paper


def git_head(repo):
    return subprocess.run(["git", "-C", repo, "rev-parse", "HEAD"], check=True,
                          capture_output=True, text=True).stdout.strip()


def paper_files(repo, commit, main):
    """The main file and the files that it and they input, in their order."""
    out = []

    def add(f):
        if f in out:
            return
        out.append(f)
        for m in re.finditer(r"^[^%\n]*\\input\{([^}]+)\}", git_show(repo, commit, f), re.M):
            g = m.group(1)
            add(g if g.endswith(".tex") else g + ".tex")
    add(main)
    return out


# ---------------------------------------------------------------------------------------------
# The source of the paper


class Paper:
    """The words of the paper outside mathematics, its sentences, and its definitions and
    theorems."""

    def __init__(self):
        self.words = []      # (word, sentence index)
        self.sentences = []  # dict(file, line, text, env)
        self.envs = []       # dict(kind, title, label, file, line, first, last)

    def add_file(self, name, text):
        n = len(text)
        i = 0
        start = 0            # the start of the current sentence
        env = None           # the open definition or theorem
        proof = 0
        count = [0]          # the words of the current sentence

        def close(end):
            nonlocal start
            raw = text[start:end].strip()
            if count[0] > 0:
                raw = re.sub(r"^\\label\{[^}]*\}\s*", "", raw)
                self.sentences.append(dict(file=name, line=text.count("\n", 0, start) + 1,
                                           text=raw, env=env if proof == 0 else None,
                                           nwords=count[0]))
            else:
                # no word: the words recorded for it, if any, are none
                pass
            count[0] = 0
            start = end

        def word(w):
            if len(w) >= 2:
                self.words.append((w.lower(), len(self.sentences)))
                count[0] += 1

        while i < n:
            c = text[i]
            if c == "%" and (i == 0 or text[i - 1] != "\\"):
                j = text.find("\n", i)
                i = n if j < 0 else j
                continue
            if c == "$":
                j = i + 2 if text.startswith("$$", i) else i + 1
                d = "$$" if text.startswith("$$", i) else "$"
                k = text.find(d, j)
                while k > 0 and text[k - 1] == "\\":
                    k = text.find(d, k + 1)
                i = n if k < 0 else k + len(d)
                continue
            if c == "\\":
                if text.startswith("\\[", i):
                    k = text.find("\\]", i)
                    i = n if k < 0 else k + 2
                    continue
                if text.startswith("\\(", i):
                    k = text.find("\\)", i)
                    i = n if k < 0 else k + 2
                    continue
                m = re.compile(r"\\([A-Za-z@]+)\*?").match(text, i)
                if not m:
                    i += 2
                    continue
                cmd = m.group(1)
                j = m.end()
                if cmd in ("begin", "end"):
                    a = re.compile(r"\{([^}]*)\}").match(text, j)
                    ename = a.group(1) if a else ""
                    j = a.end() if a else j
                    if cmd == "begin" and ename in MATH_ENVS:
                        k = text.find("\\end{" + ename + "}", j)
                        i = n if k < 0 else k + len("\\end{" + ename + "}")
                        continue
                    if cmd == "begin" and ename == "proof":
                        close(m.start())
                        proof += 1
                        o = re.compile(r"\[[^\]]*\]").match(text, j)
                        i = o.end() if o else j
                        start = i
                        continue
                    if cmd == "end" and ename == "proof":
                        close(m.start())
                        proof = max(0, proof - 1)
                        i = j
                        start = i
                        continue
                    title = None
                    if cmd == "begin" and ename == "restatable":
                        o = re.compile(r"(?:\[([^\]]*)\])?\{([^}]*)\}\{[^}]*\}").match(text, j)
                        if o and o.group(2) in ENVS:
                            title, kind = o.group(1) or "", o.group(2)
                            j = o.end()
                    elif cmd == "begin" and ename in ENVS:
                        o = re.compile(r"\[([^\]]*)\]").match(text, j)
                        title = o.group(1) if o else ""
                        j = o.end() if o else j
                        kind = ename
                    elif cmd == "begin" and ename == "contractbox":
                        o = re.compile(r"\{((?:[^{}]|\{[^{}]*\})*)\}").match(text, j)
                        t = o.group(1) if o else ""
                        j = o.end() if o else j
                        d = re.match(r"Definition~\\thetheorem\\ \((.*)\)", t)
                        if d:
                            title, kind = d.group(1), "definition"
                    if title is not None:
                        close(m.start())
                        lab = re.compile(r"\s*\\label\{([^}]*)\}").match(text, j)
                        label = lab.group(1) if lab else ""
                        if not label:
                            back = re.findall(r"\\label\{([^}]*)\}", text[max(0, m.start() - 200):m.start()])
                            label = back[-1] if back else ""
                        env = len(self.envs)
                        self.envs.append(dict(kind=kind, title=title, label=label, file=name,
                                              line=text.count("\n", 0, m.start()) + 1))
                        i = j
                        start = i
                        continue
                    if cmd == "end" and (ename in ENVS or (ename in ("contractbox", "restatable") and env is not None)):
                        close(m.start())
                        env = None
                        i = j
                        start = i
                        continue
                    if ename in ("enumerate", "itemize"):
                        close(m.start())
                        o = re.compile(r"\[[^\]]*\]").match(text, j)
                        i = o.end() if o else j
                        start = i
                        continue
                    i = j
                    continue
                if cmd in ("item", "par"):
                    close(m.start())
                    i = j
                    start = i
                    continue
                if cmd in SKIP_ARG:
                    o = re.compile(r"(\[[^\]]*\])?\{[^}]*\}").match(text, j)
                    i = o.end() if o else j
                    continue
                if cmd in ("section", "subsection", "subsubsection", "paragraph"):
                    close(m.start())
                    o = re.compile(r"\{(?:[^{}]|\{[^{}]*\})*\}").match(text, j)
                    i = o.end() if o else j
                    start = i
                    continue
                i = j
                continue
            if c.isalpha() and c.isascii():
                m = re.compile(r"[A-Za-z]+").match(text, i)
                word(m.group(0))
                i = m.end()
                continue
            if c in ".?!" and (i + 1 >= n or text[i + 1] == "\n" or text.startswith("  ", i + 1)
                               or text.startswith("'  ", i + 1) or text.startswith("'\n", i + 1)):
                end = i + 1
                if text.startswith("'", end):
                    end += 1
                close(end)
                i = end
                continue
            if c == "\n" and text.startswith("\n\n", i):
                close(i)
                i += 2
                start = i
                continue
            i += 1
        close(n)

    def find(self, ws):
        """The places where the words `ws` are in the paper, one after another."""
        out = []
        first = ws[0]
        k = len(ws)
        W = self.words
        for i in range(len(W) - k + 1):
            if W[i][0] == first and all(W[i + j][0] == ws[j] for j in range(1, k)):
                out.append(i)
        return out


# ---------------------------------------------------------------------------------------------
# The Lean files

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:open [A-Za-z. ]+ in\s+)?(?:private |protected |noncomputable )*"
                  r"(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^\s:({\[]+)")
TOP = re.compile(r"^(?:/--|/-!|@\[|theorem |lemma |def |abbrev |structure |inductive |class |instance |"
                 r"end\b|namespace |section\b|variable |open |private |protected |noncomputable |"
                 r"omit |include |set_option |macro |local |universe |attribute |#)")


def lean_words(s):
    s = re.sub(r"`[^`]*`", " ", s)
    # "Lemma (Extension)" is "Lemma~\ref{...}" in the paper: the name in brackets is no word of it
    s = re.sub(r"\b(Lemma|Theorem|Proposition|Corollary|Observation|Definition|Section|Appendix|Figure)"
               r"s?\s+\([^)]*\)", r"\1", s)
    return [w.lower() for w in re.findall(r"[A-Za-z]+", s) if len(w) >= 2]


def lean_decls(path):
    """The declarations of a Lean file that have a comment: name, kind, line, comment, text."""
    lines = open(os.path.join(ROOT, path), encoding="utf-8").read().split("\n")
    out = []
    ns = []
    i = 0
    n = len(lines)
    while i < n:
        ln = lines[i]
        m = re.match(r"^namespace\s+(\S+)", ln)
        if m:
            ns.append(("ns", m.group(1)))
        m = re.match(r"^(?:noncomputable\s+)?section(?:\s+(\S+))?", ln)
        if m:
            ns.append(("sec", m.group(1) or ""))
        m = re.match(r"^end(?:\s+(\S+))?\s*$", ln)
        if m and ns:
            ns.pop()
        if ln.startswith("/--"):
            j = i
            while "-/" not in lines[j]:
                j += 1
            doc = "\n".join(lines[i:j + 1])
            k = j + 1
            while k < n and (lines[k].startswith("@[") and not DECL.match(lines[k])
                             or re.match(r"^open [A-Za-z. ]+ in\s*$", lines[k])
                             or re.match(r"^omit .* in\s*$", lines[k])):
                k += 1
            d = DECL.match(lines[k]) if k < n else None
            if d:
                e = k + 1
                while e < n and not TOP.match(lines[e]):
                    e += 1
                body = lines[k:e]
                while body and not body[-1].strip():
                    body.pop()
                text = "\n".join(body)
                kind = d.group(1)
                name = d.group(2)
                full = ".".join([x for t, x in ns if t == "ns"] + [name]) if not name.startswith("_root_.") else name[7:]
                inner = "\n".join(re.findall(r"/--.*?-/", text, re.S))
                out.append(dict(file=path, line=k + 1, kind=kind, name=full, doc=doc, inner=inner,
                                text=text))
                i = e
                continue
            i = j + 1
            continue
        i += 1
    return out


def statement(d):
    """The text of the declaration that a person reads: a theorem without its proof."""
    t = d["text"]
    if d["kind"] in ("theorem", "lemma"):
        depth = 0
        for i, c in enumerate(t):
            if c in "([{⟨":
                depth += 1
            elif c in ")]}⟩":
                depth -= 1
            elif depth == 0 and t.startswith(":=", i):
                return t[:i].rstrip()
            elif depth == 0 and re.match(r"\swhere\s*(\n|$)", t[i:i + 8]):
                return t[:i].rstrip()
    return t


def quotations(doc):
    """The quotations of a comment, each parted at its ellipses, as lists of words."""
    out = []
    body = re.sub(r"^/--|-/$", "", doc.strip())
    for q in re.findall(r"\"([^\"]*)\"", body):
        q = re.sub(r"`[^`]*`", lambda m: " " if "…" not in m.group(0) else " ", q)
        for piece in re.split(r"…|\.\.\.", q):
            ws = lean_words(piece)
            if len(ws) >= MIN_WORDS:
                out.append((piece.strip(), ws))
    return out


def fields(doc):
    body = re.sub(r"`[^`]*`", "`x`", doc)
    diff = []
    for m in re.finditer(r"Difference:\s*([a-z, ]+)", body):
        diff += [x for x in re.split(r"[,\s]+", m.group(1).replace(" and ", " ")) if x]
    decs = []
    for m in re.finditer(r"Decisions?\s+((?:\d+(?:,\s*|\s+and\s+)?)+)", body):
        decs += [int(x) for x in re.findall(r"\d+", m.group(1))]
    arg = re.search(r"Implies:\s*(.*?)(?:\n\s*\n|-/\s*$)", doc, re.S)
    return diff, sorted(set(decs)), arg.group(1).strip() if arg else ""


# ---------------------------------------------------------------------------------------------
# The rows


def tex_escape(s):
    for a, b in (("\\", r"\textbackslash{}"), ("{", r"\{"), ("}", r"\}"), ("_", r"\_"), ("#", r"\#"),
                 ("&", r"\&"), ("%", r"\%"), ("$", r"\$"), ("^", r"\^{}"), ("~", r"\~{}")):
        s = s.replace(a, b)
    return s


def run(cfg, p, repos, outdir, accept=False):
    repo = repos.get(p["name"]) or os.path.join(os.path.dirname(ROOT), p["dir"])
    commit = p["commit"]
    full = subprocess.run(["git", "-C", repo, "rev-parse", commit], check=True, capture_output=True,
                          text=True).stdout.strip()
    paper = Paper()
    for f in paper_files(repo, commit, p["main"]):
        paper.add_file(f, git_show(repo, commit, f))
    lean_commit = git_head(ROOT)
    dirty = subprocess.run(["git", "-C", ROOT, "status", "--porcelain", "--", "Grassroots"],
                           capture_output=True, text=True).stdout.strip()
    files = []
    for d in p["lean"]:
        if d.endswith(".lean"):
            files.append(d)
            continue
        for f in sorted(os.listdir(os.path.join(ROOT, d))):
            if f.endswith(".lean"):
                files.append(os.path.join(d, f))
    order = {f: i for i, f in enumerate(p.get("order", []))}
    files.sort(key=lambda f: (order.get(os.path.basename(f), len(order)), f))
    not_found, no_sent, bad_diff, others = [], [], [], []
    covered = set()
    rows = []
    skip = p.get("not_formalised", {})

    def place(hits):
        """Of the places of a quotation: one in a definition or theorem that is formalised, if there is one,
        and of these the first whose sentence is in no row yet."""
        env = lambda h: paper.sentences[paper.words[h][1]]["env"]
        best = ([h for h in hits if env(h) is not None and paper.envs[env(h)]["label"] not in skip]
                or [h for h in hits if env(h) is not None] or hits)
        return next((h for h in best if paper.words[h][1] not in covered), best[0])
    for f in files:
        for d in lean_decls(f):
            qs = quotations(d["doc"]) + quotations(d["inner"])
            diff, decs, arg = fields(d["doc"])
            is_row = bool(diff)
            if not qs and not is_row:
                continue
            sents = []
            for piece, ws in qs:
                hits = paper.find(ws)
                if not hits:
                    not_found.append((d, piece))
                    continue
                # words that two sentences have (without their formulas) are of the first in no row yet
                h = place(hits)
                for s in sorted({paper.words[h + j][1] for j in range(len(ws))}):
                    if s not in sents:
                        sents.append(s)
                    if is_row:
                        covered.add(s)
            if not is_row:
                others.append(d)
                continue
            # a sentence of fewer than three words, as "Let G be in the set.", has no quotation:
            # it is of the row of the sentence that follows it
            for x in list(sents):
                y = x - 1
                while y >= 0 and paper.sentences[y]["nwords"] < 3 \
                        and paper.sentences[y]["env"] == paper.sentences[x]["env"]:
                    if y not in sents:
                        sents.append(y)
                    covered.add(y)
                    y -= 1
            sents.sort()
            if any(x not in KINDS for x in diff):
                bad_diff.append((d, diff))
            if not sents:
                no_sent.append(d)
            rows.append(dict(decl=d, sents=sents, diff=diff, decs=decs, arg=arg))
    # sentences of a formalised definition that are not in Lean, each with the reason
    left = []
    for x in p.get("sentences_not_formalised", []):
        for piece, ws in quotations('"' + x["quote"] + '"'):
            hits = paper.find(ws)
            if not hits:
                not_found.append((dict(file="scripts/tables.json", line=0, name="sentences_not_formalised"), piece))
                continue
            h = place(hits)
            ss = sorted({paper.words[h + j][1] for j in range(len(ws))})
            covered.update(ss)
            left.append((ss, x["reason"]))
    uncovered = []
    for si, s in enumerate(paper.sentences):
        if s["env"] is None or si in covered:
            continue
        e = paper.envs[s["env"]]
        if e["label"] in skip:
            continue
        uncovered.append((e, s))
    # the sentences with their formulas
    now = [(paper.envs[s["env"]], s, " ".join(s["text"].split())) for s in paper.sentences if s["env"] is not None]
    path = os.path.join(ROOT, "scripts", "sentences", p["name"] + ".txt")
    if accept:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        open(path, "w", encoding="utf-8").write("".join(f"{e['label']}\t{t}\n" for e, _, t in now))
    known = set(open(path, encoding="utf-8").read().split("\n")) if os.path.exists(path) else set()
    changed = [(e, s, t) for e, s, t in now if f"{e['label']}\t{t}" not in known]
    # the LaTeX file
    os.makedirs(outdir, exist_ok=True)
    L = []
    L.append(f"% The rows of the Lean formalisation of {p['title']}.")
    L.append(f"% Made by scripts/tables.py of {cfg['lean_repo']}; do not edit.")
    L.append(f"% The paper: {p['repo']} at {full}.")
    L.append(f"% The formalisation: {cfg['lean_repo']} at {lean_commit}{' (with changes not committed)' if dirty else ''}.")
    L.append("% The file that inputs this one defines \\LeanTable, \\LeanRow, \\LeanNotFormalised, LeanSentences, LeanDecl")
    L.append("% (a verbatim environment) and \\LeanArgument, and the macros of the paper.")
    L.append(f"\\LeanTable{{{p['name']}}}{{{p['repo']}}}{{{full}}}{{{cfg['lean_repo']}}}{{{lean_commit}}}")
    for r in rows:
        d = r["decl"]
        L.append("")
        L.append(f"\\LeanRow{{{tex_escape(d['name'])}}}{{{d['kind']}}}{{{tex_escape(d['file'])}}}{{{d['line']}}}"
                 f"{{{', '.join(r['diff']) or '?'}}}{{{', '.join(map(str, r['decs']))}}}")
        L.append("\\begin{LeanSentences}")
        last = None
        for s in r["sents"]:
            S = paper.sentences[s]
            if S["env"] is not None and S["env"] != last:
                e = paper.envs[S["env"]]
                L.append(f"\\LeanSource{{{e['kind'].capitalize()}}}{{{e['title']}}}{{{e['label']}}}")
                last = S["env"]
            L.append(S["text"])
        L.append("\\end{LeanSentences}")
        L.append("\\begin{LeanDecl}")
        L.append(statement(d))
        L.append("\\end{LeanDecl}")
        if r["arg"]:
            L.append(f"\\LeanArgument{{{tex_escape(r['arg'])}}}")
    for ss, reason in left:
        L.append("")
        L.append(f"\\LeanNotFormalised{{{tex_escape(reason)}}}")
        L.append("\\begin{LeanSentences}")
        for x in ss:
            S = paper.sentences[x]
            if S["env"] is not None:
                e = paper.envs[S["env"]]
                L.append(f"\\LeanSource{{{e['kind'].capitalize()}}}{{{e['title']}}}{{{e['label']}}}")
            L.append(S["text"])
        L.append("\\end{LeanSentences}")
    open(os.path.join(outdir, p["name"] + ".tex"), "w", encoding="utf-8").write("\n".join(L) + "\n")
    # the report
    R = [f"# The rows of {p['title']}", "",
         f"The paper: `{p['repo']}` at `{full}`.  The formalisation: `{cfg['lean_repo']}` at `{lean_commit}`"
         f"{' with changes not committed' if dirty else ''}.", "",
         f"- Rows: {len(rows)}.",
         f"- Definitions and theorems of the paper: {len(paper.envs)}, of them not formalised: "
         f"{sum(1 for e in paper.envs if e['label'] in skip)}.",
         f"- Quotations not in the paper: {len(not_found)}.",
         f"- Sentences of a formalised definition or theorem in no row: {len(uncovered)}.",
         f"- Rows with no sentence of the paper: {len(no_sent)}.",
         f"- Declarations with a quotation and no difference, which are not rows: {len(others)}.",
         f"- Rows with a difference of no kind: {len(bad_diff)}.",
         f"- Sentences, with their formulas, not yet compared: {len(changed)}.", ""]
    if skip:
        R += ["## Not formalised", ""] + [f"- `{k}`: {v}" for k, v in skip.items()] + [""]
    if left:
        R += ["## Sentences not formalised", ""]
        R += [f"- {paper.sentences[x]['file']}:{paper.sentences[x]['line']}: {paper.sentences[x]['text']}  "
              f"({reason})" for ss, reason in left for x in ss] + [""]
    if not_found:
        R += ["## Quotations not in the paper", ""]
        R += [f"- `{d['file']}:{d['line']}` `{d['name']}`: \"{q}\"" for d, q in not_found] + [""]
    if uncovered:
        R += ["## Sentences in no row", ""]
        cur = None
        for e, s in uncovered:
            if e is not cur:
                R.append(f"### {e['kind'].capitalize()} ({e['title']}), `{e['label']}`, {e['file']}:{e['line']}")
                R.append("")
                cur = e
            R.append(f"- {s['file']}:{s['line']}: {s['text']}")
        R.append("")
    if no_sent:
        R += ["## Rows with no sentence of the paper", ""]
        R += [f"- `{d['file']}:{d['line']}` `{d['name']}`" for d in no_sent] + [""]
    if bad_diff:
        R += ["## Rows with a difference of no kind", ""]
        R += [f"- `{d['file']}:{d['line']}` `{d['name']}`: {', '.join(x)}" for d, x in bad_diff] + [""]
    if changed:
        R += ["## Sentences not yet compared", ""]
        R += [f"- {s['file']}:{s['line']}: {t}" for _, s, t in changed] + [""]
    open(os.path.join(outdir, p["name"] + "-report.md"), "w", encoding="utf-8").write("\n".join(R))
    fails = len(not_found) + len(uncovered) + len(no_sent) + len(bad_diff) + len(changed)
    print(f"{p['name']}: {len(rows)} rows; not in the paper {len(not_found)}; sentences in no row "
          f"{len(uncovered)}; rows with no sentence {len(no_sent)}; not yet compared {len(changed)}; "
          f"{'FAILED' if fails else 'OK'}")
    return fails


def main(argv):
    cfg = json.load(open(os.path.join(ROOT, "scripts", "tables.json"), encoding="utf-8"))
    repos = {}
    outdir = os.path.join(ROOT, "tables")
    only = None
    accept = False
    i = 0
    while i < len(argv):
        if argv[i] == "--repo":
            k, v = argv[i + 1].split("=", 1)
            repos[k] = v
            i += 2
        elif argv[i] == "--out":
            outdir = argv[i + 1]
            i += 2
        elif argv[i] == "--accept":
            accept = True
            i += 1
        elif argv[i] == "--paper":
            only = argv[i + 1]
            i += 2
        else:
            sys.exit(__doc__)
    fails = 0
    for p in cfg["papers"]:
        if only and p["name"] != only:
            continue
        fails += run(cfg, p, repos, outdir, accept)
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
