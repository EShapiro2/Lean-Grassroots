#!/usr/bin/env python3
"""Lists the quotations of the comments of Lean files that are in none of the named papers.

Use:  python3 scripts/quotes.py FOLDER REPO:COMMIT:MAIN ...
It finds a quotation by its words, as scripts/tables.py does.  It prints the file, the line and the quotation, and how many
quotations it found.  It exits with 1 if one is in no paper."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tables


def main(argv):
    folder, papers = argv[0], []
    for a in argv[1:]:
        repo, commit, top = a.split(":")
        p = tables.Paper()
        for f in tables.paper_files(repo, commit, top):
            # A word in backticks is no word of a quotation, and \verb|hello| of the paper is such a word.
            p.add_file(f, re.sub(r"\\verb(\W)(.*?)\1", " ", tables.git_show(repo, commit, f)))
        papers.append(p)
    found, missing = 0, 0
    for name in sorted(os.listdir(folder)):
        if not name.endswith(".lean"):
            continue
        text = open(os.path.join(folder, name), encoding="utf-8").read()
        for m in re.finditer(r"/-.*?-/", text, re.S):
            for piece, ws in tables.quotations(m.group()):
                if any(p.find(ws) for p in papers):
                    found += 1
                else:
                    missing += 1
                    at = text.find(piece[:20], m.start())
                    print(f"{name}:{text.count(chr(10), 0, at) + 1}: {' '.join(piece.split())}")
    print(f"{found} quotations found, {missing} in no paper")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
