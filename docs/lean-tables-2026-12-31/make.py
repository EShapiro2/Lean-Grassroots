"""Prints the tables of docs/lean-tables-2026-12-31: python3 -I make.py <root of Lean-Grassroots>.
With the public repo: python3 -I make.py <root> <clone of the public repo> <its address> <folder>
prints them to the folder, with the files and the lines of its commit, each a link to the commit.
It finds the file of each Lean name, fails if there is none, and checks each label in the papers if
they are cloned beside the root."""
import re, sys, os, glob, subprocess
root = sys.argv[1]; here = os.path.join(root, 'docs/lean-tables-2026-12-31')
src, url = root, None
if len(sys.argv) > 2:
    src, url, here = sys.argv[2:]
    os.makedirs(here, exist_ok=True)
    url += '/blob/' + subprocess.check_output(['git', '-C', src, 'rev-parse', 'HEAD'], text=True).strip() + '/'
def place(n):
    a = f'{files[n]}:{lines[n]}'
    return f'[`{a}`]({url}{files[n]}#L{lines[n]})' if url else f'`{a}`'
G, V = 'Grassroots.GLP.', 'Grassroots.VMAT.'
W, P, N, D = 'whole', 'in part', 'no', 'defined'
files, lines = {}, {}
for f in glob.glob(src + '/Grassroots/GLP/*.lean') + glob.glob(src + '/Grassroots/VMAT/*.lean') :
    s = open(f).read(); ns = re.search(r'^namespace (\S+)', s, re.M)[1]
    for m in re.finditer(r'^(?:@\[[^\]]*\] *)?(?:noncomputable )?(?:theorem|def|structure|inductive|abbrev) ([^\s:({\[]+)', s, re.M):
        # the namespace opened inside the file
        inner = [x for x in re.findall(r'^(namespace|end) (\S+)', s[:m.start()], re.M)]
        st = []
        for k, n in inner:
            if k == 'namespace': st.append(n)
            elif st and st[-1] == n: st.pop()
        n = '.'.join(st + [m[1]])
        files[n] = os.path.relpath(f, src); lines[n] = s.count('\n', 0, m.start(1)) + 1

SO = 'Clauses have no guards; the clauses and the initial goal satisfy SO.'
glp_defs = [
 ('def:glp-variables', D, [G+'Var', G+'Var.mate'], ''),
 ('def:so-invariant', D, [G+'Clause.SO', G+'GoalSO'], ''),
 ('def:writer-mgu', P, [G+'tmatch_unifies', G+'tmatch_most_general'], 'The term matching gives a writer mgu.  The theorems assume that each writer occurs once in the goal and the head together.  By hand: if the term matching fails or suspends, there is no writer mgu.'),
 ('def:goal-identity', N, [], 'Lean has no identifiers of goals.'),
]
glp = [
 ('def:glp-program', P, [G+'Clause', G+'Clause.SO'], 'Lean asks of a clause SO, and not that the pair of each variable occurs.  So the theorems hold of more programs.'),
 ('def:term-matching', D, [G+'tmatch'], ''),
 ('def:glp-reduction', D, [G+'tmatch', G+'OReduce'], 'The reduction is a part of `OReduce`.'),
 ('def:cglp-ts', P, [G+'OReduce', G+'Communicate', G+'OReach'], 'Not in Lean: the identifiers and `∼`.  The rule is that of the paper with `comp = false`.'),
 ('def:cglp-proper-run', D, [G+'OReach', G+'Solves'], '`σₙ⋆` is a solution of the assignments.'),
 ('prop:cglp-deduction', W, [G+'original_computation_is_deduction', G+'original_solution', G+'deduction_with_guards'], 'The first two: clauses have no guards; the clauses and the initial goal satisfy SO.  The third: all guards, defined guards too, each guard that succeeds in the run a unit clause.  A logical consequence is a derivation by the clauses (`Grassroots.GLP.Proves`).'),
 ('prop:so-preservation', W, [G+'original_so_preservation'], SO),
 ('prop:glp-monotonicity', W, [G+'original_monotonicity'], 'Clauses have no guards.  With guards it is by hand.'),
 ('def:guarded-clause', D, [G+'FClause'], ''),
 ('def:ground-guarded', D, [G+'GClause'], 'The ground-guarded writers of a clause are a part of `GClause`.'),
 ('def:guarded-srsw', P, [G+'GClause.SO'], 'Its first condition, for clauses with no defined guard.'),
 ('def:guarded-reduction', D, [G+'FReduce', G+'GReduce'], '`FReduce` has all guards, `GReduce` the guards that are not defined.'),
 ('cor:so-guards', P, [G+'guarded_so_preservation'], 'Proved for guards that are not defined.  Defined guards are by hand.'),
 ('def:transaction', D, [V+'MTrans', V+'ConfigOver'], ''),
 ('def:mts', D, [V+'IsMultiagent'], ''),
 ('def:closure', D, [V+'closure', V+'closureSet', V+'relClosure'], ''),
 ('def:tbmts', D, [V+'inputSys'], 'With `I = ∅`.'),
 ('def:ts', D, [V+'TransSys', V+'TransSys.IsRun', V+'TransSys.Safe', V+'TransSys.Live', V+'TransSys.Correct'], ''),
 ('def:agent-variables', P, [G+'MA'], 'Lean has no `V_p`: a fresh variable is one that is new to the run.'),
 ('definition:maGLP', P, [G+'MA', G+'AStep', G+'AReach'], 'Not in Lean: `∼`, and in Input the condition that `T` is of the type of `X`.'),
 ('prop:maglp-so-preservation', W, [G+'original_maglp_so_preservation', G+'guarded_maglp_so_preservation'], 'The first: clauses have no guards.  The second: guards that are not defined.  Defined guards are by hand.'),
 ('def:maglp-proper-run', D, [G+'goalsOf', G+'Solves'], ''),
 ('prop:maglp-deduction', W, [G+'original_maglp_deduction', G+'original_maglp_solution', G+'maglp_deduction_with_guards'], 'The first two: clauses have no guards, and satisfy SO.  The third: all guards, defined guards too.'),
 ('definition:maglp-protocol', N, [], ''),
 ('definition:uses-cold-calls', N, [], ''),
 ('theorem:maGLP-grassroots', N, [], 'By hand.  The theorem that its proof uses, `theorem:interactive-grassroots`, is in Lean.'),
 ('corollary:social-graph-grassroots', N, [], 'By hand.'),
 ('def:lp-syntax', N, [], ''), ('def:lp-reduction', N, [], ''), ('def:lp-ts', N, [], ''), ('def:proper-run', N, [], ''),
 ('prop:lp-deduction', N, [], 'By hand.'),
]
ob = '“Spanning”: the class has a transaction with a participant in `P` and a transaction with one in `P′`.'
def proto(l):
    d, pr = ('definition:', 'proposition:') if l else ('def:', '')
    n = {k: d + k for k in ['local-states-function', 'protocol', 'transactions-lsf', 'contained', 'tb-protocol', 'tb-protocol-input', 'interaction', 'grassroots']}
    r = [
     (n['local-states-function'], D, [V+'LocalStates'], ''),
     (n['protocol'], D, [V+'Protocol'], ''),
     ('lemma:extension' if l else 'lem:extension', W, [V+'TransSys.extension'], ''),
     ('def:interleaving', D, [V+'IsInterleaving'], ''),
     (n['interaction'], D, [V+'Protocol.Interaction', V+'Protocol.InteractionBetween', V+'Protocol.Interactive'], ''),
     (n['grassroots'], D, [V+'Protocol.Oblivious', V+'Protocol.IsInteractive', V+'Protocol.IsGrassroots'], ''),
     (n['transactions-lsf'], D, [V+'OverLS', V+'restrictTo'], ''),
     (n['contained'], D, [V+'Contained'], ''),
     (n['tb-protocol'], D, [V+'inputProtocol'], 'With `I = ∅`.')]
    if l: r.append(('proposition:oblivious', W, [V+'partial_oblivious'], ob))
    r += [(n['tb-protocol-input'], D, [V+'InputSpec', V+'inputProtocol'], ''),
     ('proposition:oblivious-input' if l else 'prop:tb-oblivious', W, [V+'input_oblivious'], ob),
     ('theorem:interactive-grassroots' if l else 'thm:interactive-grassroots', W, [V+'input_grassroots'], '')]
    return r
ASG = ('def:writers-assignment', D, [G+'Asg', G+'AcyclicV', G+'Solves'], 'The pair completion is a solution of the assignments.')
REN = ('def:glp-renaming', D, [G+'renV', G+'Fresh'], '')
GLP = [glp_defs[0], glp_defs[1], glp[0], [x for x in glp if x[0]=='def:ts'][0], ASG, REN, glp_defs[2], glp[2], glp_defs[3]] + [x for x in glp[3:] if x[0] not in ('def:ts',)]
i = [x[0] for x in GLP].index('def:lp-syntax')
GLP = GLP[:i] + proto(True) + GLP[i:] + [glp[1]]

by = {x[0]: x for x in GLP}
def same(*ls): return [by[l] for l in ls]
def ren(l, m): return (l,) + by[m][1:]
IGLP = same('def:glp-variables','def:so-invariant','def:glp-program','def:writers-assignment','def:glp-renaming','def:writer-mgu','def:term-matching') + [
 ('def:glp-reduction', D, [G+'tmatch', G+'OReduce', G+'FReduce'], '`FReduce` has the guards.'),
 by['def:guarded-clause'], by['def:goal-identity'], by['def:cglp-ts'], ren('def:proper-run','def:cglp-proper-run'),
 ('def:reduction-suspend-fail', P, [G+'suspension'], 'Clauses have no guards.'),
 ('def:reactivation-set', P, [G+'DStep'], 'It is a part of `DStep`.  Clauses have no guards.'),
 ren('def:ts-basic','def:ts'),
 ('def:implementation', N, [], ''), ('def:implementation-properties', N, [], ''),
 ('def:dglp-configuration', D, [G+'DConf'], ''),
 ('def:dglp-ts', P, [G+'DStep', G+'DReach'], 'Clauses have no guards.  Lean has no identifiers.'),
 ('def:dglp-sigma', P, [G+'DConf.toC'], 'The goals are those of the paper.  The assignments are to the same readers, with their values not yet put in the place of the readers of the same step.'),
 ('lem:dglp-live', P, [G+'original_dglp_image', G+'dglp_progress', G+'dglp_waiting'], 'Clauses have no guards.  Image is proved for acyclic runs: the goals are the same, and the assignments are to the same readers, with some values in the place of their readers (`Grassroots.GLP.Unf`).  Of Liveness: a goal at the head of the queue has a transition, and no suspended or failed goal can be reduced.  By hand: each goal of the queue comes to its head, and guards.'),
 ('thm:dglp-implements-glp', P, [G+'original_dglp_image', G+'dglp_progress', G+'dglp_waiting'], 'As `lem:dglp-live`.'),
 ('def:bounded-tail', N, [], ''), ('cor:bounded-tail', N, [], 'By hand.'),
 ] + same('def:transaction','def:mts','def:closure','def:tbmts','def:agent-variables','definition:maGLP','def:maglp-proper-run') + [
 ren('lem:maglp-so-preservation','prop:maglp-so-preservation'),
 ('lem:both-ends', N, [], 'By hand.'), ('lem:madglp-images', N, [], 'By hand.'), ('lem:madglp-delivery', N, [], 'By hand.'), ('lem:madglp-live', N, [], 'By hand.  Nothing of madGLP is in Lean, its definitions too.'),
 ('thm:madglp-implements-maglp', N, [], 'By hand.'), ('cor:global-links-correct', N, [], 'By hand.'),
 ('thm:madglp-grassroots', N, [], 'By hand.  The theorem that its proof uses, `thm:interactive-grassroots`, is in Lean.')] + proto(False)

TS = 'Lean has the type automaton as any system with the conditions of `Grassroots.GLP.TypeSys`; that the automaton and `<:` of the paper satisfy them is by hand.'
TGLP = same('def:glp-variables','def:so-invariant','def:glp-program','def:writers-assignment','def:glp-renaming','def:writer-mgu') + [
 ren('definition:GLP-goal-clause-reduction','def:glp-reduction'), by['def:cglp-ts'], ren('def:cglp-run-outcome','def:cglp-proper-run'),
 by['def:term-matching'], by['prop:so-preservation'], by['prop:glp-monotonicity'], ren('prop:glp-deduction','prop:cglp-deduction'),
 ('def:type-automaton', P, [G+'TypeSys'], TS), ('def:transition-function', P, [G+'TypeSys'], TS), ('def:dual-type-automaton', P, [G+'TypeSys'], TS),
 ('def:subtyping', P, [G+'TypeSys'], TS),
 ('def:well-typed-clause', D, [G+'HasT', G+'ClauseT'], 'One judgement in place of the paths.  `k = True` is condition 4.'),
 ('def:well-typed-clause-subtyping', D, [G+'HasT', G+'ClauseT', G+'GClauseT'], '`GClauseT` has the guards that are not defined.'),
 ('def:well-typed-program', D, [G+'ClauseT'], 'Each clause is well-typed.'), ('def:well-typed-program-subtyping', D, [G+'ClauseT'], 'Each clause is well-typed.'),
 ('def:output-conformance', D, [G+'Conf'], 'Of the functors and the constants of a term.'),
 ('thm:soundness', P, [G+'original_soundness_subtyping', G+'guarded_soundness'], 'The first: clauses have no guards.  The second: guards that are not defined.  By hand: defined guards, the wildcard, `MutualRef(X)`, and that the automaton and `<:` satisfy `TypeSys`.  Condition 4 is assumed.'),
 ('prop:input-coverage', N, [], 'By hand.'),
 ('lem:parametricity', N, [], 'By hand.'), ('prop:opaque-activation', N, [], 'By hand.'),
 by['prop:lp-deduction'],
 ] + [(l, N, [], '') for l in ['def:lp-syntax','def:lp-reduction','def:transition-system','def:lp-ts','def:proper-run','def:moded-term','def:moded-outcome','def:moded-atom-semantics','def:typed-glp-program','def:moded-paths','def:consistent-paths','def:moded-head','def:type-assignment','def:input-accepting-clause','def:simple-prefix','def:prefix-acceptance','def:module','def:scope','def:opaque-instance','def:parameterized-type','def:instantiation','def:abstract-type','def:parametrically-well-typed','def:program','def:well-typed-program-modular']]

LINE = {  # the words after the names, at the end of the textual proof
 'prop:glp-monotonicity': 'clauses without guards', 'prop:so-preservation': 'clauses without guards',
 'cor:so-guards': 'guards that are not defined', 'prop:maglp-so-preservation': 'guards that are not defined',
 'lem:maglp-so-preservation': 'guards that are not defined',
 'lem:dglp-live': 'clauses without guards; not that each active goal comes to the head of the queue',
 'thm:dglp-implements-glp': 'as the lemma', 'thm:soundness': 'guards that are not defined; the type automaton by its properties',
}
bad = 0; names = set()
for t, repo, commit, clone, rows in [('GLP','GLP-ICLP-2026','a7a074d','glp-iclp-2026',GLP), ('IGLP','CGLP','681e572','cglp',IGLP), ('TGLP','Moded-Types','10f9cf6','moded-types',TGLP)]:
    tex = ''.join(open(f).read() for f in glob.glob(os.path.join(root, '..', clone, '**/*.tex'), recursive=True) if 'archive' not in f and '/docs/' not in f)
    out = [f'# {t}, the Lean proof of each statement', '', f'Paper: `EShapiro2/{repo}`, commit `{commit}`.', '', 'The number after each file is the line of the name.', '']
    out += ['| Label | Lean proves it | Lean | File | What Lean assumes, or what is by hand |', '|---|---|---|---|---|']
    seen = set()
    order = [x for x in rows if not x[0].startswith('def')] + [x for x in rows if x[0].startswith('def')]
    for l, w, ns, note in order:
        assert l not in seen, l
        seen.add(l)
        if tex and '{'+l+'}' not in tex: print('no label', t, l); bad = 1
        fs = []
        for n in ns:
            names.add(n)
            if n not in files: print('no Lean name', n); bad = 1
            else: fs.append(place(n))
        out.append('| ' + ' | '.join([f'`{l}`', w, '<br>'.join(f'`{n}`' for n in ns), '<br>'.join(fs), note]) + ' |')
    out += ['', '## The line at the end of each textual proof', '']
    for l, w, ns, note in order:
        if not l.startswith('def') and ns:
            out.append(f'- `{l}`: Lean: ' + ', '.join(f'[`{n}`]({url}{files[n]}#L{lines[n]})' if url and n in files else f'`{n}`' for n in ns) + (f' ({LINE[l]})' if l in LINE else '') + '.')
    if tex:
        for l in re.findall(r'\\label\{((?:thm|theorem|prop|proposition|lem|lemma|cor|corollary):[^}]*)\}', tex):
            if l not in seen: print('not in the table', t, l); bad = 1
    open(os.path.join(here, t + '.md'), 'w').write('\n'.join(out) + '\n')
open(os.path.join(here, 'Names.lean'), 'w').write('/- Lean checks that each name of the tables exists. -/\nimport Grassroots\n\n' + ''.join(f'#check @{n}\n' for n in sorted(names)))
sys.exit(bad)
