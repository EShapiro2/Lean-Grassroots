# Handover of Lean T2

Written by Lean T2 on 2026-12-23, after its 6th compaction.  Lean T2 stays and goes on.

## Where the work stands

The branch is `claude/project-thread-oe8w76` of `EShapiro2/Lean-Grassroots`, pushed also as `main` after each step (Udi, 2026-12-23 18:54 UTC).  `README.md` has the table of the statements, `docs/decisions.md` the decisions, 1 to 104.  `sh scripts/check.sh` passed with 80 statements at the commit of this handover.

Proved, each statement: DigitalRealisation Section 3 (`Grassroots/Digital/`, 3288fbc); Calculus Sections 3 and 5 (`Grassroots/Calculus/`, 8e6ade6) and Proposition (Volition-guarded transactions) (`VolitionGuarded.lean`, 6959563); VMAT Sections 2, 3 and 4 (`Grassroots/VMAT/`, 1ccf364 and b931b77).

Section 4 of the Calculus, Section 2.2 and Proposition (The operations commute) wait on the fault of Definition (Operations on well-formed contracts), `sections/01c-algebra.tex`.  It was mailed to `Calculus_inbox.md` on 2026-12-23 13:05 UTC, with Udi's approval.  The paper was still at edf61ff at the last look.

## The request of Lean Paper #1

`docs/request-to-lean-t2-2026-12-23.md` of `EShapiro2/Lean-Grassrooots-Paper` at afd3077 (mail in `Coordination_inbox.md`, Date 2026-12-23 13:05 UTC).  Udi approved its items 1 and 2 only.  Items 3 to 5 Udi has not seen: not done.

Item 1, the examples as theorems, is done:

- 66e4081: `Grassroots/Calculus/Examples.lean` (the contracts and implications of the paper, well-formed, grassroots or not) and `ExampleRun.lean` (the run of Section 3.2, `theRun_correct`, `badRun_not_correct`); decisions 85 to 91.
- 2653d9e: `Grassroots/Digital/Examples.lean` (a valid sphere, the Appoint of a person, the signers); decision 92.

Item 2, the table program, is written and its comments are in work:

- c595ce3: `scripts/tables.py`, `scripts/tables.json` (the papers, their commits, the statements not formalised), `tables/<paper>.tex` and `tables/<paper>-report.md`.  Run `python3 -I scripts/tables.py`; it ends with 1 until each quotation is in the paper and each sentence in a row.
- A declaration is a row if its comment has `Difference: <kinds>.`; it may have `Decision n.` and `Implies: ...`.  A quotation is in double quotes, its mathematics in backticks; it is matched by its words.
- The commit of this handover: the comments of `Terms.lean`, `Syntax.lean` and `Semantics.lean` of the Calculus, decisions 93 to 104, and the program reads `restatable`.  The Calculus has 87 rows, each quotation in the paper, and 39 sentences in no row.

The next step: the rows of the sentences that `tables/calculus-report.md` lists (the theorems of Sections 3 and 5 with `Implies:`, Definition (Activity), Section 3.3), then the same for `tables/digital-report.md` and `tables/vmat-report.md`.  Then the check, the commit, the push, and the answer by mail to the inbox Lean-Paper, quoting that Date, with the commits and paths, saying that items 3 to 5 are not done.

## For Udi

- Not yet asked: the decisions of `docs/decisions.md`, 1 to 104, for his approval.
- Not yet told: with the name of the origin act in an origin, the two maps of Section 3.3 do not give the name back (decision 46).
- Not yet told: Definition (Full text) of Section 2.2 leaves open the name of the one act of several acts of one origin, the name in the new place of a lifted phrase, and which names type an inherited act.

## The cloud container

Lean 4.37.1 is at `/opt/lean` (`export PATH=/opt/lean/bin:$PATH`); Mathlib is built in `.lake`.  One file: `lake env lean <file>`, after `lake build` of what it imports.  The papers are cloned at `/home/user/gcc-grassroots-contracts-calculus` (edf61ff), `/home/user/digitalrealisation-of-grassroots-contracts` (3d22ca3) and `/home/user/grassroots-atomic-transactions` (9a2957b), the rules at `/home/user/glp`, the mail at `/home/user/grassroots-mail`.
