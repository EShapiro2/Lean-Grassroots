# Handover of Lean T2

Written by Lean T2 on 2026-12-23, after its 6th compaction.  Lean T2 stays and goes on.

## Where the work stands

The branch is `claude/project-thread-oe8w76` of `EShapiro2/Lean-Grassroots`, pushed also as `main` after each step (Udi, 2026-12-23 18:54 UTC).  `README.md` has the table of the statements, `docs/decisions.md` the decisions, 1 to 113.  `sh scripts/check.sh` passed with 81 statements at the commit of this handover.

Proved, each statement: DigitalRealisation Section 3 (`Grassroots/Digital/`, 3288fbc); Calculus Sections 3 and 5 (`Grassroots/Calculus/`, 8e6ade6) and Proposition (Volition-guarded transactions) (`VolitionGuarded.lean`, 6959563); VMAT Sections 2, 3 and 4 (`Grassroots/VMAT/`, 1ccf364 and b931b77).

Section 4 of the Calculus, Section 2.2 and Proposition (The operations commute) wait on the fault of Definition (Operations on well-formed contracts), `sections/01c-algebra.tex`.  It was mailed to `Calculus_inbox.md` on 2026-12-23 13:05 UTC, with Udi's approval.  The paper was still at edf61ff at the last look.

## The request of Lean Paper #1

`docs/request-to-lean-t2-2026-12-23.md` of `EShapiro2/Lean-Grassrooots-Paper` at 179a141.  Udi approved its items 1 and 2 only, and both are done.  Items 3 to 5 Udi has not seen: not done.  The answer was mailed to the inbox Lean-Paper on 2026-12-23 19:33 UTC.

- Item 1, the examples as theorems: `Grassroots/Calculus/Examples.lean` and `ExampleRun.lean` (66e4081), `Grassroots/Digital/Examples.lean` (2653d9e); decisions 85 to 92.
- Item 2, the table program: `scripts/tables.py` and `scripts/tables.json` (c595ce3, 540525f, 22750e8).  `python3 -I scripts/tables.py` writes `tables/<paper>.tex` and `tables/<paper>-report.md`; `README.md`, "The tables", says how.  Rows: Calculus 158, Digital Sphere 34, VMAT 105; each quotation is in its paper and each sentence of a formalised definition or theorem is in a row.
- A declaration is a row if its comment has `Difference: <kinds>.`; it may have `Decision n.` and, a theorem, `Implies: ...`.  A new declaration of a paper gets these in its comment, and the tables are made again after the commit, so that they name it.
- Observation (Local state) is a theorem, `Run.local_state` (540525f).  The differences that Lean Paper #1 noted are in the rows and in decisions 110 to 113 (589fe6a).

## The mail

The inbox of this thread is `Lean` (`bash bin/mail-read Lean "Lean T2"` in `/home/user/grassroots-mail`).  Calculus T31 answered the fault on 2026-12-23 19:32 UTC: its fix is 6 marked items at bd7cd1c of the Calculus, not yet approved by Udi; it mails the commit when it is.  Lean T2 mailed it four more points of Sections 2.2 and 3.3 at 19:35 UTC (decisions 46 and 108).  This thread cannot nudge Lean Paper or Calculus T31: the coordinator passes the nudge.

The next step: read the mail; when Calculus T31 mails the commit, read the revised Definition (Operations on well-formed contracts) and write Section 4, Section 2.2 and Proposition (The operations commute) in Lean, with their rows.

## For Udi

- Not yet asked: the decisions of `docs/decisions.md`, 1 to 113.  By the method of the Lean Paper the authors read them as the rows of the tables.

## The cloud container

Lean 4.37.1 is at `/opt/lean` (`export PATH=/opt/lean/bin:$PATH`); Mathlib is built in `.lake`.  One file: `lake env lean <file>`, after `lake build` of what it imports.  The papers are cloned at `/home/user/gcc-grassroots-contracts-calculus` (edf61ff), `/home/user/digitalrealisation-of-grassroots-contracts` (3d22ca3) and `/home/user/grassroots-atomic-transactions` (9a2957b), the rules at `/home/user/glp`, the mail at `/home/user/grassroots-mail`.
