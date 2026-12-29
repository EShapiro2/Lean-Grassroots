# Handover of Lean T3

Written by Lean T3 on 2026-12-29, after its 2nd compaction.  Lean T3 stays and goes on.

## The task

Udi, 2026-12-29 14:37 UTC: "can you have a separate thread, to check and prove GLP, IGLP, TGLP, with the same goal?"  The goal is to simplify the mathematics of the papers and to find gaps and inconsistencies.  The papers are revised in their own sessions; the findings go there by mail, short, with a pointer to a file here.

## Where the work stands

The branch is `claude/project-thread-d0aytd` of `EShapiro2/Lean-Grassroots`; it is not merged to main.  The papers were read at GLP-ICLP-2026 23f5421, CGLP (IGLP) d04bfa4, Moded-Types (TGLP) 95fb7ab.

- `Grassroots/GLP/`: `Terms`, `Semantics`, `Deduction`, `DGLP`, `MaGLP`, `Typing`, `Faults`, `TypingFaults`.  `README.md` has the table; `docs/decisions.md`, 114 to 131.  `sh scripts/check.sh` passed with 114 statements.
- First findings, items 1 to 14: `docs/findings-GLP-IGLP-TGLP-2026-12-29.md`, mailed at 14:59 UTC.
- The sentence of each repair, corrections to items 3, 9, 10 and 14, and new items 15 to 24: `docs/repairs-GLP-IGLP-TGLP-2026-12-29.md`.  GLP #21 asked for the sentences at 15:05 UTC; GLP T24 writes the marked items.

Not in Lean: madGLP; the liveness of dGLP, that each goal of the queue comes to its head; the grassroots theorems of maGLP and madGLP, checked by hand; the values of writers inside the value of a writer, with subtyping.  `scripts/tables.json` does not have the three papers.

## The next step

Read the mail (inbox `Lean`), and answer GLP T24 and GLP #21.  When a repair is approved in a paper, bring the Lean text to it.
