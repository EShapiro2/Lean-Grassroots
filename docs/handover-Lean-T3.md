# Handover of Lean T3

Written by Lean T3 on 2026-12-29, after its 3rd compaction.  Lean T3 stays and goes on.

## The task

Udi, 2026-12-29 14:37 UTC: "can you have a separate thread, to check and prove GLP, IGLP, TGLP, with the same goal?"  The goal is to simplify the mathematics of the papers and to find gaps and inconsistencies.  The papers are revised in their own sessions; the findings go there by mail, short, with a pointer to a file here.

## Where the work stands

The branch is `claude/project-thread-d0aytd` of `EShapiro2/Lean-Grassroots`; it is not merged to main.  The papers were read at GLP-ICLP-2026 23f5421, CGLP (IGLP) d04bfa4, Moded-Types (TGLP) 95fb7ab.

- `Grassroots/GLP/`: `Terms`, `Semantics`, `Deduction`, `DGLP`, `MaGLP`, `Typing`, `Faults`, `TypingFaults`.  `README.md` has the table; `docs/decisions.md`, 114 to 131.  `sh scripts/check.sh` passed with 114 statements.
- First findings, items 1 to 14: `docs/findings-GLP-IGLP-TGLP-2026-12-29.md`, mailed at 14:59 UTC.
- The sentence of each repair, corrections to items 3, 9, 10 and 14, and new items 15 to 24: `docs/repairs-GLP-IGLP-TGLP-2026-12-29.md`.  GLP #21 asked for the sentences at 15:05 UTC; GLP T24 writes the marked items.

Not in Lean: madGLP; the liveness of dGLP, that each goal of the queue comes to its head; the grassroots theorems of maGLP and madGLP, checked by hand; the values of writers inside the value of a writer, with subtyping.  `scripts/tables.json` does not have the three papers.

## The next step

GLP T24 wrote the repairs as 117 marked items, and Udi asked at 19:30 UTC if I approve them.  My answer is `docs/verdicts-on-GLP-117-items-2026-12-29.md`: 106 as they stand, 11 after corrections A to D.  At 19:44 UTC Udi sent an outside audit of the items; my opinion of it, with the verdicts that I withdraw, is `docs/on-the-outside-audit-2026-12-29.md`.  At 19:51 UTC Udi chose to keep the original Reduce: `docs/original-reduce-2026-12-29.md` has what breaks and which items change, and asks him for σ ∪ τ in place of σ ∘ τ.  Next: `Semantics.lean` to the original rule; item 104 in Lean, begun in `Grassroots/GLP/TypingSub.lean`, which does not compile yet and is not committed, and a Lean text of the maGLP of item 46, with Start and with deduction for each agent from `M` alone; `MStep.reduce` states Reduce on the whole list of goals, so the owner of the reduced goal is not fixed when two splits of the list agree, and the new text is to state it on the one goal.  Read the mail (inbox `Lean`).  When a repair is approved in a paper, bring the Lean text to it.
