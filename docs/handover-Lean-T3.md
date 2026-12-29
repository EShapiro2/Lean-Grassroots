# Handover of Lean T3

Written by Lean T3 on 2026-12-29, after its 5th compaction.  Lean T3 stays and goes on.

## The task

Udi, 2026-12-29 14:37 UTC: "can you have a separate thread, to check and prove GLP, IGLP, TGLP, with the same goal?"  The goal is to simplify the mathematics of the papers and to find gaps and inconsistencies.  The papers are revised in their own sessions; the findings go there by mail, short, with a pointer to a file here.

## Where the work stands

The branch is `claude/project-thread-d0aytd` of `EShapiro2/Lean-Grassroots`; it is not merged to main.  The papers were read at GLP-ICLP-2026 23f5421, CGLP (IGLP) d04bfa4, Moded-Types (TGLP) 95fb7ab.

- `Grassroots/GLP/`: `Terms`, `Semantics`, `Deduction`, `DGLP`, `MaGLP`, `Typing`, `Faults`, `TypingFaults`, `TypingSub`, `Original`, `OriginalDGLP`.  `README.md` has the table; `docs/decisions.md`, 114 to 135.  `sh scripts/check.sh` passed with 122 statements.
- First findings, items 1 to 14: `docs/findings-GLP-IGLP-TGLP-2026-12-29.md`, mailed at 14:59 UTC.
- The sentence of each repair, corrections to items 3, 9, 10 and 14, and new items 15 to 24: `docs/repairs-GLP-IGLP-TGLP-2026-12-29.md`.  GLP #21 asked for the sentences at 15:05 UTC; GLP T24 writes the marked items.

Not in Lean: madGLP; the liveness of dGLP, that each goal of the queue comes to its head; the grassroots theorems of maGLP and madGLP, checked by hand.  `scripts/tables.json` does not have the three papers.

## The next step

GLP T24 wrote the repairs as 117 marked items, and Udi asked at 19:30 UTC if I approve them.  My answer is `docs/verdicts-on-GLP-117-items-2026-12-29.md`: 106 as they stand, 11 after corrections A to D.  At 19:44 UTC Udi sent an outside audit of the items; my opinion of it, with the verdicts that I withdraw, is `docs/on-the-outside-audit-2026-12-29.md`.  At 19:51 UTC Udi chose to keep the original Reduce: `docs/original-reduce-2026-12-29.md` has what breaks and which items change, and asks him for σ ∪ τ in place of σ ∘ τ.  Item 104 is in Lean: `soundness_subtyping` of `Grassroots/GLP/TypingSub.lean`, of the marked Reduce.

Udi chose σ ∪ τ in the original Reduce, 2026-12-29 20:52 UTC (decision 135), and GLP has it by mail.  `docs/madglp-two-answers-2026-12-29.md` has the example against σ ∘ τ, run.  GLP T24 writes the items again in two files with σ ∪ τ (its mail of 20:36 UTC in `GLP_inbox.md`): file 1 has cGLP, dGLP, maGLP and condition 4 of TGLP; file 2 has madGLP and item 104.  GLP #22 checks each proof with Lean T3 before a file goes to Udi.

Next, in this order:

1. Done in Lean: `Original.lean` and `OriginalDGLP.lean` have the original Reduce, its theorems and dGLP.
2. The maGLP of item 46, with Start and with deduction for each agent from `M` alone.  `MStep.reduce` states Reduce on the whole list of goals, so the owner of the reduced goal is not fixed when two splits agree; the new text is to state it on the one goal.
3. Now: check file 1 of GLP T24, `docs/pending-2026-12-29/lean-findings/file-1-marked-items.md` of GLP-ICLP-2026 32e9f17, 99 items.  Its mail of 21:08 UTC asks for items 23, 24, 27, 28, 58 and 94.  Found until now: item 26 has a false step (A and Hθ̄ need not have a writer mgu); items 23, 24, 27 and 28 are right by hand; items 58 and 94 are still to be judged.  The verdicts go to `docs/check-of-file-1-2026-12-29.md`, then mail to GLP T24 and GLP #22.
4. When a repair is approved in a paper, bring the Lean text to it.
