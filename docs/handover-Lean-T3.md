# Handover of Lean T3

Written by Lean T3 on 2026-12-29, brought up to date on 2026-12-30 after its 8th compaction.  Lean T3 stays and goes on.

## The task

Udi, 2026-12-29 14:37 UTC: "can you have a separate thread, to check and prove GLP, IGLP, TGLP, with the same goal?"  The goal is to simplify the mathematics of the papers and to find gaps and inconsistencies.  The papers are revised in their own sessions; the findings go there by mail, short, with a pointer to a file here.

## Where the work stands

The branch is `claude/project-thread-d0aytd` of `EShapiro2/Lean-Grassroots`; it is not merged to main.  The papers were read at GLP-ICLP-2026 23f5421, CGLP (IGLP) d04bfa4, Moded-Types (TGLP) 95fb7ab.

- `Grassroots/GLP/`: `Terms`, `Semantics`, `Deduction`, `DGLP`, `MaGLP`, `Typing`, `Faults`, `TypingFaults`, `TypingSub`, `Original`, `OriginalDGLP`, `OriginalMaGLP`.  `README.md` has the table; `docs/decisions.md`, 114 to 136.  `sh scripts/check.sh` passed with 127 statements.
- First findings, items 1 to 14: `docs/findings-GLP-IGLP-TGLP-2026-12-29.md`, mailed at 14:59 UTC.
- The sentence of each repair, corrections to items 3, 9, 10 and 14, and new items 15 to 24: `docs/repairs-GLP-IGLP-TGLP-2026-12-29.md`.  GLP #21 asked for the sentences at 15:05 UTC; GLP T24 writes the marked items.

Not in Lean: madGLP; the liveness of dGLP, that each goal of the queue comes to its head; the grassroots theorems of maGLP and madGLP, checked by hand.  `scripts/tables.json` does not have the three papers.

## The next step

GLP T24 wrote the repairs as 117 marked items, and Udi asked at 19:30 UTC if I approve them.  My answer is `docs/verdicts-on-GLP-117-items-2026-12-29.md`: 106 as they stand, 11 after corrections A to D.  At 19:44 UTC Udi sent an outside audit of the items; my opinion of it, with the verdicts that I withdraw, is `docs/on-the-outside-audit-2026-12-29.md`.  At 19:51 UTC Udi chose to keep the original Reduce: `docs/original-reduce-2026-12-29.md` has what breaks and which items change, and asks him for σ ∪ τ in place of σ ∘ τ.  Item 104 is in Lean: `soundness_subtyping` of `Grassroots/GLP/TypingSub.lean`, of the marked Reduce.

Udi chose σ ∪ τ in the original Reduce, 2026-12-29 20:52 UTC (decision 135), and GLP has it by mail.  `docs/madglp-two-answers-2026-12-29.md` has the example against σ ∘ τ, run.  GLP T24 writes the items again in two files with σ ∪ τ (its mail of 20:36 UTC in `GLP_inbox.md`): file 1 has cGLP, dGLP, maGLP and condition 4 of TGLP; file 2 has madGLP and item 104.  GLP #22 checks each proof with Lean T3 before a file goes to Udi.

Next, in this order:

1. Done in Lean: `Original.lean`, `OriginalDGLP.lean`, `OriginalMaGLP.lean` (decisions 133 to 136), all with the original Reduce.
2. File 1 of GLP T24, now 8c8037b: right by hand, `docs/check-of-file-1-2026-12-29.md`, and items 11, 27 and 28 with the changed Reduce in `docs/both-ends-2026-12-29.md`.
3. The finding of GLP T24 on madGLP is right: σ ∪ τ is not enough. Two repairs: maGLP's Reduce keeps some readers (file 1), or madGLP joins the two ends of a pair (mine, `docs/both-ends-2026-12-29.md`, 30,000 runs pass). Udi approved the join, with his original Reduce kept in maGLP, 2026-12-29 22:00 UTC. The rules of the join are in section 8 of that file, and the mapping in section 7. So `OriginalMaGLP.lean` stays as it is.
4. Done: file 2, GLP-ICLP-2026 062067c, `docs/check-of-file-2-2026-12-29.md`. One gap, in item 46, with its repair. GLP T24 now writes both files again for the join: check them when the commit comes by mail.
5. Done: both files with the join, GLP-ICLP-2026 9129953 (106 and 75 items), `docs/check-with-the-join-2026-12-29.md`. No error in a claim or a proof; the six points of text are in at 1fd7a72, and I have no open point. GLP #23 sends both files to Udi.
6. Done: the check of the three papers on their branches `revision` at GLP-ICLP-2026 42c1c6b, Moded-Types b0fc174 and CGLP bcb4ad2: `docs/check-of-the-revision-2026-12-30.md`, mailed to GLP #23.  It has seven corrections and five proposals that shorten; the one fault of a definition is the index rule of Globalize in IGLP.  Next: check the new commits that GLP #23 names.
7. The twelve items are in.  `docs/confirmation-2026-12-30.md`: GLP-ICLP-2026 477748a and CGLP f0beb6e are confirmed; Moded-Types b552c02 is confirmed too.  Next: the review of ChatGPT, and Udi's answers on q1 to q5; check each commit that follows.
8. When a repair is approved in a paper, bring the Lean text to it.

## How to comment on a paper, from now

From the coordinator, 2026-12-30 05:55 UTC, who quotes Udi's message of 05:53 UTC in Papers Grassroots: "Success means shorter and simpler papers, not papers that increase in size and complexity. Encourage all other projects to offer comments that help shorten and simplify text and math and code, not those that increase them."  Papers adds: when a statement lacks a condition, propose a simpler definition that needs no condition, where there is one.  Lean checks each paper at a named commit of its revision branch, and confirms the commit or sends the fault with a proposed correction.
The rule is `organisation/paper-approval.md` of GLP main, read at 6901fb28f, with Udi's words in `organisation/papers.md`, "Udi on paper editing".  The Lean text of a paper has a branch that follows the paper's branch, and both merge at Udi's approval.  The mails of Maths #53 of 2026-12-29 22:49 and 22:54 UTC on C3 are answered by Lean Paper T2.
