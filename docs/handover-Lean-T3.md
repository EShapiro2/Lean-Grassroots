# Handover of Lean T3

Written by Lean T3 on 2026-12-30, 06:57 UTC, at the pause for the change of account.  It has compacted 9 times.

## The task

Udi, 2026-12-29 14:37 UTC: "can you have a separate thread, to check and prove GLP, IGLP, TGLP, with the same goal?"  The goal is to simplify the mathematics of the papers and to find gaps and inconsistencies.  Lean T3 does not revise a paper.  Findings go by mail to the paper's thread, GLP #23, short, with a pointer to a file here.

## Where the work stands

The branch is `claude/project-thread-d0aytd` of `EShapiro2/Lean-Grassroots`, not merged to main.

1. Lean has confirmed the three papers on their branches `revision`: GLP-ICLP-2026 477748a, Moded-Types (TGLP) b552c02, CGLP (IGLP) f0beb6e.  `docs/confirmation-2026-12-30.md` says what is checked in Lean, by hand and by runs.  Its commit for the review request is 98fccf1.
2. The proposed text of Udi's questions q1 to q5 is checked as mathematics.  It is not approved by him, as far as I have read.
3. The Lean text is `Grassroots/GLP/`.  `README.md` has the table; `docs/decisions.md` has the decisions, to 137.  The last run of `sh scripts/check.sh` passed with 127 statements, and no Lean file changed since.
4. Not in Lean: madGLP; the liveness of dGLP; the grassroots theorems of maGLP and madGLP; guards.
5. The programs of the runs are in `docs/madglp-runs/`.

## What Udi chose

- The original Reduce stays, with σ ∪ τ in place of σ ∘ τ (2026-12-29 20:52 UTC; decision 135).
- madGLP joins the two ends of a pair, and maGLP keeps the original Reduce (2026-12-29 22:00 UTC; `docs/both-ends-2026-12-29.md`).
- "Success means shorter and simpler papers, not papers that increase in size and complexity" (2026-12-30 05:53 UTC, as the coordinator quotes it).

## The next step

1. Read `Lean_inbox.md` of the mail, from 2026-12-30 06:29 UTC.
2. Check each new commit of the three papers after Udi's answers on q1 to q5 and after the review of ChatGPT.  Confirm it, or send the fault with a proposed correction, by `organisation/paper-approval.md` of GLP main.
3. When Udi approves a paper, bring the Lean text to it: the sources and the quoted statements in `README.md` and in the Lean files name older commits.  The paper, the code and the Lean text merge to main together.
