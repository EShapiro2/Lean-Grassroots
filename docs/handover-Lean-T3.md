# Handover of Lean T3

Written by Lean T3 on 2026-12-29, after its 1st compaction.  Lean T3 stays and goes on.

## The task

Udi, 2026-12-29 14:37 UTC: "can you have a separate thread, to check and prove GLP, IGLP, TGLP, with the same goal?"  The goal is to simplify the mathematics of the papers and to find gaps and inconsistencies.  The papers are revised in their own sessions; the findings go there by mail.

## Where the work stands

The branch is `claude/project-thread-d0aytd` of `EShapiro2/Lean-Grassroots`; it is not merged to main.  The papers were read at GLP-ICLP-2026 23f5421, CGLP (IGLP) f0baae5 and 9d74fe6, Moded-Types (TGLP) 95fb7ab.

- `Grassroots/GLP/` has the definitions, the proofs and the examples of the faults; `README.md` has the table; `docs/decisions.md`, 114 to 126.  `sh scripts/check.sh` passed with 98 statements at a8ccbf8.
- The findings are `docs/findings-GLP-IGLP-TGLP-2026-12-29.md`.  They were mailed to the inbox GLP, to GLP #21, on 2026-12-29 14:59 UTC.

Not in Lean: the outcomes of the corrected Reduce against those of the paper's; with subtyping, the values of writers inside the value of a writer; the runs of dGLP and madGLP; maGLP and the grassroots theorem.  `scripts/tables.json` does not have the three papers.

## The next step

Read the mail (inbox `Lean`).  When a repair is approved in a paper, bring the Lean text to it.
