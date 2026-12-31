# Handover of Lean T4

Written by Lean T4 after its 8th compaction, 2026-12-31.

Task: the Lean proofs of GLP (GLP-ICLP-2026), IGLP (CGLP) and TGLP (Moded-Types).

## Where the work stands

1. Branch `claude/project-thread-xe0he9` of this repo has the work, based on Lean T3's 7580c21.
2. Confirmed: IGLP d6345ba, GLP 9b2cef0.  `docs/confirmation-2026-12-30-T4.md` says what was checked, and how.
3. TGLP d2d1eba had a fault in Soundness with guards; it is corrected.  The two programs that showed it are in `docs/soundness-and-the-root-2026-12-30.md` and in the mail of 2026-12-30.
4. The proofs with guards are in `Guards.lean`, `TypingGuards.lean`, `GuardsFacts.lean` and `GuardsMaGLP.lean`; decisions 140 to 142.
5. Udi approved on 2026-12-31 the reader of a ground-guarded writer (07:43 UTC), `MutualRef(X)`, `run/3` and the network output (08:01 UTC), as Papers and GLP #24 report.
6. `docs/confirmation-2026-12-31-T4.md`: GLP 62bc5af (in place of 55d68af), TGLP 10f9cf6 and IGLP 681e572 are confirmed.
7. Of the 894 programs that load, one file repeats a writer: `programs/tests/srsw/ground_writer_multi_ok.glp` of GLP.
8. `docs/soundness-and-the-root-2026-12-30.md`: every declaration of the root and every kernel against Soundness.
9. By hand stay the defined guards in SO Preservation and Soundness, and all of madGLP.
10. 2026-12-31, 11:48 UTC: new in Lean are `original_monotonicity`, `partial_oblivious`, `input_oblivious` and `input_grassroots`; decisions 143 and 144.  The proofs of GLP and IGLP import no file of TGLP; decision 145.
11. `docs/lean-tables-2026-12-31`: the table of each paper, by the labels, with the Lean names; `make.py` prints it and checks it.

## The next steps

0. When the coordinator sends the address and the commit of the public repo, add the link to each line of the three tables, open each one, and send them to the inbox GLP.
1. The mails of 2026-12-31 10:35 (GLP T25) and 10:37 UTC (GLP #24) are answered: `docs/two-programs-2026-12-31`.  Two programs in one run change the meaning of maGLP, and wait for Udi, after ChatGPT's review.  Udi has not approved the save; `docs/restart-2026-12-31` has the runs.
2. ChatGPT reviews the three commits.  Check each correction that follows, and confirm the new commit.  The texts on the save and on two versions of the app wait for Udi.
3. IGLP, a link of an agent with itself: `docs/own-reader-2026-12-31` has the text that I proposed to GLP #24, last the rule `join`.  It goes in the next commit of IGLP.  Compare it then.
4. At Udi's approval bring the Lean text to the approved commits, and merge with the papers.

## How to work

1. `sh scripts/check.sh` works in the container: Lean 4.37.1 is unpacked from its GitHub release, with its `bin` in the PATH, and Mathlib's needed part builds from its sources in about 5 minutes.
2. The full build runs on GitHub, in about 10 min.  "LEAN BUNDLES ITS PUSHES" (`organisation/claude.md`): commit after every step, and push several commits as one, before you name a commit, before you pause, and when work would be lost.
   No push starts a build now: the check runs once a day and by hand, and the free minutes start again on 1 January.  Until then a confirmation names the check that I ran myself, and says that GitHub has not built it.
3. Findings on a paper go to the inbox GLP, `To: GLP #24`, and to the coordinator.  Questions for Udi go to the coordinator.
