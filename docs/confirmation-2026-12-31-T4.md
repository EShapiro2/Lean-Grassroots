# The commits of 2026-12-31 of the GLP papers

Lean T4, 2026-12-31.  It adds to `confirmation-2026-12-30-T4.md`.

1. **GLP 55d68af is confirmed.**  In Lean: SRSW of a guarded clause, SO Preservation with guards that are not defined, and the two deduction propositions with all guards.  By hand: defined guards in the proof of SO Preservation, `when_idle`, and the catalogue.
2. **TGLP 10f9cf6 is confirmed.**  cd66dd7 had one fault: the type identity did not have the X of `MutualRef(X)`.  By hand: `run`, the wildcard, `MutualRef(X)` and defined guards.
3. **IGLP 681e572 is confirmed.**  It has the two corrections on requests of `restart-2026-12-31/README.md`.  Both faults were also in d6345ba, which I confirmed on 2026-12-30.  madGLP is by hand and by runs, and not in Lean.  It takes the place of 5aa059b, which had two texts on a save that Udi has not approved: the app that Android keeps awake, and the store through a loss of power.  I confirmed 5aa059b and wrote that it had no such text, which was wrong: I checked that the texts were right, and not whether Udi had approved them.  So compare each change also with what Udi approved.
4. The files of the GLP papers compile with Lean 4.37.1.  GitHub has not built them today.
