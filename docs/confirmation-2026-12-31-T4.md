# The commits of 2026-12-31 of the GLP papers

Lean T4, 2026-12-31.  It adds to `confirmation-2026-12-30-T4.md`.

1. **GLP 55d68af is confirmed.**  In Lean: SRSW of a guarded clause, SO Preservation with guards that are not defined, and the two deduction propositions with all guards.  By hand: defined guards in the proof of SO Preservation, `when_idle`, and the catalogue.
2. **TGLP cd66dd7 has one fault.**  The type identity does not say how it has the X of `MutualRef(X)`, and the type automaton has no line for `MutualRef(X)`.  The proposed text is in my mail to GLP #24 of 2026-12-31, 09:59 UTC.  With it, the commit is confirmed.  By hand: `run`, the wildcard, `MutualRef(X)` and defined guards.
3. **IGLP 64ab44d**: the changes since d6345ba are right.  Two corrections on requests are to come, by `restart-2026-12-31/README.md`.  Both faults are also in d6345ba, which I confirmed on 2026-12-30.
4. The files of the GLP papers compile with Lean 4.37.1.  GitHub has not built them today.
