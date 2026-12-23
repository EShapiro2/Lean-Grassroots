# Handover of Lean T2

Written by Lean T2 on 2026-12-23, after its 5th compaction.  Lean T2 stays and goes on.

## Where the work stands

The branch is `claude/project-thread-oe8w76` of `EShapiro2/Lean-Grassroots`.  `README.md` has the table of the statements, `docs/decisions.md` the decisions, 1 to 84.  `sh scripts/check.sh` passed with 56 statements at the commit of this handover.

Done before the 3rd compaction:

- DigitalRealisation Section 3, `Grassroots/Digital/`, commit 3288fbc: Lemma (Projection) and Theorem (Digital realisation), of the paper's Digital `G`.
- Calculus Sections 3 and 5, `Grassroots/Calculus/`, commits 92e61fb, 283adf7, b80bc66 (`Projections.lean`), 8e6ade6 (`Wards.lean`).

Done after the 3rd, VMAT Sections 2 and 3, `Grassroots/VMAT/`, of `EShapiro2/Grassroots-atomic-transactions` at 9a2957b:

- e99e18b: `Transactions.lean` (Section 2.1), `TransitionSystems.lean` with Lemma (Extension), `TransSys.extension`.
- 14547a3: `Closure.lean`, `Volitional.lean` with `vmSys` and Lemma (Enabled Classes).
- 87c87db: `scripts/check.sh` passes a statement that depends on some of Lean's three axioms.
- 4d7df89: `Protocols.lean` with Proposition (Coalescence).
- 5ca6d26: `Interleavings.lean` (`interleaving_safe`, `interleaving_live`), `TransactionsBased.lean` with `tb_oblivious`.
- 1ccf364: `VolitionalProtocols.lean` with `vProtocol`, `volitional_containment`, `interleaving_safety`, `v_oblivious`, `guarded_oblivious`, `volitional_coalescence`.

After the 4th compaction, the Calculus's Proposition (Volition-guarded transactions), `sections/01b-contract-object.tex` line 175: `Grassroots/Calculus/Destutter.lean` (`once`) and `Grassroots/Calculus/VolitionGuarded.lean` (`InducesT`, `vgSpec`, `sameVol`, `localStates`, `vgProtocol`, `acfg`, `Run.agentConfigs`, `volition_guarded_safe`, `volition_guarded_correct`), decisions 73 to 77.

Then VMAT Section 4, `sections/platforms.tex`, `platform-sn.tex`, `platform-coins.tex`: `Grassroots/VMAT/Extending.lean` (what the two platforms share), `SocialGraph.lean` (commit 55e1789: `SG.mutuality`, `SG.volitionallyGrassroots`), `Coins.lean` (`GC.conservation`, `GC.volitionallyGrassroots`), decisions 78 to 84.  Each statement of VMAT Sections 2, 3 and 4 is proved.

## The next step

The request of Lean Paper #1, `docs/request-to-lean-t2-2026-12-23.md` of `EShapiro2/Lean-Grassrooots-Paper` at afd3077 (mail in `Coordination_inbox.md`, Date 2026-12-23 13:05 UTC).  Udi approved its items 1 and 2 only: the examples as theorems of Lean, the Calculus's first (a new `Grassroots/Calculus/Examples.lean`, nothing of it written yet), then the Digital Sphere's, and the table program.  Items 3 to 5 Udi has not seen: not done.  The answer is a mail to the inbox Lean-Paper, quoting that Date.

Section 4 of the Calculus, Section 2.2 and Proposition (The operations commute) wait on the fault of Definition (Operations on well-formed contracts), `sections/01c-algebra.tex`.  It was mailed to `Calculus_inbox.md` on 2026-12-23 13:05 UTC, with Udi's approval.  At 18:51 UTC the paper was still at edf61ff, with no reply.

## For Udi

- Udi approved on 2026-12-23 18:54 UTC that the branch is pushed as `main`.
- Not yet asked: the decisions of `docs/decisions.md`, 1 to 84, for his approval.
- Not yet told: with the name of the origin act in an origin, the two maps of Section 3.3 do not give the name back (decision 46).
- Not yet told: Definition (Full text) of Section 2.2 leaves open the name of the one act of several acts of one origin, the name in the new place of a lifted phrase, and which names type an inherited act.

## The cloud container

Lean 4.37.1 is at `/opt/lean` (`export PATH=/opt/lean/bin:$PATH`); Mathlib is built in `.lake`.  One file: `lake env lean <file>`, after `lake build` of what it imports.  The papers are cloned at `/home/user/gcc-grassroots-contracts-calculus` (edf61ff), `/home/user/digitalrealisation-of-grassroots-contracts` (3d22ca3) and `/home/user/grassroots-atomic-transactions` (9a2957b), the rules at `/home/user/glp`.
