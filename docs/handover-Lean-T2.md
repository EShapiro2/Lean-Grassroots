# Handover of Lean T2

Written by Lean T2 on 2026-12-23, on emerging from its 1st compaction.  Lean T2 stays and goes on.

## Where the work stands

The branch is `claude/project-thread-oe8w76` of `EShapiro2/Lean-Grassroots`; `main` does not exist.  It has the work of Lean T1 (`docs/handover-Lean-T1.md`, commit 3183869).

Done, commit 56161d3: DigitalRealisation Section 3, in `Grassroots/Digital/`.

- `Contracts.lean`: the sphere, Digital Proxy, Appoint, `𝒢^D`, what Section 3 assumes (`Sphere.Valid`).
- `Acts.lean`: the reading, D1, D2, ready, the result, Appoint of `p`, the corresponding act, `μ` on volitions, runs of `𝒢^D` over `P^h`.
- `Facts.lean`, `Appoint.lean`: the facts of an act of `𝒢` and of an Appoint.
- `Projection.lean`: Lemma (Projection), `projection_represented` and `projection_ready`.
- `Realisation.lean`: Theorem (Digital realisation), `digital_realisation`.

These are of any set of contracts `𝒢'`, with `𝒢'` and Digital Proxy as `𝒢^D` (decision 25).

Done after it: the theorem of the paper's Digital `G`, with the map `μ` on the terms (decisions 38 to 43).

- `Retext.lean`: a map of the canonical texts on terms, atoms, implications and contracts.
- `RetextSemantics.lean`: the world `W.pull e`; the map on acts, configurations, volitions, states and runs; `Run.retext`, `Run.retext_correct`.
- `RetextSetting.lean`: `Setting.pull`, the contracts Digital `G` are a set of contracts as `𝒢` is.
- `DigitalG.lean`: `digitalOf`, `digitalSet`, `digitalWorld`, `Sphere.ValidOf`, and `projection_represented_mu`, `projection_ready_mu`, `digital_realisation_mu`.

`sh scripts/check.sh` passed with 19 statements.  `README.md` has the table.

## The next step

Bring Udi the two matters below.  Then, by the plan Udi approved: Calculus Sections 2 and 4, VMAT Sections 2 and 3 with the Proposition on volition-guarded transactions, VMAT Section 4.

## For Udi, not yet asked

- The decisions of `docs/decisions.md`, 1 to 43, for his approval.
- Whether the branch is merged to `main`.

## The cloud container

Lean 4.37.1 is at `/opt/lean` (`export PATH=/opt/lean/bin:$PATH`); Mathlib is built in `.lake`.  One file: `lake env lean <file>`, after `lake build` of what it imports.  The papers are cloned at `/home/user/gcc-grassroots-contracts-calculus` (edf61ff) and `/home/user/digitalrealisation-of-grassroots-contracts` (3d22ca3), the rules at `/home/user/glp`.
