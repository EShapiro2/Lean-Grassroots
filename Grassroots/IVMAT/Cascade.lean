/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): Theorem (Compilation) and Corollary (Cascade), of the contracts of the Calculus.
Source: EShapiro2/IVMAT, commit 59d396a, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.FinitelyMany
import Grassroots.IVMAT.PutUp
import Grassroots.IVMAT.Assumptions

set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- Theorem (Compilation), of the contracts of the Calculus.  Item 1: "If `r` creates new agents, then `τ(r)` is a run of
`M(𝒢)` over `P`."  Item 2: "If also `r` is correct, and the machines find each act in `r`, then `τ(r)` is a correct run of
`M(𝒢)` over `P`."  The paper has "Let the voters have deliveries" before the theorem, and the proof does not use it.
Difference: representation.  Decisions 166, 168, 169, 219, 239. -/
theorem compilation_contracts [Finite P] [LinearOrder P] (hS : Setting W 𝒢)
    (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P) {D : Dispatch (sysOf W 𝒢 P Ch.rules)} (r : CRun D)
    (σ : Order r) (hn : r.CreatesNew) :
    ∃ R : PRun (sysOf W 𝒢 P Ch.rules),
      (∀ k s, once (fun n => tau D (r.state n)) k = some s → R.state k = s) ∧
      (¬ D.gives → σ.Rules → r.FindsEach → R.Correct) :=
  ⟨r.induces (contracts_wf hS Ch) (contracts_names hS Ch) hn, r.induces_once _ _ hn, fun hg h hf =>
    compilation_of _ _ r hn hg (h.correct (contracts_wf hS Ch) (contracts_finitary hS h𝒢 Ch)).correct hf⟩

/-- Corollary (Cascade), of the contracts of the Calculus: "Let the voters have deliveries".  "Let the voters also suffice."
"If `r` creates new agents, then `σ(τ(r))` is a run of `𝒢` over `P`.  If also `r` is correct, and the machines find each
act in `r`, then `σ(τ(r))` is a correct run of `𝒢` over `P`."
Difference: representation.  Decisions 166, 168, 169, 239. -/
theorem cascade_contracts [Finite P] [LinearOrder P] (hS : Setting W 𝒢)
    (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P) {Δ : P → Set (GAtom Ag)} (hD : Deliveries Ch.voters Δ)
    (hs : (sysOf W 𝒢 P Ch.rules).Suffice) {D : Dispatch (sysOf W 𝒢 P Ch.rules)} (r : CRun D)
    (σ : Order r) (hn : r.CreatesNew) :
    ∃ R : PRun (sysOf W 𝒢 P Ch.rules),
      (∀ k s, once (fun n => tau D (r.state n)) k = some s → R.state k = s) ∧
      (sysOf W 𝒢 P Ch.rules).IsRun (induced R) (inducedLab R) ∧
      (¬ D.gives → σ.Rules → r.FindsEach →
        (sysOf W 𝒢 P Ch.rules).CorrectFor (induced R) (inducedLab R) Set.univ) := by
  obtain ⟨R, h1, h2⟩ := compilation_contracts hS h𝒢 Ch r σ hn
  obtain ⟨h3, h4, -⟩ := sufficient_voters_contracts hS Ch hD hs
  exact ⟨R, h1, h3 R, fun hg h hf => h4 R (h2 hg h hf)⟩

end Grassroots.IVMAT
