/-
Digital Realisation of Grassroots Contracts, Section 3: Theorem (Digital realisation).
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 73fef94, main.tex.

In that text the runs of `𝒢^D` are by the operational semantics of the Calculus, and the theorem
is of the map `μ`.  `DigitalG.lean` has the theorem of an earlier text, 3d22ca37.
Lean has the Calculus at edf61ff5: derived predicates and operated agents are not in it.
-/
import Grassroots.Digital.RetextSetting

namespace Grassroots.Digital

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

/-- Theorem (Digital realisation).  "The map `μ` carries each run of `𝒢^D` over `P` to a run of
`𝒢` over `P`, and each correct run to a correct run."
`𝒢^D` is the image of `𝒢` under `μ⁻¹`, and `W.pull μ` is the world in which a computable atom `s`
is true of an agent if and only if `μ(s)` is in `W`.  The theorem has no hypothesis on `𝒢`. -/
theorem mu_run (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (μ ν : String ≃ String)
    (r : Run (W.pull μ) (Contract.retext μ.symm ν.symm '' 𝒢) P) :
    ∃ r' : Run W 𝒢 P,
      (∀ n, r'.state n = (r.state n).retext μ) ∧
      (∀ n, r'.label n = (r.label n).map (Label.retext μ ν)) ∧
      (r.Correct → r'.Correct) :=
  have h := Contract.image_retext_cancel (e_cancel' μ) (e_cancel' ν) 𝒢
  ⟨(r.retext μ ν).cast h, fun _ => rfl, fun _ => rfl,
    fun hc => Run.cast_correct _ _ (Run.retext_correct μ ν r hc)⟩

/-- The converse, which the paper does not have: each run of `𝒢` over `P` is the image under `μ`
of a run of `𝒢^D` over `P`, and each correct run of a correct run. -/
theorem mu_run_onto (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag)
    (μ ν : String ≃ String) (r' : Run W 𝒢 P) :
    ∃ r : Run (W.pull μ) (Contract.retext μ.symm ν.symm '' 𝒢) P,
      (∀ n, r'.state n = (r.state n).retext μ) ∧ (r'.Correct → r.Correct) := by
  have key : ∀ W0 : World TS Ag, (W.pull μ).pull μ.symm = W0 → ∀ r' : Run W0 𝒢 P,
      ∃ r : Run (W.pull μ) (Contract.retext μ.symm ν.symm '' 𝒢) P,
        (∀ n, r'.state n = (r.state n).retext μ) ∧ (r'.Correct → r.Correct) := by
    rintro _ rfl r'
    exact ⟨r'.retext μ.symm ν.symm,
      fun n => (State.retext_cancel (e_cancel' μ) (r'.state n)).symm,
      Run.retext_correct μ.symm ν.symm r'⟩
  exact key W (World.pull_pull W μ) r'

end Grassroots.Digital
