/-
Grassroots Contracts: The Digital Sphere, Section 3: Definition (Correct digital realisation),
Theorem (Digital realisation) and Corollary (Atomic transactions).
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit db67f26a, main.tex.
-/
import Grassroots.Digital.RetextSetting
import Grassroots.Calculus.VolitionGuarded

namespace Grassroots.Digital

open Grassroots.Calculus Grassroots.VMAT

variable {TS : TypeSystem} {Ag : Type}

/-! ## The definition -/

/-- A transition of `𝒢` over `P`: its two states, its label, and that it is by one of the three rules of
the Calculus. -/
@[ext] structure Trans (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) where
  src : State TS Ag
  label : Label TS Ag
  dst : State TS Ag
  step : Step W 𝒢 P src label dst

/-- What a transition of `ℋ`, with label `l`, and its image, with label `l′`, have in common.
"a transition and its image:" "are by the same rule;" "are of the same agent, if the rule is Will or
Unwill;" "take acts with the same participants and the same sets of guards, if the rule is Act."
Difference: none. -/
def SameRule (W' W : World TS Ag) (ℋ 𝒢 : Set (Contract TS)) : Label TS Ag → Label TS Ag → Prop
  | .will p _, .will q _ => p = q
  | .unwill p _, .unwill q _ => p = q
  | .act a, .act b => a.participants W' = b.participants W ∧ a.guardSets W' ℋ = b.guardSets W 𝒢
  | _, _ => False

section Definition
variable {W' W : World TS Ag} {ℋ 𝒢 : Set (Contract TS)} {P : Set Ag}

/-- The transition `n` of a run. -/
def _root_.Grassroots.Calculus.Run.trans (r : Run W 𝒢 P) (n : ℕ) (l : Label TS Ag)
    (h : r.label n = some l) : Trans W 𝒢 P := ⟨r.state n, l, r.state (n + 1), r.step n l h⟩

/-- `ν` carries the run `r` to the run `r′`.
"The map `ν` is applied to a run at each transition."
Difference: representation.  Decision 14. -/
def Carries (ν : Trans W' ℋ P → Trans W 𝒢 P) (r : Run W' ℋ P) (r' : Run W 𝒢 P) : Prop :=
  ∀ n, (r.label n = none → r'.label n = none) ∧
    ∀ l (h : r.label n = some l), ∃ l' h', r'.trans n l' h' = ν (r.trans n l h)

variable (W' W ℋ 𝒢)

/-- "The set `ℋ` is a correct digital realisation of `𝒢` by `ν`".
"Let `ℋ` be a set of contracts as in Definition Set of contracts of the Calculus.  For each finite nonempty
`P ⊂ Π`, let `ν` map the transitions of `ℋ` over `P` to transitions of `𝒢` over `P`"  "`ν` maps the
runs of `ℋ` over `P` one-to-one onto the runs of `𝒢` over `P`, and the correct runs onto the correct
runs."
Difference: representation.  Decision 142. -/
structure CorrectRealisation (ν : ∀ P : Set Ag, Trans W' ℋ P → Trans W 𝒢 P) : Prop where
  setting : Setting W' ℋ
  rule : ∀ P : Set Ag, P.Finite → P.Nonempty → ∀ t, SameRule W' W ℋ 𝒢 t.label (ν P t).label
  maps : ∀ P : Set Ag, P.Finite → P.Nonempty → ∀ r, ∃! r', Carries (ν P) r r'
  onto : ∀ P : Set Ag, P.Finite → P.Nonempty → ∀ r', ∃! r, Carries (ν P) r r'
  correct : ∀ P : Set Ag, P.Finite → P.Nonempty → ∀ r r', Carries (ν P) r r' →
    (r.Correct ↔ r'.Correct)

end Definition

/-! ## The map `μ` -/

/-- `𝒢^D`, the contracts Digital `G` for `G ∈ 𝒢`: each `G` with the `T` that `μ` carries to `T′` for
each canonical text `T′`, and the name that `ν` carries to `n` for each name `n` of a contract.
"The set `𝒢^D` has the contracts Digital `G` for `G ∈ 𝒢`, no two of them with the same canonical text."
Difference: representation.  Decisions 39, 40, 41. -/
def digitalSet (μ ν : String ≃ String) (𝒢 : Set (Contract TS)) : Set (Contract TS) :=
  Contract.retext μ.symm ν.symm '' 𝒢

theorem Label.retext_cancel {f g ν ν' : String → String} (h : ∀ s, g (f s) = s)
    (hν : ∀ s, ν' (ν s) = s) (l : Label TS Ag) :
    Label.retext g ν' (Label.retext f ν l) = l := by
  cases l <;> simp only [Label.retext, Volition.retext_cancel h, Act.retext_cancel h hν]

variable (μ ν : String ≃ String) {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- `μ` of a transition.
"So `μ` is applied to atoms, implications, local states, configurations, volitions, states, transitions and
runs, with `μ(⟨C, A ⊢ h⟩) = ⟨μ(C), A ⊢ μ(h)⟩`."
Difference: none. -/
def mu (P : Set Ag) (t : Trans (W.pull μ) (digitalSet μ ν 𝒢) P) : Trans W 𝒢 P where
  src := t.src.retext μ
  label := t.label.retext μ ν
  dst := t.dst.retext μ
  step := by
    have := t.step.retext μ ν
    rwa [show Contract.retext μ ν '' digitalSet μ ν 𝒢 = 𝒢 from
      Contract.image_retext_cancel (e_cancel' μ) (e_cancel' ν) 𝒢] at this

theorem carries_mu_iff {r : Run (W.pull μ) (digitalSet μ ν 𝒢) P} {r' : Run W 𝒢 P} :
    Carries (mu μ ν P) r r' ↔ ∀ n, r'.state n = (r.state n).retext μ ∧
      r'.label n = (r.label n).map (Label.retext μ ν) := by
  constructor
  · intro h
    have hl : ∀ n, r'.label n = (r.label n).map (Label.retext μ ν) := by
      intro n
      rcases hn : r.label n with _ | l
      · exact (h n).1 hn
      · obtain ⟨l', h', ht⟩ := (h n).2 l hn
        rw [h', show l' = _ from congrArg Trans.label ht]
        rfl
    intro n
    refine ⟨?_, hl n⟩
    induction n with
    | zero => rw [r.init, r'.init, State.retext_initial]
    | succ n ih =>
      rcases hn : r.label n with _ | l
      · rw [(r.stop n hn).1, (r'.stop n ((h n).1 hn)).1, ih]
      · obtain ⟨l', h', ht⟩ := (h n).2 l hn
        exact congrArg Trans.dst ht
  · intro h n
    refine ⟨fun hn => by rw [(h n).2, hn]; rfl, fun l hn => ?_⟩
    refine ⟨l.retext μ ν, by rw [(h n).2, hn]; rfl, ?_⟩
    exact Trans.ext (h n).1 rfl (h (n + 1)).1

theorem run_ext {W : World TS Ag} {𝒢 : Set (Contract TS)} {r r' : Run W 𝒢 P}
    (hs : ∀ n, r.state n = r'.state n) (hl : ∀ n, r.label n = r'.label n) : r = r' := by
  cases r
  cases r'
  obtain rfl := funext hs
  obtain rfl := funext hl
  rfl

/-- `μ` carries each run of `𝒢^D` over `P` to a run of `𝒢` over `P`, and each correct run to a
correct run.
"It carries the finite runs of `𝒢^D` over `P` one-to-one onto those of `𝒢`."  "An infinite run is determined by
its finite prefixes, so the same holds of the infinite runs."  "So it carries the correct runs onto the
correct runs."  Decision 142. -/
theorem mu_run (r : Run (W.pull μ) (digitalSet μ ν 𝒢) P) :
    ∃ r' : Run W 𝒢 P, Carries (mu μ ν P) r r' ∧ (r.Correct → r'.Correct) :=
  have h := Contract.image_retext_cancel (e_cancel' μ) (e_cancel' ν) 𝒢
  ⟨(r.retext μ ν).cast h, (carries_mu_iff μ ν).2 fun _ => ⟨rfl, rfl⟩,
    fun hc => Run.cast_correct _ _ (Run.retext_correct μ ν r hc)⟩

/-- Each run of `𝒢` over `P` is `μ` of a run of `𝒢^D` over `P`, and each correct run of a correct
run.
Decision 142. -/
theorem mu_run_onto (r' : Run W 𝒢 P) :
    ∃ r : Run (W.pull μ) (digitalSet μ ν 𝒢) P,
      Carries (mu μ ν P) r r' ∧ (r'.Correct → r.Correct) := by
  have key : ∀ W0 : World TS Ag, (W.pull μ).pull μ.symm = W0 → ∀ r' : Run W0 𝒢 P,
      ∃ r : Run (W.pull μ) (digitalSet μ ν 𝒢) P,
        (∀ n, r'.state n = (r.state n).retext μ ∧
          r'.label n = (r.label n).map (Label.retext μ ν)) ∧ (r'.Correct → r.Correct) := by
    rintro _ rfl r'
    refine ⟨r'.retext μ.symm ν.symm, fun n => ⟨?_, ?_⟩, Run.retext_correct μ.symm ν.symm r'⟩
    · exact (State.retext_cancel (e_cancel' μ) (r'.state n)).symm
    · show r'.label n = ((r'.label n).map (Label.retext μ.symm ν.symm)).map (Label.retext μ ν)
      rcases r'.label n with _ | l
      · rfl
      · exact congrArg some (Label.retext_cancel (e_cancel' μ) (e_cancel' ν) l).symm
  obtain ⟨r, h, hc⟩ := key W (World.pull_pull W μ) r'
  exact ⟨r, (carries_mu_iff μ ν).2 h, hc⟩

/-- Theorem (Digital realisation).
"The set `𝒢^D` is a correct digital realisation of `𝒢` by `μ`."
Difference: representation.  Decisions 39, 40, 41, 42. -/
theorem digital_realisation (h𝒢 : Setting W 𝒢) :
    CorrectRealisation (W.pull μ) W (digitalSet μ ν 𝒢) 𝒢 (mu μ ν) where
  setting := h𝒢.pull μ ν
  rule := by
    intro P _ _ t
    show SameRule _ _ _ _ t.label (t.label.retext μ ν)
    rcases t.label with ⟨p, i⟩ | ⟨p, i⟩ | a
    · exact rfl
    · exact rfl
    · refine ⟨(Act.retext_participants W μ ν a).symm, ?_⟩
      have h := Act.guardSets_retext μ ν (W := W) (𝒢 := digitalSet μ ν 𝒢) a
      rw [show Contract.retext μ ν '' digitalSet μ ν 𝒢 = 𝒢 from Contract.image_retext_cancel (e_cancel' μ) (e_cancel' ν) 𝒢] at h
      exact h.symm
  maps := by
    intro P _ _ r
    obtain ⟨r', h, -⟩ := mu_run μ ν r
    refine ⟨r', h, fun r2 h2 => run_ext (fun n => ?_) (fun n => ?_)⟩
    · rw [((carries_mu_iff μ ν).1 h n).1, ((carries_mu_iff μ ν).1 h2 n).1]
    · rw [((carries_mu_iff μ ν).1 h n).2, ((carries_mu_iff μ ν).1 h2 n).2]
  onto := by
    intro P _ _ r'
    obtain ⟨r, h, -⟩ := mu_run_onto μ ν r'
    refine ⟨r, h, fun r2 h2 => run_ext (fun n => ?_) (fun n => ?_)⟩
    · have h3 := ((carries_mu_iff μ ν).1 h n).1.symm.trans ((carries_mu_iff μ ν).1 h2 n).1
      exact (Function.LeftInverse.injective (g := State.retext μ.symm)
        (State.retext_cancel (e_cancel μ)) h3).symm
    · have h3 := ((carries_mu_iff μ ν).1 h n).2.symm.trans ((carries_mu_iff μ ν).1 h2 n).2
      exact (Option.map_injective (Function.LeftInverse.injective (g := Label.retext μ.symm ν.symm)
        (Label.retext_cancel (e_cancel μ) (e_cancel ν))) h3).symm
  correct := by
    intro P _ _ r r' h
    obtain ⟨r1, h1, hc1⟩ := mu_run μ ν r
    obtain ⟨r2, h2, hc2⟩ := mu_run_onto μ ν r'
    have e1 : r1 = r' := run_ext
      (fun n => by rw [((carries_mu_iff μ ν).1 h n).1, ((carries_mu_iff μ ν).1 h1 n).1])
      (fun n => by rw [((carries_mu_iff μ ν).1 h n).2, ((carries_mu_iff μ ν).1 h1 n).2])
    have e2 : r2 = r := run_ext
      (fun n => Function.LeftInverse.injective (g := State.retext μ.symm)
        (State.retext_cancel (e_cancel μ))
        (((carries_mu_iff μ ν).1 h2 n).1.symm.trans ((carries_mu_iff μ ν).1 h n).1))
      (fun n => Option.map_injective (Function.LeftInverse.injective
        (g := Label.retext μ.symm ν.symm) (Label.retext_cancel (e_cancel μ) (e_cancel ν)))
        (((carries_mu_iff μ ν).1 h2 n).2.symm.trans ((carries_mu_iff μ ν).1 h n).2))
    subst e1 e2
    exact ⟨hc1, hc2⟩

/-- Corollary (Atomic transactions).
"The agent configurations of each run of `𝒢^D` over `P` are a safe run of a protocol of
volition-guarded multiagent atomic transactions."
Difference: representation.  Decisions 39, 40, 41, 42, 77. -/
theorem atomic_transactions (h𝒢 : Setting W 𝒢)
    (r : Run (W.pull μ) (digitalSet μ ν 𝒢) P) :
    ((vgProtocol (h𝒢.pull μ ν).wf (W.pull μ)).sys P).IsRun r.agentConfigs ∧
      ((vgProtocol (h𝒢.pull μ ν).wf (W.pull μ)).sys P).Safe r.agentConfigs :=
  volition_guarded_safe (h𝒢.pull μ ν).wf r

end Grassroots.Digital
