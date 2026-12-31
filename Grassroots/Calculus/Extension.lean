/-
Grassroots Contracts Calculus, Section 5 and Appendix A: Lemma (Extension).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 8fec415b,
sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Observations
import Grassroots.Calculus.Countable
import Mathlib.Data.Nat.Pairing

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem Imp.agents_finite (C : Imp TS) : C.agents.Finite := by
  refine (((List.finite_toSet C.head).image (fun l => l.agent)).union
    ((List.finite_toSet C.body).image (fun l => l.agent))).subset ?_
  rintro x (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr ⟨l, hl, rfl⟩

section Construction
variable (W 𝒢 P) (σ : ℕ → Act TS Ag)

open Classical in
/-- A round considers the acts in the order of the enumeration: from the place `x.2` on, the first
act that may be taken in the state `x.1`. -/
noncomputable def extNext (x : State TS Ag × ℕ) : Option (Act TS Ag × ℕ) :=
  if h : ∃ k, x.2 ≤ k ∧ MayBeTaken W 𝒢 P x.1 (σ k) then some (σ (Nat.find h), Nat.find h)
  else none

variable {W 𝒢 P σ}

theorem extNext_some {x : State TS Ag × ℕ} {a : Act TS Ag} {k : ℕ}
    (h : extNext W 𝒢 P σ x = some (a, k)) :
    x.2 ≤ k ∧ a = σ k ∧ MayBeTaken W 𝒢 P x.1 a ∧
      ∀ k', x.2 ≤ k' → MayBeTaken W 𝒢 P x.1 (σ k') → k ≤ k' := by
  classical
  unfold extNext at h
  split_ifs at h with hex
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(Nat.find_spec hex).1, rfl, (Nat.find_spec hex).2,
    fun k' h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩

theorem extNext_none {x : State TS Ag × ℕ} (h : extNext W 𝒢 P σ x = none) :
    ∀ k, x.2 ≤ k → ¬ MayBeTaken W 𝒢 P x.1 (σ k) := by
  classical
  unfold extNext at h
  split_ifs at h with hex
  intro k hk he
  exact hex ⟨k, hk, he⟩

variable (W 𝒢 P σ)

/-- The states of the extension, each with its place in the enumeration. -/
noncomputable def extSeq (s0 : State TS Ag) : ℕ → State TS Ag × ℕ
  | 0 => (s0, 0)
  | m + 1 =>
    match extNext W 𝒢 P σ (extSeq s0 m) with
    | some (a, k) =>
      (⟨produce (sig 𝒢) (extSeq s0 m).1.conf (a.head W (sig 𝒢)),
        {x ∈ (extSeq s0 m).1.wills | x.2 ≠ a.volition W (sig 𝒢)}⟩, k + 1)
    | none => extSeq s0 m

/-- The extension of a run `r` with `L` transitions: "Extend the run in rounds." -/
noncomputable def extRun (r : Run W 𝒢 P) (L : ℕ) (hL : ∀ m, m < L → r.label m ≠ none) :
    Run W 𝒢 P where
  state m := if m ≤ L then r.state m else (extSeq W 𝒢 P σ (r.state L) (m - L)).1
  label m := if m < L then r.label m
    else (extNext W 𝒢 P σ (extSeq W 𝒢 P σ (r.state L) (m - L))).map (fun y => Label.act y.1)
  init := by simp [r.init]
  step := by
    intro m l hl
    by_cases hm : m < L
    · simp only [hm, ite_true] at hl
      have h1 : m ≤ L := Nat.le_of_lt hm
      have h2 : m + 1 ≤ L := hm
      simp only [h1, h2, ite_true]
      exact r.step m l hl
    · simp only [hm, ite_false] at hl
      have hm' : L ≤ m := Nat.le_of_not_lt hm
      have hs : (if m ≤ L then r.state m else (extSeq W 𝒢 P σ (r.state L) (m - L)).1) =
          (extSeq W 𝒢 P σ (r.state L) (m - L)).1 := by
        split_ifs with h
        · have : m = L := Nat.le_antisymm h hm'
          subst this
          simp [extSeq]
        · rfl
      have h3 : ¬ (m + 1 ≤ L) := by omega
      have h4 : m + 1 - L = (m - L) + 1 := by omega
      simp only [h3, ite_false, hs, h4]
      cases hn : extNext W 𝒢 P σ (extSeq W 𝒢 P σ (r.state L) (m - L)) with
      | none => simp [hn] at hl
      | some y =>
        obtain ⟨a, k⟩ := y
        simp only [hn, Option.map_some, Option.some.injEq] at hl
        subst hl
        simp only [extSeq, hn]
        exact Step.act (extNext_some hn).2.2.1
  stop := by
    intro m hl
    by_cases hm : m < L
    · simp only [hm, ite_true] at hl
      exact absurd hl (hL m hm)
    · simp only [hm, ite_false] at hl
      have hm' : L ≤ m := Nat.le_of_not_lt hm
      have hs : (if m ≤ L then r.state m else (extSeq W 𝒢 P σ (r.state L) (m - L)).1) =
          (extSeq W 𝒢 P σ (r.state L) (m - L)).1 := by
        split_ifs with h
        · have : m = L := Nat.le_antisymm h hm'
          subst this
          simp [extSeq]
        · rfl
      have h3 : ¬ (m + 1 ≤ L) := by omega
      have h3' : ¬ (m + 1 < L) := by omega
      have h4 : m + 1 - L = (m - L) + 1 := by omega
      have hn : extNext W 𝒢 P σ (extSeq W 𝒢 P σ (r.state L) (m - L)) = none := by
        cases hn : extNext W 𝒢 P σ (extSeq W 𝒢 P σ (r.state L) (m - L)) with
        | none => rfl
        | some y => simp [hn] at hl
      have hseq : extSeq W 𝒢 P σ (r.state L) ((m - L) + 1) =
          extSeq W 𝒢 P σ (r.state L) (m - L) := by
        simp only [extSeq, hn]
      simp only [h3, h3', ite_false, hs, h4, hseq, hn, Option.map_none, and_self]

variable {W 𝒢 P σ}

theorem extRun_state {r : Run W 𝒢 P} {L : ℕ} {hL : ∀ m, m < L → r.label m ≠ none} (d : ℕ) :
    (extRun W 𝒢 P σ r L hL).state (L + d) = (extSeq W 𝒢 P σ (r.state L) d).1 := by
  show (if L + d ≤ L then r.state (L + d) else (extSeq W 𝒢 P σ (r.state L) (L + d - L)).1) = _
  split_ifs with h
  · have : d = 0 := by omega
    subst this
    simp [extSeq]
  · simp

theorem extRun_label {r : Run W 𝒢 P} {L : ℕ} {hL : ∀ m, m < L → r.label m ≠ none} (d : ℕ) :
    (extRun W 𝒢 P σ r L hL).label (L + d) =
      (extNext W 𝒢 P σ (extSeq W 𝒢 P σ (r.state L) d)).map (fun y => Label.act y.1) := by
  show (if L + d < L then r.label (L + d) else _) = _
  have : ¬ (L + d < L) := by omega
  simp [this]

theorem extRun_isPrefix {r : Run W 𝒢 P} {L : ℕ} {hL : ∀ m, m < L → r.label m ≠ none}
    (hend : r.label L = none) : r.IsPrefix (extRun W 𝒢 P σ r L hL) := by
  refine ⟨L, hend, fun m hm => ?_, fun m hm => ?_⟩
  · show r.label m = if m < L then r.label m else _
    simp [hm]
  · show r.state m = if m ≤ L then r.state m else _
    simp [hm]

/-- The extension is correct, if each act is at infinitely many places of `σ`. -/
theorem extRun_correct (hS : ContractSet.WellFormed 𝒢) {r : Run W 𝒢 P} {L : ℕ}
    {hL : ∀ m, m < L → r.label m ≠ none}
    (hσ : ∀ a : Act TS Ag, a.IsAct W 𝒢 → ∀ N, ∃ k, N ≤ k ∧ a.Agree (σ k)) :
    (extRun W 𝒢 P σ r L hL).Correct := by
  intro g n hen
  by_contra hno
  push Not at hno
  -- from the transition `L + d0` on
  set d0 := n with hd0
  have hen' : ∀ d, d0 ≤ d → MayBeTaken W 𝒢 P (extSeq W 𝒢 P σ (r.state L) d).1 g := by
    intro d hd
    have := hen (L + d) (by omega)
    rwa [extRun_state] at this
  obtain ⟨K, hK, hσK⟩ := hσ g (hen' d0 (Nat.le_refl _)).isAct (extSeq W 𝒢 P σ (r.state L) d0).2
  have key : ∀ j, (extSeq W 𝒢 P σ (r.state L) (d0 + j)).2 ≤ K ∧
      (extSeq W 𝒢 P σ (r.state L) d0).2 + j ≤ (extSeq W 𝒢 P σ (r.state L) (d0 + j)).2 := by
    intro j
    induction j with
    | zero => exact ⟨hK, Nat.le_refl _⟩
    | succ j ih =>
      have he := hσK.mayBeTaken hS (hen' (d0 + j) (Nat.le_add_right _ _))
      cases hn : extNext W 𝒢 P σ (extSeq W 𝒢 P σ (r.state L) (d0 + j)) with
      | none => exact absurd he (extNext_none hn K ih.1)
      | some y =>
        obtain ⟨a, k⟩ := y
        obtain ⟨h1, h2, -, h4⟩ := extNext_some hn
        have hkK : k ≤ K := h4 K ih.1 he
        have hne : k ≠ K := by
          rintro rfl
          have hl := extRun_label (r := r) (L := L) (hL := hL) (σ := σ) (d0 + j)
          rw [hn] at hl
          exact hno (L + (d0 + j)) (by omega) a hl ((h2 ▸ hσK : g.Agree a).same _)
        have hseq : (extSeq W 𝒢 P σ (r.state L) (d0 + (j + 1))).2 = k + 1 := by
          show (extSeq W 𝒢 P σ (r.state L) ((d0 + j) + 1)).2 = _
          simp only [extSeq, hn]
        rw [hseq]
        constructor <;> omega
  have := key (K + 1)
  omega

end Construction

/-- A finite run has a number of transitions. -/
theorem Run.Finite.exists_length {r : Run W 𝒢 P} (h : r.Finite) :
    ∃ L, r.label L = none ∧ ∀ m, m < L → r.label m ≠ none := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

/-- Lemma (Extension).  "Every finite run of `𝒢` over `P` is a prefix of a correct run of `𝒢`
over `P`."
Difference: representation, widening.  Decisions 14, 15.
Implies: By decision 14 a finite run is a run with `r.Finite`.  `r.IsPrefix r'` is that `r'` has
the states and the transitions of `r` first.  `hS` is that `𝒢` is a well-formed set of contracts. -/
theorem extension (hS : ContractSet.WellFormed 𝒢) (r : Run W 𝒢 P) (hfin : r.Finite) :
    ∃ r' : Run W 𝒢 P, r.IsPrefix r' ∧ r'.Correct := by
  obtain ⟨L, hend, hL⟩ := hfin.exists_length
  obtain ⟨σ, hσ⟩ := exists_schedule hS W
  exact ⟨extRun W 𝒢 P σ r L hL, extRun_isPrefix hend, extRun_correct hS hσ⟩

end Grassroots.Calculus
