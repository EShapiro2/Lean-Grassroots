/-
Grassroots Contracts Calculus, Section 5 and Appendix A: Lemma (Extension).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5,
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

/-- The volition of an act has finitely many participants and a finite head. -/
theorem IsVolition.finite {i : Volition Ag} (h : IsVolition W 𝒢 i) :
    i.parts.Finite ∧ i.head.Finite := by
  obtain ⟨a, -, rfl⟩ := h
  refine ⟨(a.imp.agents_finite.image (fun x => W.agentOf (a.val x))).subset ?_,
    List.finite_toSet _⟩
  rintro p ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- "Let `i₁, i₂, …` enumerate them, with repetitions": each volition is at infinitely many
places of the enumeration. -/
theorem exists_schedule (W : World TS Ag) (𝒢 : Set (Contract TS)) :
    ∃ σ : ℕ → Volition Ag, ∀ i, IsVolition W 𝒢 i → ∀ N, ∃ k, N ≤ k ∧ σ k = i := by
  have := W.countable
  have hc : {i : Volition Ag | IsVolition W 𝒢 i}.Countable :=
    countable_finite_volitions.mono (fun i hi => IsVolition.finite hi)
  by_cases hne : {i : Volition Ag | IsVolition W 𝒢 i}.Nonempty
  · obtain ⟨f, hf⟩ := hc.exists_eq_range hne
    refine ⟨fun k => f (Nat.unpair k).1, fun i hi N => ?_⟩
    have : i ∈ Set.range f := by rw [← hf]; exact hi
    obtain ⟨j, rfl⟩ := this
    exact ⟨Nat.pair j N, Nat.right_le_pair j N, by simp⟩
  · refine ⟨fun _ => ⟨∅, ∅⟩, fun i hi => ?_⟩
    exact absurd ⟨i, hi⟩ hne

section Construction
variable (W 𝒢 P) (σ : ℕ → Volition Ag)

open Classical in
/-- A round: from the place `x.2` of the enumeration on, the first volition that is enabled in
the state `x.1`, with an act that has it and may be taken. -/
noncomputable def extNext (x : State Ag × ℕ) : Option (Act TS Ag × ℕ) :=
  if h : ∃ k, x.2 ≤ k ∧ Enabled W 𝒢 P x.1 (σ k) then
    some (Classical.choose (Nat.find_spec h).2, Nat.find h)
  else none

variable {W 𝒢 P σ}

theorem extNext_some {x : State Ag × ℕ} {a : Act TS Ag} {k : ℕ}
    (h : extNext W 𝒢 P σ x = some (a, k)) :
    x.2 ≤ k ∧ a.volition W = σ k ∧ MayBeTaken W 𝒢 P x.1 a ∧
      ∀ k', x.2 ≤ k' → Enabled W 𝒢 P x.1 (σ k') → k ≤ k' := by
  classical
  unfold extNext at h
  split_ifs at h with hex
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨(Nat.find_spec hex).1, (Classical.choose_spec (Nat.find_spec hex).2).1,
    (Classical.choose_spec (Nat.find_spec hex).2).2, fun k' h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩

theorem extNext_none {x : State Ag × ℕ} (h : extNext W 𝒢 P σ x = none) :
    ∀ k, x.2 ≤ k → ¬ Enabled W 𝒢 P x.1 (σ k) := by
  classical
  unfold extNext at h
  split_ifs at h with hex
  intro k hk he
  exact hex ⟨k, hk, he⟩

variable (W 𝒢 P σ)

/-- The states of the extension, each with its place in the enumeration. -/
noncomputable def extSeq (s0 : State Ag) : ℕ → State Ag × ℕ
  | 0 => (s0, 0)
  | m + 1 =>
    match extNext W 𝒢 P σ (extSeq s0 m) with
    | some (a, k) =>
      (⟨produce (extSeq s0 m).1.conf (a.head W),
        {x ∈ (extSeq s0 m).1.wills | x.2 ≠ a.volition W}⟩, k + 1)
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

/-- The extension is correct, if each volition is at infinitely many places of `σ`. -/
theorem extRun_correct {r : Run W 𝒢 P} {L : ℕ} {hL : ∀ m, m < L → r.label m ≠ none}
    (hσ : ∀ i, IsVolition W 𝒢 i → ∀ N, ∃ k, N ≤ k ∧ σ k = i) :
    (extRun W 𝒢 P σ r L hL).Correct := by
  rintro ⟨i, n, hen, hno⟩
  -- from the transition `L + d0` on
  set d0 := n with hd0
  have hen' : ∀ d, d0 ≤ d → Enabled W 𝒢 P (extSeq W 𝒢 P σ (r.state L) d).1 i := by
    intro d hd
    have := hen (L + d) (by omega)
    rwa [extRun_state] at this
  have hvol : IsVolition W 𝒢 i := by
    obtain ⟨a, ha, hm⟩ := hen' d0 (Nat.le_refl _)
    exact ⟨a, hm.isAct, ha⟩
  obtain ⟨K, hK, hσK⟩ := hσ i hvol (extSeq W 𝒢 P σ (r.state L) d0).2
  have key : ∀ j, (extSeq W 𝒢 P σ (r.state L) (d0 + j)).2 ≤ K ∧
      (extSeq W 𝒢 P σ (r.state L) d0).2 + j ≤ (extSeq W 𝒢 P σ (r.state L) (d0 + j)).2 := by
    intro j
    induction j with
    | zero => exact ⟨hK, Nat.le_refl _⟩
    | succ j ih =>
      have he := hen' (d0 + j) (Nat.le_add_right _ _)
      cases hn : extNext W 𝒢 P σ (extSeq W 𝒢 P σ (r.state L) (d0 + j)) with
      | none => exact absurd (hσK ▸ he) (extNext_none hn K ih.1)
      | some y =>
        obtain ⟨a, k⟩ := y
        obtain ⟨h1, h2, -, h4⟩ := extNext_some hn
        have hkK : k ≤ K := h4 K ih.1 (hσK ▸ he)
        have hne : k ≠ K := by
          rintro rfl
          have hl := extRun_label (r := r) (L := L) (hL := hL) (σ := σ) (d0 + j)
          rw [hn] at hl
          exact hno (L + (d0 + j)) (by omega) a hl (h2.trans hσK)
        have hseq : extSeq W 𝒢 P σ (r.state L) (d0 + (j + 1)) =
            (⟨produce (extSeq W 𝒢 P σ (r.state L) (d0 + j)).1.conf (a.head W),
              {x ∈ (extSeq W 𝒢 P σ (r.state L) (d0 + j)).1.wills | x.2 ≠ a.volition W}⟩,
              k + 1) := by
          show extSeq W 𝒢 P σ (r.state L) ((d0 + j) + 1) = _
          simp only [extSeq, hn]
        rw [hseq]
        constructor
        · show k + 1 ≤ K
          omega
        · show _ ≤ k + 1
          omega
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
the states and the transitions of `r` first. -/
theorem extension (r : Run W 𝒢 P) (hfin : r.Finite) :
    ∃ r' : Run W 𝒢 P, r.IsPrefix r' ∧ r'.Correct := by
  obtain ⟨L, hend, hL⟩ := hfin.exists_length
  obtain ⟨σ, hσ⟩ := exists_schedule W 𝒢
  exact ⟨extRun W 𝒢 P σ r L hL, extRun_isPrefix hend, extRun_correct hσ⟩

end Grassroots.Calculus
