/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the
proposals and the attempts of a run, over time.  The proofs of Lemma (Termination) and Lemma
(Delivery) use these facts.
Source: EShapiro2/IVMAT, commit 3547faa, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Decided

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

/-! ## In every state of a suffix -/

/-- `P` holds in every state of a suffix. -/
def Ev (P : ℕ → Prop) : Prop := ∃ N, ∀ n ≥ N, P n

theorem Ev.and {P Q : ℕ → Prop} (h : Ev P) (h' : Ev Q) : Ev fun n => P n ∧ Q n := by
  obtain ⟨N, h⟩ := h
  obtain ⟨N', h'⟩ := h'
  exact ⟨max N N', fun n hn => ⟨h n (le_trans (le_max_left _ _) hn),
    h' n (le_trans (le_max_right _ _) hn)⟩⟩

theorem Ev.mono {P Q : ℕ → Prop} (h : Ev P) (hq : ∀ n, P n → Q n) : Ev Q := by
  obtain ⟨N, h⟩ := h
  exact ⟨N, fun n hn => hq n (h n hn)⟩

theorem Ev.from {P : ℕ → Prop} (h : Ev P) (m : ℕ) : ∃ N ≥ m, ∀ n ≥ N, P n := by
  obtain ⟨N, h⟩ := h
  exact ⟨max N m, le_max_right _ _, fun n hn => h n (le_trans (le_max_left _ _) hn)⟩

theorem Ev.all {ι : Type} {s : Set ι} (hs : s.Finite) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ s, Ev (P i)) : Ev fun n => ∀ i ∈ s, P i n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ _ ih =>
    refine ((h a (by simp)).and (ih fun i hi => h i (by simp [hi]))).mono ?_
    rintro n ⟨h1, h2⟩ i (rfl | hi)
    · exact h1
    · exact h2 i hi

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag}

/-! ## Attempts -/

/-- An attempt is made by Attempt. -/
theorem PRun.atts_new (L : Live S M Δ r T) {n : ℕ} {r₁ : Att Ag} {g : A}
    (h : (r₁, g) ∈ (r.hist (n + 1)).atts) : (r₁, g) ∈ (r.hist n).atts ∨
      ∃ a, r₁.try_ = a + 1 ∧ .prop r₁.num a g ∈ r.at n r₁.by_ ∧ Free S g r₁.by_ (r.at n r₁.by_) := by
  have I := r.inv L n
  by_cases h0 : (r₁, g) ∈ (r.hist n).atts
  · exact .inl h0
  right
  cases hl : r.label n with
  | none => simp only [PRun.hist, hl, Hist.after] at h; exact absurd h h0
  | some l =>
    cases l with
    | loc x l =>
      cases l with
      | attempt k =>
        simp only [PRun.hist, hl, Hist.after] at h
        rcases h with h | ⟨h1, h2⟩
        · exact absurd h h0
        · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
          rw [he, mem_upd] at h2
          cases hf with
          | attempt hp _ _ hfr _ =>
            rcases h2 with ⟨-, ⟨h2, -⟩ | h2⟩ | ⟨h2, -⟩
            · exact absurd (I.rec_att _ _ _ h2).1 h0
            · simp at h2
              obtain ⟨rfl, rfl⟩ := h2
              exact ⟨_, rfl, hp, hfr⟩
            · exact absurd rfl h2
      | _ => simp only [PRun.hist, hl, Hist.after] at h; exact absurd h h0
    | _ => simp only [PRun.hist, hl, Hist.after] at h; exact absurd h h0

theorem PRun.atts_bound (L : Live S M Δ r T) (n : ℕ) :
    ∃ B, ∀ r₁ g, (r₁, g) ∈ (r.hist n).atts → r₁.try_ ≤ B := by
  induction n with
  | zero => exact ⟨0, fun r₁ g h => absurd h id⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases hex : ∃ r₁ g, (r₁, g) ∈ (r.hist (n + 1)).atts ∧ (r₁, g) ∉ (r.hist n).atts
    · -- the new attempts are of one agent, with the number of its proposal
      cases hl : r.label n with
      | none => obtain ⟨r₁, g, h, h'⟩ := hex; simp only [PRun.hist, hl, Hist.after] at h; exact absurd h h'
      | some l =>
        cases l with
        | loc x l =>
          cases l with
          | attempt k =>
            obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
            cases hf with
            | @attempt g₀ k₀ a₀ hp _ _ hfr _ =>
              refine ⟨max B (a₀ + 1), fun r₁ g h => ?_⟩
              simp only [PRun.hist, hl, Hist.after] at h
              rcases h with h | ⟨h1, h2⟩
              · exact le_trans (hB _ _ h) (le_max_left _ _)
              · rw [he, mem_upd] at h2
                rcases h2 with ⟨-, ⟨h2, -⟩ | h2⟩ | ⟨h2, -⟩
                · exact le_trans (hB _ _ ((r.inv L n).rec_att _ _ _ h2).1) (le_max_left _ _)
                · simp at h2
                  obtain ⟨rfl, rfl⟩ := h2
                  exact le_max_right _ _
                · exact absurd rfl h2
          | _ => obtain ⟨r₁, g, h, h'⟩ := hex; simp only [PRun.hist, hl, Hist.after] at h; exact absurd h h'
        | _ => obtain ⟨r₁, g, h, h'⟩ := hex; simp only [PRun.hist, hl, Hist.after] at h; exact absurd h h'
    · push Not at hex
      exact ⟨B, fun r₁ g h => hB _ _ (hex _ _ h)⟩

/-! ## Proposals -/

theorem PRun.count_mono (r : PRun S) {n m : ℕ} (hm : n ≤ m) {p : Ag} {K : ℕ}
    (h : .count K ∈ r.at n p) : ∃ K' ≥ K, .count K' ∈ r.at m p := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨K, le_rfl, h⟩
  | succ m _ ih =>
    obtain ⟨K', h1, h2⟩ := ih
    by_cases h3 : .count K' ∈ r.at (m + 1) p
    · exact ⟨K', h1, h3⟩
    · rcases r.lost h2 h3 with ⟨μ, y, -, e⟩ | ⟨l, D, N, hl, hf, hD⟩
      · exact absurd e (by simp)
      · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
        cases hf with
        | propose =>
          rw [PRun.at, he, mem_upd] at h3
          refine ⟨_ + 1, ?_, by rw [PRun.at, he, mem_upd]; exact .inl ⟨rfl, .inr (.inr rfl)⟩⟩
          simp at h3; have := h3.1 h2; omega
        | _ => rw [PRun.at, he, mem_upd] at h3; simp_all

/-- "A proposal that ended is not a proposal of its agent later, by Propose." -/
theorem PRun.prop_back_wf (wf : S.WF) (r : PRun S) {n m : ℕ} (hm : n ≤ m) {p : Ag} {K k a : ℕ} {g : A}
    (h : .count K ∈ r.at n p) (hk : k ≤ K) (hp : .prop k a g ∈ r.at m p) :
    ∃ a' ≤ a, .prop k a' g ∈ r.at n p := by
  induction m, hm using Nat.le_induction generalizing a with
  | base => exact ⟨a, le_rfl, hp⟩
  | succ m hm ih =>
    by_cases h0 : .prop k a g ∈ r.at m p
    · exact ih h0
    · rcases r.gained h0 hp id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      · obtain ⟨K', h1, h2⟩ := r.count_mono hm h
        have I := (r.facts wf m).1
        cases hf <;> simp at hN
        case propose k₀ hc _ _ _ _ _ _ =>
          exfalso
          rcases hc with hc | ⟨rfl, hc⟩
          · have := I.count_unique _ _ _ hc h2; omega
          · exact hc _ h2
        case attempt g₀ k₀ a₀ hp' _ _ _ _ =>
          obtain ⟨rfl, rfl, rfl⟩ := hN
          obtain ⟨a', h3, h4⟩ := ih hp'
          exact ⟨a', by omega, h4⟩

/-- The proposal `k` of `p` is of the act `g`. -/
def ActOf (r : PRun S) (p : Ag) (k : ℕ) (g : A) : Prop := ∃ n a, .prop k a g ∈ r.at n p

theorem act_unique (wf : S.WF) {p : Ag} {k : ℕ} {g g' : A} (h : ActOf r p k g)
    (h' : ActOf r p k g') : g = g' := by
  have key : ∀ {n m a a' g g'}, n ≤ m → .prop k a g ∈ r.at n p → .prop k a' g' ∈ r.at m p →
      g = g' := by
    intro n m a a' g g' hnm h h'
    obtain ⟨K, h1, h2⟩ := (r.facts wf n).1.prop_le _ _ _ _ h
    obtain ⟨a'', -, h3⟩ := r.prop_back_wf wf hnm h1 h2 h'
    exact ((r.facts wf n).1.prop_unique _ _ _ _ _ _ h h3).2
  obtain ⟨n, a, h⟩ := h
  obtain ⟨m, a', h'⟩ := h'
  rcases le_total n m with hnm | hnm
  · exact key hnm h h'
  · exact (key hnm h' h).symm

theorem PRun.prop_back (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {p : Ag} {K k a : ℕ} {g : A}
    (h : .count K ∈ r.at n p) (hk : k ≤ K) (hp : .prop k a g ∈ r.at m p) :
    ∃ a' ≤ a, .prop k a' g ∈ r.at n p := r.prop_back_wf L.wf hm h hk hp

theorem ActOf.unique (L : Live S M Δ r T) {p : Ag} {k : ℕ} {g g' : A} (h : ActOf r p k g)
    (h' : ActOf r p k g') : g = g' := act_unique L.wf h h'

theorem PRun.atts_act (L : Live S M Δ r T) {n : ℕ} {r₁ : Att Ag} {g : A}
    (h : (r₁, g) ∈ (r.hist n).atts) : ActOf r r₁.by_ r₁.num g := by
  induction n with
  | zero => exact absurd h id
  | succ n ih =>
    rcases r.atts_new L h with h | ⟨a, -, h, -⟩
    · exact ih h
    · exact ⟨n, a, h⟩

theorem ActOf.voter (L : Live S M Δ r T) {p : Ag} {k : ℕ} {g : A} (h : ActOf r p k g) :
    p ∈ S.voters g := by
  obtain ⟨n, a, h⟩ := h
  exact (r.inv L n).prop_voter _ _ _ _ h

/-- A proposal is one of its agent in every state of a suffix, or in none. -/
theorem PRun.prop_ends (L : Live S M Δ r T) {p : Ag} {k : ℕ} {g : A} (h : ActOf r p k g) :
    Ev (fun n => ∃ a, .prop k a g ∈ r.at n p) ∨ Ev (fun n => ∀ a g', .prop k a g' ∉ r.at n p) := by
  obtain ⟨n₀, a₀, h0⟩ := id h
  obtain ⟨K, h1, h2⟩ := (r.inv L n₀).prop_le _ _ _ _ h0
  by_cases hex : ∃ N ≥ n₀, ∀ a, .prop k a g ∉ r.at N p
  · obtain ⟨N, hN, h3⟩ := hex
    right
    refine ⟨N, fun n hn a g' hp => ?_⟩
    have e : g' = g := ActOf.unique L ⟨n, a, hp⟩ h
    subst e
    obtain ⟨K', h4, h5⟩ := r.count_mono hN h1
    obtain ⟨a', -, h6⟩ := r.prop_back L hn h5 (by omega) hp
    exact h3 _ h6
  · push Not at hex
    exact .inl ⟨n₀, hex⟩

/-! ## The record -/

/-- "An attempt that left the record of an agent is not in it later." -/
theorem gone_of_left (L : Live S M Δ r T) {n : ℕ} {y : Ag} {r₁ : Att Ag} {g : A}
    (h : .recd (.att r₁ g) ∈ r.at n y) (h' : .recd (.att r₁ g) ∉ r.at (n + 1) y) :
    Gone r (n + 1) y r₁ := by
  have I := r.inv L n
  have K := r.msgs L n
  have hat := (I.rec_att _ _ _ h).1
  have hat' := (r.hist_mono (Nat.le_succ n)).1 hat
  have I' := r.inv L (n + 1)
  refine ⟨⟨g, hat'⟩, fun g' hh => ?_, fun z g' hh => ?_⟩
  · have e := I'.atts_fun _ _ _ (I'.rec_att _ _ _ hh).1 hat'
    subst e; exact h' hh
  · have e := I'.atts_fun _ _ _ (I'.send_att _ _ _ _ hh).1 hat'
    subst e
    by_cases h0 : .send (.att r₁ g') y ∈ r.at n z
    · exact (K.send_att _ _ _ _ h0).2.1 h
    · rcases r.gained h0 hh id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      · cases hf <;> simp at hN
        case attempt hp _ _ _ _ =>
          obtain ⟨-, -, e, -⟩ := hN
          subst e
          have := (I.atts_prop _ _ _ _ hat hp).1
          simp only at this
          omega

/-- An attempt is in the record of an agent in every state of a suffix, or in none. -/
theorem PRun.rec_ends (L : Live S M Δ r T) (y : Ag) (r₁ : Att Ag) (g : A) :
    Ev (fun n => .recd (.att r₁ g) ∈ r.at n y) ∨ Ev (fun n => .recd (.att r₁ g) ∉ r.at n y) := by
  by_cases h0 : ∃ n, .recd (.att r₁ g) ∈ r.at n y
  · obtain ⟨n₀, h0⟩ := h0
    by_cases hall : ∀ n ≥ n₀, .recd (.att r₁ g) ∈ r.at n y
    · exact .inl ⟨n₀, hall⟩
    · push Not at hall
      obtain ⟨n, hn, h1⟩ := hall
      rcases r.stays_or_lost h0 n hn with h2 | ⟨j, h2, h3, h4, h5⟩
      · exact absurd h2 h1
      · exact .inr ⟨j + 1, fun m hm => ((gone_of_left L h4 h5).stays L hm).2.1 g⟩
  · push Not at h0
    exact .inr ⟨0, fun n _ => h0 n⟩

/-- An agent agrees to an attempt in every state of a suffix, or in none. -/
theorem PRun.busy_ends (L : Live S M Δ r T) (y : Ag) (r₁ : Att Ag) :
    Ev (fun n => .busy r₁ ∈ r.at n y) ∨ Ev (fun n => .busy r₁ ∉ r.at n y) := by
  by_cases h0 : ∃ n, .busy r₁ ∈ r.at n y
  · obtain ⟨n₀, h0⟩ := h0
    by_cases hall : ∀ n ≥ n₀, .busy r₁ ∈ r.at n y
    · exact .inl ⟨n₀, hall⟩
    · push Not at hall
      obtain ⟨n, hn, h1⟩ := hall
      rcases r.stays_or_lost h0 n hn with h2 | ⟨j, h2, h3, h4, h5⟩
      · exact absurd h2 h1
      · obtain ⟨g, h6, -⟩ := (r.inv L j).busy_rec _ _ h4
        have h7 : .recd (.att r₁ g) ∉ r.at (j + 1) y := by
          rcases r.lost h4 h5 with ⟨μ, y, -, e⟩ | ⟨l, D, N, hl, -, -⟩
          · exact absurd e (by simp)
          · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
            have I := r.inv L j
            have h5' := h5
            simp only [PRun.at, he, mem_upd] at h5' ⊢
            have e1 := fun g' h => I.atts_fun r₁ g' g h (I.rec_att _ _ _ h6).1
            have e2 := fun g' h => e1 g' (I.rec_att y r₁ g' h).1
            cases hf <;> simp at h5' ⊢ <;> grind
        have G := gone_of_left L h6 h7
        refine .inr ⟨j + 1, fun m hm hb => ?_⟩
        obtain ⟨g', h8, -⟩ := (r.inv L m).busy_rec _ _ hb
        exact (G.stays L hm).2.1 _ h8
  · push Not at h0
    exact .inr ⟨0, fun n _ => h0 n⟩

/-- An agent comes to agree to an attempt only when it is free for its act, and the attempt is first at it. -/
theorem PRun.busy_new (L : Live S M Δ r T) {n : ℕ} {x : Ag} {r₁ : Att Ag} (h : .busy r₁ ∉ r.at n x)
    (h' : .busy r₁ ∈ r.at (n + 1) x) : ∃ g, Free S g x (r.at n x) ∧ First S g x (r.at n x) r₁ ∧
      (.recd (.att r₁ g) ∈ r.at n x ∨ r₁.by_ = x ∧ ∃ a, .prop r₁.num a g ∈ r.at n x) ∧
      .recd (.att r₁ g) ∈ r.at (n + 1) x := by
  rcases r.gained h h' id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, -, -⟩
  · exact absurd e (by simp)
  · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
    have hN : .busy r₁ ∈ N := by
      rw [PRun.at, he, mem_upd] at h'
      rcases h' with ⟨-, ⟨h', -⟩ | h'⟩ | ⟨h', -⟩
      · exact absurd h' h
      · exact h'
      · exact absurd rfl h'
    have h3 : ∀ b, b ∈ (r.at n x \ D) ∪ N → b ∈ r.at (n + 1) x := fun b hb => by
      rw [PRun.at, he, mem_upd]; exact .inl ⟨rfl, hb⟩
    cases hf <;> simp at hN
    case attempt h1 _ _ h2 h4 =>
      subst hN; exact ⟨_, h2, h4, .inr ⟨rfl, _, h1⟩, h3 _ (by simp)⟩
    case voteYes h1 _ _ h2 h4 =>
      subst hN; exact ⟨_, h2, h4, .inl h1, h3 _ (by simp; exact h1)⟩

/-- An agent agreed to finitely many attempts. -/
theorem PRun.busy_finite (wf : S.WF) (r : PRun S) (n : ℕ) (x : Ag) : {r₁ | .busy r₁ ∈ r.at n x}.Finite := by
  induction n with
  | zero => rw [PRun.at, r.init]; exact Set.finite_empty
  | succ n ih =>
    by_cases hex : ∃ r₁, .busy r₁ ∉ r.at n x ∧ .busy r₁ ∈ r.at (n + 1) x
    · obtain ⟨r₁, h1, h2⟩ := hex
      refine (ih.insert r₁).subset fun r₂ h3 => ?_
      by_cases h4 : .busy r₂ ∈ r.at n x
      · exact .inr h4
      · rcases r.gained h1 h2 id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
        · exact absurd e (by simp)
        · rcases r.gained h4 h3 id with ⟨μ, y, -, e, -⟩ | ⟨l', D', N', hl', hf', hN'⟩
          · exact absurd e (by simp)
          · rw [hl] at hl'
            simp only [Option.some.injEq, PLabel.loc.injEq, true_and] at hl'
            subst hl'
            obtain ⟨D₀, N₀, -, he, -⟩ := r.at_loc hl
            left
            cases hf <;> simp at hN <;> cases hf' <;> simp at hN' <;> subst hN <;> subst hN'
            · have := (r.facts wf n).1.prop_unique x
              grind
            · rfl
    · push Not at hex
      exact ih.subset fun r₁ h => by_contra fun h' => hex r₁ h' h

end Grassroots.IVMAT
