/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): Lemma
(Votes Unwilling).
Source: EShapiro2/IVMAT, commit 3547faa, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Conditions

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag} {X : Set A}

/-- What the Calculus has of the acts, that the proof of Liveness needs.
Difference: representation.  Decision 124. -/
structure Acts (S : Sys Ag Atom Vol A) : Prop where
  /-- "If `C` has no guard, it has … an agent `x` as in W5 of the Calculus": the head of `C` at `x`
  adds an atom whose absence its body at `x` requires, or removes, and does not add, an atom that its body
  at `x` requires.  So the act changes the local state of the voter `x` where it is ready at `x`. -/
  changes : ∀ g, S.guards g = ∅ → ∃ x ∈ S.voters g, ∀ s, S.Reach s → S.cond g x (s.conf x) →
    S.produce s.conf g x ≠ s.conf x
  /-- W7: "a guard of `g` is an initiator of its implication". -/
  guard_initiator : ∀ g, S.guards g ≠ ∅ → ∃ x ∈ S.guards g, x ∈ S.initiators g
  init_cond : ∀ g x s, x ∈ S.initiators g → S.cond g x s → S.condInit g x s
  /-- R2: each participant of an act with no guard has undertaken a contract. -/
  undertaken : ∀ g x s, S.guards g = ∅ → x ∈ S.initiators g → S.cond g x s → s.Nonempty
  /-- An agent that an act creates is a participant of it. -/
  created_parts : ∀ g, S.created g ⊆ S.parts g

/-- "A guard `m` of an act of an implication `C`, of `N` with `t`, may propose the act in a state if
`m` is an initiator of `C` or has an atom `heard(r, N, t)`."
Difference: none. -/
def MayPropose (r : PRun S) (n : ℕ) (m : Ag) (g : A) : Prop :=
  m ∈ S.initiators g ∨ ∃ r₁, .heard r₁ g ∈ r.at n m

/-- "Each implication keeps the atoms of `heard`." -/
theorem heard_stays (r : PRun S) {n m : ℕ} (hm : n ≤ m) {x : Ag} {r₁ : Att Ag} {g : A}
    (h : .heard r₁ g ∈ r.at n x) : .heard r₁ g ∈ r.at m x := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    by_contra h'
    rcases r.lost ih h' with ⟨μ, y, -, e⟩ | ⟨l, D, N, hl, hf, hD⟩
    · exact absurd e (by simp)
    · cases hf <;> simp at hD

theorem joined_stays (r : PRun S) {n m : ℕ} (hm : n ≤ m) {x : Ag}
    (h : .joined ∈ r.at n x) : .joined ∈ r.at m x := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    by_contra h'
    rcases r.lost ih h' with ⟨μ, y, -, e⟩ | ⟨l, D, N, hl, hf, hD⟩
    · exact absurd e (by simp)
    · cases hf <;> simp at hD

/-- A decline, and a vote unwilling, is of a transition by Vote of the agent that voted. -/
theorem unwilling_vote (r : PRun S) (u : ℕ) : ∀ x (e : Att Ag) (y : Ag),
    (.recd (.unwilling e y) ∈ r.at u x ∨ (∃ z, .send (.unwilling e y) z ∈ r.at u x) ∨
      ∃ g, .declined g e y ∈ r.at u x) → ∃ t < u, r.label t = some (.loc y (.voteUnwilling e)) := by
  induction u with
  | zero => intro x e y h; simp [PRun.at, r.init, PState.initial] at h
  | succ u ih =>
    have up : ∀ {e : Att Ag} {y : Ag}, (∃ t < u, r.label t = some (.loc y (.voteUnwilling e))) →
        ∃ t < u + 1, r.label t = some (.loc y (.voteUnwilling e)) := fun ⟨t, h, h'⟩ => ⟨t, by omega, h'⟩
    intro x e y h
    rcases h with h | ⟨z, h⟩ | ⟨g, h⟩
    · by_cases h0 : .recd (.unwilling e y) ∈ r.at u x
      · exact up (ih x e y (.inl h0))
      · rcases r.gained h0 h id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N, hl, hf, hN⟩
        · simp only [PAtom.recd.injEq] at e'; subst e'; exact up (ih w e y (.inr (.inl ⟨_, h1⟩)))
        · cases hf <;> simp at hN
    · by_cases h0 : .send (.unwilling e y) z ∈ r.at u x
      · exact up (ih x e y (.inr (.inl ⟨z, h0⟩)))
      · rcases r.gained h0 h id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N, hl, hf, hN⟩
        · exact absurd e' (by simp)
        · cases hf <;> simp at hN
          case voteUnwilling => obtain ⟨⟨rfl, rfl⟩, -⟩ := hN; exact ⟨u, by omega, hl⟩
    · by_cases h0 : .declined g e y ∈ r.at u x
      · exact up (ih x e y (.inr (.inr ⟨g, h0⟩)))
      · rcases r.gained h0 h id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N, hl, hf, hN⟩
        · exact absurd e' (by simp)
        · cases hf <;> simp at hN
          case abortUnwilling h1 => obtain ⟨rfl, rfl, rfl⟩ := hN; exact up (ih x _ _ (.inl h1))

/-- A decline is there from the abort of its attempt on. -/
theorem declined_back (L : Live S M Δ r T) {m u : ℕ} (hm : m ≤ u) {x : Ag} {g : A} {e : Att Ag}
    {y : Ag} (h : .declined g e y ∈ r.at u x) (ha : e ∈ (r.hist m).abt) :
    .declined g e y ∈ r.at m x := by
  induction u, hm using Nat.le_induction with
  | base => exact h
  | succ u hu ih =>
    by_cases h0 : .declined g e y ∈ r.at u x
    · exact ih h0
    · exfalso
      rcases r.gained h0 h id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e' (by simp)
      · cases hf <;> simp at hN
        case abortUnwilling h1 h2 _ _ _ =>
          obtain ⟨rfl, rfl, rfl⟩ := hN
          exact (((r.inv L u).rec_att _ _ _ h2).2.2 h1.symm).2 ((r.hist_mono hu).2.2 ha)

/-- An agent comes to be willing a volition only by Willing. -/
theorem willing_new (r : PRun S) {n : ℕ} {x : Ag} {i : Vol} (h : .willing i ∉ r.at n x)
    (h' : .willing i ∈ r.at (n + 1) x) :
    (∀ g e y, S.vol g = i → .declined g e y ∉ r.at n x) ∨
      ∃ g, S.vol g = i ∧ (S.created g).Nonempty ∧ ∀ z ∈ S.created g, r.at n z = ∅ := by
  cases hl : r.label n with
  | none => rw [PRun.at, (r.stop n hl).1] at h'; exact absurd h' h
  | some l =>
    have hs := r.step n l hl
    simp only [PRun.at] at *
    generalize r.state n = s at *
    generalize r.state (n + 1) = s' at *
    cases hs with
    | will => exact absurd h' h
    | unwill => exact absurd h' h
    | join => simp only [Function.update_apply] at h'; split at h' <;> simp_all
    | meet => simp only [Function.update_apply] at h'; split at h' <;> simp_all
    | create _ _ hne _ _ _ _ hz =>
      right
      simp only [Set.mem_union, Set.mem_ofPred_eq] at h'
      rcases h' with (h' | ⟨rfl, h' | h'⟩) | h'
      · exact absurd h' h
      · simp only [PAtom.willing.injEq] at h'
        exact ⟨_, h'.symm, hne, fun z hz' => (hz z hz').2⟩
      · simp at h'
      · simp at h'
    | communicate hxy => simp only [mem_comm hxy] at h'; grind
    | loc _ hf =>
      left
      simp only [mem_upd] at h'
      rcases h' with ⟨rfl, ⟨h1, -⟩ | h1⟩ | ⟨-, h1⟩
      · exact absurd h1 h
      · cases hf <;> simp at h1 <;> subst h1 <;> intro g e y hv <;> exact (by assumption : ∀ g' r y, S.vol g' = S.vol _ → PAtom.declined g' r y ∉ _) g e y hv
      · exact absurd h1 h

/-- An agent comes to be bound to a volition only when it is willing it. -/
theorem bound_new (L : Live S M Δ r T) {n : ℕ} {x : Ag} {i : Vol}
    (h : ¬ Bound S (r.state n).conf x i) (h' : Bound S (r.state (n + 1)).conf x i) :
    .willing i ∈ r.at n x := by
  obtain ⟨e, g, h1, h2, h3, h4⟩ := h'
  have I := r.inv L n
  have I' := r.inv L (n + 1)
  by_cases h0 : .busy e ∈ r.at n x
  · obtain ⟨g', h5, -⟩ := I.busy_rec _ _ h0
    have e' := I'.atts_fun _ _ _ ((r.hist_mono (Nat.le_succ n)).1 (I.rec_att _ _ _ h5).1)
      (I'.rec_att _ _ _ h2).1
    subst e'
    exact absurd ⟨e, g', h0, h5, h3, h4⟩ h
  · rcases r.gained h0 h1 id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N, hl, hf, hN⟩
    · exact absurd e' (by simp)
    · have same : ∀ g', (e, g') ∈ (r.hist (n + 1)).atts → g' = g := fun g' hh =>
        I'.atts_fun _ _ _ hh (I'.rec_att _ _ _ h2).1
      obtain ⟨D', N', hf', he, -⟩ := r.at_loc hl
      cases hf <;> simp at hN
      case attempt g₀ k₀ a₀ hp hw _ _ _ =>
        subst hN
        have : g₀ = g := same _ ((I'.rec_att x _ _ (by
          cases hf' with
          | attempt hp' =>
            obtain ⟨rfl, rfl⟩ := I.prop_unique _ _ _ _ _ _ hp hp'
            rw [he, mem_upd]; simp)).1)
        subst this
        exact h4 ▸ hw h3
      case voteYes h5 h6 hw _ _ _ =>
        subst hN
        have := same _ ((r.hist_mono (Nat.le_succ n)).1 (I.rec_att _ _ _ h6).1)
        subst this
        exact h4 ▸ hw h3

/-- "We show that `t_x` is before the Attempt of `e_{x′}`", and so before the vote that its decline
has: `x` votes unwilling on `e` at `t`, and has at `u` the decline of its attempt `e'`, by a vote at
`t'`. -/
theorem vote_before (L : Live S M Δ r T) (ha : Acts S) {u t t' : ℕ} {g : A} {x y : Ag}
    {e e' : Att Ag} (hxg : x ∈ S.guards g) (hat : (e, g) ∈ (r.hist t).atts) (htu : t < u)
    (ht : r.label t = some (.loc x (.voteUnwilling e)))
    (hw : (x, S.vol g) ∈ sigmaWills S (r.state u).conf) (hd : .declined g e' y ∈ r.at u x)
    (ht' : r.label t' = some (.loc y (.voteUnwilling e'))) : t < t' := by
  by_contra hno
  push Not at hno
  obtain ⟨D, N, hf, -⟩ := r.at_loc ht
  obtain ⟨D', N', hf', -⟩ := r.at_loc ht'
  have I := r.inv L t
  obtain ⟨d1, d2, d3⟩ := (r.refs L u).declined _ _ _ _ hd
  cases hf with
  | @voteUnwilling g₂ _ h1 h2 h3 h4 h5 =>
  have e1 := I.atts_fun _ _ _ (I.rec_att _ _ _ h3).1 hat
  subst e1
  cases hf' with
  | @voteUnwilling g₃ _ k1 k2 k3 k4 k5 =>
  -- `e'` was made before `t`, and is decided at `t`, as `x` is free
  have hat' := (r.hist_mono hno).1 ((r.inv L t').rec_att _ _ _ k3).1
  have habt : e' ∈ (r.hist t).abt := by
    by_contra h6
    have h7 : e' ∉ (r.hist t).com := fun h => (r.inv L u).dec_once _ ((r.hist_mono htu.le).2.1 h) d2
    have h8 := ((r.msgs L t).undecided _ _ hat' h7 h6)
    have h9 := (r.inv L u).atts_fun _ _ _ ((r.hist_mono htu.le).1 hat') d3
    rw [d1, h9] at h8
    exact h5 _ _ h8.2.1 h8.1 (L.wf.conflict_refl (L.wf.guards_voters _ h1))
  have hdec : ∀ m ≥ t, m ≤ u → .declined g₂ e' y ∈ r.at m x := fun m h1 h2 =>
    declined_back L h2 hd ((r.hist_mono h1).2.2 habt)
  have key : ∀ m ≥ t, m ≤ u → .willing (S.vol g₂) ∉ r.at m x ∧
      ¬ Bound S (r.state m).conf x (S.vol g₂) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => ⟨h4, fun ⟨e, g', h, h', h6, h7⟩ =>
        h5 e g' h h' (L.wf.conflict_vol _ _ _ (L.wf.guards_voters _ h6) h7)⟩
    | succ m hm ih =>
      intro hmu
      obtain ⟨j1, j2⟩ := ih (by omega)
      refine ⟨fun h => ?_, fun h => j1 (bound_new L j2 h)⟩
      rcases willing_new r j1 h with h | ⟨g₄, h6, ⟨z, h7⟩, h8⟩
      · exact h _ _ _ rfl (hdec m hm (by omega))
      · have h9 : z ∈ M.names (S.vol g₂) := h6 ▸ M.parts _ (ha.created_parts _ h7)
        have := joined_stays r hm ((r.jn L t _ _ h3).2 z h9)
        rw [h8 z h7] at this
        exact this
  exact hw.1.elim (key u htu.le le_rfl).1 (key u htu.le le_rfl).2

/-- Lemma (Votes Unwilling): "Some guard of `g` that may propose `g` in `u` has no decline of `g`
in `u`." -/
theorem votes_unwilling (L : Live S M Δ r T) (ha : Acts S) {u : ℕ} {g : A} (hg : S.guards g ≠ ∅)
    (hw : ∀ x ∈ S.guards g, (x, S.vol g) ∈ sigmaWills S (r.state u).conf) :
    ∃ m ∈ S.guards g, MayPropose r u m g ∧ ∀ e y, .declined g e y ∉ r.at u m := by
  by_contra hno
  push Not at hno
  have key : ∀ n : ℕ, ∃ m e y t, m ∈ S.guards g ∧ .declined g e y ∈ r.at u m ∧ t < u ∧
      r.label t = some (.loc y (.voteUnwilling e)) ∧ n ≤ t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨m, h1, h2⟩ := ha.guard_initiator g hg
      obtain ⟨e, y, h3⟩ := hno m h1 (.inl h2)
      obtain ⟨t, h4, h5⟩ := unwilling_vote r u m e y (.inr (.inr ⟨g, h3⟩))
      exact ⟨m, e, y, t, h1, h3, h4, h5, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨m, e, y, t, h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨D, N, hf, he, -⟩ := r.at_loc h4
      cases hf with
      | @voteUnwilling g₂ _ k1 k2 k3 k4 k5 =>
      have hat := ((r.inv L t).rec_att _ _ _ k3).1
      have e1 := (r.inv L u).atts_fun _ _ _ ((r.hist_mono h3.le).1 hat)
        ((r.refs L u).declined _ _ _ _ h2).2.2
      subst e1
      have hh : .heard e g₂ ∈ r.at (t + 1) y := by rw [PRun.at, he, mem_upd]; simp
      obtain ⟨e', y', h6⟩ := hno y k1 (.inr ⟨e, heard_stays r h3 hh⟩)
      obtain ⟨t', h7, h8⟩ := unwilling_vote r u y e' y' (.inr (.inr ⟨g₂, h6⟩))
      have := vote_before L ha k1 hat h3 h4 (hw y k1) h6 h8
      exact ⟨y, e', y', t', k1, h6, h7, h8, by omega⟩
  obtain ⟨m, e, y, t, -, -, h1, -, h2⟩ := key u
  omega

end Grassroots.IVMAT
