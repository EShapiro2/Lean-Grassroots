/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4, Rest: "The agents must not send messages
for ever while no act is taken."
Source: EShapiro2/IVMAT, commit 59d396a, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Liveness
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {r : PRun S}

/-! ## Finite sets that only shrink -/

theorem shrink {α : Type} {Q : ℕ → Set α} {N : ℕ} (hN : (Q N).Finite) (h : ∀ n ≥ N, Q (n + 1) ⊆ Q n) :
    Ev fun n => ∀ a ∈ Q n, a ∈ Q (n + 1) := by
  have mono : ∀ m ≥ N, ∀ n ≥ m, Q n ⊆ Q m := by
    intro m hm n hn
    induction n, hn using Nat.le_induction with
    | base => exact subset_rfl
    | succ n hn ih => exact (h n (by omega)).trans ih
  have fin : ∀ n ≥ N, (Q n).Finite := fun n hn => hN.subset (mono N le_rfl n hn)
  obtain ⟨c, ⟨n, hn, hc⟩, hmin⟩ : ∃ c, (∃ n ≥ N, (Q n).ncard = c) ∧ ∀ c' < c, ¬ ∃ n ≥ N, (Q n).ncard = c' := by
    classical
    have hex : ∃ c, ∃ n ≥ N, (Q n).ncard = c := ⟨_, N, le_rfl, rfl⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun c' hc' => Nat.find_min hex hc'⟩
  have same : ∀ m ≥ n, Q m = Q n := fun m hm =>
    Set.eq_of_subset_of_ncard_le (mono n hn m hm) (by
      by_contra hlt; exact hmin _ (hc ▸ not_le.1 hlt) ⟨m, by omega, rfl⟩) (fin n hn)
  exact ⟨n, fun m hm a ha => by rw [same (m + 1) (by omega)]; rwa [same m hm] at ha⟩

/-! ## The states are finite -/

theorem ex_fin [Finite Ag] {β : Type} (V : Set Ag) (P : Ag → Prop) (f : Ag → β) :
    {b | ∃ y ∈ V, P y ∧ b = f y}.Finite :=
  (Set.finite_range f).subset (by rintro b ⟨y, -, -, rfl⟩; exact ⟨y, rfl⟩)

theorem ex_fin2 [Finite Ag] {β : Type} (V : Set Ag) (P Q : Ag → Prop) (f : Ag → β) :
    {b | ∃ y ∈ V, P y ∧ Q y ∧ b = f y}.Finite :=
  (Set.finite_range f).subset (by rintro b ⟨y, -, -, -, rfl⟩; exact ⟨y, rfl⟩)

theorem Fires.finite [Finite Ag] (wf : S.WF) {x : Ag} {s : PLoc Ag Atom Vol A} (hs : s.app.Finite) {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x s l D N) : N.Finite := by
  cases hf
  case commit => exact ((wf.add_finite _ _ _ hs).image _).union (ex_fin _ _ _)
  case closeVoter => exact (wf.add_finite _ _ _ hs).image _
  case closeRecipient => exact (wf.add_finite _ _ _ hs).image _
  case ask => exact (Set.toFinite _).union (ex_fin _ _ _)
  case cancel => exact ex_fin _ _ _
  case cancelWaits => exact (ex_fin _ _ _).union (Set.toFinite _)
  case cancelAt => exact (ex_fin _ _ _).union (ex_fin2 _ _ _ _)
  case giveUp => exact (ex_fin _ _ _).union (ex_fin2 _ _ _ _)
  case abort => exact (Set.toFinite _).union (ex_fin2 _ _ _ _)
  all_goals exact Set.toFinite _

theorem PRun.at_finite [Finite Ag] (wf : S.WF) (r : PRun S) (n : ℕ) : ∀ x, (r.at n x).Finite := by
  induction n with
  | zero => intro x; simp [PRun.at, r.init, PState.initial]
  | succ n ih =>
    intro x
    cases hl : r.label n with
    | none => rw [PRun.at, (r.stop n hl).1]; exact ih x
    | some l =>
      have hs := r.step n l hl
      simp only [PRun.at] at *
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hs with
      | will => exact ih x
      | unwill => exact ih x
      | join => simp only [Function.update_apply]; split; exacts [(ih _).insert _, ih x]
      | meet => simp only [Function.update_apply]; split; exacts [(ih _).insert _, ih x]
      | @create c w g y =>
        refine ((ih x).union ?_).union ?_
        · refine ((Set.finite_range (fun z : Ag => (.started z : PAtom Ag Atom Vol A))).insert (.willing (S.vol g))).subset ?_
          rintro b ⟨-, rfl | ⟨z, -, rfl⟩⟩
          · exact .inl rfl
          · exact .inr ⟨z, rfl⟩
        · refine (Set.toFinite {.joined, .maker y}).subset ?_
          rintro b ⟨-, rfl | rfl⟩ <;> simp
      | @communicate c w x₀ μ y hxy =>
        refine ((ih x).insert (.recd μ)).subset fun b hb => ?_
        simp only at hb
        rw [mem_comm hxy] at hb
        rcases hb with ⟨rfl, h | h⟩ | ⟨rfl, h, -⟩ | ⟨-, -, h⟩
        exacts [.inl h, .inr h, .inr h, .inr h]
      | loc _ hf =>
        simp only [Function.update_apply]
        split
        · subst_vars
          refine ((ih _).subset Set.sdiff_subset).union (hf.finite wf ?_)
          exact ((ih _).preimage (f := PAtom.app) (fun a _ b _ h => by simpa using h))
        · exact ih x

theorem PRun.wills_finite (r : PRun S) (n : ℕ) : (r.state n).wills.Finite := by
  induction n with
  | zero => simp [r.init, PState.initial]
  | succ n ih =>
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih
    | some l =>
      have hs := r.step n l hl
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hs with
      | will => exact ih.insert _
      | unwill => exact ih.subset Set.sdiff_subset
      | communicate => exact ih
      | _ => exact ih.subset (Set.sep_subset _ _)

/-- The atoms of the state, each with its agent. -/
theorem pairs_finite [Finite Ag] (wf : S.WF) (r : PRun S) (n : ℕ) :
    {q : Ag × PAtom Ag Atom Vol A | q.2 ∈ r.at n q.1}.Finite := by
  refine (Set.finite_iUnion (fun x => (r.at_finite wf n x).image (Prod.mk x))).subset ?_
  rintro ⟨x, b⟩ h
  exact Set.mem_iUnion.2 ⟨x, b, h, rfl⟩

/-- What the proof uses of a correct run: that each act is given up in it finitely many times.  In a correct run of `M(𝒢)`
no act is given up. -/
structure Given (S : Sys Ag Atom Vol A) (r : PRun S) : Prop where
  wf : S.WF
  given : ∀ g, ∃ N, ∀ n ≥ N, ∀ l, r.label n = some l → ¬ GivesUp g l

theorem Given.inv (L : Given S r) (n : ℕ) : Inv S (r.state n).conf (r.hist n) := (r.facts L.wf n).1
theorem Given.msgs (L : Given S r) (n : ℕ) : Msgs S (r.state n).conf (r.hist n) := (r.facts L.wf n).2

/-! ## A suffix in which no act is taken -/

/-- The order in which the transitions come to be taken no more, in a run in which finitely many acts are taken.  After
the third, no attempt is opened (`Steady`). -/
def Rule.rank : Rule Ag Vol A → ℕ
  | .willing _ | .withdraw _ | .commit _ _ => 0
  | .closeCommit _ _ => 2
  | .ask _ => 3
  | .cancel _ _ | .giveUp _ _ => 4
  | .abort _ _ => 5
  | .attempt _ _ => 6
  | .lineUp _ => 8
  | .voteNo _ => 9
  | .voteYes _ _ => 10
  | .closeRetry _ => 11
  | .consent e _ => if e.try_ = 0 then 13 else 12
  | .closeAbort _ | .closeCancel _ _ | .clear _ => 15

def Msg.rank : Msg Ag A → ℕ
  | .commit _ _ => 1
  | .req _ _ _ | .cancel _ _ _ | .att _ _ | .abort _ | .retry _ => 7
  | _ => 14

def PLabel.rank : PLabel Ag Vol A → ℕ
  | .loc _ l => l.rank
  | .communicate _ μ _ => μ.rank
  | _ => 0

/-- From the state `n` no transition of rank `k` or less is taken. -/
def Past (r : PRun S) (k n : ℕ) : Prop := ∀ l, r.label n = some l → k < l.rank

/-- No attempt is opened from the state `n`. -/
def Steady (r : PRun S) (n : ℕ) : Prop := (r.hist (n + 1)).atts ⊆ (r.hist n).atts

theorem Ev.strict {α : Type} {B C : ℕ → Prop} {Q : ℕ → Set α} (h : Ev B) (fin : ∀ n, (Q n).Finite)
    (sub : ∀ n, B n → Q (n + 1) ⊆ Q n) (st : ∀ n, B n → C n → ∃ a ∈ Q n, a ∉ Q (n + 1)) : Ev fun n => B n ∧ ¬ C n := by
  obtain ⟨N, h⟩ := h
  obtain ⟨N', h'⟩ := shrink (fin N) fun n hn => sub n (h n hn)
  refine ⟨max N N', fun n hn => ⟨h n (by omega), fun hc => ?_⟩⟩
  obtain ⟨a, ha, ha'⟩ := st n (h n (by omega)) hc
  exact ha' (h' n (by omega) a ha)

theorem PRun.gain (r : PRun S) {n : ℕ} {x : Ag} {b : PAtom Ag Atom Vol A} (h : b ∉ r.at n x)
    (h' : b ∈ r.at (n + 1) x) (hb : ¬ b.Other) :
    (∃ μ y, r.label n = some (.communicate y μ x) ∧ b = .recd μ ∧ .send μ x ∈ r.at n y) ∨
      ∃ l D N, r.label n = some (.loc x l) ∧ Fires S x (r.at n x) l D N ∧ b ∈ N ∧
        (r.state (n + 1)).conf = Function.update (r.state n).conf x ((r.at n x \ D) ∪ N) := by
  rcases r.gained h h' hb with h1 | ⟨l, D, N, hl, -, -⟩
  · exact .inl h1
  · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
    refine .inr ⟨l, D, N, hl, hf, ?_, he⟩
    rw [PRun.at, he, mem_upd] at h'
    rcases h' with ⟨-, h1 | h1⟩ | ⟨h1, -⟩
    · exact absurd h1.1 h
    · exact h1
    · exact absurd rfl h1

theorem no_guarded (hw : Ev fun n => ∀ x v, r.label n ≠ some (.will x v)) :
    Ev fun n => ∀ l, r.label n = some l → (∃ x μ y, l = .communicate x μ y) ∨
      ∃ x l', l = .loc x l' ∧ l'.vol x = none := by
  obtain ⟨N, hN⟩ := hw
  refine (shrink (Q := fun n => (r.state n).wills) (N := N) (r.wills_finite N) fun n hn => ?_).and ⟨N, hN⟩ |>.mono ?_
  · cases hl : r.label n with
    | none => rw [(r.stop n hl).1]
    | some l =>
      have h0 : ∀ x v, r.label n ≠ some (.will x v) := hN n hn
      have hs := r.step n l hl
      rw [hl] at h0
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hs with
      | will => exact absurd rfl (h0 _ _)
      | unwill => exact Set.sdiff_subset
      | communicate => exact subset_rfl
      | _ => exact Set.sep_subset _ _
  · rintro n ⟨h1, h0⟩ l hl
    have hs := r.step n l hl
    rw [hl] at h0
    generalize r.state n = s at *
    generalize r.state (n + 1) = s' at *
    cases hs with
    | will => exact absurd rfl (h0 _ _)
    | unwill h => exact absurd rfl (h1 _ h).2
    | join _ h => exact absurd rfl (h1 _ h).2
    | meet _ _ _ _ _ h => exact absurd rfl (h1 _ h).2
    | create _ _ _ _ _ _ _ _ h => exact absurd rfl (h1 _ h).2
    | communicate => exact .inl ⟨_, _, _, rfl⟩
    | @loc c w x l' D N' _ _ h =>
      refine .inr ⟨x, l', rfl, ?_⟩
      cases hv : l'.vol x with
      | none => rfl
      | some v => exact absurd hv.symm (h1 _ (h v hv)).2

theorem past_zero (hw : Ev fun n => ∀ x v, r.label n ≠ some (.will x v))
    (hc : Ev fun n => ∀ x e g, r.label n ≠ some (.loc x (.commit e g))) : Ev (Past r 0) := by
  refine ((no_guarded hw).and hc).mono ?_
  rintro n ⟨h1, h2⟩ l hl
  rcases h1 l hl with ⟨x, μ, y, rfl⟩ | ⟨x, l', rfl, h3⟩
  · cases μ <;> simp [PLabel.rank, Msg.rank]
  · cases l' <;> simp [PLabel.rank, Rule.rank, Rule.vol] at h3 ⊢
    · split <;> simp
    · exact h2 _ _ _ hl

theorem PRun.at_comm (r : PRun S) {n : ℕ} {x y : Ag} {μ : Msg Ag A} (hl : r.label n = some (.communicate x μ y)) :
    .send μ y ∈ r.at n x ∧ .send μ y ∉ r.at (n + 1) x := by
  have hs := r.step n _ hl
  simp only [PRun.at]
  generalize r.state n = s at *
  generalize r.state (n + 1) = s' at *
  cases hs with
  | communicate hxy _ _ hm => exact ⟨hm, by rw [mem_comm hxy]; simp [hxy]⟩

/-- The step from one rank to the next, by a finite set of atoms that only shrinks. -/
theorem past_next [Finite Ag] (L : Given S r) {k : ℕ} {B : ℕ → Prop} (h : Ev fun n => Past r k n ∧ B n)
    (P : Ag → PAtom Ag Atom Vol A → Prop)
    (hadd : ∀ n, Past r k n → B n → ∀ x b, P x b → b ∉ r.at n x → b ∉ r.at (n + 1) x)
    (hlose : ∀ n, Past r k n → B n → ∀ l, r.label n = some l → l.rank = k + 1 →
      ∃ x b, P x b ∧ b ∈ r.at n x ∧ b ∉ r.at (n + 1) x) : Ev fun n => Past r (k + 1) n ∧ B n := by
  refine (h.strict (C := fun n => ∃ l, r.label n = some l ∧ l.rank = k + 1)
    (Q := fun n => {q : Ag × PAtom Ag Atom Vol A | P q.1 q.2 ∧ q.2 ∈ r.at n q.1})
    (fun n => (pairs_finite L.wf r n).subset fun q hq => hq.2) ?_ ?_).mono ?_
  · rintro n ⟨h1, h2⟩ ⟨x, b⟩ ⟨h3, h4⟩
    exact ⟨h3, by_contra fun h5 => hadd n h1 h2 x b h3 h5 h4⟩
  · rintro n ⟨h1, h2⟩ ⟨l, hl, hr⟩
    obtain ⟨x, b, h3, h4, h5⟩ := hlose n h1 h2 l hl hr
    exact ⟨(x, b), ⟨h3, h4⟩, fun h6 => h5 h6.2⟩
  · rintro n ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun l hl => lt_of_le_of_ne (h1 l hl) fun e => h3 ⟨l, hl, e.symm⟩, h2⟩

end Grassroots.IVMAT
