/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4, Rest: "The agents must not send messages
for ever while no act is taken."
Source: EShapiro2/IVMAT, commit 48e5add, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Liveness
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S}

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

theorem Fires.finite [Finite Ag] (wf : S.WF) {x : Ag} {s : PLoc Ag Atom Vol A} (hs : s.app.Finite) {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x s l D N) : N.Finite := by
  cases hf
  case commit => exact ((wf.add_finite _ _ _ hs).image _).union (ex_fin _ _ _)
  case closeVoter => exact (wf.add_finite _ _ _ hs).image _
  case closeRecipient => exact (wf.add_finite _ _ _ hs).image _
  case attempt => exact (Set.toFinite _).union (ex_fin _ _ _)
  case abortNo => exact (Set.toFinite _).union (ex_fin _ _ _)
  case abortUnwilling => exact (Set.toFinite _).union (ex_fin _ _ _)
  case abortWithdrawal => exact ex_fin _ _ _
  case abortWound => exact ex_fin _ _ _
  case giveUp => exact ex_fin _ _ _
  case wound r' g' _ _ _ _ =>
    exact (Set.toFinite _).union ((Set.finite_singleton (.send (.wound r' x) r'.by_)).subset (by rintro b ⟨-, rfl⟩; rfl))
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
theorem pairs_finite [Finite Ag] (L : Live S M Δ r ∅) (n : ℕ) :
    {q : Ag × PAtom Ag Atom Vol A | q.2 ∈ r.at n q.1}.Finite := by
  refine (Set.finite_iUnion (fun x => (r.at_finite L.wf n x).image (Prod.mk x))).subset ?_
  rintro ⟨x, b⟩ h
  exact Set.mem_iUnion.2 ⟨x, b, h, rfl⟩

/-! ## A suffix in which no act is taken -/

/-- The order in which the rules come to be taken no more, in a run in which finitely many acts are taken. -/
def Rule.rank : Rule Ag Vol A → ℕ
  | .willing _ | .withdraw _ | .commit _ _ => 0
  | .closeCommit _ _ => 1
  | .propose _ => 2
  | .attempt _ => 3
  | .voteNo _ | .voteUnwilling _ | .abort _ _ | .giveUp _ _ => 4
  | .closeAbort _ => 5
  | .voteYes _ => 6
  | .wound _ => 7
  | .drop _ | .dropGiveUp _ _ => 8
  | .retract _ => 9
  | .clear _ => 10

/-- From some state on, no transition is by a rule of rank `k` or less, and each is by Communicate or of one agent. -/
def Past (r : PRun S) (k n : ℕ) : Prop :=
  ∀ l, r.label n = some l → (∃ x μ y, l = .communicate x μ y) ∨ ∃ x l', l = .loc x l' ∧ k < l'.rank

theorem Past.gained {k n : ℕ} (h : Past r k n) {x : Ag} {b : PAtom Ag Atom Vol A} (h0 : b ∉ r.at n x)
    (h1 : b ∈ r.at (n + 1) x) :
    (∃ μ y, r.label n = some (.communicate y μ x) ∧ b = .recd μ ∧ .send μ x ∈ r.at n y) ∨
      ∃ l D N, r.label n = some (.loc x l) ∧ k < l.rank ∧ Fires S x (r.at n x) l D N ∧ b ∈ N := by
  cases hl : r.label n with
  | none => rw [PRun.at, (r.stop n hl).1] at h1; exact absurd h1 h0
  | some l =>
    rcases h l hl with ⟨x', μ, y, rfl⟩ | ⟨x', l', rfl, hr⟩
    · have hs := r.step n _ hl
      simp only [PRun.at] at h0 h1 ⊢
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hs with
      | communicate hxy _ _ hm =>
        simp only at h1; rw [mem_comm hxy] at h1
        rcases h1 with ⟨rfl, rfl | h1⟩ | ⟨rfl, h1, -⟩ | ⟨-, -, h1⟩
        · exact .inl ⟨_, _, rfl, rfl, hm⟩
        all_goals exact absurd h1 h0
    · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
      rw [PRun.at, he, mem_upd] at h1
      rcases h1 with ⟨rfl, ⟨h1, -⟩ | h1⟩ | ⟨-, h1⟩
      · exact absurd h1 h0
      · exact .inr ⟨l', D, N, rfl, hr, hf, h1⟩
      · exact absurd h1 h0

theorem Past.rank {k n : ℕ} (h : Past r k n) {x : Ag} {l : Rule Ag Vol A} (hl : r.label n = some (.loc x l)) :
    k < l.rank := by
  rcases h _ hl with ⟨_, _, _, e⟩ | ⟨_, _, e, h3⟩
  · exact absurd e (by simp)
  · simp only [PLabel.loc.injEq] at e; exact e.2 ▸ h3

theorem Past.up {k n : ℕ} (h : Past r k n)
    (h' : ∀ x l, r.label n = some (.loc x l) → l.rank ≠ k + 1) : Past r (k + 1) n := by
  intro l hl
  rcases h l hl with h1 | ⟨x, l', rfl, h1⟩
  · exact .inl h1
  · exact .inr ⟨x, l', rfl, lt_of_le_of_ne h1 (Ne.symm (h' x l' hl))⟩

/-- After finitely many acts by Will, no act with a guard is taken. -/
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
    (hc : Ev fun n => ∀ x r₁ g, r.label n ≠ some (.loc x (.commit r₁ g))) : Ev (Past r 0) := by
  refine ((no_guarded hw).and hc).mono ?_
  rintro n ⟨h1, h2⟩ l hl
  rcases h1 l hl with h3 | ⟨x, l', rfl, h3⟩
  · exact .inl h3
  · refine .inr ⟨x, l', rfl, ?_⟩
    cases l' <;> simp [Rule.rank, Rule.vol] at h3 ⊢
    exact h2 _ _ _ hl

/-- The atoms of a state with the shape `f`. -/
theorem shape_finite [Finite Ag] (L : Live S M Δ r ∅) (n : ℕ) {β : Type} (f : β → Ag × PAtom Ag Atom Vol A)
    (hf : ∀ a b, f a = f b → a = b) : {q | (f q).2 ∈ r.at n (f q).1}.Finite :=
  (pairs_finite L n).preimage fun a _ b _ h => hf a b h

/-- The messages of the shape `f` that an agent has in its record, or an agent has to send to it. -/
theorem mess_finite [Finite Ag] (L : Live S M Δ r ∅) (n : ℕ) {β : Type} (f : β → Ag × Msg Ag A)
    (hf : ∀ a b, f a = f b → a = b) :
    {q | .recd (f q).2 ∈ r.at n (f q).1 ∨ ∃ y, .send (f q).2 (f q).1 ∈ r.at n y}.Finite := by
  have h1 : {q | .recd (f q).2 ∈ r.at n (f q).1}.Finite :=
    shape_finite L n (fun q => ((f q).1, .recd (f q).2)) fun a b h => hf a b (by
      simp at h; exact Prod.ext h.1 h.2)
  have h2 : ∀ y, {q | .send (f q).2 (f q).1 ∈ r.at n y}.Finite := fun y =>
    (r.at_finite L.wf n y).preimage (f := fun q : β => (.send (f q).2 (f q).1 : PAtom Ag Atom Vol A)) fun a _ b _ h => hf a b (by
      simp at h; exact Prod.ext h.2 h.1)
  refine (h1.union (Set.finite_iUnion h2)).subset ?_
  rintro q (h | ⟨y, h⟩)
  · exact .inl h
  · exact .inr (Set.mem_iUnion.2 ⟨y, h⟩)

/-- "Each participant of an act takes Close of its transaction at most once." -/
theorem past_one [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 0)) : Ev (Past r 1) := by
  obtain ⟨N, h⟩ := h
  refine ((shrink (Q := fun n => {q : Ag × Att Ag × A | .recd (.commit q.2.1 q.2.2) ∈ r.at n q.1 ∨
    ∃ y, .send (.commit q.2.1 q.2.2) q.1 ∈ r.at n y}) (N := N) ?_ fun n hn => ?_).and ⟨N, h⟩).mono ?_
  · exact mess_finite L N (fun q : Ag × Att Ag × A => (q.1, .commit q.2.1 q.2.2)) fun a b h => by
      simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · rintro ⟨x, r₁, g⟩ hq
    by_contra h0
    simp only [Set.mem_ofPred_eq, not_or, not_exists] at h0 hq
    rcases hq with hq | ⟨y, hq⟩
    · rcases (h n hn).gained h0.1 hq with ⟨μ, y, -, e, h1⟩ | ⟨l, D, N', -, h1, hf, hN⟩
      · simp only [PAtom.recd.injEq] at e; subst e; exact h0.2 _ h1
      · cases hf <;> simp at hN
    · rcases (h n hn).gained (h0.2 y) hq with ⟨μ, y, -, e, h1⟩ | ⟨l, D, N', -, h1, hf, hN⟩
      · exact absurd e (by simp)
      · cases hf <;> simp [Rule.rank] at hN h1
  · rintro n ⟨h1, h2⟩
    refine h2.up fun x l hl hr => ?_
    cases l <;> simp [Rule.rank] at hr
    rename_i r₁ g
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    have h3 : .recd (.commit r₁ g) ∈ r.at n x := by cases hf <;> assumption
    have h4 := (r.inv L n).commit_rec _ _ _ h3
    rcases h1 (x, r₁, g) (.inl h3) with h5 | ⟨y, h5⟩
    · simp only [PRun.at, he, mem_upd] at h5; cases hf <;> simp at h5
    · simp only [PRun.at, he, mem_upd] at h5
      rcases h5 with ⟨rfl, ⟨h5, -⟩ | h5⟩ | ⟨-, h5⟩
      · exact h4.2.2.2.2.2 _ h5
      · cases hf <;> simp at h5
      · exact h4.2.2.2.2.2 _ h5

/-- The agent has the attempt in its record, or an agent has it to send to it. -/
def HasAtt (r : PRun S) (n : ℕ) (q : Ag × Att Ag × A) : Prop :=
  .recd (.att q.2.1 q.2.2) ∈ r.at n q.1 ∨ ∃ y, .send (.att q.2.1 q.2.2) q.1 ∈ r.at n y

theorem hasAtt_finite [Finite Ag] (L : Live S M Δ r ∅) (n : ℕ) : {q | HasAtt r n q}.Finite :=
  mess_finite L n (fun q : Ag × Att Ag × A => (q.1, .att q.2.1 q.2.2)) fun a b h => by
    simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

/-! ## Finitely many attempts -/

theorem past_three [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 2)) : Ev (Past r 3) := by
  obtain ⟨N, h⟩ := h
  -- the proposals of the suffix are those of its first state
  let Q : ℕ → Set (Ag × ℕ) := fun n => {q | ∃ a g, .prop q.2 a g ∈ r.at n q.1}
  have back : ∀ n ≥ N, Q n ⊆ Q N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact subset_rfl
    | succ n hn ih =>
      rintro ⟨x, k⟩ ⟨a, g, h1⟩
      by_cases h0 : .prop k a g ∈ r.at n x
      · exact ih ⟨a, g, h0⟩
      · rcases (h n hn).gained h0 h1 with ⟨μ, y, -, e, -⟩ | ⟨l, D, N', -, h4, hf, hN⟩
        · exact absurd e (by simp)
        · cases hf <;> simp [Rule.rank] at hN h4
          case attempt a1 a2 a3 a4 a5 a6 =>
            obtain ⟨rfl, rfl, rfl⟩ := hN
            exact ih ⟨_, _, by assumption⟩
  have hQ : (Q N).Finite := by
    refine ((pairs_finite L N).image (fun q : Ag × PAtom Ag Atom Vol A =>
      (q.1, match q.2 with | .prop k _ _ => k | _ => 0))).subset ?_
    rintro ⟨x, k⟩ ⟨a, g, h1⟩
    exact ⟨(x, .prop k a g), h1, rfl⟩
  have key : Ev fun n => ∀ q ∈ Q N, r.label n ≠ some (.loc q.1 (.attempt q.2)) := by
    refine Ev.all hQ fun ⟨p, k⟩ ⟨a, g, h1⟩ => ?_
    obtain ⟨B, hB⟩ := (termination L ⟨N, a, h1⟩ (not_holds_empty g)).1
    refine (shrink (Q := fun n => {a : ℕ | a ≤ B ∧ ∀ g', ((⟨p, k, a⟩ : Att Ag), g') ∉ (r.hist n).atts}) (N := 0)
      ((Set.finite_le_nat B).subset fun a ha => ha.1)
      fun n _ a ha => ⟨ha.1, fun g' hg => ha.2 g' ((r.hist_mono (Nat.le_succ n)).1 hg)⟩).mono ?_
    intro n h2 hl
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    have ex : ∃ a₁ g₁, .prop k a₁ g₁ ∈ r.at n p ∧ .recd (.att ⟨p, k, a₁ + 1⟩ g₁) ∈ N' := by
      cases hf; exact ⟨_, _, by assumption, by simp⟩
    obtain ⟨a₁, g₁, a1, a2⟩ := ex
    · have new : .recd (.att ⟨p, k, a₁ + 1⟩ g₁) ∈ r.at (n + 1) p := by
        rw [PRun.at, he, mem_upd]; exact .inl ⟨rfl, .inr a2⟩
      have h3 := ((r.inv L (n + 1)).rec_att _ _ _ new).1
      refine (h2 (a₁ + 1) ⟨hB _ _ _ h3, fun g' hg => ?_⟩).2 _ h3
      have := ((r.inv L n).atts_prop _ _ _ _ hg a1).1
      simp only at this
      omega
  refine (key.and ⟨N, h⟩ |>.and ⟨N, fun n hn => hn⟩).mono ?_
  rintro n ⟨⟨h1, h2⟩, hn⟩
  refine h2.up fun x l hl hr => ?_
  obtain ⟨D, N', hf, -⟩ := r.at_loc hl
  cases hf <;> simp [Rule.rank] at hr
  case attempt g k a a1 a2 a3 a4 a5 => exact h1 (x, k) (back n hn ⟨_, _, a1⟩) hl

/-! ## Finitely many proposals of an act -/

section Proposes
variable {N : ℕ}

theorem willing_stays (h : ∀ n ≥ N, Past r 1 n) {x : Ag} {i : Vol} {n m : ℕ} (hn : n ≥ N) (hm : m ≥ n)
    (h1 : .willing i ∈ r.at n x) : .willing i ∈ r.at m x := by
  induction m, hm using Nat.le_induction with
  | base => exact h1
  | succ m hm ih =>
    by_contra h2
    rcases r.lost ih h2 with ⟨μ, y, -, e⟩ | ⟨l, D, N', hl, hf, hD⟩
    · exact absurd e (by simp)
    · have h3 := (h m (by omega)).rank hl
      cases hf <;> simp [Rule.rank] at hD h3

theorem willing_back (h : ∀ n ≥ N, Past r 1 n) {x : Ag} {i : Vol} {n m : ℕ} (hn : n ≥ N) (hm : m ≥ n)
    (h1 : .willing i ∈ r.at m x) : .willing i ∈ r.at n x := by
  induction m, hm using Nat.le_induction with
  | base => exact h1
  | succ m hm ih =>
    by_contra h2
    have h0 : .willing i ∉ r.at m x := fun h0 => h2 (ih h0)
    rcases (h m (by omega)).gained h0 h1 with ⟨μ, y, -, e, -⟩ | ⟨l, D, N', -, h3, hf, hN⟩
    · exact absurd e (by simp)
    · cases hf <;> simp [Rule.rank] at hN h3

theorem unchanged_stays (h : ∀ n ≥ N, Past r 1 n) {x : Ag} {r₁ : Att Ag} {n m : ℕ} (hn : n ≥ N) (hm : m ≥ n)
    (h1 : .unchanged r₁ ∈ r.at n x) : .unchanged r₁ ∈ r.at m x := by
  induction m, hm using Nat.le_induction with
  | base => exact h1
  | succ m hm ih =>
    by_contra h2
    rcases r.lost ih h2 with ⟨μ, y, -, e⟩ | ⟨l, D, N', hl, hf, hD⟩
    · exact absurd e (by simp)
    · have h3 := (h m (by omega)).rank hl
      cases hf <;> simp [Rule.rank] at hD h3

theorem retract_atts (L : Live S M Δ r ∅) (n : ℕ) {r₁ : Att Ag} {y : Ag} :
    (∀ x z, .send (.retract r₁ y) z ∈ r.at n x → ∃ g, (r₁, g) ∈ (r.hist n).atts) ∧
      ∀ x, .recd (.retract r₁ y) ∈ r.at n x → ∃ g, (r₁, g) ∈ (r.hist n).atts := by
  induction n with
  | zero => simp [PRun.at, r.init, PState.initial]
  | succ n ih =>
    have up : (∃ g, (r₁, g) ∈ (r.hist n).atts) → ∃ g, (r₁, g) ∈ (r.hist (n + 1)).atts :=
      fun ⟨g, h⟩ => ⟨g, (r.hist_mono (Nat.le_succ n)).1 h⟩
    constructor
    · intro x z h1
      by_cases h0 : .send (.retract r₁ y) z ∈ r.at n x
      · exact up (ih.1 _ _ h0)
      · rcases r.gained h0 h1 id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N', -, hf, hN⟩
        · exact absurd e (by simp)
        · cases hf <;> simp at hN
          case retract a1 a2 a3 a4 =>
            obtain ⟨⟨rfl, -⟩, -⟩ := hN; exact up ⟨_, ((r.msgs L n).no_rec _ _ _ _ a3).1⟩
    · intro x h1
      by_cases h0 : .recd (.retract r₁ y) ∈ r.at n x
      · exact up (ih.2 _ h0)
      · rcases r.gained h0 h1 id with ⟨μ, y, -, e, h2⟩ | ⟨l, D, N', -, hf, hN⟩
        · simp only [PAtom.recd.injEq] at e; subst e; exact up (ih.1 _ _ h2)
        · cases hf <;> simp at hN

/-- "Then a literal of `B_x` does not hold in the local state of `x`, in each later state, and `x` has
`unchanged(e)` in each later state.  So `x` takes no Retract of its vote or of the refusal": of an attempt that is
made in the suffix. -/
theorem no_retract (L : Live S M Δ r ∅) (h : ∀ n ≥ N, Past r 1 n) {r₁ : Att Ag}
    (hr : ∀ g, (r₁, g) ∉ (r.hist N).atts) : ∀ n ≥ N,
      (∀ y g, .recd (.no r₁ g y) ∈ r.at n y → y ≠ r₁.by_ → .unchanged r₁ ∈ r.at n y) ∧
      (∀ x y z, .send (.retract r₁ y) z ∉ r.at n x) ∧ ∀ x y, .recd (.retract r₁ y) ∉ r.at n x := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun y g h1 _ => absurd ((r.msgs L N).no_rec _ _ _ _ h1).1 (hr g), fun x y z h1 => ?_, fun x y h1 => ?_⟩
    · obtain ⟨g, h2⟩ := (retract_atts L N).1 _ _ h1; exact hr g h2
    · obtain ⟨g, h2⟩ := (retract_atts L N).2 _ h1; exact hr g h2
  | succ n hn ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun y g h1 hy => ?_, fun x y z h1 => ?_, fun x y h1 => ?_⟩
    · by_cases h0 : .recd (.no r₁ g y) ∈ r.at n y
      · exact unchanged_stays h hn (Nat.le_succ n) (i1 y g h0 hy)
      · rcases (h n hn).gained h0 h1 with ⟨μ, w, -, e, h2⟩ | ⟨l, D, N', hl, -, hf, hN⟩
        · simp only [PAtom.recd.injEq] at e; subst e
          exact absurd ((r.refs L n).no_from _ _ _ _ _ h2).2 hy
        · obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
          rw [PRun.at, he, mem_upd]
          rw [PRun.at, he, mem_upd] at h1
          cases hf <;> simp [h0] at h1 ⊢
          case voteNo => exact .inr h1.1
    · rcases (h n hn).gained (i2 x y z) h1 with ⟨μ, w, -, e, h2⟩ | ⟨l, D, N', hl, -, hf, hN⟩
      · exact absurd e (by simp)
      · cases hf <;> simp at hN
        case retract g r₂ a1 a2 a3 a4 =>
          obtain ⟨⟨rfl, rfl⟩, -⟩ := hN
          have h3 := i1 y g a3 a2
          rcases a4 with a4 | ⟨a4, -⟩
          · exact r.unchanged_cond L n h3 (.inl ⟨a2, a3⟩) a4
          · exact a4 h3
    · rcases (h n hn).gained (i3 x y) h1 with ⟨μ, w, -, e, h2⟩ | ⟨l, D, N', hl, -, hf, hN⟩
      · simp only [PAtom.recd.injEq] at e; subst e; exact i2 _ _ _ h2
      · cases hf <;> simp at hN

/-- "Then each Propose of `g` by `p` in `r′` requires that `p` agreed to an attempt of an act with the volition `i`.
It agrees to none in `r′`": of a guard that is not willing. -/
theorem unwilling_proposes [Finite Ag] (L : Live S M Δ r ∅) (h : ∀ n ≥ N, Past r 1 n) {p : Ag} {g : A}
    (hp : p ∈ S.guards g) (hw : .willing (S.vol g) ∉ r.at N p) :
    Ev fun n => r.label n ≠ some (.loc p (.propose g)) := by
  have hw' : ∀ n ≥ N, .willing (S.vol g) ∉ r.at n p := fun n hn h1 => hw (willing_back h le_rfl hn h1)
  let Z : ℕ → Set (Att Ag × A) := fun n => {z | .busy z.1 ∈ r.at n p ∧ .recd (.att z.1 z.2) ∈ r.at n p ∧
    p ∈ S.guards z.2 ∧ S.vol z.2 = S.vol g}
  have back : ∀ n ≥ N, Z (n + 1) ⊆ Z n := by
    rintro n hn ⟨r₁, g'⟩ ⟨h1, h2, h3, h4⟩
    have hv : p ∈ S.voters g' := L.wf.guards_voters _ h3
    by_cases h5 : .busy r₁ ∈ r.at n p
    · obtain ⟨g'', h6, -⟩ := (r.inv L n).busy_rec _ _ h5
      have e := (r.inv L (n + 1)).atts_fun _ _ _ ((r.inv L (n + 1)).rec_att _ _ _ h2).1
        ((r.hist_mono (Nat.le_succ n)).1 ((r.inv L n).rec_att _ _ _ h6).1)
      exact ⟨h5, e ▸ h6, h3, h4⟩
    · exfalso
      rcases (h n hn).gained h5 h1 with ⟨μ, w, -, e, -⟩ | ⟨l, D, N', hl, -, hf, hN⟩
      · exact absurd e (by simp)
      · obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
        have same : ∀ g₁, .recd (.att r₁ g₁) ∈ r.at (n + 1) p → g₁ = g' := fun g₁ h6 =>
          (r.inv L (n + 1)).atts_fun _ _ _ ((r.inv L (n + 1)).rec_att _ _ _ h6).1
            ((r.inv L (n + 1)).rec_att _ _ _ h2).1
        rw [PRun.at, he, mem_upd] at h1
        cases hf <;> simp [h5] at h1
        case attempt g₁ k a a1 a2 a3 a4 a5 =>
          subst h1
          have e := same g₁ (by rw [PRun.at, he, mem_upd]; simp)
          subst e; exact hw' n hn (h4 ▸ a2 h3)
        case voteYes g₁ r₂ a1 a2 a3 a4 a5 a6 a7 =>
          subst h1
          have e := same g₁ (by rw [PRun.at, he, mem_upd]; simp [a3])
          subst e; exact hw' n hn (h4 ▸ a4 h3)
  have mono : ∀ n ≥ N, ∀ m ≥ n, Z m ⊆ Z n := by
    intro n hn m hm
    induction m, hm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m hm ih => exact (back m (by omega)).trans ih
  have fin : (Z N).Finite := by
    refine ((shape_finite L N (fun z : Att Ag × A => (p, .recd (.att z.1 z.2))) fun a b h => by
      simp at h; exact Prod.ext h.1 h.2)).subset fun z hz => hz.2.1
  refine ((Ev.all fin (P := fun z n => z ∉ Z n) fun z hz => ?_).and ⟨N, fun n hn => hn⟩).mono ?_
  · obtain ⟨r₁, g'⟩ := z
    by_contra hno
    have h1 : ∀ n ≥ N, (r₁, g') ∈ Z n := fun n hn => by
      by_contra h1; exact hno ⟨n, fun m hm h2 => h1 (mono n hn m hm h2)⟩
    have hat := ((r.inv L N).rec_att _ _ _ hz.2.1).1
    exact (termination L (r.atts_act L hat) (not_holds_empty g')).2.1 p id r₁.try_
      ⟨N, fun n hn => (h1 n hn).2.1⟩
  · rintro n ⟨h1, hn⟩ hl
    obtain ⟨D, N', hf, -⟩ := r.at_loc hl
    cases hf with
    | propose _ _ a3 =>
      rcases a3 hp with h2 | ⟨r', g', h2, h3, h4, h5⟩
      · exact hw' n hn h2
      · have h6 : (r', g') ∈ Z n := ⟨h2, h3, h4, h5⟩
        exact h1 _ (mono N le_rfl n hn h6) h6

/-- "(2) An agent `p` proposes an act `g` finitely many times." -/
theorem proposes_finitely [Finite Ag] (L : Live S M Δ r ∅) (h : ∀ n ≥ N, Past r 1 n) (p : Ag) (g : A) :
    Ev fun n => r.label n ≠ some (.loc p (.propose g)) := by
  by_cases hw : p ∈ S.guards g → .willing (S.vol g) ∈ r.at N p
  swap
  · push Not at hw; exact unwilling_proposes L h hw.1 hw.2
  have hw' : ∀ n ≥ N, p ∈ S.guards g → .willing (S.vol g) ∈ r.at n p := fun n hn hp =>
    willing_stays h le_rfl hn (hw hp)
  by_contra hno
  obtain ⟨N₁, hN₁, hgu⟩ := Ev.from (L.correct.given g fun _ _ h => h) N
  obtain ⟨n, hn, hl⟩ : ∃ n ≥ N₁, r.label n = some (.loc p (.propose g)) := by
    by_contra h1; push Not at h1; exact hno ⟨N₁, h1⟩
  obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
  cases hf with
  | @propose _ k₀ b1 b2 b3 b4 b5 b6 b7 b8 =>
    have hprop : .prop (k₀ + 1) 0 g ∈ r.at (n + 1) p := by rw [PRun.at, he, mem_upd]; simp
    -- the attempts of the proposal are made in the suffix
    have new : ∀ a g', ((⟨p, k₀ + 1, a⟩ : Att Ag), g') ∉ (r.hist N).atts := by
      intro a g' h1
      obtain ⟨K, h2, h3⟩ := (r.inv L n).atts_le _ _ ((r.hist_mono (by omega : N ≤ n)).1 h1)
      simp only at h2 h3
      rcases b2 with b2 | ⟨rfl, b2⟩
      · have := (r.inv L n).count_unique _ _ _ h2 b2; omega
      · exact b2 _ h2
    have hact : ActOf r p (k₀ + 1) g := ⟨_, _, hprop⟩
    obtain ⟨N₂, hN₂⟩ := (termination L hact (not_holds_empty g)).2.2 id
    -- the state after which the proposal is gone
    obtain ⟨m, hm, a, h1, h2⟩ : ∃ m ≥ n + 1, ∃ a, .prop (k₀ + 1) a g ∈ r.at m p ∧
        ∀ a, .prop (k₀ + 1) a g ∉ r.at (m + 1) p := by
      by_contra h3
      push Not at h3
      have : ∀ m ≥ n + 1, ∃ a, .prop (k₀ + 1) a g ∈ r.at m p := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact ⟨0, hprop⟩
        | succ m hm ih => obtain ⟨a, ha⟩ := ih; exact h3 m hm a ha
      obtain ⟨a, ha⟩ := this (max N₂ (n + 1)) (le_max_right _ _)
      exact hN₂ _ (le_max_left _ _) _ _ ha
    -- it leaves a refusal or a decline, which stays
    suffices hs : ∀ j ≥ m + 1, (∃ r₁ y, .refused g r₁ y ∈ r.at j p) ∨ ∃ r₁ y, .declined g r₁ y ∈ r.at j p by
      refine hno ⟨m + 1, fun j hj hl' => ?_⟩
      obtain ⟨D, N', hf', -⟩ := r.at_loc hl'
      cases hf' with
      | propose _ _ _ _ _ _ c7 c8 =>
        rcases hs j hj with ⟨r₁, y, h3⟩ | ⟨r₁, y, h3⟩
        · exact c7 _ _ h3
        · exact c8 _ _ h3
    have I := r.inv L m
    -- a refusal of an attempt of the proposal stays
    have ref : ∀ a y, .refused g ⟨p, k₀ + 1, a⟩ y ∈ r.at (m + 1) p →
        (y = p → .unchanged ⟨p, k₀ + 1, a⟩ ∈ r.at (m + 1) p) →
        ∀ j ≥ m + 1, .refused g ⟨p, k₀ + 1, a⟩ y ∈ r.at j p := by
      intro a y h3 h4 j hj
      induction j, hj using Nat.le_induction with
      | base => exact h3
      | succ j hj ih =>
        by_contra h5
        rcases r.lost ih h5 with ⟨μ, w, -, e⟩ | ⟨l, D, N', hl', hf', hD⟩
        · exact absurd e (by simp)
        · cases hf' <;> simp at hD
          case retracted c1 c2 c3 =>
            obtain ⟨rfl, rfl, rfl⟩ := hD
            exact (no_retract L h (new a) j (by omega)).2.2 _ _ c2
          case retractOwn c1 c2 c3 =>
            obtain ⟨rfl, rfl, rfl⟩ := hD
            have h6 := unchanged_stays h (by omega) hj (h4 rfl)
            rcases c3 with c3 | ⟨c3, -⟩
            · exact r.unchanged_cond L j h6 (.inr ⟨rfl, ih⟩) c3
            · exact c3 h6
    have dec : ∀ r₁ y, S.guards g ≠ ∅ → .declined g r₁ y ∈ r.at (m + 1) p →
        ∀ j ≥ m + 1, .declined g r₁ y ∈ r.at j p := by
      intro r₁ y hg h3 j hj
      induction j, hj using Nat.le_induction with
      | base => exact h3
      | succ j hj ih =>
        by_contra h5
        rcases r.lost ih h5 with ⟨μ, w, -, e⟩ | ⟨l, D, N', hl', hf', hD⟩
        · exact absurd e (by simp)
        · cases hf' <;> simp at hD
          case retractDecline c1 c2 c3 =>
            obtain ⟨rfl, rfl, rfl⟩ := hD
            exact c3 (hw' j (by omega) (b1.resolve_right fun h6 => hg h6.1))
    rcases r.lost h1 (h2 a) with ⟨μ, w, -, e⟩ | ⟨l, D, N', hlm, -, -⟩
    · exact absurd e (by simp)
    obtain ⟨D, N', hf', he', -⟩ := r.at_loc hlm
    have hrk := (h m (by omega)).rank hlm
    have hD : .prop (k₀ + 1) a g ∈ D := by
      have := h2 a
      rw [PRun.at, he', mem_upd] at this
      by_contra h
      exact this (.inl ⟨rfl, .inl ⟨h1, h⟩⟩)
    have hN' : ∀ b ∈ N', b ∈ r.at (m + 1) p := fun b hb => by rw [PRun.at, he', mem_upd]; exact .inl ⟨rfl, .inr hb⟩
    cases hf' <;> simp [Rule.rank] at hD hrk
    case attempt =>
      obtain ⟨rfl, rfl, rfl⟩ := hD
      exact absurd (hN' (.prop (k₀ + 1) (a + 1) g) (by simp)) (h2 (a + 1))
    case abortNo r₁ y c1 c2 c3 c4 c5 =>
      obtain ⟨e1, e2, rfl⟩ := hD
      obtain ⟨q, k, t⟩ := r₁
      simp only at c1 e1 e2
      subst c1 e1 e2
      exact fun j hj => .inl ⟨_, _, ref _ _ (hN' (.refused _ _ _) (by simp; rfl)) (fun e => absurd e ((r.msgs L m).no_rec _ _ _ _ c5).2.2) j hj⟩
    case abortUnwilling r₁ y c1 c2 c3 c4 c5 =>
      obtain ⟨-, -, rfl⟩ := hD
      obtain ⟨g', h3, h4, -⟩ := (r.msgs L m).unwilling_rec _ _ _ c5
      have e := I.atts_fun _ _ _ h3 (I.rec_att _ _ _ c2).1
      subst e
      exact fun j hj => .inr ⟨_, _, dec _ _ (fun h5 => by rw [h5] at h4; exact h4) (hN' (.declined _ r₁ y) (by simp)) j hj⟩
    case abortWithdrawal c1 c2 c3 c4 c5 c6 =>
      obtain ⟨-, -, rfl⟩ := hD
      exact absurd (hw' m (by omega) c2) c6
    case dropUnwilling c1 c2 c3 c4 =>
      obtain ⟨-, -, rfl⟩ := hD
      exact absurd (hw' m (by omega) c2) c3
    case dropNo c1 c2 c3 c4 c5 =>
      obtain ⟨rfl, rfl, rfl⟩ := hD
      exact fun j hj => .inl ⟨_, _, ref (a + 1) p (hN' _ (by simp)) (fun _ => hN' _ (by simp)) j hj⟩
    case giveUp =>
      obtain ⟨-, -, rfl⟩ := hD
      exact absurd rfl (hgu m (by omega) _ _ hlm)
    case dropGiveUp =>
      obtain ⟨-, -, rfl⟩ := hD
      exact absurd rfl (hgu m (by omega) _ _ hlm)

/-! ## Finitely many acts -/

/-- The acts of the proposals, of the attempts and of the atoms of `heard` in a state. -/
def Heard (r : PRun S) (n : ℕ) : Set A :=
  {g | (∃ x k a, .prop k a g ∈ r.at n x) ∨ (∃ x r₁, HasAtt r n (x, r₁, g)) ∨ ∃ x r₁, .heard r₁ g ∈ r.at n x}

theorem heard_finite [Finite Ag] (L : Live S M Δ r ∅) (n : ℕ) : (Heard r n).Finite := by
  have h1 : {g | ∃ x k a, .prop k a g ∈ r.at n x}.Finite := by
    refine ((shape_finite L n (fun q : Ag × ℕ × ℕ × A => (q.1, .prop q.2.1 q.2.2.1 q.2.2.2)) fun a b h => by
      simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))).image fun q => q.2.2.2).subset ?_
    rintro g ⟨x, k, a, h⟩; exact ⟨(x, k, a, g), h, rfl⟩
  have h2 : {g | ∃ x r₁, HasAtt r n (x, r₁, g)}.Finite := by
    refine ((hasAtt_finite L n).image fun q => q.2.2).subset ?_
    rintro g ⟨x, r₁, h⟩; exact ⟨(x, r₁, g), h, rfl⟩
  have h3 : {g | ∃ x r₁, .heard r₁ g ∈ r.at n x}.Finite := by
    refine ((shape_finite L n (fun q : Ag × Att Ag × A => (q.1, .heard q.2.1 q.2.2)) fun a b h => by
      simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)).image fun q => q.2.2).subset ?_
    rintro g ⟨x, r₁, h⟩; exact ⟨(x, r₁, g), h, rfl⟩
  exact h1.union (h2.union h3)

/-- "By W7 of the Calculus each value of `t` other than `p` is in the local state of `p`, is in `i` if `g` has a guard, or is computed from
such values": in a state of the agent an initiator has finitely many acts, of finitely many volitions, by the atoms by which it has their values. -/
def Sys.Finitary (S : Sys Ag Atom Vol A) : Prop :=
  ∀ (p : Ag) (s : Set Atom) (I : Set Vol), s.Finite → I.Finite →
    {g | p ∈ S.initiators g ∧ S.condInit g p s ∧ (S.guards g ≠ ∅ → S.vol g ∈ I)}.Finite

/-- "(1) Finitely many acts are proposed in `r`." -/
theorem past_two [Finite Ag] (L : Live S M Δ r ∅) (hS : S.Finitary) (h : Ev (Past r 1)) : Ev (Past r 2) := by
  obtain ⟨N, h⟩ := h
  -- the volitions that an agent is willing, or bound to
  let I : Ag → Set Vol := fun x => {i | .willing i ∈ r.at N x ∨ ∃ r₁ g, .busy r₁ ∈ r.at N x ∧
    .recd (.att r₁ g) ∈ r.at N x ∧ x ∈ S.guards g ∧ S.vol g = i}
  have hI : ∀ x, (I x).Finite := by
    intro x
    have h1 : {i | .willing i ∈ r.at N x}.Finite :=
      shape_finite L N (fun i : Vol => (x, .willing i)) fun a b h => by simpa using h
    have h2 := (shape_finite L N (fun q : Att Ag × A => (x, .recd (.att q.1 q.2))) fun a b h => by
      simp at h; exact Prod.ext h.1 h.2).image fun q => S.vol q.2
    refine (h1.union h2).subset ?_
    rintro i (h | ⟨r₁, g, -, h, -, rfl⟩)
    · exact .inl h
    · exact .inr ⟨(r₁, g), h, rfl⟩
  have bound : ∀ n ≥ N, ∀ x r₁ g, .busy r₁ ∈ r.at n x → .recd (.att r₁ g) ∈ r.at n x → x ∈ S.guards g →
      S.vol g ∈ I x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun x r₁ g h1 h2 h3 => .inr ⟨r₁, g, h1, h2, h3, rfl⟩
    | succ n hn ih =>
      intro x r₁ g h1 h2 h3
      by_cases h4 : Bound S (r.state n).conf x (S.vol g)
      · obtain ⟨r₂, g₂, h5, h6, h7, h8⟩ := h4
        exact h8 ▸ ih x r₂ g₂ h5 h6 h7
      · exact .inl (willing_back h le_rfl hn (bound_new L h4 ⟨r₁, g, h1, h2, h3, rfl⟩))
  have app : ∀ n ≥ N, ∀ x, (r.at n x).app = (r.at N x).app := by
    intro n hn x
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rcases r.app_taken L.wf n x with ⟨h1, -⟩ | ⟨r₁, g, h1 | h1, -⟩
      · exact h1.trans ih
      · exact absurd ((h n hn).rank h1) (by simp [Rule.rank])
      · exact absurd ((h n hn).rank h1) (by simp [Rule.rank])
  let T : Set A := ⋃ x, {g | x ∈ S.initiators g ∧ S.condInit g x (r.at N x).app ∧ (S.guards g ≠ ∅ → S.vol g ∈ I x)}
  have hT : T.Finite := Set.finite_iUnion fun x => hS x _ _
    (shape_finite L N (fun a : Atom => (x, .app a)) fun a b h => by simpa using h) (hI x)
  have known : ∀ n ≥ N, Heard r n ⊆ Heard r N ∪ T := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact Set.subset_union_left
    | succ n hn ih =>
      -- of an attempt that is not there yet the act is that of a proposal
      have att : ∀ x l D N' r₁ g, Past r 1 n → r.label n = some (.loc x l) → Fires S x (r.at n x) l D N' →
          (.recd (.att r₁ g) ∈ N' ∨ ∃ y, .send (.att r₁ g) y ∈ N') → g ∈ Heard r n := by
        intro x l D N' r₁ g h1 h2 hf h3
        cases hf <;> simp at h3
        case attempt a1 a2 a3 a4 a5 =>
          rcases h3 with ⟨-, e⟩ | ⟨_, _, _, -, e⟩ <;> exact .inl ⟨_, _, _, e ▸ a1⟩
      rintro g hg
      by_contra h0
      have hk : g ∉ Heard r n := fun h1 => h0 (ih h1)
      simp only [Heard, Set.mem_ofPred_eq, not_or, not_exists, HasAtt] at hk
      obtain ⟨k1, k2, k3⟩ := hk
      rcases hg with ⟨x, k, a, h1⟩ | ⟨x, r₁, h1 | ⟨y, h1⟩⟩ | ⟨x, r₁, h1⟩
      · rcases (h n hn).gained (k1 x k a) h1 with ⟨μ, y, -, e, -⟩ | ⟨l, D, N', hl, h2, hf, hN⟩
        · exact absurd e (by simp)
        · cases hf <;> simp at hN
          case propose b1 b2 b3 b4 b5 b6 b7 b8 =>
            obtain ⟨-, -, rfl⟩ := hN
            refine h0 (.inr (Set.mem_iUnion.2 ⟨x, ?_⟩))
            rcases b4 with ⟨c1, c2⟩ | ⟨-, r₁, c2⟩
            · refine ⟨c1, by rw [← app n hn x]; exact c2, fun c3 => ?_⟩
              rcases b3 (b1.resolve_right fun c4 => c3 c4.1) with c4 | ⟨r', g', c4, c5, c6, c7⟩
              · exact .inl (willing_back h le_rfl hn c4)
              · exact c7 ▸ bound n hn x r' g' c4 c5 c6
            · exact absurd c2 (k3 x r₁)
          case attempt a1 a2 a3 a4 a5 => obtain ⟨-, -, rfl⟩ := hN; exact k1 _ _ _ a1
      · rcases (h n hn).gained (k2 x r₁).1 h1 with ⟨μ, y, -, e, h2⟩ | ⟨l, D, N', hl, -, hf, hN⟩
        · simp only [PAtom.recd.injEq] at e; subst e; exact (k2 x r₁).2 y h2
        · exact h0 (ih (att _ _ _ _ _ _ (h n hn) hl hf (.inl hN)))
      · rcases (h n hn).gained ((k2 x r₁).2 y) h1 with ⟨μ, y, -, e, h2⟩ | ⟨l, D, N', hl, -, hf, hN⟩
        · exact absurd e (by simp)
        · exact h0 (ih (att _ _ _ _ _ _ (h n hn) hl hf (.inr ⟨_, hN⟩)))
      · rcases (h n hn).gained (k3 x r₁) h1 with ⟨μ, y, -, e, h2⟩ | ⟨l, D, N', hl, -, hf, hN⟩
        · exact absurd e (by simp)
        · cases hf <;> simp at hN
          case voteUnwilling a1 a2 a3 a4 a5 => obtain ⟨-, rfl⟩ := hN; exact (k2 x _).1 a3
  have key := Ev.all (((heard_finite L N).union hT).prod (Set.toFinite (Set.univ : Set Ag)))
    (P := fun q n => r.label n ≠ some (.loc q.2 (.propose q.1))) fun q _ => proposes_finitely L h q.2 q.1
  refine ((key.and ⟨N, h⟩).and ⟨N, fun n hn => hn⟩).mono ?_
  rintro n ⟨⟨h1, h2⟩, hn⟩
  refine h2.up fun x l hl hr => ?_
  cases l <;> simp [Rule.rank] at hr
  rename_i g
  obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
  refine h1 (g, x) ⟨known (n + 1) (by omega) (.inl ⟨x, ?_⟩), trivial⟩ hl
  cases hf
  exact ⟨_, _, by rw [PRun.at, he, mem_upd]; exact .inl ⟨rfl, .inr (.inl rfl)⟩⟩

end Proposes


/-! ## After the last proposal and the last attempt -/

theorem hasAtt_back {k n : ℕ} (h : Past r k n) (hk : 3 ≤ k) {q : Ag × Att Ag × A} (hq : HasAtt r (n + 1) q) :
    HasAtt r n q := by
  obtain ⟨x, r₁, g⟩ := q
  by_contra h0
  simp only [HasAtt, not_or, not_exists] at h0 hq
  rcases hq with hq | ⟨y, hq⟩
  · rcases h.gained h0.1 hq with ⟨μ, y, -, e, h1⟩ | ⟨l, D, N', -, h1, hf, hN⟩
    · simp only [PAtom.recd.injEq] at e; subst e; exact h0.2 _ h1
    · cases hf <;> simp [Rule.rank] at hN h1; omega
  · rcases h.gained (h0.2 y) hq with ⟨μ, y, -, e, h1⟩ | ⟨l, D, N', -, h1, hf, hN⟩
    · exact absurd e (by simp)
    · cases hf <;> simp [Rule.rank] at hN h1; omega

/-- An agent that removes an attempt from its record does not have it again. -/
theorem hasAtt_lost (L : Live S M Δ r ∅) {k n : ℕ} (h : Past r k n) (hk : 3 ≤ k) {x : Ag} {r₁ : Att Ag} {g : A}
    (h1 : .recd (.att r₁ g) ∈ r.at n x) (h2 : .recd (.att r₁ g) ∉ r.at (n + 1) x) : ¬ HasAtt r (n + 1) (x, r₁, g) := by
  rintro (h3 | ⟨y, h3⟩)
  · exact h2 h3
  · by_cases h4 : .send (.att r₁ g) x ∈ r.at n y
    · exact ((r.msgs L n).send_att _ _ _ _ h4).2.1 h1
    · rcases h.gained h4 h3 with ⟨μ, y, -, e, -⟩ | ⟨l, D, N', -, h5, hf, hN⟩
      · exact absurd e (by simp)
      · cases hf <;> simp [Rule.rank] at hN h5; omega

theorem past_four [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 3)) : Ev (Past r 5) := by
  obtain ⟨N, h⟩ := h
  have hA := (shrink (Q := fun n => {q | HasAtt r n q}) (N := N) (hasAtt_finite L N)
    fun n hn q hq => hasAtt_back (h n hn) le_rfl hq).and ⟨N, h⟩
  have h4 : Ev fun n => Past r 4 n ∧ ∀ q, HasAtt r n q → HasAtt r (n + 1) q := by
    refine hA.mono ?_
    rintro n ⟨h1, h2⟩
    refine ⟨h2.up fun x l hl hr => ?_, h1⟩
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    have key : ∀ r₁ g, .recd (.att r₁ g) ∈ r.at n x → .recd (.att r₁ g) ∈ D → .recd (.att r₁ g) ∉ N' → False := by
      intro r₁ g h3 h4 h5
      refine hasAtt_lost L h2 le_rfl h3 ?_ (h1 (x, r₁, g) (.inl h3))
      rw [PRun.at, he, mem_upd]; simp [h4, h5]
    cases hf <;> simp [Rule.rank] at hr <;> exact key _ _ (by assumption) (by simp) (by simp)
  obtain ⟨N, h4⟩ := h4
  refine ((shrink (Q := fun n => {q : Ag × Att Ag | .voted q.2 ∈ r.at n q.1}) (N := N) ?_
    fun n hn => ?_).and ⟨N, h4⟩).mono ?_
  · exact shape_finite L N (fun q : Ag × Att Ag => (q.1, .voted q.2)) fun a b h => by
      simp at h; exact Prod.ext h.1 h.2
  · rintro ⟨x, r₁⟩ hq
    by_contra h0
    rcases (h4 n hn).1.gained h0 hq with ⟨μ, y, -, e, h1⟩ | ⟨l, D, N', -, h1, hf, hN⟩
    · exact absurd e (by simp)
    · cases hf <;> simp [Rule.rank] at hN h1
  · rintro n ⟨h1, h2, h3⟩
    refine h2.up fun x l hl hr => ?_
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    have key : ∀ r₁ g, .recd (.att r₁ g) ∈ r.at n x → .recd (.att r₁ g) ∈ D → .recd (.att r₁ g) ∉ N' → False := by
      intro r₁ g h4 h5 h6
      refine hasAtt_lost L h2 (by omega) h4 ?_ (h3 (x, r₁, g) (.inl h4))
      rw [PRun.at, he, mem_upd]; simp [h5, h6]
    cases hf <;> simp [Rule.rank] at hr
    case closeAbort => exact key _ _ (by assumption) (by simp) (by simp)
    case closeAbortFree => exact key _ _ (by assumption) (by simp) (by simp)
    case closeAbortVoted r₁ _ _ h4 =>
      have h5 := h1 (x, r₁) h4
      simp only [Set.mem_ofPred_eq, PRun.at, he, mem_upd] at h5; simp at h5

theorem past_six [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 5)) : Ev (Past r 6) := by
  obtain ⟨N, h⟩ := h
  refine ((shrink (Q := fun n => {q : Ag × Att Ag × A | HasAtt r n q ∧ .busy q.2.1 ∉ r.at n q.1}) (N := N)
    ((hasAtt_finite L N).subset fun q hq => hq.1) fun n hn => ?_).and ⟨N, h⟩).mono ?_
  · rintro ⟨x, r₁, g⟩ ⟨hq, h1⟩
    refine ⟨hasAtt_back (h n hn) (by omega) hq, fun h2 => ?_⟩
    rcases r.lost h2 h1 with ⟨μ, y, -, e⟩ | ⟨l, D, N', hl, hf, hD⟩
    · exact absurd e (by simp)
    · have h3 := (h n hn).rank hl
      cases hf <;> simp [Rule.rank] at hD h3
  · rintro n ⟨h1, h2⟩
    refine h2.up fun x l hl hr => ?_
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    cases hf <;> simp [Rule.rank] at hr
    case voteYes g r₁ a1 a2 a3 a4 a5 a6 a7 =>
      have h3 := (h1 (x, r₁, g) ⟨.inl a3, fun h4 => a6 _ _ h4 a3 (L.wf.conflict_refl a1)⟩).2
      simp only [PRun.at, he, mem_upd] at h3; simp at h3

theorem past_seven [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 6)) : Ev (Past r 7) := by
  obtain ⟨N, h⟩ := h
  refine ((shrink (Q := fun n => {q : Ag × Att Ag | .busy q.2 ∈ r.at n q.1 ∧ .recd (.wound q.2 q.1) ∉ r.at n q.1})
    (N := N) ((shape_finite L N (fun q : Ag × Att Ag => (q.1, .busy q.2)) fun a b h => by
      simp at h; exact Prod.ext h.1 h.2).subset fun q hq => hq.1) fun n hn => ?_).and ⟨N, h⟩).mono ?_
  · rintro ⟨x, r₁⟩ ⟨h1, h2⟩
    have h3 : .busy r₁ ∈ r.at n x := by
      by_contra h0
      rcases (h n hn).gained h0 h1 with ⟨μ, y, -, e, -⟩ | ⟨l, D, N', -, h4, hf, hN⟩
      · exact absurd e (by simp)
      · cases hf <;> simp [Rule.rank] at hN h4
    refine ⟨h3, fun h4 => ?_⟩
    rcases r.lost h4 h2 with ⟨μ, y, -, e⟩ | ⟨l, D, N', hl, hf, hD⟩
    · exact absurd e (by simp)
    · have h5 := (h n hn).rank hl
      cases hf <;> simp [Rule.rank] at hD h5
      case clear a1 a2 a3 a4 =>
        subst hD
        obtain ⟨g, h6, -⟩ := (r.inv L n).busy_rec _ _ h3
        simp at a2; subst a2
        exact a4 _ h6
  · rintro n ⟨h1, h2⟩
    refine h2.up fun x l hl hr => ?_
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    cases hf <;> simp [Rule.rank] at hr
    case wound r₁ g a1 a2 a3 a4 =>
      have h3 := (h1 (x, r₁) ⟨a1, a3⟩).2
      simp only [PRun.at, he, mem_upd] at h3; simp at h3

/-- A rule of rank `k + 1` that removes an atom that no rule after rank `k` adds is taken finitely often. -/
theorem past_atoms [Finite Ag] (L : Live S M Δ r ∅) {k : ℕ} (P : Ag → PAtom Ag Atom Vol A → Prop)
    (h : Ev (Past r k))
    (hadd : ∀ n, Past r k n → ∀ x b, P x b → b ∉ r.at n x → b ∉ r.at (n + 1) x)
    (hlose : ∀ n, Past r k n → ∀ x l D N, r.label n = some (.loc x l) → l.rank = k + 1 →
      Fires S x (r.at n x) l D N → ∃ b, P x b ∧ b ∈ r.at n x ∧ b ∈ D ∧ b ∉ N) : Ev (Past r (k + 1)) := by
  obtain ⟨N, h⟩ := h
  refine ((shrink (Q := fun n => {q : Ag × PAtom Ag Atom Vol A | P q.1 q.2 ∧ q.2 ∈ r.at n q.1}) (N := N)
    ((pairs_finite L N).subset fun q hq => hq.2) fun n hn => ?_).and ⟨N, h⟩).mono ?_
  · rintro ⟨x, b⟩ ⟨h1, h2⟩
    exact ⟨h1, by_contra fun h0 => hadd n (h n hn) x b h1 h0 h2⟩
  · rintro n ⟨h1, h2⟩
    refine h2.up fun x l hl hr => ?_
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    obtain ⟨b, h3, h4, h5, h6⟩ := hlose n h2 x l D N' hl hr hf
    have h7 := (h1 (x, b) ⟨h3, h4⟩).2
    simp only [PRun.at, he, mem_upd] at h7
    simp [h5, h6] at h7

theorem past_eight [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 7)) : Ev (Past r 8) := by
  refine past_atoms L (fun _ b => ∃ k a g, b = .prop k a g) h ?_ ?_
  · rintro n hn x b ⟨k, a, g, rfl⟩ h0 h1
    rcases hn.gained h0 h1 with ⟨μ, y, -, e, -⟩ | ⟨l, D, N', -, h4, hf, hN⟩
    · exact absurd e (by simp)
    · cases hf <;> simp [Rule.rank] at hN h4
  · intro n hn x l D N hl hr hf
    cases hf <;> simp [Rule.rank] at hr <;> exact ⟨_, ⟨_, _, _, rfl⟩, by assumption, by simp, by simp⟩

theorem past_nine [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 8)) : Ev (Past r 9) := by
  refine past_atoms L (fun x b => (∃ r₁ g, b = .recd (.no r₁ g x) ∧ x ≠ r₁.by_) ∨ (∃ g r₁ y, b = .refused g r₁ y) ∨
    ∃ g r₁ y, b = .declined g r₁ y) h ?_ ?_
  · rintro n hn x b hb h0 h1
    rcases hn.gained h0 h1 with ⟨μ, y, -, e, h2⟩ | ⟨l, D, N', -, h4, hf, hN⟩
    · subst e
      rcases hb with ⟨r₁, g, e, h3⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩
      · simp only [PAtom.recd.injEq] at e; subst e
        exact h3 ((r.refs L n).no_from _ _ _ _ _ h2).2
      · exact absurd e (by simp)
      · exact absurd e (by simp)
    · rcases hb with ⟨r₁, g, rfl, h3⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        cases hf <;> simp [Rule.rank] at hN h4
  · intro n hn x l D N hl hr hf
    cases hf <;> simp [Rule.rank] at hr
    case retract a1 a2 a3 a4 => exact ⟨_, .inl ⟨_, _, rfl, a2⟩, a3, by simp, by simp⟩
    case retracted a1 a2 a3 => exact ⟨_, .inr (.inl ⟨_, _, _, rfl⟩), a3, by simp, by simp⟩
    case retractOwn a1 a2 a3 => exact ⟨_, .inr (.inl ⟨_, _, _, rfl⟩), a2, by simp, by simp⟩
    case retractDecline a1 a2 a3 => exact ⟨_, .inr (.inr ⟨_, _, _, rfl⟩), a2, by simp, by simp⟩

/-- The end of the proof: "So `r′` is finite". -/
theorem past_stops [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 9)) : ∃ n, r.label n = none := by
  -- no message is sent
  obtain ⟨N, h⟩ := h
  obtain ⟨N₁, hN₁, h1⟩ := (shrink (Q := fun n => {q : Ag × PAtom Ag Atom Vol A | (∃ μ y, q.2 = .send μ y) ∧
    q.2 ∈ r.at n q.1}) (N := N) ((pairs_finite L N).subset fun q hq => hq.2) (by
      rintro n hn ⟨x, b⟩ ⟨⟨μ, y, rfl⟩, h1⟩
      refine ⟨⟨μ, y, rfl⟩, by_contra fun h0 => ?_⟩
      rcases (h n hn).gained h0 h1 with ⟨μ, y, -, e, -⟩ | ⟨l, D, N', -, h4, hf, hN⟩
      · exact absurd e (by simp)
      · cases hf <;> simp [Rule.rank] at hN h4)).from N
  have hloc : ∀ n ≥ N₁, ∀ l, r.label n = some l → ∃ x μ, l = .loc x (.clear μ) := by
    intro n hn l hl
    rcases h n (by omega) l hl with ⟨x, μ, y, rfl⟩ | ⟨x, l', rfl, h2⟩
    · exfalso
      have hs := r.step n _ hl
      have h3 := h1 n hn
      simp only [PRun.at] at h3
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hs with
      | communicate hxy _ _ hm =>
        have h4 := (h3 (x, .send μ y) ⟨⟨_, _, rfl⟩, hm⟩).2
        simp only [mem_comm hxy] at h4
        simp [hxy] at h4
    · cases l' <;> simp [Rule.rank] at h2
      exact ⟨_, _, rfl⟩
  obtain ⟨N₂, hN₂, h2⟩ := (shrink (Q := fun n => {q : Ag × PAtom Ag Atom Vol A | q.2 ∈ r.at n q.1}) (N := N₁)
    (pairs_finite L N₁) (by
      rintro n hn ⟨x, b⟩ h3
      by_contra h0
      rcases (h n (by omega)).gained h0 h3 with ⟨μ, y, hl, -⟩ | ⟨l, D, N', hl, -, hf, hN⟩
      · obtain ⟨_, _, e⟩ := hloc n hn _ hl; exact absurd e (by simp)
      · obtain ⟨_, _, e⟩ := hloc n hn _ hl
        simp only [PLabel.loc.injEq] at e
        obtain ⟨-, rfl⟩ := e
        cases hf; exact hN)).from N₁
  refine ⟨N₂, ?_⟩
  cases hl : r.label N₂ with
  | none => rfl
  | some l =>
    exfalso
    obtain ⟨x, μ, rfl⟩ := hloc N₂ hN₂ l hl
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    cases hf with
    | clear a1 a2 a3 a4 =>
      have h3 := h2 N₂ le_rfl (x, _) a3
      simp only [Set.mem_ofPred_eq, PRun.at, he, mem_upd] at h3; simp at h3

/-- Proposition (Rest): "A correct run of `𝒢^P` over `P` with finitely many transitions by Will and by Decide with
the commit is finite."
Difference: reading.  Decision 219. -/
theorem rest [Finite Ag] (L : Live S M Δ r ∅) (hS : S.Finitary)
    (hw : Ev fun n => ∀ x v, r.label n ≠ some (.will x v))
    (hc : Ev fun n => ∀ x r₁ g, r.label n ≠ some (.loc x (.commit r₁ g))) : ∃ n, r.label n = none :=
  past_stops L (past_nine L (past_eight L (past_seven L (past_six L (past_four L (past_three L
    (past_two L hS (past_one L (past_zero hw hc)))))))))

end Grassroots.IVMAT
