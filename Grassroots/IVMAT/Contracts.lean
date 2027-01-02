/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 2 (Grassroots Contracts) and
the definitions of voters and deliveries of Sections 3 and 4.
Source: EShapiro2/IVMAT, commit 48e5add, sections/digital-contracts.tex, sections/cvgi.tex and
sections/cvgi-correct.tex.
-/
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Use

namespace Grassroots.IVMAT

/-- The acts of `𝒢` over `P`, by what the protocol reads of them.  `Ag` is `P`, `Atom` the ground
primitive atoms of `𝒢`, `Vol` the volitions, and `A` the acts of `𝒢` over `P`: an act is an
implication with its contract, `N`, and the values `t`.
Difference: representation.  Decision 116. -/
structure Sys (Ag Atom Vol A : Type) where
  person : Ag → Prop
  operated : Ag → Prop
  /-- The atoms `undertake(T)`. -/
  undertaking : Atom → Prop
  /-- "A local state is a finite set of ground primitive atoms", as the Calculus has it. -/
  isLocal : Set Atom → Prop
  /-- The atoms of the predicates that are neither functional nor counted. -/
  loose : Atom → Prop
  parts : A → Set Ag
  guards : A → Set Ag
  /-- "Each implication `C` of a contract of `𝒢` has voters". -/
  voters : A → Set Ag
  /-- The participants for the initiators of the implication (W7 of the Calculus). -/
  initiators : A → Set Ag
  /-- The agents that the act creates, and the guard that starts them. -/
  created : A → Set Ag
  starter : A → Ag
  vol : A → Vol
  /-- "If `C` has no guard, its proposer is an initiator of `C`." -/
  proposer : A → Ag
  /-- The atoms that the head adds at `x`, and those that it removes there, for the local state `s`
  of `x` in which the act is taken.  If the head has `x:a` of a counted predicate, it adds in place
  of an atom of `s` the atom with the sum, and so they depend on `s`. -/
  add : A → Ag → Set Atom → Set Atom
  del : A → Ag → Set Atom → Set Atom
  /-- `B_x`: the conditions of the act on `x` hold in a local state of `x`. -/
  cond : A → Ag → Set Atom → Prop
  /-- The primitive atoms of `B_x` in which an agent other than `x` occurs hold. -/
  condOther : A → Ag → Set Atom → Prop
  /-- The atoms of `B_p` by which an initiator `p` has the variables of `t` that are not in `i`. -/
  condInit : A → Ag → Set Atom → Prop
  /-- The literals of `B_x` that W2 and W3 of the Calculus require for `H_x`. -/
  condHead : A → Ag → Set Atom → Prop
  /-- The other agents of `C` or of `H` that the conditions on `x` do not name and that `C` does
  not create. -/
  unnamed : A → Ag → Set Ag
  /-- "We order the ground terms, and write an act with a set of its guards as the first of its terms with these
  guards." -/
  firstTerm : A → Prop
  /-- "Two acts conflict at a participant `x` of both" (Definition Conflict). -/
  conflict : A → A → Ag → Prop

variable {Ag Atom Vol A : Type}

/-! ## Runs of contracts -/

/-- A state `(c, W)` of `𝒢` over `P`. -/
@[ext] structure SState (Ag Atom Vol : Type) where
  conf : Ag → Set Atom
  wills : Set (Ag × Vol)

def SState.initial : SState Ag Atom Vol := ⟨fun _ => ∅, ∅⟩

inductive SLabel (Ag Vol A : Type)
  | will (p : Ag) (i : Vol)
  | unwill (p : Ag) (i : Vol)
  | act (g : A)

/-- `c ⊕ η`: "the local state of each `p` is `c_p` with `s` removed for each `¬p:s ∈ η`, and then
`s` added for each `p:s ∈ η`".  "To add the atom is to add the number, and to remove the atom is to
subtract the number." -/
def Sys.produce (S : Sys Ag Atom Vol A) (c : Ag → Set Atom) (g : A) : Ag → Set Atom :=
  fun x => (c x \ S.del g x (c x)) ∪ S.add g x (c x)

/-- What the transaction of `g` produces at `x` from the local state `s`. -/
def Sys.put (S : Sys Ag Atom Vol A) (x : Ag) (s : Set Atom) (g : A) : Set Atom :=
  (s \ S.del g x s) ∪ S.add g x s

/-- An act is ready in a configuration of a run "if and only if it is ready at each of its
participants" (Lemma Locality).
Difference: representation.  Decision 116. -/
def Sys.Ready (S : Sys Ag Atom Vol A) (c : Ag → Set Atom) (g : A) : Prop :=
  ∀ x ∈ S.parts g, S.cond g x (c x)

/-- "If the premises of Act hold of an act in a state, then the act may be taken in it." -/
structure Sys.MayBeTaken (S : Sys Ag Atom Vol A) (s : SState Ag Atom Vol) (g : A) : Prop where
  ready : S.Ready s.conf g
  willed : ∀ q ∈ S.guards g, (q, S.vol g) ∈ s.wills

/-- The three rules Will, Unwill and Act of Definition (Runs of Contracts). -/
inductive Sys.Step (S : Sys Ag Atom Vol A) :
    SState Ag Atom Vol → SLabel Ag Vol A → SState Ag Atom Vol → Prop
  | will {c w p g} : p ∈ S.guards g → (S.person p ∨ S.operated p ∧ (c p).Nonempty) →
      (p, S.vol g) ∉ w → S.Step ⟨c, w⟩ (.will p (S.vol g)) ⟨c, insert (p, S.vol g) w⟩
  | unwill {c w p i} : (p, i) ∈ w → S.Step ⟨c, w⟩ (.unwill p i) ⟨c, w \ {(p, i)}⟩
  | act {s g} : S.MayBeTaken s g →
      S.Step s (.act g) ⟨S.produce s.conf g, {x ∈ s.wills | x.2 ≠ S.vol g}⟩

/-- A state of a run of `𝒢` over `P`. -/
inductive Sys.Reach (S : Sys Ag Atom Vol A) : SState Ag Atom Vol → Prop
  | init : S.Reach .initial
  | step {s l s'} : S.Reach s → S.Step s l s' → S.Reach s'

/-- "The voters suffice if the following holds of each state `(c, W)` of each run of `𝒢` over `P`.
An act whose volition is willed for each of its guards, and that is ready at each of its voters
`m` in `c_m`, is ready in `c`."
Difference: none. -/
def Sys.Suffice (S : Sys Ag Atom Vol A) : Prop :=
  ∀ s, S.Reach s → ∀ g, (∀ q ∈ S.guards g, (q, S.vol g) ∈ s.wills) →
    (∀ m ∈ S.voters g, S.cond g m (s.conf m)) → S.Ready s.conf g

/-! ## Voters and deliveries -/

namespace Sys

/-- "It changes the atoms that it adds or removes." -/
def changes (S : Sys Ag Atom Vol A) (g : A) (x : Ag) (s : Set Atom) : Set Atom := S.add g x s ∪ S.del g x s

/-- "some act that does not conflict with `g` at `x` changes there each atom in which they differ" -/
def Indiff (S : Sys Ag Atom Vol A) (g : A) (x : Ag) (s s' : Set Atom) : Prop :=
  ∀ a, ¬ (a ∈ s ↔ a ∈ s') → ∃ g' t, x ∈ S.voters g' ∧ ¬ S.conflict g' g x ∧ a ∈ S.changes g' x t

/-- What Definition (Voters, Recipient) and the Calculus have of the acts. -/
structure WF (S : Sys Ag Atom Vol A) : Prop where
  /-- "a set of agents of `C` that has each guard of `C`" -/
  guards_voters : ∀ g, S.guards g ⊆ S.voters g
  voters_parts : ∀ g, S.voters g ⊆ S.parts g
  /-- An implication has finitely many agents. -/
  voters_finite : ∀ g, (S.voters g).Finite
  /-- "Each agent of `C` is a voter of `C` if `C` creates an agent." -/
  creating : ∀ g, S.created g ≠ ∅ → S.voters g = S.parts g
  initiators_parts : ∀ g, S.initiators g ⊆ S.parts g
  /-- "If `C` has no guard, its proposer is an initiator of `C`." -/
  proposer : ∀ g, S.guards g = ∅ → S.proposer g ∈ S.initiators g
  /-- "If `C` has no guard, `p` is an initiator of `C` that is a voter." -/
  proposer_voter : ∀ g, S.guards g = ∅ → S.proposer g ∈ S.voters g
  /-- "Two acts with the same volition have the same voters." -/
  vol_voters : ∀ g g', S.vol g = S.vol g' → S.voters g = S.voters g'
  /-- An implication has guards or has none, and a volition has the implication. -/
  vol_guards : ∀ g g', S.vol g = S.vol g' → S.guards g = ∅ → S.guards g' = ∅
  /-- A volition has the participants and the head. -/
  vol_parts : ∀ g g', S.vol g = S.vol g' → S.parts g = S.parts g'
  vol_add : ∀ g g', S.vol g = S.vol g' → S.add g = S.add g'
  vol_del : ∀ g g', S.vol g = S.vol g' → S.del g = S.del g'
  /-- Each literal of the head is at a participant. -/
  add_parts : ∀ g x s, x ∉ S.parts g → S.add g x s = ∅
  del_parts : ∀ g x s, x ∉ S.parts g → S.del g x s = ∅
  /-- No act removes an undertaking. -/
  permanent : ∀ g x s a, a ∈ S.del g x s → ¬ S.undertaking a
  /-- Each agent has a local state in each state of a run of `𝒢` over `P`. -/
  local_reach : ∀ s, S.Reach s → ∀ x, S.isLocal (s.conf x)
  local_subset : ∀ s t, S.isLocal s → t ⊆ s → S.isLocal t
  local_finite : ∀ s, S.isLocal s → s.Finite
  /-- "of predicates that are neither functional nor counted": a local state with such an atom is a local state. -/
  local_loose : ∀ s, S.isLocal s → ∀ d, S.loose d → S.isLocal (s ∪ {d})
  /-- An act that is ready at a voter `x` in a local state `s` produces a local state there, by W3 of the Calculus
  (`Act.produce_isLocalState`).  If
  the act creates `x`, then `x` has no undertaking in `s`, and an agent with no undertaking has only deliveries. -/
  local_put : ∀ g x s, x ∈ S.voters g → S.isLocal s → ((∀ a ∈ s, ¬ S.undertaking a) → ∀ a ∈ s, S.loose a) →
    S.cond g x s → S.isLocal (S.put x s g)
  /-- "By R2 of the Calculus each participant of an act has undertaken" its contract, "or undertakes it by the act." -/
  undertaken_put : ∀ g x s, x ∈ S.voters g → S.cond g x s → ∃ a ∈ S.put x s g, S.undertaking a
  add_finite : ∀ g x s, s.Finite → (S.add g x s).Finite
  conflict_symm : ∀ g g' x, S.conflict g g' x → S.conflict g' g x
  /-- "Two acts conflict at a participant `x` of both if they have the same volition". -/
  conflict_vol : ∀ g g' x, x ∈ S.voters g → S.vol g = S.vol g' → S.conflict g g' x
  /-- Lemma (Acts that do not Conflict), item 2. -/
  apart : ∀ g g' x, x ∈ S.voters g → x ∈ S.voters g' → ¬ S.conflict g' g x →
    ∀ s s' a, a ∈ S.changes g' x s → a ∉ S.changes g x s'
  /-- Lemma (Acts that do not Conflict), item 1. -/
  indiff : ∀ g x, x ∈ S.voters g → ∀ s s', S.Indiff g x s s' →
    (S.cond g x s ↔ S.cond g x s') ∧ (S.condHead g x s ↔ S.condHead g x s') ∧
      S.add g x s = S.add g x s' ∧ S.del g x s = S.del g x s'

/-- Two acts with one volition have one set of guards or not; a guard of either is a voter of
both. -/
theorem WF.guard_voter {S : Sys Ag Atom Vol A} (h : S.WF) {g g' : A} {x : Ag}
    (hv : S.vol g = S.vol g') (hx : x ∈ S.guards g) : x ∈ S.voters g' :=
  h.vol_voters g g' hv ▸ h.guards_voters g hx

theorem WF.conflict_refl {S : Sys Ag Atom Vol A} (h : S.WF) {g : A} {x : Ag} (hx : x ∈ S.voters g) :
    S.conflict g g x := h.conflict_vol g g x hx rfl

/-- "for each agent `m` let `Δ_m` be a set of ground primitive atoms …, the deliveries at `m`.  The
voters have these deliveries if": items 1 and 2.
Difference: representation.  Decision 210. -/
structure HasDeliveries (S : Sys Ag Atom Vol A) (Δ : Ag → Set Atom) : Prop where
  /-- "if `m` is a recipient of `g`, then each atom that `g` changes at `m` is a delivery at `m`,
  and `g` adds it" -/
  recipient_del : ∀ g m s, m ∈ S.parts g → m ∉ S.voters g → S.del g m s = ∅
  recipient_add : ∀ g m s, m ∈ S.parts g → m ∉ S.voters g → S.add g m s ⊆ Δ m
  recipient_same : ∀ g m s s', m ∈ S.parts g → m ∉ S.voters g → S.add g m s = S.add g m s'
  /-- "if `m` is a voter of `g`, then `g` removes no delivery at `m`" -/
  voter_del : ∀ g m, m ∈ S.voters g → ∀ s, ∀ a ∈ S.del g m s, a ∉ Δ m
  /-- "atoms of predicates that are neither functional nor counted": a delivery is no atom that a
  counted predicate has in place of another, so what an act changes at a voter does not depend on
  the deliveries. -/
  voter_same : ∀ g m, m ∈ S.voters g → ∀ s D, D ⊆ Δ m →
    S.add g m (s ∪ D) = S.add g m s ∧ S.del g m (s ∪ D) = S.del g m s
  /-- "atoms of predicates that are neither functional nor counted" -/
  loose : ∀ m, ∀ d ∈ Δ m, S.loose d
  /-- "If also `g` is ready at `m` in a local state `s`, then it is ready at `m` in `s ∪ {d}` for each
  delivery `d` at `m`." -/
  keeps : ∀ g m, m ∈ S.voters g → ∀ s, S.isLocal s → ∀ d ∈ Δ m, S.cond g m s → S.cond g m (s ∪ {d})

/-- What one delivery keeps, finitely many keep. -/
theorem _root_.Set.Finite.union_induct {α : Type} {I : Set α → Prop} {D : Set α} (hD : D.Finite) {s : Set α}
    (h : ∀ t, s ⊆ t → t ⊆ s ∪ D → I t → ∀ d ∈ D, I (t ∪ {d})) (h0 : I s) : I (s ∪ D) := by
  have key : ∀ F : Set α, F.Finite → F ⊆ D → I (s ∪ F) := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty => intro _; rwa [Set.union_empty]
    | @insert a F _ _ ih =>
      intro hs
      have hF : F ⊆ D := fun x hx => hs (.inr hx)
      have := h _ Set.subset_union_left (Set.union_subset_union_right s hF) (ih hF) a (hs (.inl rfl))
      rwa [Set.union_assoc, Set.union_singleton] at this
  exact key D hD subset_rfl

variable {S : Sys Ag Atom Vol A} {Δ : Ag → Set Atom}

/-- A local state with finitely many deliveries is a local state. -/
theorem HasDeliveries.local_union (h : S.HasDeliveries Δ) (wf : S.WF) {m : Ag} {s D : Set Atom} (hs : S.isLocal s)
    (hf : D.Finite) (hD : D ⊆ Δ m) : S.isLocal (s ∪ D) :=
  hf.union_induct (fun t _ _ ht d hd => wf.local_loose t ht d (h.loose m d (hD hd))) hs

/-- An act that is ready at a voter stays ready with the deliveries of a local state. -/
theorem HasDeliveries.keeps_union (h : S.HasDeliveries Δ) (wf : S.WF) {g : A} {m : Ag}
    (hm : m ∈ S.voters g) {s D : Set Atom} (hl : S.isLocal (s ∪ D)) (hD : D ⊆ Δ m) (hc : S.cond g m s) :
    S.cond g m (s ∪ D) :=
  ((wf.local_finite _ hl).subset Set.subset_union_right).union_induct
    (fun t _ ht hc d hd => h.keeps g m hm t (wf.local_subset _ _ hl ht) d (hD hd) hc) hc

end Sys

end Grassroots.IVMAT
