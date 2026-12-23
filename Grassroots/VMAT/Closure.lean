/-
Volition-Guarded Multiagent Atomic Transactions, Section 2.2: Definition (Multiagent Transition
System), Definition (Transaction Closure); Appendix B: Definition (Transactions-Based Multiagent
Transition System), Lemma (Compositionality of Closure).
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/transition-systems.tex and sections/appendix-proofs.tex.
-/
import Grassroots.VMAT.Transactions
import Grassroots.VMAT.TransitionSystems

namespace Grassroots.VMAT

variable {Ag S : Type} [Inhabited S]

/-- Definition (Multiagent Transition System): "a transition system `TS = (C, c₀, T, ∼)` with
configurations `C := S^P`, initial configuration `c₀ := {s₀}^P`, transitions `T ⊆ C²` a set of
transactions over `P` and `S`, and `∼` a partial equivalence on `T`."
Difference: representation.  Decision 57. -/
structure IsMultiagent (TS : TransSys (Ag → S)) (P : Set Ag) (St : Set S) : Prop where
  states : TS.states = {c | ConfigOver P St c}
  init : TS.init = fun _ => default

/-- "`p` is stationary in `t` if `c_p = c'_p`."
Difference: none. -/
def Stationary (x : (Ag → S) × (Ag → S)) (p : Ag) : Prop := x.1 p = x.2 p

/-- Definition (Transaction Closure): "the `P`-closure of `t`, `t↑P`, is the set of transitions
over `P` and `S` … `{t' ∈ C² : ∀ q ∈ Q. (t_q = t'_q) ∧ ∀ p ∈ P ∖ Q. (p is stationary in t')}` if
`Q ⊆ P`, `∅` otherwise."
"Let `P ⊂ Π`, `S` a set of machine states, and `C := S^P`."
Difference: representation.  Decision 61. -/
def closure (St : Set S) (t : MTrans Ag S) (P : Set Ag) : Set ((Ag → S) × (Ag → S)) :=
  {x | t.parts ⊆ P ∧ ConfigOver P St x.1 ∧ ConfigOver P St x.2 ∧
    (∀ q, q ∈ t.parts → x.1 q = t.src q ∧ x.2 q = t.tgt q) ∧
    ∀ p, p ∈ P → p ∉ t.parts → Stationary x p}

/-- "The `P`-closure of `M`, `M↑P := ⋃_{t ∈ M} t↑P`."
Difference: none. -/
def closureSet (St : Set S) (M : Set (MTrans Ag S)) (P : Set Ag) : Set ((Ag → S) × (Ag → S)) :=
  {x | ∃ t, t ∈ M ∧ x ∈ closure St t P}

/-- "Given a relation `∼` on `M`, its `P`-closure `∼↑P` is the relation on `M↑P` with
`t̂ (∼↑P) t̂'` iff `t̂ ∈ t↑P` and `t̂' ∈ t'↑P` for some `t ∼ t'`."
Difference: none. -/
def relClosure (St : Set S) (r : MTrans Ag S → MTrans Ag S → Prop) (P : Set Ag)
    (x y : (Ag → S) × (Ag → S)) : Prop :=
  ∃ t t', r t t' ∧ x ∈ closure St t P ∧ y ∈ closure St t' P

/-- "A transition over `P` is unary if it lies in the `P`-closure of a unary transaction."
Difference: none. -/
def UnaryTransition (St : Set S) (P : Set Ag) (x : (Ag → S) × (Ag → S)) : Prop :=
  ∃ t : MTrans Ag S, t.Unary ∧ x ∈ closure St t P

theorem closure_ne {St : Set S} {t : MTrans Ag S} {P : Set Ag} {x : (Ag → S) × (Ag → S)}
    (h : x ∈ closure St t P) : x.1 ≠ x.2 := by
  intro he
  apply t.ne
  funext q
  by_cases hq : q ∈ t.parts
  · rw [← (h.2.2.2.1 q hq).1, ← (h.2.2.2.1 q hq).2, he]
  · rw [t.src_out q hq, t.tgt_out q hq]

/-- Lemma (Compositionality of Closure): "`(R ∪ R')↑P = R↑P ∪ R'↑P`".
"For sets of machine transactions `R, R'` over `S` and any `P ⊂ Π`"
Difference: representation.  Decision 61.
Implies: `closureSet St R P` is `R↑P`, over the machine states `St`, by decision 61. -/
theorem closureSet_union (St : Set S) (R R' : Set (MTrans Ag S)) (P : Set Ag) :
    closureSet St (R ∪ R') P = closureSet St R P ∪ closureSet St R' P := by
  ext x
  constructor
  · rintro ⟨t, ht | ht, hx⟩
    · exact Or.inl ⟨t, ht, hx⟩
    · exact Or.inr ⟨t, ht, hx⟩
  · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
    · exact ⟨t, Or.inl ht, hx⟩
    · exact ⟨t, Or.inr ht, hx⟩

/-- Lemma (Compositionality of Closure): "`R ⊆ R'` implies `R↑P ⊆ R'↑P`".
"For sets of machine transactions `R, R'` over `S` and any `P ⊂ Π`"
Difference: representation.  Decision 61.
Implies: `closureSet St R P` is `R↑P`, over the machine states `St`, by decision 61. -/
theorem closureSet_mono (St : Set S) {R R' : Set (MTrans Ag S)} (h : R ⊆ R') (P : Set Ag) :
    closureSet St R P ⊆ closureSet St R' P := by
  rintro x ⟨t, ht, hx⟩
  exact ⟨t, h ht, hx⟩

/-- The multiagent transition system `(S^P, {s₀}^P, M↑P, ∼↑P)` of a set `M` of machine
transactions "in which distinct transactions have disjoint `P`-closures", with a transaction
equivalence `∼` (Definition (Transactions-Based Protocol)). -/
def closureSys (St : Set S) (h0 : default ∈ St) (M : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) (he : TransEquiv M r) (P : Set Ag)
    (hdisj : ∀ t, t ∈ M → ∀ t', t' ∈ M → ∀ x, x ∈ closure St t P → x ∈ closure St t' P → t = t') :
    TransSys (Ag → S) where
  states := {c | ConfigOver P St c}
  init := fun _ => default
  init_mem := ⟨fun _ _ => h0, fun _ _ => rfl⟩
  T := closureSet St M P
  T_states := by
    rintro x ⟨t, -, hx⟩
    exact ⟨hx.2.1, hx.2.2.1⟩
  T_ne := by
    rintro x ⟨t, -, hx⟩
    exact closure_ne hx
  rel := relClosure St r P
  rel_T := by
    rintro x y ⟨t, t', htt, hx, hy⟩
    exact ⟨⟨t, (he.mem _ _ htt).1, hx⟩, ⟨t', (he.mem _ _ htt).2, hy⟩⟩
  symm := by
    rintro x y ⟨t, t', htt, hx, hy⟩
    exact ⟨t', t, he.symm _ _ htt, hy, hx⟩
  trans := by
    rintro x y z ⟨t, t', htt, hx, hy⟩ ⟨u, u', huu, hy', hz⟩
    have : t' = u := hdisj t' (he.mem _ _ htt).2 u (he.mem _ _ huu).1 y hy hy'
    subst this
    exact ⟨t, u', he.trans _ _ _ htt huu, hx, hz⟩
  countable := by
    refine (he.countable.image (fun K => {y | ∃ t', t' ∈ K ∧ y ∈ closure St t' P})).mono ?_
    rintro K ⟨x, ⟨t, t', htt, hx, hx'⟩, rfl⟩
    refine ⟨cls r t, ⟨t, (he.mem _ _ htt).1, rfl⟩, ?_⟩
    ext y
    constructor
    · rintro ⟨u, hu, hy⟩
      exact ⟨t, u, hu, hx, hy⟩
    · rintro ⟨u, u', huu, hxu, hy⟩
      have : u = t := hdisj u (he.mem _ _ huu).1 t (he.mem _ _ htt).1 x hxu hx
      subst this
      exact ⟨u', huu, hy⟩

/-- Definition (Transactions-Based Multiagent Transition System): "the multiagent transition
system `TS = (S^P, {s₀}^P, R↑P, ∅)`, with `∼` the empty partial equivalence."
Difference: none. -/
def tbSys (St : Set S) (h0 : default ∈ St) (R : Set (MTrans Ag S)) (P : Set Ag) :
    TransSys (Ag → S) where
  states := {c | ConfigOver P St c}
  init := fun _ => default
  init_mem := ⟨fun _ _ => h0, fun _ _ => rfl⟩
  T := closureSet St R P
  T_states := by
    rintro x ⟨t, -, hx⟩
    exact ⟨hx.2.1, hx.2.2.1⟩
  T_ne := by
    rintro x ⟨t, -, hx⟩
    exact closure_ne hx
  rel := fun _ _ => False
  rel_T := fun _ _ h => h.elim
  symm := fun _ _ h => h
  trans := fun _ _ _ h _ => h
  countable := by
    refine Set.countable_empty.mono ?_
    rintro K ⟨t, hf, -⟩
    exact hf.elim

theorem tbSys_isMultiagent (St : Set S) (h0 : default ∈ St) (R : Set (MTrans Ag S))
    (P : Set Ag) : IsMultiagent (tbSys St h0 R P) P St := ⟨rfl, rfl⟩

end Grassroots.VMAT
