/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 6 (A Check of the Contracts):
Definitions (Plain), (Rests On) and (Check of the Voters), Lemma (Rests), and Proposition (The Check).
Definition (Adds, Removes, Writes, Reads) of Section 3.
Source: EShapiro2/IVMAT, commit 32623e3, sections/check.tex, sections/cvgi.tex and sections/proofs.tex.
-/
import Mathlib.Data.Set.Finite.Lattice
import Grassroots.IVMAT.OfCalculus

namespace Grassroots.IVMAT

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag)

/-- An atom of an act, with the anonymous variable. -/
abbrev PatAtom (Ag : Type) := Atom (Tm (Option Ag))

/-! ## What an act requires and forbids -/

/-- "The atoms of `m` are `person`, if `m` is a person, and `φ(m)` for each reflexive predicate `φ`."
Difference: none. -/
def AtomOf (m : Ag) (b : GAtom Ag) : Prop :=
  ((sig 𝒢).reflexive b.pred ∧ b.args = [Tm.leaf m]) ∨
    (W.person m ∧ b.pred = Pred.person ∧ b.args = [])

/-- "At `x` the act `g` adds each atom of `H_x`", here at `m`.
Difference: none. -/
def AddsAt (a : Act TS Ag) (m : Ag) (b : GAtom Ag) : Prop :=
  (⟨false, m, b.up⟩ : GLit Ag) ∈ a.head W (sig 𝒢)

/-- "removes each ground instance of the atom of a negated literal of `H_x`", here at `m`.
Difference: none. -/
def RemovesAt (a : Act TS Ag) (m : Ag) (b : GAtom Ag) : Prop :=
  ∃ l ∈ a.head W (sig 𝒢), l.neg = true ∧ l.agent = m ∧ Atom.IsInstance l.atom b

/-- "`x` undertakes a contract by `C`" (Definition (Changes, Conditions), item 3): the head has the atom `undertake(T)` of a
contract of `𝒢` at `m`. -/
def UndertakesOne (a : Act TS Ag) (m : Ag) : Prop :=
  ∃ K ∈ 𝒢, a.Undertakes W (sig 𝒢) m K.text

/-- "The act `g` requires at `m` each primitive atom of `B_m`".  By Definition (Changes, Conditions) these are the
primitive atoms of the body at `m`, and by its items 1 and 3: "the atom `undertake(T)` of `G`, and of each supercontract of
a contract that `x` undertakes by `C`, if `x` does not undertake that contract by `C`"; "and the atom `undertake(T)` of `G`,
if `x` undertakes a contract by `C`, is not a guard of `C`, and `C` does not create it".
Difference: none. -/
def Requires (a : Act TS Ag) (m : Ag) (s : PatAtom Ag) : Prop :=
  m ∈ a.participants W ∧
  (((sig 𝒢).primitive s.pred ∧ (⟨false, m, s⟩ : PLit Ag) ∈ a.body W) ∨
   (∃ T, s = undertakeAtom T ∧ ¬ a.Undertakes W (sig 𝒢) m T ∧
      (T = a.contract.text ∨ ∃ K ∈ 𝒢, a.Undertakes W (sig 𝒢) m K.text ∧ T ∈ K.supers)) ∨
   (s = undertakeAtom a.contract.text ∧ UndertakesOne W 𝒢 a m ∧ m ∉ a.guards W ∧ m ∉ a.created W))

/-- "and forbids at `m` each primitive atom `u` with `¬u` in `B_m`": of a literal of the body, or `undertake(_)`
or `person` by items 2 and 3 of Definition (Changes, Conditions).
Difference: none. -/
def Forbids (a : Act TS Ag) (m : Ag) (s : PatAtom Ag) : Prop :=
  m ∈ a.participants W ∧
  (((sig 𝒢).primitive s.pred ∧ (⟨true, m, s⟩ : PLit Ag) ∈ a.body W) ∨
   (s = undertakeAny ∧ m ∈ a.created W) ∨
   (s = personAtom ∧ (m ∈ a.created W ∨ (UndertakesOne W 𝒢 a m ∧ m ∉ a.guards W))))

/-- The atom has an instance among the atoms of `M`, or, for a counted predicate, one of them has a number that is not
smaller: what items 1 and 2 of the Herbrand model have of a primitive atom (`trueAt_split`).
Difference: representation.  Decision 103. -/
def TrueBy (S : Sig TS) (M : Set (GAtom Ag)) (u : PatAtom Ag) : Prop :=
  (∃ a ∈ M, Atom.IsInstance u a) ∨
  (S.counted u.pred ∧ ∃ a ∈ M, u.pred = a.pred ∧ ∃ (ts : List (Tm (Option Ag))) (us : List (Tm Ag)) (n m : ℤ),
    u.args = ts ++ [Tm.const (.int n)] ∧ a.args = us ++ [Tm.const (.int m)] ∧
      List.Forall₂ Tm.IsInstance ts us ∧ n ≤ m ∧ 1 ≤ n)

/-- A primitive atom is true in the set `s` with the atoms of `m`, as in a model of the Calculus.  Of the atoms of `m`:
"They are true at `m` in every configuration." -/
def TrueWith (m : Ag) (s : LocalState Ag) (u : PatAtom Ag) : Prop :=
  TrueBy (sig 𝒢) (model W (sig 𝒢) (fun _ => s) m) u

/-- The literals of `B_m` of primitive predicates hold in `s`: each atom that `g` requires at `m` is true in `s` with the
atoms of `m`, and no atom that `g` forbids at `m` is. -/
def Meets (a : Act TS Ag) (m : Ag) (s : LocalState Ag) : Prop :=
  (∀ u, Requires W 𝒢 a m u → TrueWith W 𝒢 m s u) ∧ (∀ u, Forbids W 𝒢 a m u → ¬ TrueWith W 𝒢 m s u)

/-- Each literal of a computable or of a defined predicate of the body of `g` at `m` holds in `s`.
Each other literal of a body is of a primitive predicate. -/
def OthersHold (a : Act TS Ag) (m : Ag) (s : LocalState Ag) : Prop :=
  ∀ l ∈ a.body W, l.agent = m → ¬ (sig 𝒢).primitive l.atom.pred → LitAt W 𝒢 m s l

/-- "A computable atom depends on the predicates whose atoms its algorithm is given."  Here it depends on `φ` if
one of its atoms is true at an agent in one of two local states that differ only in atoms of `φ`, and is not true
there in the other.  Such a `φ` is one of the paper's (`depends_given`).
Difference: widening.  Decisions 144, 217. -/
def DependsOn (ψ φ : Pred) : Prop :=
  (sig 𝒢).computable ψ ∧ ∃ (p : Ag) (s s' : LocalState Ag) (b : GAtom Ag), b.pred = ψ ∧
    (∀ d : GAtom Ag, d.pred ≠ φ → (d ∈ s ↔ d ∈ s')) ∧ W.compTrue p s b ∧ ¬ W.compTrue p s' b

/-- "It derives at `m` from each predicate on which a computable or a defined atom of a literal of `B_m` depends."
"A defined atom depends on the predicates of the primitive atoms of its clause, and on those that a computable atom of its
clause depends on."
Difference: none. -/
def DerivesFrom (a : Act TS Ag) (m : Ag) (φ : Pred) : Prop :=
  ∃ l ∈ a.body W, l.agent = m ∧ (DependsOn W 𝒢 l.atom.pred φ ∨
    ∃ cl, (sig 𝒢).clause l.atom.pred cl ∧ ∃ s ∈ cl.body, s.pred = φ ∨ DependsOn W 𝒢 s.pred φ)

/-- "The act `g` is plain at `m` if each literal of its body at `m` is of a primitive predicate, no atom
that it forbids at `m` is `person` or has an atom of `m` as an instance, it does not create `m`, and it adds
no undertaking at `m`."
Difference: none. -/
structure Plain (a : Act TS Ag) (m : Ag) : Prop where
  primitive : ∀ l ∈ a.body W, l.agent = m → (sig 𝒢).primitive l.atom.pred
  forbids : ∀ u, Forbids W 𝒢 a m u → u ≠ personAtom ∧
    ∀ b, AtomOf W 𝒢 m b → ¬ Atom.IsInstance u b
  created : m ∉ a.created W
  undertakes : ∀ T, ¬ a.Undertakes W (sig 𝒢) m T

section
variable {W 𝒢 P} (hS : ContractSet.WellFormed 𝒢)
include hS

theorem trueWith_iff {m : Ag} {s : LocalState Ag} {u : PatAtom Ag} (h : (sig 𝒢).primitive u.pred) :
    TrueAt W (sig 𝒢) (fun _ => s) m u ↔ TrueWith W 𝒢 m s u := trueAt_split hS h

theorem trueWith_undertake {m : Ag} {s : LocalState Ag} {T : String} :
    TrueWith W 𝒢 m s (undertakeAtom T) ↔ undertakeAtom T ∈ s := by
  rw [← trueWith_iff hS (sig_primitive_undertake), trueAt_undertake hS]
  rfl

theorem trueWith_person {m : Ag} {s : LocalState Ag} :
    TrueWith W 𝒢 m s personAtom ↔ TrueAt W (sig 𝒢) (fun _ => s) m personAtom :=
  (trueWith_iff hS (u := personAtom) sig_primitive_person).symm

/-- "An act `g` of `𝒢` is ready at a participant `x` in a local state if the conditions of `g` on `x` hold in it", by the
literals of `B_x` of primitive predicates and the others. -/
theorem conditions {a : Act TS Ag} {m : Ag} (hm : m ∈ a.participants W) {s : LocalState Ag} :
    ReadyAt W 𝒢 a m s ↔ Meets W 𝒢 a m s ∧ OthersHold W 𝒢 a m s := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, fun l hl hag _ => h.body l hl hag⟩
    · rintro u ⟨-, ⟨h1, h2⟩ | ⟨T, rfl, h1, h2⟩ | ⟨rfl, ⟨K, hK, h1⟩, h2, h3⟩⟩
      · exact (trueWith_iff hS h1).1 ((h.body _ h2 rfl).1 rfl)
      · refine (trueWith_undertake hS).2 ?_
        rcases h2 with rfl | ⟨K, hK, h2, h3⟩
        · exact h.r2.resolve_right h1
        · exact ((h.r4 K hK h2).1 T h3).resolve_right h1
      · exact (trueWith_undertake hS).2 ((h.r4 K hK h1).2 h2 h3).2
    · rintro u ⟨-, ⟨h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ ht
      · exact (h.body _ h2 rfl).2 rfl ((trueWith_iff hS h1).2 ht)
      · exact (h.r3 h1).2 ((trueWith_iff hS (u := undertakeAny) sig_primitive_undertake).2 ht)
      · have hpm := (trueWith_person hS).1 ht
        by_cases hc : m ∈ a.created W
        · exact (h.r3 hc).1 hpm
        · obtain ⟨⟨K, hK, h2⟩, h3⟩ := h1.resolve_left hc
          exact ((h.r4 K hK h2).2 h3 hc).1 hpm
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, fun hc => ⟨fun hpm => ?_, fun hT => ?_⟩, fun K hK hu => ⟨fun T' hT' => ?_,
      fun hg hc => ⟨fun hpm => ?_, ?_⟩⟩⟩
    · rintro l hl rfl
      by_cases hpr : (sig 𝒢).primitive l.atom.pred
      · obtain ⟨n, q, u⟩ := l
        refine ⟨?_, ?_⟩
        · rintro rfl
          exact (trueWith_iff hS hpr).2 (h1 u ⟨hm, .inl ⟨hpr, hl⟩⟩)
        · rintro rfl ht
          exact h2 u ⟨hm, .inl ⟨hpr, hl⟩⟩ ((trueWith_iff hS hpr).1 ht)
      · exact h3 l hl rfl hpr
    · by_cases hu : a.Undertakes W (sig 𝒢) m a.contract.text
      · exact .inr hu
      · exact .inl ((trueWith_undertake hS).1 (h1 _ ⟨hm, .inr (.inl ⟨_, rfl, hu, .inl rfl⟩)⟩))
    · exact h2 _ ⟨hm, .inr (.inr ⟨rfl, .inl hc⟩)⟩ ((trueWith_person hS).2 hpm)
    · exact h2 _ ⟨hm, .inr (.inl ⟨rfl, hc⟩)⟩ ((trueWith_iff hS (u := undertakeAny) sig_primitive_undertake).1 hT)
    · by_cases hu' : a.Undertakes W (sig 𝒢) m T'
      · exact .inr hu'
      · exact .inl ((trueWith_undertake hS).1
          (h1 _ ⟨hm, .inr (.inl ⟨_, rfl, hu', .inr ⟨K, hK, hu, hT'⟩⟩)⟩))
    · exact h2 _ ⟨hm, .inr (.inr ⟨rfl, .inr ⟨⟨K, hK, hu⟩, hg⟩⟩)⟩ ((trueWith_person hS).2 hpm)
    · exact (trueWith_undertake hS).1 (h1 _ ⟨hm, .inr (.inr ⟨rfl, ⟨K, hK, hu⟩, hg, hc⟩)⟩)

end

/-! ## An atom that rests on another -/

/-- `v` at `m` rests directly on `u` at `q`; `x` is the pair `(m, v)` and `y` the pair `(q, u)`.
The agents are of `P`, by decision 145.
"Let `u` and `v` be ground primitive atoms, and `q` and `m` agents, with `v` neither `person` nor an
atom of `m`, and neither `u` nor `v` of a counted predicate.  Let each act of `𝒢` over `P` that adds
`v` at `m` require `u` at `q` or add `u` at `q`, and let each act that removes `u` at `q` remove `v` at
`m` and not add it there.  Then `v` at `m` rests directly on `u` at `q`."
Difference: none. -/
structure RestsDirectly (x y : P × GAtom Ag) : Prop where
  primitive : (sig 𝒢).primitive x.2.pred ∧ (sig 𝒢).primitive y.2.pred
  not_person : x.2 ≠ personAtom
  not_atomOf : ¬ AtomOf W 𝒢 x.1 x.2
  counted : ¬ (sig 𝒢).counted x.2.pred ∧ ¬ (sig 𝒢).counted y.2.pred
  adds : ∀ g : ActOver W 𝒢 P, AddsAt W 𝒢 g.1 x.1 x.2 →
    Requires W 𝒢 g.1 y.1 y.2.up ∨ AddsAt W 𝒢 g.1 y.1 y.2
  removes : ∀ g : ActOver W 𝒢 P, RemovesAt W 𝒢 g.1 y.1 y.2 →
    RemovesAt W 𝒢 g.1 x.1 x.2 ∧ ¬ AddsAt W 𝒢 g.1 x.1 x.2

/-- "The relation rests on is the reflexive and transitive closure of the relation rests directly
on."
Difference: none. -/
def Rests : P × GAtom Ag → P × GAtom Ag → Prop :=
  Relation.ReflTransGen (RestsDirectly W 𝒢 P)

section
variable {W 𝒢 P} (hS : ContractSet.WellFormed 𝒢)

/-- The model of `m` with the local state `s`. -/
abbrev modelAt (W : World TS Ag) (𝒢 : Set (Contract TS)) (m : Ag) (s : LocalState Ag) :
    Set (GAtom Ag) := model W (sig 𝒢) (fun _ => s) m

theorem mem_modelAt {m : Ag} {s : LocalState Ag} {b : GAtom Ag} :
    b ∈ modelAt W 𝒢 m s ↔ b ∈ s ∨ AtomOf W 𝒢 m b := Iff.rfl

/-- A ground atom of a predicate that is not counted is true if it is in the model. -/
theorem trueWith_up {m : Ag} {s : LocalState Ag} {b : GAtom Ag} (hc : ¬ (sig 𝒢).counted b.pred) :
    TrueWith W 𝒢 m s b.up ↔ b ∈ modelAt W 𝒢 m s := by
  constructor
  · rintro (⟨b', h, hi⟩ | ⟨h, -⟩)
    · exact hi.eq_of_up ▸ h
    · exact absurd h hc
  · exact fun h => .inl ⟨b, h, Atom.isInstance_up b⟩

/-- An atom with an instance in the model is true. -/
theorem trueWith_of_mem {m : Ag} {s : LocalState Ag} {u : PatAtom Ag} {b : GAtom Ag}
    (h : b ∈ modelAt W 𝒢 m s) (hi : Atom.IsInstance u b) : TrueWith W 𝒢 m s u := .inl ⟨b, h, hi⟩

/-- The atoms of a predicate that is not counted after an act. -/
theorem mem_newState {a : Act TS Ag} {x : Ag} {s : LocalState Ag} {b : GAtom Ag}
    (hc : ¬ (sig 𝒢).counted b.pred) :
    b ∈ newState W 𝒢 a x s ↔ (b ∈ s ∧ ¬ RemovesAt W 𝒢 a x b) ∨ AddsAt W 𝒢 a x b := by
  rw [newState, mem_produce_iff (fun _ _ _ _ => hc)]
  simp only [RemovesAt, AddsAt]
  push Not
  exact Iff.rfl

include hS

/-- Lemma (Rests), of one step. -/
theorem rests_directly (R : Rules W 𝒢 P) {s : SState P (GAtom Ag) (Volition TS Ag)}
    (h : (sysOf W 𝒢 P R).Reach s) {x y : P × GAtom Ag} (hxy : RestsDirectly W 𝒢 P x y)
    (hv : x.2 ∈ s.conf x.1) :
    y.2 ∈ modelAt W 𝒢 y.1 (s.conf y.1) := by
  induction h with
  | init => exact absurd hv (by simp [SState.initial])
  | @step t l t' h hstep ih =>
    cases hstep with
    | will => exact ih hv
    | unwill => exact ih hv
    | @act _ g hg =>
      have e : ∀ z : P, (sysOf W 𝒢 P R).produce t.conf g z = newState W 𝒢 g.1 z.1 (t.conf z) :=
        fun z => newState_eq g.1 z.1 (t.conf z)
      replace hv : x.2 ∈ newState W 𝒢 g.1 x.1 (t.conf x.1) := (e x.1) ▸ hv
      show y.2 ∈ modelAt W 𝒢 y.1 ((sysOf W 𝒢 P R).produce t.conf g y.1)
      rw [e, mem_modelAt]
      rw [mem_newState hxy.counted.1] at hv
      rw [mem_newState hxy.counted.2]
      have hnr : ¬ RemovesAt W 𝒢 g.1 y.1 y.2 := by
        intro hr
        obtain ⟨h1, h2⟩ := hxy.removes g hr
        exact hv.elim (fun h => h.2 h1) h2
      have hkeep : y.2 ∈ modelAt W 𝒢 y.1 (t.conf y.1) →
          ((y.2 ∈ t.conf y.1 ∧ ¬ RemovesAt W 𝒢 g.1 y.1 y.2) ∨ AddsAt W 𝒢 g.1 y.1 y.2) ∨
            AtomOf W 𝒢 y.1 y.2 := fun h => h.imp (fun h => .inl ⟨h, hnr⟩) id
      rcases hv with ⟨hv, -⟩ | hv
      · exact hkeep (ih hv)
      · rcases hxy.adds g hv with hr | ha
        · have hready : ReadyAt W 𝒢 g.1 y.1 (t.conf y.1) := hg.ready y.1 hr.1
          exact hkeep ((trueWith_up hxy.counted.2).1
            (((conditions hS hr.1).1 hready).1.1 _ hr))
        · exact .inl (.inr ha)

/-- Lemma (Rests).
"Let `v` at `m` rest on `u` at `q`, and let `c` be a configuration of a run of `𝒢` over `P`."  "If
`v ∈ c_m` then `u` is true at `q` in `c`."
Difference: none. -/
theorem rests (R : Rules W 𝒢 P) {s : SState P (GAtom Ag) (Volition TS Ag)}
    (h : (sysOf W 𝒢 P R).Reach s) {x y : P × GAtom Ag} (hxy : Rests W 𝒢 P x y)
    (hv : x.2 ∈ s.conf x.1) : y.2 ∈ modelAt W 𝒢 y.1 (s.conf y.1) := by
  induction hxy with
  | refl => exact .inl hv
  | @tail b c hb hbc ih =>
    exact rests_directly hS R h hbc (ih.resolve_right hbc.not_atomOf)

end

/-! ## The check of the voters -/

variable {W 𝒢 P} in
/-- "The act `g` passes at a voter `m` of `g` if:" "`g` removes no delivery at `m`;"
"no delivery at `m` is an instance of an atom that `g` forbids at `m`; and" "no delivery at `m` is of a
predicate that `g` derives from at `m`."
Difference: none. -/
structure PassesVoter (Δ : P → Set (GAtom Ag)) (g : ActOver W 𝒢 P) (m : P) : Prop where
  removes : ∀ d ∈ Δ m, ¬ RemovesAt W 𝒢 g.1 m d
  forbids : ∀ d ∈ Δ m, ∀ u, Forbids W 𝒢 g.1 m u → ¬ Atom.IsInstance u d
  derives : ∀ d ∈ Δ m, ¬ DerivesFrom W 𝒢 g.1 m d.pred

variable {W 𝒢 P} in
/-- "The act `g` passes at a recipient `m` of `g` if:" "`g` is plain at `m`;" "`g` removes no atom at
`m`, and each atom that `g` adds at `m` is a delivery at `m`;" "each atom that `g` requires at `m` has an
instance `u` such that `v` at `m′` rests on `u` at `m`, for a voter `m′` of `g` and a ground atom `v`
that `g` requires at `m′`; and" "each atom `u` that `g` forbids at `m` is ground, and `u` at `m` rests on
`v` at `m′`, for a voter `m′` of `g` and an instance `v` of an atom that `g` forbids at `m′`."
Difference: none. -/
structure PassesRecipient (V : ActOver W 𝒢 P → Set P) (Δ : P → Set (GAtom Ag)) (g : ActOver W 𝒢 P)
    (m : P) : Prop where
  plain : Plain W 𝒢 g.1 m
  removes : ∀ b, ¬ RemovesAt W 𝒢 g.1 m b
  adds : ∀ b, AddsAt W 𝒢 g.1 m b → b ∈ Δ m
  requires : ∀ s, Requires W 𝒢 g.1 m s → ∃ u, Atom.IsInstance s u ∧
    ∃ m' ∈ V g, ∃ v, Requires W 𝒢 g.1 m' v.up ∧ Rests W 𝒢 P (m', v) (m, u)
  forbids : ∀ s, Forbids W 𝒢 g.1 m s → ∃ u : GAtom Ag, s = u.up ∧
    ∃ m' ∈ V g, ∃ v f, Forbids W 𝒢 g.1 m' f ∧ Atom.IsInstance f v ∧ Rests W 𝒢 P (m, u) (m', v)

variable {W 𝒢 P} in
/-- "For each agent `m` let `Δ_m` be a set of ground primitive atoms of predicates that are neither
functional nor counted, the deliveries at `m`."  "The voters with the deliveries pass the check if each
act of `𝒢` over `P` passes at each of its participants."
Difference: none. -/
structure PassCheck (V : ActOver W 𝒢 P → Set P) (Δ : P → Set (GAtom Ag)) : Prop where
  deliveries : ∀ m, ∀ d ∈ Δ m, (sig 𝒢).primitive d.pred ∧ ¬ (sig 𝒢).functional d.pred ∧
    ¬ (sig 𝒢).counted d.pred
  voter : ∀ g m, m ∈ V g → PassesVoter Δ g m
  recipient : ∀ (g : ActOver W 𝒢 P) (m : P), m.1 ∈ g.1.participants W → m ∉ V g →
    PassesRecipient V Δ g m

section
variable {W 𝒢 P}

theorem Tm.exists_instance (t : Tm (Option Ag)) : ∃ u, Tm.IsInstance t u := by
  refine ⟨_, Tm.map (fun o => o.elim (Sum.inr (Tm.const (.int 0))) Sum.inl) t, ?_, rfl⟩
  rw [Tm.map_map]
  conv_lhs => rw [← Tm.map_id t]
  congr 1
  funext o
  cases o <;> rfl

/-- Each atom has a ground instance. -/
theorem Atom.exists_instance (s : PatAtom Ag) : ∃ b, Atom.IsInstance s b := by
  choose f hf using fun t : Tm (Option Ag) => Tm.exists_instance t
  exact ⟨⟨s.pred, s.args.map f⟩, rfl,
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun t _ => hf t)⟩

theorem TrueBy.mono {S : Sig TS} {M M' : Set (GAtom Ag)} (h : M ⊆ M') {u : PatAtom Ag}
    (hu : TrueBy S M u) : TrueBy S M' u :=
  hu.imp (fun ⟨b, hb, hi⟩ => ⟨b, h hb, hi⟩) (fun ⟨hc, b, hb, hr⟩ => ⟨hc, b, h hb, hr⟩)

theorem trueBy_congr_pred {S : Sig TS} {M M' : Set (GAtom Ag)} {u : PatAtom Ag}
    (h : ∀ b : GAtom Ag, b.pred = u.pred → (b ∈ M ↔ b ∈ M')) : TrueBy S M u ↔ TrueBy S M' u := by
  refine or_congr ⟨?_, ?_⟩ (and_congr_right fun _ => ⟨?_, ?_⟩)
  · exact fun ⟨b, hb, hi⟩ => ⟨b, (h b hi.1.symm).1 hb, hi⟩
  · exact fun ⟨b, hb, hi⟩ => ⟨b, (h b hi.1.symm).2 hb, hi⟩
  · exact fun ⟨b, hb, hi, hr⟩ => ⟨b, (h b hi.symm).1 hb, hi, hr⟩
  · exact fun ⟨b, hb, hi, hr⟩ => ⟨b, (h b hi.symm).2 hb, hi, hr⟩

/-- An atom of `ψ` that depends on no predicate of `D` keeps its truth with `D` added, for `D` of
finitely many predicates. -/
theorem compTrue_union_list {ψ : Pred} (hψ : (sig 𝒢).computable ψ) {p : Ag} {b : GAtom Ag}
    (hb : b.pred = ψ) (F : List Pred) : ∀ (s D : LocalState Ag),
    (∀ d ∈ D, ¬ DependsOn W 𝒢 ψ d.pred) → (∀ d ∈ D, d.pred ∈ F) →
    (W.compTrue p (s ∪ D) b ↔ W.compTrue p s b) := by
  induction F with
  | nil =>
    intro s D _ h
    have : D = ∅ := Set.eq_empty_iff_forall_notMem.2 fun d hd => absurd (h d hd) (by simp)
    rw [this, Set.union_empty]
  | cons φ F ih =>
    intro s D h1 h2
    have h3 := ih s {d ∈ D | d.pred ≠ φ} (fun d hd => h1 d hd.1)
      (fun d hd => (List.mem_cons.1 (h2 d hd.1)).resolve_left hd.2)
    refine Iff.trans ?_ h3
    by_cases hφ : ∃ d ∈ D, d.pred = φ
    · obtain ⟨d, hd, rfl⟩ := hφ
      have hno := h1 d hd
      have hdiff : ∀ e : GAtom Ag, e.pred ≠ d.pred →
          (e ∈ s ∪ D ↔ e ∈ s ∪ {e ∈ D | e.pred ≠ d.pred}) := by
        intro e he
        simp [he]
      constructor
      · intro h
        by_contra h'
        exact hno ⟨hψ, p, _, _, b, hb, hdiff, h, h'⟩
      · intro h
        by_contra h'
        exact hno ⟨hψ, p, _, _, b, hb, fun e he => (hdiff e he).symm, h, h'⟩
    · have : {d ∈ D | d.pred ≠ φ} = D := Set.ext fun d =>
        ⟨And.left, fun hd => ⟨hd, fun h => hφ ⟨d, hd, h⟩⟩⟩
      rw [this]

/-- A contract has finitely many predicates of its own and of its supercontracts. -/
theorem hasPred_finite (hS : ContractSet.WellFormed 𝒢) (G : Contract TS) :
    {φ | G.HasPred 𝒢 φ}.Finite := by
  have hd : ∀ K : Contract TS, {φ | K.Declares φ}.Finite := fun K =>
    ((List.finite_toSet K.decls).image (fun d => d.pred)).subset
      fun φ ⟨d, h1, h2⟩ => ⟨d, h1, h2⟩
  have hs : {K | G.IsSuper 𝒢 K}.Finite :=
    Set.Finite.of_finite_image ((List.finite_toSet G.supers).subset
      (fun T ⟨K, h, e⟩ => e ▸ h.2 : (fun K : Contract TS => K.text) '' {K | G.IsSuper 𝒢 K} ⊆ _))
      (fun K h K' h' e => hS.s1 K h.1 K' h'.1 e)
  refine ((hd G).union (hs.biUnion fun K _ => hd K)).subset ?_
  rintro φ (h | ⟨K, h1, h2⟩)
  · exact .inl h
  · exact .inr (Set.mem_biUnion h1 h2)

variable (hS : Setting W 𝒢)
include hS

/-- An atom of `ψ` that depends on no predicate of `D` keeps its truth with `D` added. -/
theorem compTrue_union {ψ : Pred} (hψ : (sig 𝒢).computable ψ) {p : Ag} {b : GAtom Ag}
    (hb : b.pred = ψ) {s D : LocalState Ag} (h : ∀ d ∈ D, ¬ DependsOn W 𝒢 ψ d.pred) :
    W.compTrue p (s ∪ D) b ↔ W.compTrue p s b := by
  obtain ⟨G, hG, d, hd, hdp, hdc⟩ := hψ
  have hψ : (sig 𝒢).computable ψ := ⟨G, hG, d, hd, hdp, hdc⟩
  have hF := hasPred_finite hS.wf G
  refine (hS.comp_local G hG p b (s ∪ D) (s ∪ {e ∈ D | G.HasPred 𝒢 e.pred})
    ⟨d, hd, hdp.trans hb.symm, hdc⟩ (fun e he => by simp [he])).trans ?_
  exact compTrue_union_list hψ hb hF.toFinset.toList s _ (fun e he => h e he.1)
    (fun e he => by simpa using he.2)

/-- Items 1 to 3 of the Herbrand model make an atom true with `D` added if and only if they do without it, if no atom of
`D` is of its predicate or of one that it depends on. -/
theorem trueIn_base_union {m : Ag} {s D : LocalState Ag} {u : PatAtom Ag} (h1 : ∀ d ∈ D, d.pred ≠ u.pred)
    (h2 : ∀ d ∈ D, ¬ DependsOn W 𝒢 u.pred d.pred) :
    TrueIn (base W (sig 𝒢) (fun _ => s ∪ D) m) u ↔ TrueIn (base W (sig 𝒢) (fun _ => s) m) u := by
  rw [trueIn_base, trueIn_base]
  refine or_congr ?_ (or_congr ?_ ?_)
  · refine exists_congr fun b => and_congr_left fun hb => ?_
    have : b ∉ D := fun hd => h1 b hd hb.1.symm
    simp only [model, Set.mem_ofPred_eq, Set.mem_union, this, or_false]
  · refine exists_congr fun b => and_congr_left fun hb => and_congr_right fun _ => exists_congr fun d => ?_
    refine ⟨fun ⟨h3, h4, h5⟩ => ⟨h3.resolve_right fun hd => h1 d hd (h4.trans hb.1.symm), h4, h5⟩,
      fun ⟨h3, h4⟩ => ⟨.inl h3, h4⟩⟩
  · exact and_congr_right fun hc => exists_congr fun b => and_congr_left fun hb =>
      compTrue_union hS hc hb.1.symm h2

/-- A literal of a computable or of a defined predicate of an act that derives from no predicate of `D`
keeps its truth with `D` added. -/
theorem litAt_union {a : Act TS Ag} {m : Ag} {s D : LocalState Ag}
    (hD : ∀ d ∈ D, (sig 𝒢).primitive d.pred) (h : ∀ d ∈ D, ¬ DerivesFrom W 𝒢 a m d.pred) {l : PLit Ag} (hl : l ∈ a.body W) (hag : l.agent = m)
    (hn : ¬ (sig 𝒢).primitive l.atom.pred) : LitAt W 𝒢 m (s ∪ D) l ↔ LitAt W 𝒢 m s l := by
  have key : TrueAt W (sig 𝒢) (fun _ => s ∪ D) m l.atom ↔
      TrueAt W (sig 𝒢) (fun _ => s) m l.atom := by
    rw [trueAt_iff, trueAt_iff]
    refine or_congr (trueIn_base_union hS (fun d hd e => hn (e ▸ hD d hd)) fun d hd hdep =>
      h d hd ⟨l, hl, hag, .inl hdep⟩) ?_
    refine exists_congr fun cl => and_congr_right fun hcl => exists_congr fun g => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun u hu => ?_
    exact trueIn_base_union hS (fun d hd e => h d hd ⟨l, hl, hag, .inr ⟨cl, hcl, u, hu, .inl e.symm⟩⟩)
      fun d hd hdep => h d hd ⟨l, hl, hag, .inr ⟨cl, hcl, u, hu, .inr hdep⟩⟩
  simp only [LitAt, key]

/-- An act that is ready at a voter stays ready with deliveries added. -/
theorem PassesVoter.keeps {Δ : P → Set (GAtom Ag)} {g : ActOver W 𝒢 P} {m : P}
    (h : PassesVoter Δ g m) (hp : ∀ d ∈ Δ m, (sig 𝒢).primitive d.pred) (hc : ∀ d ∈ Δ m, ¬ (sig 𝒢).counted d.pred)
    (hm : m.1 ∈ g.1.participants W) {s D : LocalState Ag} (hD : D ⊆ Δ m)
    (hr : ReadyAt W 𝒢 g.1 m s) : ReadyAt W 𝒢 g.1 m (s ∪ D) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (conditions hS.wf hm).1 hr
  refine (conditions hS.wf hm).2 ⟨⟨fun u hu => ?_, fun u hu ht => ?_⟩, fun l hl hag hn => ?_⟩
  · exact TrueBy.mono (M := modelAt W 𝒢 m s) (fun b hb => Or.imp .inl id hb) (h1 u hu)
  · refine h2 u hu (ht.imp ?_ ?_)
    · rintro ⟨b, (hb | hb) | hb, hi⟩
      · exact ⟨b, .inl hb, hi⟩
      · exact absurd hi (h.forbids b (hD hb) u hu)
      · exact ⟨b, .inr hb, hi⟩
    · rintro ⟨hcu, b, (hb | hb) | hb, hi, hr⟩
      · exact ⟨hcu, b, .inl hb, hi, hr⟩
      · exact absurd (show (sig 𝒢).counted b.pred from hi ▸ hcu) (hc b (hD hb))
      · exact ⟨hcu, b, .inr hb, hi, hr⟩
  · exact (litAt_union hS (fun d hd => hp d (hD hd)) (fun d hd => h.derives d (hD hd)) hl hag hn).2 (h3 l hl hag hn)

omit hS in
theorem _root_.Grassroots.Calculus.IsLocalState.subset {S : Sig TS} {s t : LocalState Ag}
    (h : IsLocalState S s) (hts : t ⊆ s) : IsLocalState S t :=
  ⟨h.finite.subset hts, fun a ha => h.primitive a (hts ha),
    fun a ha b hb => h.functional a (hts ha) b (hts hb), fun a ha => h.counted a (hts ha)⟩

omit hS in
theorem _root_.Grassroots.Calculus.IsLocalState.empty (S : Sig TS) : IsLocalState (Ag := Ag) S ∅ :=
  ⟨Set.finite_empty, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩

omit hS in
/-- Definition (Deliveries).  "For each agent `m` let `Δ_m` be a set of ground primitive atoms of
predicates that are neither functional nor counted, the deliveries at `m`.  The voters have these
deliveries if, for each act `g` of `𝒢` over `P` and each participant `m` of `g`:"
Difference: none. -/
structure Deliveries (V : ActOver W 𝒢 P → Set P) (Δ : P → Set (GAtom Ag)) : Prop where
  atoms : ∀ m, ∀ d ∈ Δ m, (sig 𝒢).primitive d.pred ∧ ¬ (sig 𝒢).functional d.pred ∧
    ¬ (sig 𝒢).counted d.pred
  /-- "if `m` is a recipient of `g`, then each atom that `g` writes at `m` is a delivery at `m`, and `g`
  adds it" -/
  recipient : ∀ (g : ActOver W 𝒢 P) (m : P), m.1 ∈ g.1.participants W → m ∉ V g →
    ∀ s, IsLocalState (sig 𝒢) s → dels W 𝒢 g.1 m s = ∅ ∧ adds W 𝒢 g.1 m s ⊆ Δ m
  /-- "if `m` is a voter of `g`, then `g` removes no delivery at `m`." -/
  voter : ∀ g m, m ∈ V g → ∀ s, IsLocalState (sig 𝒢) s → ∀ d ∈ Δ m,
    d ∉ dels W 𝒢 g.1 m s
  /-- "If also `g` is ready at `m` in a local state `s`, then it is ready at `m` in `s ∪ {d}` for each
  delivery `d` at `m`." -/
  keeps : ∀ g m, m ∈ V g → ∀ s, IsLocalState (sig 𝒢) s → ∀ d ∈ Δ m, ReadyAt W 𝒢 g.1 m s →
    ReadyAt W 𝒢 g.1 m (s ∪ {d})
  /-- "Also, let `d` be a delivery at `m`, and `s` a local state.  A literal of `B_m` of a computable or of a
  defined predicate holds in `s ∪ {d}` if and only if it holds in `s`." -/
  others : ∀ g m, m ∈ V g → ∀ d ∈ Δ m, ∀ s, IsLocalState (sig 𝒢) s → ∀ l ∈ g.1.body W, l.agent = m.1 →
    ¬ (sig 𝒢).primitive l.atom.pred → (LitAt W 𝒢 m (s ∪ {d}) l ↔ LitAt W 𝒢 m s l)

omit hS
variable {V : ActOver W 𝒢 P → Set P} {Δ : P → Set (GAtom Ag)}

/-- What item 2 has of one delivery holds of the deliveries of a local state. -/
theorem Deliveries.others_union (h : Deliveries V Δ) {g : ActOver W 𝒢 P} {m : P} (hm : m ∈ V g)
    {s D : LocalState Ag} (hl : IsLocalState (sig 𝒢) (s ∪ D)) (hD : D ⊆ Δ m) {l : PLit Ag}
    (hb : l ∈ g.1.body W) (hag : l.agent = m.1) (hn : ¬ (sig 𝒢).primitive l.atom.pred) :
    LitAt W 𝒢 m (s ∪ D) l ↔ LitAt W 𝒢 m s l :=
  (hl.finite.subset Set.subset_union_right).union_induct (I := fun t => LitAt W 𝒢 m t l ↔ LitAt W 𝒢 m s l)
    (fun t _ ht hi d hd => (h.others g m hm d (hD hd) t (hl.subset ht) l hb hag hn).trans hi) Iff.rfl

include hS

/-- An act changes no number at a recipient: a delivery is of a predicate that is not counted. -/
theorem Deliveries.not_counted (h : Deliveries V Δ) {g : ActOver W 𝒢 P} {m : P}
    (hm : m.1 ∈ g.1.participants W) (hmv : m ∉ V g) :
    ∀ l ∈ g.1.head W (sig 𝒢), l.agent = m.1 → ¬ (sig 𝒢).counted l.atom.pred := by
  have pos : ∀ l ∈ g.1.head W (sig 𝒢), l.neg = false → l.agent = m.1 → ¬ (sig 𝒢).counted l.atom.pred := by
    intro l hl hn hag hc
    obtain ⟨A, hA⟩ := Act.head_ground hS.wf g.2.1 hl hn
    have hcA : (sig 𝒢).counted A.pred := by rw [hA] at hc; exact hc
    refine (h.atoms m A ((h.recipient g m hm hmv ∅ (.empty _)).2 (.inr ⟨hcA, ?_, id⟩))).2.2 hcA
    refine .inr (.inl ⟨l, hl, hn, hag, hA, fun _ b hb => ?_⟩)
    rcases hb with ⟨hb, -⟩ | ⟨_, _, _, _, _, hb, _⟩ <;> exact hb.elim
  intro l hl hag hc
  cases hn : l.neg with
  | false => exact pos l hl hn hag hc
  | true =>
    have cnt : ∀ l ∈ g.1.head W (sig 𝒢), (sig 𝒢).counted l.atom.pred → ∃ ts u, l.atom.args = ts ++ [u] ∧
        (u = Tm.leaf none ∨ ∃ n : ℤ, 0 < n ∧ u = Tm.const (.int n)) := by
      intro l hl hc
      obtain ⟨l0, hl0, rfl, -⟩ := Act.mem_head.1 hl
      exact Act.lit_counted hS.wf g.2.1 (.inl hl0) hc
    obtain ⟨ts, u, e, hu⟩ := cnt l hl hc
    choose f hf using fun t : Tm (Option Ag) => Tm.exists_instance t
    obtain ⟨n, hn0, hun⟩ : ∃ n : ℤ, 0 < n ∧ Tm.IsInstance u (Tm.const (.int n) : Tm Ag) := by
      rcases hu with rfl | ⟨n, hn, rfl⟩
      · exact ⟨1, by omega, Tm.isInstance_anon _⟩
      · exact ⟨n, hn, by simpa [Tm.map] using Tm.isInstance_map_some (Tm.const (.int n) : Tm Ag)⟩
    let b : GAtom Ag := ⟨l.atom.pred, ts.map f ++ [Tm.const (.int n)]⟩
    have hi : Atom.IsInstance l.atom b := by
      refine ⟨rfl, ?_⟩
      rw [e]
      exact List.rel_append (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun t _ => hf t))
        (.cons hun .nil)
    have hlb : IsLocalState (sig 𝒢) {b} := by
      refine ⟨Set.finite_singleton _, ?_, ?_, ?_⟩
      · rintro _ rfl; exact Act.head_primitive hS.wf g.2.1 hl
      · rintro _ rfl _ rfl _ _ ts v w h1 h2
        exact (append_singleton_inj (h1.symm.trans h2)).2
      · rintro _ rfl _; exact ⟨_, n, hn0, rfl⟩
    have hmem : b ∈ dels W 𝒢 g.1 m {b} := by
      refine .inr ⟨hc, rfl, ?_⟩
      rintro (⟨⟨-, h1⟩ | ⟨l', h1, h2, h3, B, hB, n', m', h4, h5, h6⟩, -⟩ | ⟨l', h1, h2, h3, h4, -⟩ |
        ⟨l', h1, h2, h3, B, -, n', m', h4, -⟩)
      · exact (h1 l hl hn hag).1 hi
      · obtain ⟨ts', u', e', hu'⟩ := cnt l' h1 h4.1
        obtain ⟨-, -, vs, h7, h8⟩ := h4
        have e1 := (append_singleton_inj (e'.symm.trans h7)).2
        have hB : B = b := hB
        subst hB
        have e2 := (append_singleton_inj h8).2
        have e3 := (append_singleton_inj (congrArg Atom.args h6)).2
        rcases hu' with rfl | ⟨k, hk, rfl⟩
        · simp at e1
        · simp only [Tm.const.injEq, Const.int.injEq] at e1 e2 e3
          omega
      · exact pos l' h1 h2 h3 (by rw [h4]; exact hc)
      · exact pos l' h1 h2 h3 h4.1
    rw [(h.recipient g m hm hmv {b} hlb).1] at hmem
    exact hmem

/-- What the definition of the deliveries has of local states holds, for what an act changes, of each
set of atoms. -/
theorem Deliveries.has (R : Rules W 𝒢 P) (h : Deliveries R.voters Δ) :
    (sysOf W 𝒢 P R).HasDeliveries Δ := by
  -- what an act changes at a recipient
  have hno : ∀ (g : ActOver W 𝒢 P) (m : P), m.1 ∈ g.1.participants W → m ∉ R.voters g →
      ∀ l ∈ g.1.head W (sig 𝒢), l.neg = true → l.agent = m.1 → False := by
    intro g m hm hmv l hl hn hag
    obtain ⟨b, hb⟩ := Atom.exists_instance l.atom
    have hc := h.not_counted hS hm hmv l hl hag
    have : b ∈ dels W 𝒢 g.1 m ∅ := .inl ⟨by rw [← hb.1]; exact hc, l, hl, hn, hag, hb⟩
    rw [(h.recipient g m hm hmv ∅ (.empty _)).1] at this
    exact this
  have hrec : ∀ (g : ActOver W 𝒢 P) (m : P), m.1 ∈ g.1.participants W → m ∉ R.voters g →
      ∀ s b, b ∈ newState W 𝒢 g.1 m s ↔ b ∈ s ∨ AddsAt W 𝒢 g.1 m b := by
    intro g m hm hmv s b
    rw [newState, mem_produce_iff]
    · exact or_congr (and_iff_left fun l hl hn hag => (hno g m hm hmv l hl hn hag).elim) Iff.rfl
    · intro l hl hag hpr
      rw [← hpr]
      exact h.not_counted hS hm hmv l hl hag
  have hadd : ∀ (g : ActOver W 𝒢 P) (m : P), m.1 ∈ g.1.participants W → m ∉ R.voters g →
      ∀ s, adds W 𝒢 g.1 m s = {b | AddsAt W 𝒢 g.1 m b} := by
    intro g m hm hmv s
    ext b
    constructor
    · rintro (⟨-, h1⟩ | ⟨-, h1, h2⟩)
      · exact h1
      · exact ((hrec g m hm hmv s b).1 h1).resolve_left h2
    · exact fun hb => .inl ⟨h.not_counted hS hm hmv _ hb rfl, hb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun g m hm s hs d hd => h.keeps g m hm s hs d hd⟩
  · intro g m s hm hmv
    refine Set.eq_empty_iff_forall_notMem.2 fun b hb => ?_
    rcases hb with ⟨-, l, hl, hn, hag, -⟩ | ⟨-, h1, h2⟩
    · exact hno g m hm hmv l hl hn hag
    · exact h2 ((hrec g m hm hmv s b).2 (.inl h1))
  · intro g m s hm hmv
    have := (h.recipient g m hm hmv ∅ (.empty _)).2
    rw [hadd g m hm hmv] at this
    exact (hadd g m hm hmv s).trans_subset this
  · intro g m s s' hm hmv
    exact (hadd g m hm hmv s).trans (hadd g m hm hmv s').symm
  · intro g m hm s b hb hd
    rcases hb with ⟨h0, h1⟩ | ⟨h1, -⟩
    · exact h.voter g m hm ∅ (.empty _) b hd (.inl ⟨h0, h1⟩)
    · exact (h.atoms m b hd).2.2 h1
  · intro g m hm s D hD
    have h1 : ∀ b : GAtom Ag, (sig 𝒢).counted b.pred → (b ∈ s ∪ D ↔ b ∈ s) := fun b hb =>
      or_iff_left fun hd => (h.atoms m b (hD hd)).2.2 hb
    have h2 : ∀ b : GAtom Ag, (sig 𝒢).counted b.pred →
        (b ∈ newState W 𝒢 g.1 m (s ∪ D) ↔ b ∈ newState W 𝒢 g.1 m s) := fun b hb =>
      produce_congr_pred _ fun B hB => h1 B (hB ▸ hb)
    constructor
    · ext b
      exact or_congr Iff.rfl (and_congr_right fun hb => by rw [h1 b hb, h2 b hb])
    · ext b
      exact or_congr Iff.rfl (and_congr_right fun hb => by rw [h1 b hb, h2 b hb])
  · exact fun m d hd => h.atoms m d hd

/-- Proposition (The Check).
"Let the voters pass the check with the deliveries."  "The voters have the deliveries, and they
suffice."
Difference: none. -/
theorem the_check (R : Rules W 𝒢 P) {Δ : P → Set (GAtom Ag)} (h : PassCheck R.voters Δ)
    (hv : ∀ g, ∀ m ∈ R.voters g, m.1 ∈ g.1.participants W) :
    Deliveries R.voters Δ ∧ (sysOf W 𝒢 P R).Suffice := by
  -- what an act changes at a recipient
  have hrec : ∀ (g : ActOver W 𝒢 P) (m : P), m.1 ∈ g.1.participants W → m ∉ R.voters g →
      ∀ s b, b ∈ newState W 𝒢 g.1 m s ↔ b ∈ s ∨ AddsAt W 𝒢 g.1 m b := by
    intro g m hm hmv s b
    have hp := h.recipient g m hm hmv
    have hno : ∀ l ∈ g.1.head W (sig 𝒢), l.neg = true → l.agent = m.1 → False := by
      intro l hl hn hag
      obtain ⟨b, hb⟩ := Atom.exists_instance l.atom
      exact hp.removes b ⟨l, hl, hn, hag, hb⟩
    rw [newState, mem_produce_iff]
    · exact or_congr (and_iff_left fun l hl hn hag => (hno l hl hn hag).elim) Iff.rfl
    · intro l hl hag hpr
      cases hn : l.neg with
      | true => exact (hno l hl hn hag).elim
      | false =>
        obtain ⟨A, hA⟩ := Act.head_ground hS.wf g.2.1 hl hn
        have : AddsAt W 𝒢 g.1 m A := by
          obtain ⟨n, q, u⟩ := l
          simp only at hn hag hA
          subst hn hag hA
          exact hl
        rw [← hpr, hA]
        exact (h.deliveries m A (hp.adds A this)).2.2
  refine ⟨⟨h.deliveries, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g m hm hmv s _
    have hp := h.recipient g m hm hmv
    constructor
    · refine Set.eq_empty_iff_forall_notMem.2 fun b hb => ?_
      rcases hb with ⟨-, h1⟩ | ⟨-, h1, h2⟩
      · exact hp.removes b h1
      · exact h2 ((hrec g m hm hmv s b).2 (.inl h1))
    · rintro b (⟨-, h1⟩ | ⟨-, h1, h2⟩)
      · exact hp.adds b h1
      · exact hp.adds b (((hrec g m hm hmv s b).1 h1).resolve_left h2)
  · intro g m hm s _ d hd
    have hc := (h.deliveries m d hd).2.2
    exact fun hb => hb.elim (fun h1 => (h.voter g m hm).removes d hd h1.2) fun h1 => hc h1.1
  · intro g m hm s _ d hd hr
    exact (h.voter g m hm).keeps hS (fun d hd => (h.deliveries m d hd).1) (fun d hd => (h.deliveries m d hd).2.2) (hv g m hm)
      (Set.singleton_subset_iff.2 hd) hr
  · intro g m hm d hd s _ l hl hag hn
    exact litAt_union hS (D := {d}) (fun e he => (h.deliveries m e ((show e = d from he) ▸ hd)).1) (fun e he => (h.voter g m hm).derives e ((show e = d from he) ▸ hd)) hl hag hn
  · intro s hs g _ hr q hq
    by_cases hqv : q ∈ R.voters g
    · exact hr q hqv
    have hp := h.recipient g q hq hqv
    have hmeets : ∀ m ∈ R.voters g, Meets W 𝒢 g.1 m (s.conf m) := fun m hm =>
      ((conditions hS.wf (hv g m hm)).1 (hr m hm)).1
    refine (conditions hS.wf hq).2 ⟨⟨fun u hu => ?_, fun u hu ht => ?_⟩, fun l hl hag hn =>
      absurd (hp.plain.primitive l hl hag) hn⟩
    · obtain ⟨b, hb, m, hm, v, hv, hrest⟩ := hp.requires u hu
      rcases hrest.cases_head with e | ⟨y, h1, -⟩
      · exact absurd (by have e : m = q := congrArg Prod.fst e; exact e ▸ hm) hqv
      · have h2 := (trueWith_up h1.counted.1).1 ((hmeets m hm).1 _ hv)
        exact trueWith_of_mem (rests hS.wf R hs hrest (h2.resolve_right h1.not_atomOf)) hb
    · obtain ⟨b, rfl, m, hm, v, f, hf, hi, hrest⟩ := hp.forbids u hu
      rcases hrest.cases_head with e | ⟨y, h1, -⟩
      · exact hqv (by have e : q = m := congrArg Prod.fst e; exact e ▸ hm)
      · have h2 := (trueWith_up h1.counted.1).1 ht
        exact (hmeets m hm).2 f hf
          (trueWith_of_mem (rests hS.wf R hs hrest (h2.resolve_right h1.not_atomOf)) hi)

omit hS in
/-- "The voters pass the check, with no deliveries, if each agent of each implication is a voter of it." -/
theorem passCheck_all {V : ActOver W 𝒢 P → Set P} (h : ∀ g, ∀ m : P, m.1 ∈ g.1.participants W → m ∈ V g) :
    PassCheck V (fun _ => ∅) :=
  ⟨by simp, fun _ _ _ => ⟨by simp, by simp, by simp⟩, fun g m hm hv => absurd (h g m hm) hv⟩

end

end Grassroots.IVMAT
