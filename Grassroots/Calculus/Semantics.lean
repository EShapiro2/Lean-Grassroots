/-
Grassroots Contracts Calculus, Section 3.2, Definition (Operational semantics).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 081d6300, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Syntax

namespace Grassroots.Calculus

/-- The agents `Π`, the persons among them, the well-typed values, and the computable
predicates.
"Let `𝒢` be as in Definition"
Difference: representation, widening.  Decisions 2, 15, 101. -/
structure World (TS : TypeSystem) (Ag : Type) where
  /-- The agents that are persons. -/
  person : Ag → Prop
  /-- The agents that are operated. -/
  operated : Ag → Prop
  /-- "`Π` a countably infinite set of agents, countably many of them persons, countably many
  operated and countably many neither" -/
  countable : Countable Ag
  disjoint : ∀ p, person p → ¬ operated p
  persons_infinite : {p | person p}.Infinite
  operated_infinite : {p | operated p}.Infinite
  others_infinite : {p | ¬ person p ∧ ¬ operated p}.Infinite
  /-- A ground term is a well-typed value of a type. -/
  hasType : Tm Ag → TS.Ty → Prop
  /-- The values of a variable over agents are the agents. -/
  over_iff : ∀ τ, TS.overAgents τ → ∀ t, hasType t τ ↔ ∃ p, t = Tm.leaf p
  /-- An agent occurs only in a term of a type that includes an agent. -/
  no_agent : ∀ τ, ¬ TS.includesAgent τ → ∀ t, hasType t τ → ∀ p, ¬ t.Occurs p
  /-- "We take each type to have a ground term" (Appendix A). -/
  inhabited : ∀ τ, ∃ t, hasType t τ
  /-- "The last argument of a counted predicate is a positive integer." -/
  count_val : ∀ τ, TS.count τ → ∀ t, hasType t τ → ∃ n : ℤ, 0 < n ∧ t = Tm.const (.int n)
  /-- "A computable predicate has an algorithm that determines, for each agent `p`, each local state
  of `p` and each of its ground atoms, whether the atom is true of `p` in that local state." -/
  compTrue : Ag → Set (Atom (Tm Ag)) → Atom (Tm Ag) → Prop

variable {TS : TypeSystem} {Ag : Type}

/-- A ground atom.
"A ground term is an agent of `Π`, a constant, or a compound term of ground terms, and an atom of
ground terms is a ground atom."
Difference: representation.  Decision 93. -/
abbrev GAtom (Ag : Type) := Atom (Tm Ag)
/-- A literal of a ground instance; its atom "is ground if it has no existentially quantified
variable".
"Its literals are `p:s` and `¬p:s`, with `p` an agent and `s` an atom"
Difference: representation.  Decisions 93, 133. -/
abbrev PLit (Ag : Type) := Lit Ag (Tm (Option Ag))
/-- A literal of the head of a ground instance. -/
abbrev GLit (Ag : Type) := PLit Ag

/-- A ground atom as an atom in which no anonymous variable occurs. -/
def Atom.up {α : Type} (a : Atom (Tm α)) : Atom (Tm (Option α)) :=
  ⟨a.pred, a.args.map (Tm.map some)⟩

/-- A local state, as a set of ground atoms. -/
abbrev LocalState (Ag : Type) := Set (GAtom Ag)

/-- A configuration.  A configuration over `P` has the empty local state at each agent that is
not in `P`.
"A function `c` from `P` to local states is a configuration over `P`, with `c_p` the local state
of `p ∈ P`."
Difference: representation.  Decision 11. -/
abbrev Config (Ag : Type) := Ag → LocalState Ag

/-- "A local state is a finite set of ground primitive atoms.  It has at most one atom
`φ(t₁, …, tₖ, v)` of each functional or counted predicate `φ` for each `t₁, …, tₖ`.  The empty set is
the initial local state."  "The last argument of a counted predicate is a positive integer."
Difference: none. -/
structure IsLocalState (S : Sig TS) (s : LocalState Ag) : Prop where
  finite : s.Finite
  primitive : ∀ a ∈ s, S.primitive a.pred
  functional : ∀ a ∈ s, ∀ b ∈ s, S.functional a.pred ∨ S.counted a.pred → a.pred = b.pred →
    ∀ ts v w, a.args = ts ++ [v] → b.args = ts ++ [w] → v = w
  counted : ∀ a ∈ s, S.counted a.pred → ∃ ts, ∃ n : ℤ, 0 < n ∧ a.args = ts ++ [Tm.const (.int n)]

/-- "A local state records the agents that occur in its atoms" (Definition Activity).
Difference: none. -/
def Records (s : LocalState Ag) (q : Ag) : Prop := ∃ a ∈ s, ∃ t ∈ a.args, t.Occurs q

/-! ## Acts -/

/-- A ground instance of an implication of a contract, taken with the contract.
"A ground instance `g` of an implication `C` has a well-typed value, an agent or a ground term,
for each universally quantified variable of `C`."
Difference: representation.  Decisions 12, 112. -/
structure Act (TS : TypeSystem) (Ag : Type) where
  contract : Contract TS
  imp : Imp TS
  /-- The value of each universally quantified variable. -/
  val : Var → Tm Ag

namespace Imp
variable (C : Imp TS)

open Classical in
/-- The one variable in place of the variables over agents with the value of `v`. -/
noncomputable def rep (val : Var → Tm Ag) (v : Var) : Var :=
  if v ∈ C.vars ∧ TS.overAgents (C.ty v) then
    Classical.epsilon (fun u => u ∈ C.vars ∧ TS.overAgents (C.ty u) ∧ val u = val v)
  else v

/-- The literal is `x:φ(x)` with `φ` reflexive. -/
def _root_.Grassroots.Calculus.Lit.IsSelf (S : Sig TS) (l : HLit) : Prop :=
  l.neg = false ∧ S.reflexive l.atom.pred ∧ l.atom.args = [Tm.leaf (some l.agent)]

open Classical in
/-- "Let `C′` be `C` with one variable in place of each set of variables over agents with the same
value, and without its head atoms `x:φ(x)` of reflexive predicates."
Difference: representation.  Decision 136. -/
noncomputable def merge (S : Sig TS) (val : Var → Tm Ag) : Imp TS where
  head := (C.head.map (Lit.ren (C.rep val))).filter (fun l => decide (¬ l.IsSelf S))
  body := C.body.map (Lit.ren (C.rep val))
  guards := C.guards.map (C.rep val)
  ty := C.ty
  one := C.one

end Imp

open Classical in
/-- The agent that a ground term is; the values of the agents of an implication are agents. -/
noncomputable def World.agentOf (W : World TS Ag) : Tm Ag → Ag
  | Tm.leaf p => p
  | _ => Classical.choice W.persons_infinite.nonempty.to_subtype |>.1

@[simp] theorem World.agentOf_leaf (W : World TS Ag) (p : Ag) : W.agentOf (Tm.leaf p) = p := rfl

/-- "The volition of an act of an implication of `N`, with participants `A`, is `⟨N, A ⊢ H⟩`."
Difference: representation.  Decisions 3, 214, 215, 231. -/
@[ext] structure Volition (TS : TypeSystem) (Ag : Type) where
  named : Set (Parts BLit BLit)
  parts : Set Ag
  head : Set (GLit Ag)

namespace Act
variable (W : World TS Ag) (a : Act TS Ag)

/-- A body literal with the values of the ground instance. -/
noncomputable def bodyLit (l : BLit) : PLit Ag :=
  ⟨l.neg, W.agentOf (a.val l.agent), ⟨l.atom.pred, l.atom.args.map (Tm.bind (bodyVal a.val))⟩⟩

/-- The literal is `p:φ(p)` with `φ` reflexive. -/
def _root_.Grassroots.Calculus.Lit.IsReflexive (S : Sig TS) (l : GLit Ag) : Prop :=
  l.neg = false ∧ S.reflexive l.atom.pred ∧ l.atom.args = [Tm.leaf (some l.agent)]

/-- A head literal with the values of the ground instance. -/
noncomputable abbrev headLit (l : HLit) : GLit Ag := a.bodyLit W l

open Classical in
/-- The head of the ground instance.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values, the head without its
atoms `p:φ(p)` of reflexive predicates."
Difference: representation.  Decisions 3, 12, 136. -/
noncomputable def head (S : Sig TS) : List (GLit Ag) :=
  (a.imp.head.map (a.headLit W)).filter (fun l => decide (¬ l.IsReflexive S))

/-- The body of the ground instance.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values, the head without its
atoms `p:φ(p)` of reflexive predicates."
Difference: representation.  Decisions 3, 12, 136. -/
noncomputable def body : List (PLit Ag) := a.imp.body.map (a.bodyLit W)

/-- The participants: the agents of the implication, with these values.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values, the head without its
atoms `p:φ(p)` of reflexive predicates."
Difference: none. -/
def participants : Set Ag := {p | ∃ x ∈ a.imp.agents, W.agentOf (a.val x) = p}

/-- The guards.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values, the head without its
atoms `p:φ(p)` of reflexive predicates."
Difference: none. -/
def guards : Set Ag := {p | ∃ x ∈ a.imp.guards, W.agentOf (a.val x) = p}

/-- The agents that the ground instance creates.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values, the head without its
atoms `p:φ(p)` of reflexive predicates."
Difference: none. -/
def created : Set Ag := {p | ∃ x, a.imp.Creates x ∧ W.agentOf (a.val x) = p}

/-- "A ground instance `g` of an implication `C` has a well-typed value … for each universally
quantified variable of `C`."
Difference: representation.  Decision 12. -/
def WellTyped : Prop := ∀ x ∈ a.imp.vars, W.hasType (a.val x) (a.imp.ty x)

/-- "The ground instance is proper if each two variables over agents with the same value are possibly
one, and `C′` is well-formed and creates the agents that `C` creates.  A proper ground instance of an
implication `C` of `G` in `𝒢`, taken with `C` and `G`, is an act of `C` and of `G`."
Difference: representation.  Decision 136. -/
structure IsAct (𝒢 : Set (Contract TS)) : Prop where
  mem : a.contract ∈ 𝒢
  impIn : a.contract.ImpIn a.imp
  wellTyped : a.WellTyped W
  one : ∀ x ∈ a.imp.vars, ∀ y ∈ a.imp.vars, TS.overAgents (a.imp.ty x) →
    TS.overAgents (a.imp.ty y) → x ≠ y → a.val x = a.val y →
    (x, y) ∈ a.imp.one ∨ (y, x) ∈ a.imp.one
  wf : (a.imp.merge (sig 𝒢) a.val).WellFormed (sig 𝒢)
  creates : ∀ t, (∃ x, (a.imp.merge (sig 𝒢) a.val).Creates x ∧ a.val x = t) ↔
    ∃ x, a.imp.Creates x ∧ a.val x = t

/-- The two are one ground instance: they are of one contract and one implication, with the same value of
each universally quantified variable.  By decision 137. -/
def Agree (a b : Act TS Ag) : Prop :=
  a.contract = b.contract ∧ a.imp = b.imp ∧ ∀ x ∈ a.imp.vars, a.val x = b.val x

/-- The ground instance of `D`, an implication of the named act of `a`, with the values of `a`. -/
def withImp (D : Imp TS) : Act TS Ag := ⟨a.contract, D, a.val⟩

/-- "The volition of an act of an implication of `N`, with participants `A`, is `⟨N, A ⊢ H⟩`.  Here `H` is the
union of the heads of the implications of `N`, with the values of the act and without its atoms `p:φ(p)` of
reflexive predicates."
Difference: representation.  Decisions 3, 214, 215, 231. -/
def volition (S : Sig TS) : Volition TS Ag :=
  ⟨Imp.parts '' a.contract.named a.imp, a.participants W,
    {l | ∃ D ∈ a.contract.named a.imp, l ∈ (a.withImp D).head W S}⟩

/-- "Two acts of one implication and of one contract with the same head, body, participants, created agents and
volition are one act.  It has the guards of each of its ground instances, so it may have several sets of guards,
and each agent of one of them guards it."
Difference: reading.  Decisions 157, 215, 232. -/
structure Same (S : Sig TS) (a b : Act TS Ag) : Prop where
  contract : a.contract = b.contract
  imp : a.imp.parts = b.imp.parts
  head : ∀ l, l ∈ a.head W S ↔ l ∈ b.head W S
  body : ∀ l, l ∈ a.body W ↔ l ∈ b.body W
  participants : a.participants W = b.participants W
  created : a.created W = b.created W
  volition : a.volition W S = b.volition W S

/-- The two ground instances are of implications of one named act, with the same values for its arguments.
"The arguments of a named act `N` are the universally quantified variables that each implication of `N` has, with
one type.  Two acts of implications of `N` are alternatives if they have ground instances with the same values for
its arguments"
Difference: none. -/
def OneArgs (a b : Act TS Ag) : Prop :=
  a.contract = b.contract ∧ b.imp ∈ a.contract.named a.imp ∧
    ∀ x, (∀ D ∈ a.contract.named a.imp, x ∈ D.vars ∧ D.ty x = a.imp.ty x) → a.val x = b.val x

/-- The acts of the two ground instances are alternatives.
"Two acts of implications of `N` are alternatives if they have ground instances with the same values for its
arguments, and each act is an alternative of itself."
Difference: reading.  Decision 232. -/
def Alternative (𝒢 : Set (Contract TS)) (a b : Act TS Ag) : Prop :=
  a.IsAct W 𝒢 ∧ b.IsAct W 𝒢 ∧
    ∃ a' b', a.Same W (sig 𝒢) a' ∧ a'.IsAct W 𝒢 ∧ b.Same W (sig 𝒢) b' ∧ b'.IsAct W 𝒢 ∧ a'.OneArgs b'

end Act

/-! ## Truth -/

section Truth
variable (W : World TS Ag) (S : Sig TS)

/-- Item 1 of the Herbrand model of `p` in `c`: "Each atom of `c_p`, the atom `φ(p)` for each reflexive
predicate `φ`, and `person` if `p` is a person."
Difference: none. -/
def model (c : Config Ag) (p : Ag) : Set (GAtom Ag) :=
  {a | a ∈ c p ∨ (S.reflexive a.pred ∧ a.args = [Tm.leaf p]) ∨
    (W.person p ∧ a.pred = Pred.person ∧ a.args = [])}

/-- Item 2 of the Herbrand model: "The atom `φ(t₁, …, tₖ, m)` for each atom `φ(t₁, …, tₖ, n)` of `c_p` of a
counted predicate and each `m` from `1` to `n`."
Difference: none. -/
def counts (s : LocalState Ag) : Set (GAtom Ag) :=
  {a | S.counted a.pred ∧ ∃ b ∈ s, b.pred = a.pred ∧ ∃ ts : List (Tm Ag), ∃ m n : ℤ, 1 ≤ m ∧ m ≤ n ∧
    a.args = ts ++ [Tm.const (.int m)] ∧ b.args = ts ++ [Tm.const (.int n)]}

/-- Items 1 to 3 of the Herbrand model.  Item 3: "Each ground atom of a computable predicate that is true of
`p` in `c_p`."
Difference: none. -/
def base (c : Config Ag) (p : Ag) : Set (GAtom Ag) :=
  {a | a ∈ model W S c p ∨ a ∈ counts S (c p) ∨ (S.computable a.pred ∧ W.compTrue p (c p) a)}

/-- The ground atom is an instance of the atom: a ground term is in place of each anonymous variable.
"An atom is true at `p` in `c` if it has an instance in this model."
Difference: reading.  Decision 103. -/
def Atom.IsInstance (pat : Atom (Tm (Option Ag))) (a : GAtom Ag) : Prop :=
  pat.pred = a.pred ∧ List.Forall₂ Tm.IsInstance pat.args a.args

/-- The atom has an instance among the atoms of `M`. -/
def TrueIn (M : Set (GAtom Ag)) (s : Atom (Tm (Option Ag))) : Prop := ∃ a ∈ M, Atom.IsInstance s a

/-- An atom of a clause with the values `g`. -/
def Atom.at (g : Var → Tm Ag) (s : Atom (Tm (Option Var))) : Atom (Tm (Option Ag)) :=
  ⟨s.pred, s.args.map (Tm.bind (bodyVal g))⟩

/-- "The Herbrand model of an agent `p` in a configuration `c` is the set of these ground atoms:" items 1 to 3,
and item 4: "The atom `φ(v₁, …, vₖ)` for each defined predicate `φ`, with clause
`x:φ(x₁, …, xₖ) ← x:s₁, …, x:sₙ`, and well-typed values of its universally quantified variables, with `p` for `x`
and `vᵢ` for `xᵢ`, if each of `s₁, …, sₙ` with these values has an instance among the atoms of items 1 to 3."
Difference: representation.  Decision 230. -/
def herbrand (c : Config Ag) (p : Ag) : Set (GAtom Ag) :=
  {a | a ∈ base W S c p ∨ ∃ cl, S.clause a.pred cl ∧ ∃ g : Var → Tm Ag, (∀ x, W.hasType (g x) (cl.ty x)) ∧
    g cl.self = Tm.leaf p ∧ a.args = cl.params.map g ∧ ∀ b ∈ cl.body, TrueIn (base W S c p) (b.at g)}

/-- "An atom is true at `p` in `c` if it has an instance in this model."
Difference: none. -/
def TrueAt (c : Config Ag) (p : Ag) (s : Atom (Tm (Option Ag))) : Prop := TrueIn (herbrand W S c p) s

/-- "The body `b` holds in `c`, written `c ⊨ b`, if `s` is true at `p` in `c` for each `p:s ∈ b`, and is not
for
each `¬p:s ∈ b`."
Difference: none. -/
def Holds (c : Config Ag) (b : List (PLit Ag)) : Prop :=
  ∀ l ∈ b, (l.neg = false → TrueAt W S c l.agent l.atom) ∧
    (l.neg = true → ¬ TrueAt W S c l.agent l.atom)

end Truth

section Produce
variable (S : Sig TS)

/-- The atom `a` is that of the counted predicate of `s` with the arguments of `s` before the last,
and `m` in `a` and `n` in `s` are the last arguments.
"its atom `φ(t₁, …, tₖ, m)`" -/
def CountsAt (s : Atom (Tm (Option Ag))) (a : GAtom Ag) (n m : ℤ) : Prop :=
  S.counted s.pred ∧ a.pred = s.pred ∧ ∃ ts : List (Tm Ag),
    s.args = ts.map (Tm.map some) ++ [Tm.const (.int n)] ∧ a.args = ts ++ [Tm.const (.int m)]

/-- The atom `a` with the last argument `m`. -/
def Atom.setLast {α : Type} (a : Atom (Tm α)) (m : ℤ) : Atom (Tm α) :=
  ⟨a.pred, a.args.dropLast ++ [Tm.const (.int m)]⟩

/-- The local state `s` with the atoms of the negated literals of `h` at `p` removed.
"If `s` has the anonymous variable, each atom of the local state that is an instance of `s` is
removed.  To remove a ground atom `φ(t₁, …, tₖ, n)` of a counted predicate from a local state is to
subtract `n` from the last argument of its atom `φ(t₁, …, tₖ, m)`.  If `m = n`, that atom is
removed."
Difference: widening.  Decision 138. -/
def remove (h : List (GLit Ag)) (p : Ag) (s : LocalState Ag) : LocalState Ag :=
  {a | (a ∈ s ∧ ∀ l ∈ h, l.neg = true → l.agent = p →
      ¬ Atom.IsInstance l.atom a ∧ ∀ n m, ¬ CountsAt S l.atom a n m) ∨
    ∃ l ∈ h, l.neg = true ∧ l.agent = p ∧ ∃ b ∈ s, ∃ n m, CountsAt S l.atom b n m ∧ n < m ∧
      a = b.setLast (m - n)}

/-- The local state `s` with the atoms of `h` at `p` added.
"To add `φ(t₁, …, tₖ, n)` is to add `n` to that argument, or to add the atom if the local state has no
atom `φ(t₁, …, tₖ, m)`."
Difference: widening.  Decision 138. -/
def add (h : List (GLit Ag)) (p : Ag) (s : LocalState Ag) : LocalState Ag :=
  {a | (a ∈ s ∧ ∀ l ∈ h, l.neg = false → l.agent = p → ∀ n m, ¬ CountsAt S l.atom a n m) ∨
    (∃ l ∈ h, l.neg = false ∧ l.agent = p ∧ l.atom = a.up ∧
      (S.counted a.pred → ∀ b ∈ s, ∀ n m, ¬ CountsAt S l.atom b n m)) ∨
    ∃ l ∈ h, l.neg = false ∧ l.agent = p ∧ ∃ b ∈ s, ∃ n m, CountsAt S l.atom b n m ∧
      a = b.setLast (m + n)}

/-- `c ⊕ h`: "In it the local state of each `p` is `c_p` with `s` removed for each `¬p:s ∈ h`, and
then `s` added for each `p:s ∈ h`."
"If `b` holds in `c`, then `c ⊕ h` is the configuration over `P` that `h` produces from `c`."
Difference: widening.  Decision 104. -/
def produce (c : Config Ag) (h : List (GLit Ag)) : Config Ag :=
  fun p => add S h p (remove S h p (c p))

end Produce

/-! ## Undertaking -/

/-- "An agent `p` has undertaken a contract … with canonical text `T`, in `c` if `c_p` has
`undertake(T)`."
Difference: none. -/
def Undertaken (c : Config Ag) (p : Ag) (T : String) : Prop := undertakeAtom T ∈ c p

/-- The act has `p:undertake(T)` in its head.
"It undertakes the terms of `G` by an act with `p:undertake(T)` in its head."
Difference: none. -/
def Act.Undertakes (W : World TS Ag) (S : Sig TS) (a : Act TS Ag) (p : Ag) (T : String) : Prop :=
  (⟨false, p, undertakeAtom T⟩ : GLit Ag) ∈ a.head W S

/-- "An act of `G` is ready in `c`."
"An act of `G` is ready in `c` if:" "Its body holds in `c`."
"Each of its participants has undertaken `G` in `c`, or undertakes its terms by the act."
"Each agent that it creates is not a person, and has the empty local state in `c`." "For each atom
`p:undertake(T′)` of its head, with `T′` the canonical text of a contract `G′` of `𝒢`, `p` has
undertaken the supercontracts of `G′` in `c` or undertakes their terms by the act.  If `p` neither
guards the act nor is created by it, then `p` is not a person and has undertaken `G` in `c`."
Difference: widening.  Decision 113. -/
structure Ready (W : World TS Ag) (𝒢 : Set (Contract TS)) (c : Config Ag) (a : Act TS Ag) :
    Prop where
  /-- (R1) -/
  body : Holds W (sig 𝒢) c (a.body W)
  /-- (R2) -/
  r2 : ∀ p ∈ a.participants W, Undertaken c p a.contract.text ∨ a.Undertakes W (sig 𝒢) p a.contract.text
  /-- (R3) -/
  r3 : ∀ p ∈ a.created W, ¬ W.person p ∧ c p = ∅
  /-- (R4) -/
  r4 : ∀ p T, a.Undertakes W (sig 𝒢) p T → ∀ K ∈ 𝒢, K.text = T →
    (∀ T' ∈ K.supers, Undertaken c p T' ∨ a.Undertakes W (sig 𝒢) p T') ∧
    (p ∉ a.guards W → p ∉ a.created W → ¬ W.person p ∧ Undertaken c p a.contract.text)

/-! ## Volitions and states -/

/-- The volition `i` is of an act that `p` guards.
"`i` a volition over `P` of an act that `p` guards"
Difference: reading.  Decision 13. -/
def GuardsVolition (W : World TS Ag) (𝒢 : Set (Contract TS)) (p : Ag) (i : Volition TS Ag) : Prop :=
  ∃ a : Act TS Ag, a.IsAct W 𝒢 ∧ a.volition W (sig 𝒢) = i ∧ p ∈ a.guards W

/-- "A volition `⟨N, A ⊢ H⟩` is over `P` if `A ⊆ P` and the atoms of `H` have only agents of `P`."
Difference: none. -/
def Volition.Over (i : Volition TS Ag) (P : Set Ag) : Prop :=
  i.parts ⊆ P ∧ ∀ l ∈ i.head, ∀ t ∈ l.atom.args, ∀ q, t.Occurs (some q) → q ∈ P

/-- A configuration with the wills.
"The volitions of `W_p = {i : (p, i) ∈ W}` are willed for `p`."
Difference: representation.  Decision 11. -/
@[ext] structure State (TS : TypeSystem) (Ag : Type) where
  conf : Config Ag
  wills : Set (Ag × Volition TS Ag)

/-- "A configuration `c` over `P` with `W` is a state `(c, W)` of `𝒢` over `P`."
"Let `W` be a finite set of pairs `(p, i)` of an agent `p ∈ P` that is a person or operated and a
volition `i` over `P` of an act that `p` guards."
Difference: reading.  Decisions 11, 13. -/
structure State.IsOver (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (s : State TS Ag) :
    Prop where
  local_ : ∀ p, IsLocalState (sig 𝒢) (s.conf p)
  outside : ∀ p, p ∉ P → s.conf p = ∅
  finite : s.wills.Finite
  wills : ∀ x ∈ s.wills, x.1 ∈ P ∧ (W.person x.1 ∨ W.operated x.1) ∧
    GuardsVolition W 𝒢 x.1 x.2 ∧ x.2.Over P

/-- "In the initial state of `𝒢` over `P` each local state is empty and `W` is empty."
Difference: representation.  Decision 11. -/
def State.initial : State TS Ag := ⟨fun _ => ∅, ∅⟩

/-! ## Transitions -/

/-- The label of a transition.
"The transition by Act takes the act, and transitions that take different acts are different."
Difference: representation.  Decision 104. -/
inductive Label (TS : TypeSystem) (Ag : Type)
  | will (p : Ag) (i : Volition TS Ag)
  | unwill (p : Ag) (i : Volition TS Ag)
  | act (a : Act TS Ag)

section Transitions
variable (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag)

/-- The premises of Act hold of the ground instance `a`, with its guards.
"An act may be taken by `Q` in a state if the premises of Act hold of it with the guards `Q`"
Difference: representation.  Decision 232. -/
structure MayBeTaken (s : State TS Ag) (a : Act TS Ag) : Prop where
  isAct : a.IsAct W 𝒢
  parts : a.participants W ⊆ P
  ready : Ready W 𝒢 s.conf a
  willed : ∀ q ∈ a.guards W, (q, a.volition W (sig 𝒢)) ∈ s.wills

/-- "An act may be taken by `Q` in a state if the premises of Act hold of it with the guards `Q`, and it may be
taken if it may be taken by a set of its guards."
Difference: none. -/
def MayBeTakenBy (s : State TS Ag) (a : Act TS Ag) (Q : Set Ag) : Prop :=
  ∃ b, a.Same W (sig 𝒢) b ∧ MayBeTaken W 𝒢 P s b ∧ b.guards W = Q

/-- "A transition of `𝒢` over `P` … by one of three rules": Will, Unwill and Act.
"A transition of `𝒢` over `P` is between two states of `𝒢` over `P`, by one of three rules, with
its label on the arrow:"
Difference: widening.  Decisions 13, 104. -/
inductive Step : State TS Ag → Label TS Ag → State TS Ag → Prop
  | will {c : Config Ag} {w : Set (Ag × Volition TS Ag)} {p : Ag} {i : Volition TS Ag} :
      GuardsVolition W 𝒢 p i → i.Over P → (W.person p ∨ W.operated p ∧ c p ≠ ∅) → (p, i) ∉ w →
      Step ⟨c, w⟩ (.will p i) ⟨c, insert (p, i) w⟩
  | unwill {c : Config Ag} {w : Set (Ag × Volition TS Ag)} {p : Ag} {i : Volition TS Ag} :
      (p, i) ∈ w → Step ⟨c, w⟩ (.unwill p i) ⟨c, w \ {(p, i)}⟩
  | act {s : State TS Ag} {a : Act TS Ag} : MayBeTaken W 𝒢 P s a →
      Step s (.act a) ⟨produce (sig 𝒢) s.conf (a.head W (sig 𝒢)), {x ∈ s.wills | x.2 ≠ a.volition W (sig 𝒢)}⟩

/-- "A finite or infinite sequence of transitions of `𝒢` over `P` from the initial state of `𝒢`
over `P` is a run of `𝒢` over `P`."  A finite run is here the sequence that repeats its last
state, with no label from there on.
Difference: representation, widening.  Decisions 14, 15. -/
structure Run where
  state : ℕ → State TS Ag
  label : ℕ → Option (Label TS Ag)
  init : state 0 = State.initial
  step : ∀ n l, label n = some l → Step W 𝒢 P (state n) l (state (n + 1))
  stop : ∀ n, label n = none → state (n + 1) = state n ∧ label (n + 1) = none

variable {W 𝒢 P}

/-- The run is finite. -/
def Run.Finite (r : Run W 𝒢 P) : Prop := ∃ n, r.label n = none

/-- The run takes the act `a` in its transition `n`. -/
def Run.Takes (r : Run W 𝒢 P) (n : ℕ) (a : Act TS Ag) : Prop := r.label n = some (.act a)

/-- "A run is correct if, for each act `g` and each set `Q`, it takes an alternative of `g` in each suffix of it in
every state of which an alternative of `g` may be taken by `Q`; the last state of a finite run is a suffix of
it."
Difference: representation.  Decisions 14, 232. -/
def Run.Correct (r : Run W 𝒢 P) : Prop :=
  ∀ a Q n, (∀ m, n ≤ m → ∃ b : Act TS Ag, Act.Alternative W 𝒢 a b ∧ MayBeTakenBy W 𝒢 P (r.state m) b Q) →
    ∃ m, n ≤ m ∧ ∃ b, r.Takes m b ∧ Act.Alternative W 𝒢 a b

/-- A finite run `r` is a prefix of `r'`: `r` has `n` transitions, the first `n` of `r'`. -/
def Run.IsPrefix (r r' : Run W 𝒢 P) : Prop :=
  ∃ n, r.label n = none ∧ (∀ m, m < n → r.label m = r'.label m) ∧ (∀ m, m ≤ n → r.state m = r'.state m)

end Transitions

/-- "A run of a contract `G` of `𝒢` over `P` is a run over `P` of `G` with its supercontracts."
Difference: none. -/
def Contract.withSupers (𝒢 : Set (Contract TS)) (G : Contract TS) : Set (Contract TS) :=
  {K | K ∈ 𝒢 ∧ (K = G ∨ K.text ∈ G.supers)}

/-- The assumptions of Definition (Operational semantics) on `𝒢`, `Π` and `P`.
"Let `𝒢` be as in Definition"
Difference: none. -/
structure Setting (W : World TS Ag) (𝒢 : Set (Contract TS)) : Prop where
  wf : ContractSet.WellFormed 𝒢
  /-- (S1) "The canonical texts of the contracts of `𝒢` are the values of the type contract." -/
  contract_values : ∀ τ, TS.contract τ → ∀ t, W.hasType t τ ↔ ∃ G ∈ 𝒢, t = textTm G.text
  /-- "This depends only on the atoms in the local state of the predicates of the contract that
  declares the computable predicate." -/
  comp_local : ∀ G ∈ 𝒢, ∀ p (a : GAtom Ag) (s s' : LocalState Ag),
    (∃ d ∈ G.decls, d.pred = a.pred ∧ d.computable = true) →
    (∀ b : GAtom Ag, G.HasPred 𝒢 b.pred → (b ∈ s ↔ b ∈ s')) →
    (W.compTrue p s a ↔ W.compTrue p s' a)
  /-- "If the predicate is functional, at most one of its ground atoms `φ(t₁, …, tₖ, v)` is true
  of `p` in a local state for each `t₁, …, tₖ`." -/
  comp_functional : ∀ p s (a b : GAtom Ag), (sig 𝒢).computable a.pred →
    (sig 𝒢).functional a.pred → a.pred = b.pred → W.compTrue p s a → W.compTrue p s b →
    ∀ ts v w, a.args = ts ++ [v] → b.args = ts ++ [w] → v = w

end Grassroots.Calculus
