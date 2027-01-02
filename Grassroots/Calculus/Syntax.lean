/-
Grassroots Contracts Calculus, Section 3.1, Definition (Syntax).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, branch revision, commit 081d6300, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Terms

namespace Grassroots.Calculus

/-! ## Types

The paper takes the types of Typed GLP.  Here a type system is a parameter, with what the
definitions name: the variables over agents, the agent variables, the answer types and the type
contract. -/

/-- The types of terms.
"Terms, atoms, implications and clauses are typed, with the types of Typed GLP"
Difference: widening.  Decisions 2, 110. -/
structure TypeSystem where
  Ty : Type
  /-- A variable of such a type is a variable over agents. -/
  overAgents : Ty → Prop
  /-- "A variable of a type that includes an agent is an agent variable." -/
  includesAgent : Ty → Prop
  /-- "A type with no recursion or parameters is an answer type." -/
  answer : Ty → Prop
  /-- The type contract. -/
  contract : Ty → Prop
  /-- The type of agents. -/
  agent : Ty
  agent_over : overAgents agent
  agent_answer : answer agent
  over_includes : ∀ τ, overAgents τ → includesAgent τ
  /-- The type of the positive integers, of the last argument of a counted predicate. -/
  count : Ty → Prop

/-! ## Implications -/

/-- A literal of a body or of a head.  The leaf `none` is the anonymous variable.
"the head `H` is a finite nonempty set of agent literals and the body `B` a finite set of agent
literals"  "Each occurrence of the anonymous variable is existentially quantified within its atom,
and every other variable is universally quantified."
Difference: representation.  Decisions 3, 93, 133. -/
abbrev BLit := Lit Var (Tm (Option Var))
/-- A literal of a head.  "The anonymous variable is only in `B` and in the negated atoms of `H`" is
in `Imp.Form`. -/
abbrev HLit := BLit

/-- The value of a term with the anonymous variable, which stays. -/
def bodyVal {α β : Type} (g : β → Tm α) : Option β → Tm (Option α)
  | some x => Tm.map some (g x)
  | none => Tm.leaf none

/-- A volition-guarded implication `H ← B guarded by Q`, with the type of each variable.
A list is read as the set of its members.
"In a volition-guarded implication `C`, or implication, the head `H` is a finite nonempty set of
agent literals and the body `B` a finite set of agent literals" "its guards are the set `Q` of
agents of `C`, which may be empty.  Two implications with the same head, body and guards are one implication" (`Imp.parts`)
Difference: representation.  Decisions 2, 3, 237. -/
structure Imp (TS : TypeSystem) where
  head : List HLit
  body : List BLit
  guards : List Var
  ty : Var → TS.Ty
  /-- "In `G` each implication has also a set of pairs of its variables over agents, each pair possibly
  one" (C3). -/
  one : List (Var × Var) := []

/-- The clause `x:φ(x₁, …, xₖ) ← x:s₁, …, x:sₙ` of the declaration of a defined predicate, with the
types of its variables.
"The declaration of a defined predicate `φ` has its clause `x:φ(x₁, …, xₖ) ← x:s₁, …, x:sₙ`"
"The variables of a clause are quantified as those of an implication."
Difference: representation.  Decision 134. -/
structure Clause (TS : TypeSystem) where
  self : Var
  params : List Var
  body : List (Atom (Tm (Option Var)))
  ty : Var → TS.Ty

/-- The declarations of predicates that the conditions W1 to W9 refer to.
"A predicate is declared primitive, computable or defined, and a primitive predicate may be declared
reflexive, persistent, functional or counted."  "A computable predicate may be declared functional."
Difference: widening.  Decision 94. -/
structure Sig (TS : TypeSystem) where
  primitive : Pred → Prop
  computable : Pred → Prop
  reflexive : Pred → Prop
  persistent : Pred → Prop
  functional : Pred → Prop
  counted : Pred → Prop
  /-- The clause of a defined predicate. -/
  clause : Pred → Clause TS → Prop

/-- "In it `x, x₁, …, xₖ` are different variables, `x` over agents, and `s₁, …, sₙ` are atoms of
primitive and computable predicates, the computable ones with no anonymous variable.  Each variable
of the clause that is not `x` or one of `x₁, …, xₖ` is in a primitive atom of the clause."  "with
`n ≥ 1`"
Difference: none. -/
structure Clause.WellFormed {TS : TypeSystem} (cl : Clause TS) (S : Sig TS) : Prop where
  nonempty : cl.body ≠ []
  distinct : (cl.self :: cl.params).Nodup
  over : TS.overAgents (cl.ty cl.self)
  atoms : ∀ s ∈ cl.body, S.primitive s.pred ∨ S.computable s.pred
  computable : ∀ s ∈ cl.body, S.computable s.pred → ∀ t ∈ s.args, ¬ t.Occurs none
  bound : ∀ s ∈ cl.body, ∀ t ∈ s.args, ∀ v, t.Occurs (some v) → v = cl.self ∨ v ∈ cl.params ∨
    ∃ s' ∈ cl.body, S.primitive s'.pred ∧ ∃ t' ∈ s'.args, t'.Occurs (some v)

/-- A literal with the term `σ v` in place of each variable `v` of its atom, at the agent `ρ x`. -/
def Lit.inst (σ : Var → Tm Var) (ρ : Var → Var) (l : BLit) : BLit :=
  ⟨l.neg, ρ l.agent, ⟨l.atom.pred, l.atom.args.map (Tm.bind (bodyVal σ))⟩⟩

/-- A literal with its variables renamed by `ρ`. -/
def Lit.ren (ρ : Var → Var) (l : BLit) : BLit :=
  ⟨l.neg, ρ l.agent, ⟨l.atom.pred, l.atom.args.map (Tm.map (Option.map ρ))⟩⟩

namespace Imp
variable {TS : TypeSystem} (C : Imp TS)

/-- "The agents of `C` are the variables `x` of its literals `x:s` and `¬x:s`."
Difference: none. -/
def agents : Set Var := {x | (∃ l ∈ C.head, l.agent = x) ∨ (∃ l ∈ C.body, l.agent = x)}

/-- The variables that occur in the head: its agents and the variables of its atoms. -/
def headVars : Set Var := {x | ∃ l ∈ C.head, l.agent = x ∨ ∃ t ∈ l.atom.args, t.Occurs (some x)}

/-- The variables that occur in the body. -/
def bodyVars : Set Var := {x | ∃ l ∈ C.body, l.agent = x ∨ ∃ t ∈ l.atom.args, t.Occurs (some x)}

/-- The universally quantified variables of `C`.
"every other variable is universally quantified"
Difference: reading.  Decision 94. -/
def vars : Set Var := C.headVars ∪ C.bodyVars ∪ {x | x ∈ C.guards}

/-- "If `Q` is not empty, an agent of `C` that is not a guard and does not occur in `B` is
created by `C`."
Difference: reading.  Decision 5. -/
def Creates (x : Var) : Prop := C.guards ≠ [] ∧ x ∈ C.agents ∧ x ∉ C.guards ∧ x ∉ C.bodyVars

/-- `x` has the body atom `l`, a primitive agent atom of `B`.
"An agent atom of `H` is a head atom, and an agent atom of `B` a body atom."
Difference: reading.  Decision 4. -/
def PrimBodyAtom (S : Sig TS) (x : Var) (l : BLit) : Prop :=
  l ∈ C.body ∧ l.neg = false ∧ l.agent = x ∧ S.primitive l.atom.pred

/-- The form of an implication: the head is not empty, the guards are agents of `C`, each agent of
`C` is a variable over agents, and an atom of the head has no anonymous variable.
"the head `H` is a finite nonempty set of agent literals"  "its guards are the set `Q` of agents of
`C`"  "In an agent literal, `x` is a variable over agents"  "The anonymous variable is only in `B`
and in the negated atoms of `H`."
Difference: none. -/
structure Form : Prop where
  head : C.head ≠ []
  guards : ∀ x ∈ C.guards, x ∈ C.agents
  agents : ∀ x ∈ C.agents, TS.overAgents (C.ty x)
  anon : ∀ l ∈ C.head, l.neg = false → ∀ t ∈ l.atom.args, ¬ t.Occurs none

/-- "Terms, atoms, implications and clauses are typed", as the proofs use it.  "The last argument of
a counted predicate is a positive integer."  The argument of a reflexive predicate, if it is a
variable, is a variable over agents.
Difference: widening.  Decisions 110, 135. -/
def Typed (S : Sig TS) : Prop :=
  ∀ l, l ∈ C.head ∨ l ∈ C.body →
    (S.counted l.atom.pred → ∃ ts u, l.atom.args = ts ++ [u] ∧
      (u = Tm.leaf none ∨ (∃ n : ℤ, 0 < n ∧ u = Tm.const (.int n)) ∨
        ∃ v, u = Tm.leaf (some v) ∧ TS.count (C.ty v))) ∧
    (S.reflexive l.atom.pred → ∃ u, l.atom.args = [u] ∧
      ∀ v, u = Tm.leaf (some v) → TS.overAgents (C.ty v))

/-- (W1) Head.
"Head.  Each literal of `H` is of a primitive predicate.  No literal of `H` is `x:φ(x)` or
`¬x:φ(x)` for a reflexive predicate `φ`, and no literal `¬x:s` of `H` is of a persistent
predicate."
Difference: none. -/
def W1 (S : Sig TS) : Prop :=
  (∀ l ∈ C.head, S.primitive l.atom.pred) ∧
  (∀ l ∈ C.head, S.reflexive l.atom.pred → l.atom.args ≠ [Tm.leaf (some l.agent)]) ∧
  (∀ l ∈ C.head, l.neg = true → ¬ S.persistent l.atom.pred)

/-- (W2) Deletion.
"Deletion.  `B` has `x:s` for each literal `¬x:s` of `H` with no anonymous variable."
Difference: none. -/
def W2 : Prop := ∀ l ∈ C.head, l.neg = true → (∀ t ∈ l.atom.args, ¬ t.Occurs none) →
  ({ l with neg := false } : BLit) ∈ C.body

/-- Two atoms have a common instance.  Each occurrence of the anonymous variable is a different
variable (decision 130). -/
def CommonInstance (s s' : Atom (Tm (Option Var))) : Prop :=
  s.pred = s'.pred ∧ ∃ (f f' : Var → Tm Var) (u : List (Tm Var)),
    List.Forall₂ Tm.IsInstance (s.args.map (Tm.bind (bodyVal f))) u ∧
    List.Forall₂ Tm.IsInstance (s'.args.map (Tm.bind (bodyVal f'))) u

/-- (W3) Functional and counted.
"Let `H` have an atom `x:φ(t₁, …, tₖ, v)` of a functional predicate `φ`.  Then `H` has no other
atom of `φ` at `x`, and `B` or `H` has `¬x:φ(t₁, …, tₖ, _)` if `C` does not create `x`."  "Let `H`
have two atoms `x:φ(t₁, …, tₖ, n)` and `x:φ(t′₁, …, t′ₖ, n′)` of a counted predicate `φ`, or the
negations of two such atoms.  Then `φ(t₁, …, tₖ, _)` and `φ(t′₁, …, t′ₖ, _)` have no common
instance."
Difference: reading.  Decision 4. -/
def W3 (S : Sig TS) : Prop :=
  (∀ l ∈ C.head, l.neg = false → S.functional l.atom.pred →
    (∀ l' ∈ C.head, l'.neg = false → l'.agent = l.agent → l'.atom.pred = l.atom.pred → l' = l) ∧
    ∃ ts v, l.atom.args = ts ++ [v] ∧
      (¬ C.Creates l.agent →
        (⟨true, l.agent, ⟨l.atom.pred, ts ++ [Tm.leaf none]⟩⟩ : BLit) ∈ C.body ∨
        (⟨true, l.agent, ⟨l.atom.pred, ts ++ [Tm.leaf none]⟩⟩ : BLit) ∈ C.head)) ∧
  (∀ l ∈ C.head, ∀ l' ∈ C.head, l.neg = l'.neg → l.agent = l'.agent → l.atom.pred = l'.atom.pred →
    S.counted l.atom.pred → l ≠ l' → ∀ ts u ts' u', l.atom.args = ts ++ [u] →
      l'.atom.args = ts' ++ [u'] →
      ¬ CommonInstance ⟨l.atom.pred, ts ++ [Tm.leaf none]⟩ ⟨l.atom.pred, ts' ++ [Tm.leaf none]⟩)

/-- (W4) Computable atoms.
"Computable atoms.  No computable atom of `C` has an anonymous variable.  A defined atom of `C` has
the anonymous variable as its argument `i` only if `xᵢ` is in a primitive atom of its clause."
Difference: none. -/
def W4 (S : Sig TS) : Prop :=
  (∀ l ∈ C.body, S.computable l.atom.pred → ∀ t ∈ l.atom.args, ¬ t.Occurs none) ∧
  (∀ l ∈ C.body, ∀ cl : Clause TS, S.clause l.atom.pred cl → ∀ i : ℕ,
    l.atom.args[i]? = some (Tm.leaf none) → ∀ x, cl.params[i]? = some x →
      ∃ s ∈ cl.body, S.primitive s.pred ∧ ∃ t ∈ s.args, t.Occurs (some x))

/-- The atom `s` is `s′` with a term in place of each anonymous variable. -/
def InstanceOf (s s' : Atom (Tm (Option Var))) : Prop :=
  s'.pred = s.pred ∧ ∃ u : List (Tm Var), s.args = u.map (Tm.map some) ∧
    List.Forall₂ Tm.IsInstance s'.args u

/-- (W5) No guard.
"No guard.  If `Q` is empty, each agent of `C` has a literal in `H`, and one of two holds.  Either
`H` has an atom `x:s` and `B` has `¬x:s′`, where `s` is `s′` with a term in place of each anonymous
variable.  Or `H` has `¬x:s`, `B` has `x:s`, and `H` has no atom at `x` that has a common instance
with `s`.  In this case `s` has no anonymous variable if its predicate is reflexive or counted."
Difference: reading.  Decision 130. -/
def W5 (S : Sig TS) : Prop := C.guards = [] →
  (∀ x ∈ C.agents, ∃ l ∈ C.head, l.agent = x) ∧
  ((∃ l ∈ C.head, l.neg = false ∧ ∃ b ∈ C.body, b.neg = true ∧ b.agent = l.agent ∧
      InstanceOf l.atom b.atom) ∨
    (∃ l ∈ C.head, l.neg = true ∧ ({ l with neg := false } : BLit) ∈ C.body ∧
      (∀ l' ∈ C.head, l'.neg = false → l'.agent = l.agent → ¬ CommonInstance l.atom l'.atom) ∧
      (S.reflexive l.atom.pred ∨ S.counted l.atom.pred → ∀ t ∈ l.atom.args, ¬ t.Occurs none)))

/-- (W6) Guard.
"Guard.  If `Q` is not empty, each variable of `H` is of an answer type."
Difference: none. -/
def W6 : Prop := C.guards ≠ [] → ∀ x ∈ C.headVars, TS.answer (C.ty x)

/-- The body literal `x:person`. -/
def personLit (x : Var) : BLit := ⟨false, x, ⟨Pred.person, []⟩⟩

/-- "An implication with agents `x` and `y`, both its guards, and with body `x:person, y:person`
is introductory if its head has only atoms, with `y` in each head atom of `x` and `x` in each
head atom of `y`."
Difference: reading.  Decisions 6, 111. -/
def IntroductoryAt (x y : Var) : Prop :=
  x ≠ y ∧ (∀ z, z ∈ C.agents ↔ z = x ∨ z = y) ∧ x ∈ C.guards ∧ y ∈ C.guards ∧
  (∀ l, l ∈ C.body ↔ l = personLit x ∨ l = personLit y) ∧
  (∀ l ∈ C.head, l.neg = false) ∧
  (∀ l ∈ C.head, l.agent = x → ∃ t ∈ l.atom.args, t.Occurs (some y)) ∧
  (∀ l ∈ C.head, l.agent = y → ∃ t ∈ l.atom.args, t.Occurs (some x))

def Introductory : Prop := ∃ x y, C.IntroductoryAt x y

/-- "An implication `C'` augments an implication `C` if the head, the body and the guards of `C'`
include those of `C` and, for each agent `x` of `C`, `C'` creates `x` if and only if `C` creates
`x`."
Difference: widening.  Decision 111. -/
def Augments (C' C : Imp TS) : Prop :=
  (∀ l ∈ C.head, l ∈ C'.head) ∧ (∀ l ∈ C.body, l ∈ C'.body) ∧ (∀ x ∈ C.guards, x ∈ C'.guards) ∧
  ∀ x ∈ C.agents, C'.Creates x ↔ C.Creates x

/-- (W7) "The variables given by an agent `x` are defined inductively."
"A variable is given by `x` if it occurs in a primitive body atom of `x`.  It is also given by `x` if
`x ∈ Q`, it occurs in `H`, and one of three holds: it is not an agent variable, `C` creates it, or `x` and
it are agents of an introductory implication that `C` is or augments.  The last argument of a
functional computable body atom of `x` is also given by `x` if it has no agent variable and each
variable of the other arguments of that atom is given by `x`."
Difference: reading.  Decision 4. -/
inductive GivenBy (S : Sig TS) (x : Var) : Var → Prop
  | body {l : BLit} {t : Tm (Option Var)} {v : Var} : C.PrimBodyAtom S x l → t ∈ l.atom.args →
      t.Occurs (some v) → GivenBy S x v
  | head {v : Var} : x ∈ C.guards → v ∈ C.headVars →
      (¬ TS.includesAgent (C.ty v) ∨ C.Creates v ∨
        ∃ I : Imp TS, I.Introductory ∧ C.Augments I ∧ x ∈ I.agents ∧ v ∈ I.agents) → GivenBy S x v
  | comp {l : BLit} {ts : List (Tm (Option Var))} {u : Tm (Option Var)} {v : Var} :
      l ∈ C.body → l.neg = false → l.agent = x → S.computable l.atom.pred →
      S.functional l.atom.pred → l.atom.args = ts ++ [u] →
      (∀ w, u.Occurs (some w) → ¬ TS.includesAgent (C.ty w)) →
      (∀ t ∈ ts, ∀ w, t.Occurs (some w) → GivenBy S x w) → u.Occurs (some v) → GivenBy S x v

/-- "An agent `x` of `C` is an initiator if each other universally quantified variable is given
by `x`."
Difference: none. -/
def Initiator (S : Sig TS) (x : Var) : Prop := x ∈ C.agents ∧ ∀ v ∈ C.vars, v ≠ x → C.GivenBy S x v

/-- (W7) Initiator.
"`C` has an initiator, in `Q` if `Q` is not empty."
Difference: none. -/
def W7 (S : Sig TS) : Prop :=
  ∃ x, C.Initiator S x ∧ (C.guards ≠ [] → x ∈ C.guards)

/-- `v` occurs in a primitive body atom of `u`. -/
def InPrimBodyAtomOf (S : Sig TS) (u v : Var) : Prop :=
  ∃ l, C.PrimBodyAtom S u l ∧ ∃ t ∈ l.atom.args, t.Occurs (some v)

/-- (W8) Agent provenance.
"Agent provenance.  Each agent variable in a head atom is an agent of `C` or occurs in a primitive
body atom."
Difference: reading.  Decision 4. -/
def W8 (S : Sig TS) : Prop :=
  ∀ l ∈ C.head, l.neg = false → ∀ t ∈ l.atom.args, ∀ v, t.Occurs (some v) → TS.includesAgent (C.ty v) →
    v ∈ C.agents ∨ ∃ u, C.InPrimBodyAtomOf S u v

/-- An edge of the graph of `C`.
"The graph of `C` has its agents as vertices, with an edge between `u` and `v` if `v` occurs in a
primitive body atom of `u`."
Difference: representation.  Decision 95. -/
def Edge (S : Sig TS) (u v : Var) : Prop :=
  u ∈ C.agents ∧ v ∈ C.agents ∧ u ≠ v ∧ C.InPrimBodyAtomOf S u v

/-- Two agents of `C` are in one connected component of its graph. -/
def Connected (S : Sig TS) : Var → Var → Prop :=
  Relation.ReflTransGen (fun u v => C.Edge S u v ∨ C.Edge S v u)

/-- (W9) Volition.
"It is connected, or each of its connected components has a guard or an agent that `C` creates."
Difference: representation.  Decision 95. -/
def W9 (S : Sig TS) : Prop :=
  (∀ u ∈ C.agents, ∀ v ∈ C.agents, C.Connected S u v) ∨
  (∀ u ∈ C.agents, ∃ w, C.Connected S u w ∧ (w ∈ C.guards ∨ C.Creates w))

/-- "Well-formed implications."
"An implication `C = H ← B` guarded by `Q` is well-formed if:"
Difference: none. -/
structure WellFormed (S : Sig TS) : Prop where
  form : C.Form
  typed : C.Typed S
  w1 : C.W1 S
  w2 : C.W2
  w3 : C.W3 S
  w4 : C.W4 S
  w5 : C.W5 S
  w6 : C.W6
  w7 : C.W7 S
  w8 : C.W8 S
  w9 : C.W9 S

/-- An implication with the term `σ v` in place of each variable `v`, which is the variable `ρ x` for an
agent `x`. -/
def inst (σ : Var → Tm Var) (ρ : Var → Var) (ty : Var → TS.Ty) : Imp TS where
  head := C.head.map (Lit.inst σ ρ)
  body := C.body.map (Lit.inst σ ρ)
  guards := C.guards.map ρ
  ty := ty
  one := C.one

/-- `σ` has a term in place of each variable of `C`, for the implication `C'`.  The terms are typed, so the
term of a variable `x` over agents is a variable `ρ x` over agents.
"Two variables over agents that have the same term, or terms that are possibly one in `C`, are possibly one."
Difference: reading.  Decision 189. -/
structure Terms (C' : Imp TS) (σ : Var → Tm Var) (ρ : Var → Var) : Prop where
  over : ∀ x ∈ C.vars, TS.overAgents (C.ty x) → σ x = Tm.leaf (ρ x) ∧ TS.overAgents (C'.ty (ρ x))
  one : ∀ x ∈ C.vars, ∀ y ∈ C.vars, TS.overAgents (C.ty x) → TS.overAgents (C.ty y) → x ≠ y →
    ρ x = ρ y ∨ (ρ x, ρ y) ∈ C'.one ∨ (ρ y, ρ x) ∈ C'.one → (x, y) ∈ C.one ∨ (y, x) ∈ C.one

end Imp

/-- The effects, the conditions and the agents of an act, or the head, the body and the guards of an
implication, as sets.  Decision 159. -/
@[ext] structure Parts (α β : Type) where
  head : Set α
  body : Set β
  guards : Set Var

def Parts.map {α β γ δ : Type} (f : α → γ) (g : β → δ) (p : Parts α β) : Parts γ δ :=
  ⟨f '' p.head, g '' p.body, p.guards⟩

/-- The head, the body and the guards of an implication, as sets. -/
def Imp.parts {TS : TypeSystem} (C : Imp TS) : Parts BLit BLit :=
  ⟨{l | l ∈ C.head}, {l | l ∈ C.body}, {x | x ∈ C.guards}⟩

/-- `C` and `D` have the same literals and guards, the same types of the variables of `C`, and the same pairs of variables
possibly one.  They are then one implication, and for this the same head, body and guards suffice (`Imp.parts`, decision
237). -/
def Imp.Same {TS : TypeSystem} (C D : Imp TS) : Prop :=
  ((∀ l, l ∈ C.head ↔ l ∈ D.head) ∧ (∀ l, l ∈ C.body ↔ l ∈ D.body) ∧ ∀ x, x ∈ C.guards ↔ x ∈ D.guards) ∧
    (∀ x ∈ C.vars, C.ty x = D.ty x) ∧ ∀ v, v ∈ C.one ↔ v ∈ D.one

/-- The order of the literals and of the guards does not matter. -/
theorem Imp.Same.parts {TS : TypeSystem} {C D : Imp TS} (h : C.Same D) : C.parts = D.parts :=
  Parts.ext (Set.ext h.1.1) (Set.ext h.1.2.1) (Set.ext h.1.2.2)

theorem Imp.Same.refl {TS : TypeSystem} (C : Imp TS) : C.Same C :=
  ⟨⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, fun _ _ => rfl, fun _ => Iff.rfl⟩

theorem Imp.Introductory.congr {TS : TypeSystem} {C D : Imp TS} (h : C.Introductory) (h1 : ∀ l, l ∈ C.head ↔ l ∈ D.head)
    (h2 : ∀ l, l ∈ C.body ↔ l ∈ D.body) (h3 : ∀ x, x ∈ C.guards ↔ x ∈ D.guards) : D.Introductory := by
  unfold Imp.Introductory Imp.IntroductoryAt Imp.agents at *
  simpa only [h1, h2, h3] using h

theorem Imp.Same.introductory {TS : TypeSystem} {C D : Imp TS} (h : C.Same D) : C.Introductory ↔ D.Introductory :=
  ⟨fun i => i.congr h.1.1 h.1.2.1 h.1.2.2,
    fun i => i.congr (fun l => (h.1.1 l).symm) (fun l => (h.1.2.1 l).symm) fun x => (h.1.2.2 x).symm⟩

/-! ## Contracts -/

/-- A declaration of a predicate, with its origin, the canonical text of a contract.
"With `φ` the name of a predicate and `τᵢ` a type: declaration `D ::= [reflexive | persistent | functional |
counted]` primitive predicate `φ(τ₁, …, τₖ) | [functional]` computable predicate `φ(τ₁, …, τₖ) |` defined
predicate `φ(τ₁, …, τₖ)` with `x:φ(x₁, …, xₖ) ← x:s₁, …, x:sₙ`".  The number of the arguments and their types
are not in Lean.
"Each predicate that it declares, other than `person`, has an origin, a contract that declares a
predicate of the same name."  "The type of argument `i` of `φ` is `τᵢ`."
Difference: representation, widening.  Decisions 10, 110. -/
structure Decl (TS : TypeSystem) where
  pred : Pred
  computable : Bool
  reflexive : Bool
  persistent : Bool
  functional : Bool
  origin : String
  counted : Bool := false
  /-- The clause, of a defined predicate. -/
  clause : Option (Clause TS) := none

/-- An implication of a contract, with its name and its origin.
"It has a name and each of its implications has a name, a name being a string.  Each implication `C`
of `G` has one origin, the name of `G` or of another contract and an implication `C′` that `C` augments, with
the name
of `C′`."
Difference: none. -/
structure NamedImp (TS : TypeSystem) where
  name : String
  imp : Imp TS
  originContract : String
  originName : String
  originImp : Imp TS

/-- A contract: its name, its canonical text (S1), its declarations, its implications, and the
canonical texts of its supercontracts, `G₁, …, Gₖ`.
"A finite set of predicate declarations with a finite set of well-formed implications is a
well-formed contract `G`, a subcontract of well-formed contracts `G₁, …, Gₖ`, `k ≥ 0`, if:" "Each
contract of `𝒢` has a string, its canonical text"
Difference: representation.  Decisions 3, 7. -/
structure Contract (TS : TypeSystem) where
  name : String
  text : String
  decls : List (Decl TS)
  imps : List (NamedImp TS)
  supers : List String

/-- The term of the canonical text `T`, a value of the type contract. -/
def textTm {α : Type} (T : String) : Tm α := Tm.const (Const.text T)

/-- The atom `undertake(T)`. -/
def undertakeAtom {α : Type} (T : String) : Atom (Tm α) := ⟨Pred.undertake, [textTm T]⟩

section ContractSet
variable {TS : TypeSystem}

/-- The declarations of a set of contracts.  `person` is primitive, and `undertake` is "a
persistent primitive predicate that no contract declares".
Difference: reading.  Decision 94. -/
def sig (𝒢 : Set (Contract TS)) : Sig TS where
  primitive φ := φ = Pred.person ∨ φ = Pred.undertake ∨
    ∃ G ∈ 𝒢, ∃ d ∈ G.decls, d.pred = φ ∧ d.computable = false ∧ d.clause = none
  computable φ := ∃ G ∈ 𝒢, ∃ d ∈ G.decls, d.pred = φ ∧ d.computable = true
  reflexive φ := ∃ G ∈ 𝒢, ∃ d ∈ G.decls, d.pred = φ ∧ d.reflexive = true
  persistent φ := φ = Pred.undertake ∨ ∃ G ∈ 𝒢, ∃ d ∈ G.decls, d.pred = φ ∧ d.persistent = true
  functional φ := ∃ G ∈ 𝒢, ∃ d ∈ G.decls, d.pred = φ ∧ d.functional = true
  counted φ := ∃ G ∈ 𝒢, ∃ d ∈ G.decls, d.pred = φ ∧ d.counted = true
  clause φ cl := ∃ G ∈ 𝒢, ∃ d ∈ G.decls, d.pred = φ ∧ d.clause = some cl

namespace Contract
variable (G : Contract TS)

/-- `G` declares the predicate `φ`. -/
def Declares (φ : Pred) : Prop := ∃ d ∈ G.decls, d.pred = φ

/-- `K` is a supercontract of `G` in `𝒢`.
"The contracts that `G` is a subcontract of are its supercontracts"
Difference: representation.  Decision 7. -/
def IsSuper (𝒢 : Set (Contract TS)) (K : Contract TS) : Prop := K ∈ 𝒢 ∧ K.text ∈ G.supers

/-- The predicates of `G`: "those that it declares and those of its supercontracts".
Difference: none. -/
def HasPred (𝒢 : Set (Contract TS)) (φ : Pred) : Prop :=
  G.Declares φ ∨ ∃ K, G.IsSuper 𝒢 K ∧ K.Declares φ

/-- (C1)
"Its implications and the clauses of its declarations are of the predicates that it declares, of the
predicates of `G₁, …, Gₖ` and of `undertake`."  "An atom with the name of one of these predicates is an
atom of that predicate."  "The head of each implication `C` of `G` has only literals of predicates that
`G` declares and of `undertake`, and the head literals of one `C′` that `C` augments."  "Here `C′` is an
implication of a supercontract of `G`, with a term without `_` in place of each universally quantified variable."
Difference: widening, reading.  Decisions 111, 189. -/
def C1 (𝒢 : Set (Contract TS)) : Prop :=
  (∀ n ∈ G.imps, (∀ l ∈ n.imp.head, G.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake) ∧
    (∀ l ∈ n.imp.body, G.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake)) ∧
  (∀ d ∈ G.decls, ∀ cl, d.clause = some cl → ∀ s ∈ cl.body,
    G.HasPred 𝒢 s.pred ∨ s.pred = Pred.undertake) ∧
  (∀ n ∈ G.imps,
    (∀ l ∈ n.imp.head, G.Declares l.atom.pred ∨ l.atom.pred = Pred.undertake) ∨
    ∃ K, G.IsSuper 𝒢 K ∧ ∃ m ∈ K.imps, ∃ σ ρ, m.imp.Terms n.imp σ ρ ∧
      n.imp.Augments (m.imp.inst σ ρ n.imp.ty) ∧
      ∀ l ∈ n.imp.head, G.Declares l.atom.pred ∨ l.atom.pred = Pred.undertake ∨
        l ∈ (m.imp.inst σ ρ n.imp.ty).head)

/-- (C2)
"It declares `person`, a primitive predicate with no arguments, and `k = 0`; or it does not
declare `person`, and `k ≥ 1`."
Difference: reading.  Decision 96. -/
def C2 : Prop :=
  (∀ d ∈ G.decls, d.pred = Pred.person →
    d.computable = false ∧ d.reflexive = false ∧ d.functional = false ∧ d.counted = false ∧
      d.clause = none) ∧
  ((G.Declares Pred.person ∧ G.supers = []) ∨ (¬ G.Declares Pred.person ∧ G.supers ≠ []))

/-- The two implications have origins with the same name of a contract and the same name of an implication.
"The implications of `G` whose origins have the same name of a contract and the same name of an implication are
a named act of `G`."
Difference: none. -/
def _root_.Grassroots.Calculus.NamedImp.SameAct (n m : NamedImp TS) : Prop :=
  n.originContract = m.originContract ∧ n.originName = m.originName

/-- What C3 requires of two implications of one named act.
"They have the same agents and the same pairs, and create the same agents.  Each universally quantified
variable of one of their heads is in each of these implications, with one type."
Difference: reading.  Decision 231. -/
structure _root_.Grassroots.Calculus.Imp.OneNamed (C D : Imp TS) : Prop where
  agents : ∀ x ∈ C.agents, x ∈ D.agents ∧ D.ty x = C.ty x
  one : ∀ v ∈ C.one, v ∈ D.one
  creates : ∀ x, C.Creates x → D.Creates x
  head : ∀ x ∈ C.headVars, x ∈ D.vars ∧ D.ty x = C.ty x

/-- (C3)
"The names of the predicates that it declares and of the predicates of `G₁, …, Gₖ` are distinct."  "Each
implication `C` of `G` has one origin, the name of `G` or of another contract and an implication `C′` that `C`
augments, with the name of `C′`."  "In `G` each implication has also a set of pairs of its variables over
agents, each pair possibly one, and `C` has the set of `C′`."  "If `C` or `C′` is introductory, then `C`
is `C′`."  "The implications of `G` whose origins have the same name of a contract and the same name of an
implication are a named act of `G`.  They have the same agents and the same pairs, and create the same agents.
Each universally quantified variable of one of their heads is in each of these implications, with one type."
"Each predicate that it declares, other than `person`, has an origin, a
contract that declares a predicate of the same name."
The last condition is that an implication, its head, its body and its guards, has one origin, and so is of one named act.
Difference: reading.  Decisions 10, 97, 231, 234, 237. -/
def C3 (𝒢 : Set (Contract TS)) : Prop :=
  (∀ n ∈ G.imps, n.imp.Augments n.originImp ∧ ∀ v, v ∈ n.imp.one ↔ v ∈ n.originImp.one) ∧
  (∀ n ∈ G.imps, n.imp.Introductory ∨ n.originImp.Introductory → n.originImp.Same n.imp) ∧
  (∀ n ∈ G.imps, ∀ m ∈ G.imps, n.SameAct m → n.imp.OneNamed m.imp) ∧
  (∀ d ∈ G.decls, d.pred ≠ Pred.person → ∃ K : Contract TS, K.text = d.origin ∧
    ∃ name, K.Declares (Pred.decl K.text name) ∧ ∃ T, d.pred = Pred.decl T name) ∧
  (∀ T T' name, G.HasPred 𝒢 (Pred.decl T name) → G.HasPred 𝒢 (Pred.decl T' name) → T = T') ∧
  (∀ n ∈ G.imps, ∀ m ∈ G.imps, n.imp.parts = m.imp.parts → n.SameAct m)

/-- (C4)
"No head of its implications has a literal of `person`.  A head atom of `undertake`, a persistent
primitive predicate that no contract declares, is `x:undertake(t)` with `t` of the type contract
and `x` neither a guard nor possibly one with a guard, in an implication with guards."
Difference: reading.  Decisions 4, 98. -/
def C4 (𝒢 : Set (Contract TS)) : Prop :=
  ∀ n ∈ G.imps, ∀ l ∈ n.imp.head, l.atom.pred ≠ Pred.person ∧
    (l.neg = false → l.atom.pred = Pred.undertake →
      (∃ t, l.atom.args = [t] ∧
        ((∃ K ∈ 𝒢, t = textTm K.text) ∨ ∃ v, t = Tm.leaf (some v) ∧ TS.contract (n.imp.ty v))) ∧
      (l.agent ∉ n.imp.guards ∧ ∀ y ∈ n.imp.guards, (l.agent, y) ∉ n.imp.one ∧ (y, l.agent) ∉ n.imp.one) ∧
      n.imp.guards ≠ [])

/-- The form of the declarations: a computable predicate is declared neither reflexive nor
persistent; no contract declares `undertake`; (S3) each declared predicate other than `person`
is a pair of the canonical text of the contract and a name; and a contract declares a predicate
once.
"Each predicate that a contract `G` of `𝒢` declares, other than `person`, is a pair of the canonical
text of `G` and the name of the predicate."  "A contract declares the predicates of its declarations."
Difference: narrowing.  Decisions 8, 94. -/
def DeclForm : Prop :=
  (∀ d ∈ G.decls, (d.computable = true →
      d.reflexive = false ∧ d.persistent = false ∧ d.counted = false ∧ d.clause = none) ∧
    (d.clause ≠ none → d.reflexive = false ∧ d.persistent = false ∧ d.functional = false ∧
      d.counted = false) ∧
    (d.counted = true → d.functional = false ∧ d.reflexive = false) ∧
    (d.pred = Pred.person ∨ ∃ name, d.pred = Pred.decl G.text name)) ∧
  ∀ d ∈ G.decls, ∀ d' ∈ G.decls, d.pred = d'.pred → d = d'

/-- "Well-formed contract", in a set of contracts.
"A finite set of predicate declarations with a finite set of well-formed implications is a
well-formed contract `G`, a subcontract of well-formed contracts `G₁, …, Gₖ`, `k ≥ 0`, if:"
Difference: representation.  Decision 7. -/
structure WellFormed (𝒢 : Set (Contract TS)) : Prop where
  imps : ∀ n ∈ G.imps, n.imp.WellFormed (sig 𝒢)
  decls : G.DeclForm
  clauses : ∀ d ∈ G.decls, ∀ cl, d.clause = some cl → cl.WellFormed (sig 𝒢)
  c1 : G.C1 𝒢
  c2 : G.C2
  c3 : G.C3 𝒢
  c4 : G.C4 𝒢

/-- "A well-formed contract is syntactically grassroots if it or one of its supercontracts has an
introductory implication."
Difference: widening.  Decision 99. -/
def SyntacticallyGrassroots (𝒢 : Set (Contract TS)) : Prop :=
  ∃ K ∈ 𝒢, (K = G ∨ K.text ∈ G.supers) ∧ ∃ n ∈ K.imps, n.imp.Introductory

/-- The variable of the implied undertaking. -/
def undertaker : Var := "x"

/-- The head literal `x:undertake(T)`. -/
def undLit (x : Var) (T : String) : HLit := ⟨false, x, undertakeAtom T⟩

/-- "The implied undertaking of a contract `G` of `𝒢`, with canonical text `T`, is the implication"
`x:undertake(T) ← x:person, x:undertake(T₁), …, x:undertake(Tₖ)`, guarded by `x`.
"Here `T₁, …, Tₖ` are the canonical texts of the supercontracts of `G`."
Difference: representation.  Decision 100. -/
def impliedUndertaking : Imp TS where
  head := [undLit undertaker G.text]
  body := Imp.personLit undertaker :: G.supers.map fun T => undLit undertaker T
  guards := [undertaker]
  ty := fun _ => TS.agent

open Classical in
/-- The agents that `C` creates, each an agent of a head literal. -/
noncomputable def _root_.Grassroots.Calculus.Imp.createdList (C : Imp TS) : List Var :=
  (C.head.map (fun l => l.agent)).filter (fun x => decide (C.Creates x))

/-- "The head of an implication of `G` has also `x:undertake(T), x:undertake(T₁), …, x:undertake(Tₖ)`
for each agent `x` that the implication creates."
Difference: representation.  Decision 100. -/
noncomputable def withUndertakings (C : Imp TS) : Imp TS where
  head := C.head ++ C.createdList.flatMap (fun x => (G.text :: G.supers).map (undLit x))
  body := C.body
  guards := C.guards
  ty := C.ty
  one := C.one

/-- "The implications of `G` in `𝒢` are the implied undertaking `C` of `G`, with the name of `G` and `C`
as its origin, and the implications of `G`."  Each is with the undertakings of the agents that it creates.
Difference: representation.  Decision 100. -/
def ImpIn (C : Imp TS) : Prop :=
  C = G.impliedUndertaking ∨ ∃ n ∈ G.imps, C = G.withUndertakings n.imp

/-- The named act of the implication `C` of `G` in `𝒢`, as the set of its implications.
"The implied undertaking is a named act with one implication."
"The implications of `G` whose origins have the same name of a contract and the same name of an implication are
a named act of `G`."
Difference: reading.  Decisions 231, 234. -/
def named (C : Imp TS) : Set (Imp TS) :=
  {D | D = C ∨ ∃ n ∈ G.imps, ∃ m ∈ G.imps, n.SameAct m ∧ C = G.withUndertakings n.imp ∧
    D = G.withUndertakings m.imp}

end Contract

/-- Definition (Set of contracts): `𝒢` is a set of well-formed contracts with S1 to S3.  S3 is in
`Contract.DeclForm`.  The supercontracts of a contract are finitely many, and it is none of
them.
"We consider sets `𝒢` of well-formed contracts such that:" "Each contract of `𝒢` has a string, its
canonical text, and no two have the same canonical text." "`𝒢` has each supercontract of each of
its contracts."  "A subcontract of a subcontract of a contract `G′` is a subcontract of `G′`."
Difference: narrowing.  Decisions 7, 8. -/
structure ContractSet.WellFormed (𝒢 : Set (Contract TS)) : Prop where
  wf : ∀ G ∈ 𝒢, G.WellFormed 𝒢
  /-- (S1) No two contracts have the same canonical text. -/
  s1 : ∀ G ∈ 𝒢, ∀ K ∈ 𝒢, G.text = K.text → G = K
  /-- (S2) `𝒢` has each supercontract of each of its contracts, and a subcontract of a subcontract
  of a contract is a subcontract of that contract. -/
  s2 : ∀ G ∈ 𝒢, ∀ T ∈ G.supers, ∃ K ∈ 𝒢, K.text = T ∧ ∀ T' ∈ K.supers, T' ∈ G.supers
  /-- No contract is a supercontract of itself. -/
  irrefl : ∀ G ∈ 𝒢, G.text ∉ G.supers

end ContractSet

end Grassroots.Calculus
