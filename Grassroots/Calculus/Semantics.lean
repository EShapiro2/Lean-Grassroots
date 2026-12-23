/-
Grassroots Contracts Calculus, Section 3.2, Definition (Operational semantics).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5, sections/01b-contract-object.tex.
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
  /-- "`Π` a countably infinite set of agents, countably many of them persons and countably many
  not." -/
  countable : Countable Ag
  persons_infinite : {p | person p}.Infinite
  others_infinite : {p | ¬ person p}.Infinite
  /-- A ground term is a well-typed value of a type. -/
  hasType : Tm Ag → TS.Ty → Prop
  /-- The values of a variable over agents are the agents. -/
  over_iff : ∀ τ, TS.overAgents τ → ∀ t, hasType t τ ↔ ∃ p, t = Tm.leaf p
  /-- An agent occurs only in a term of a type that includes an agent. -/
  no_agent : ∀ τ, ¬ TS.includesAgent τ → ∀ t, hasType t τ → ∀ p, ¬ t.Occurs p
  /-- "We take each type to have a ground term" (Appendix A). -/
  inhabited : ∀ τ, ∃ t, hasType t τ
  /-- "A computable predicate has an algorithm that determines, for each agent `p` and each of its
  ground atoms, whether the atom is true of `p`." -/
  compTrue : Ag → Atom (Tm Ag) → Prop

variable {TS : TypeSystem} {Ag : Type}

/-- A ground atom.
"A ground term is an agent of `Π`, a constant, or a compound term of ground terms, and an atom of
ground terms is a ground atom."
Difference: representation.  Decision 93. -/
abbrev GAtom (Ag : Type) := Atom (Tm Ag)
/-- A literal of the head of a ground instance.
"Its literals are `p:s` and `¬p:s`, with `p` an agent and `s` an atom"
Difference: representation.  Decision 93. -/
abbrev GLit (Ag : Type) := Lit Ag (Tm Ag)
/-- A literal of the body of a ground instance; its atom "is ground if it has no existentially
quantified variable".
Difference: representation.  Decision 93. -/
abbrev PLit (Ag : Type) := Lit Ag (Tm (Option Ag))

/-- A local state, as a set of ground atoms. -/
abbrev LocalState (Ag : Type) := Set (GAtom Ag)

/-- A configuration.  A configuration over `P` has the empty local state at each agent that is
not in `P`.
"A function `c` from `P` to local states is a configuration over `P`, with `c_p` the local state
of `p ∈ P`."
Difference: representation.  Decision 11. -/
abbrev Config (Ag : Type) := Ag → LocalState Ag

/-- "A finite set of ground primitive atoms with at most one atom `φ(t₁, …, tₖ, v)` of each
functional predicate `φ` for each `t₁, …, tₖ` is a local state."
"and the empty set is the initial local state"
Difference: none. -/
structure IsLocalState (S : Sig) (s : LocalState Ag) : Prop where
  finite : s.Finite
  primitive : ∀ a ∈ s, S.primitive a.pred
  functional : ∀ a ∈ s, ∀ b ∈ s, S.functional a.pred → a.pred = b.pred →
    ∀ ts v w, a.args = ts ++ [v] → b.args = ts ++ [w] → v = w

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

open Classical in
/-- The agent that a ground term is; the values of the agents of an implication are agents. -/
noncomputable def World.agentOf (W : World TS Ag) : Tm Ag → Ag
  | Tm.leaf p => p
  | _ => Classical.choice W.persons_infinite.nonempty.to_subtype |>.1

@[simp] theorem World.agentOf_leaf (W : World TS Ag) (p : Ag) : W.agentOf (Tm.leaf p) = p := rfl

/-- The value of a term of a body: the anonymous variable stays. -/
def bodyVal (g : Var → Tm Ag) : Option Var → Tm (Option Ag)
  | some x => Tm.map some (g x)
  | none => Tm.leaf none

namespace Act
variable (W : World TS Ag) (a : Act TS Ag)

/-- A head literal with the values of the ground instance. -/
noncomputable def headLit (l : HLit) : GLit Ag :=
  ⟨l.neg, W.agentOf (a.val l.agent), ⟨l.atom.pred, l.atom.args.map (Tm.bind a.val)⟩⟩

/-- A body literal with the values of the ground instance. -/
noncomputable def bodyLit (l : BLit) : PLit Ag :=
  ⟨l.neg, W.agentOf (a.val l.agent), ⟨l.atom.pred, l.atom.args.map (Tm.bind (bodyVal a.val))⟩⟩

/-- The head of the ground instance.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values."
Difference: representation.  Decisions 3, 12. -/
noncomputable def head : List (GLit Ag) := a.imp.head.map (a.headLit W)

/-- The body of the ground instance.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values."
Difference: representation.  Decisions 3, 12. -/
noncomputable def body : List (PLit Ag) := a.imp.body.map (a.bodyLit W)

/-- The participants: the agents of the implication, with these values.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values."
Difference: none. -/
def participants : Set Ag := {p | ∃ x ∈ a.imp.agents, W.agentOf (a.val x) = p}

/-- The guards.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values."
Difference: none. -/
def guards : Set Ag := {p | ∃ x ∈ a.imp.guards, W.agentOf (a.val x) = p}

/-- The agents that the ground instance creates.
"Its head, its body, its guards, its participants and the agents it creates are the head, the
body, the guards, the agents and the agents created by `C`, with these values."
Difference: none. -/
def created : Set Ag := {p | ∃ x, a.imp.Creates x ∧ W.agentOf (a.val x) = p}

/-- "A ground instance `g` of an implication `C` has a well-typed value … for each universally
quantified variable of `C`."
Difference: representation.  Decision 12. -/
def WellTyped : Prop := ∀ x, W.hasType (a.val x) (a.imp.ty x)

/-- "It is proper if no two variables over agents have the same value."
Difference: reading.  Decision 102. -/
def Proper : Prop :=
  ∀ x ∈ a.imp.vars, ∀ y ∈ a.imp.vars, TS.overAgents (a.imp.ty x) → TS.overAgents (a.imp.ty y) →
    x ≠ y → a.val x ≠ a.val y

/-- "A proper ground instance of an implication of `G` in `𝒢`, taken with `G`, is an act of
`G`."
Difference: none. -/
structure IsAct (𝒢 : Set (Contract TS)) : Prop where
  mem : a.contract ∈ 𝒢
  impIn : a.contract.ImpIn a.imp
  wellTyped : a.WellTyped W
  proper : a.Proper

end Act

/-! ## Truth -/

section Truth
variable (W : World TS Ag) (S : Sig)

/-- "The model of an agent `p` in a configuration `c` is `c_p` with the atom `φ(p)` for each
reflexive predicate `φ`, and with `person` if `p` is a person."
Difference: none. -/
def model (c : Config Ag) (p : Ag) : Set (GAtom Ag) :=
  {a | a ∈ c p ∨ (S.reflexive a.pred ∧ a.args = [Tm.leaf p]) ∨
    (W.person p ∧ a.pred = Pred.person ∧ a.args = [])}

/-- A ground atom is an instance of an atom with the anonymous variable.
"A primitive atom is true in a model if it has an instance in the model."
Difference: reading.  Decision 103. -/
def Atom.IsInstance (pat : Atom (Tm (Option Ag))) (a : GAtom Ag) : Prop :=
  pat.pred = a.pred ∧ List.Forall₂ Tm.IsInstance pat.args a.args

/-- "An atom is true at `p` in `c` if it is primitive and true in the model of `p` in `c`, or
computable and true of `p`."  "A primitive atom is true in a model if it has an instance in the
model."
Difference: reading.  Decision 103. -/
def TrueAt (c : Config Ag) (p : Ag) (s : Atom (Tm (Option Ag))) : Prop :=
  (S.primitive s.pred ∧ ∃ a ∈ model W S c p, Atom.IsInstance s a) ∨
  (S.computable s.pred ∧ ∃ a : GAtom Ag, a.pred = s.pred ∧ s.args = a.args.map (Tm.map some) ∧
    W.compTrue p a)

/-- "`c ⊨ b`, and `b` holds in `c`."
"`c ⊨ b`, and `b` holds in `c`, if `s` is true at `p` in `c` for each `p:s ∈ b`, and is not for
each `¬p:s ∈ b`."
Difference: none. -/
def Holds (c : Config Ag) (b : List (PLit Ag)) : Prop :=
  ∀ l ∈ b, (l.neg = false → TrueAt W S c l.agent l.atom) ∧
    (l.neg = true → ¬ TrueAt W S c l.agent l.atom)

end Truth

/-- "A literal `p:s` of `h` changes `c` if `s ∉ c_p`, and a literal `¬p:s` of `h` changes `c` if
`s ∈ c_p`."
Difference: none. -/
def Changes (c : Config Ag) (l : GLit Ag) : Prop :=
  (l.neg = false → l.atom ∉ c l.agent) ∧ (l.neg = true → l.atom ∈ c l.agent)

/-- `c ⊕ h`: "the local state of each `p` is `c_p` with `s` added for each `p:s ∈ h` and `s`
removed for each `¬p:s ∈ h`."
"If `b` holds in `c` and each literal of `h` changes `c`, then `c ⊕ h` is the configuration over
`P` that `h` produces from `c`."
"Let `h` and `b` be the head and the body of a ground instance with participants in `P`, and `c` a
configuration over `P`."
Difference: widening.  Decision 104. -/
def produce (c : Config Ag) (h : List (GLit Ag)) : Config Ag :=
  fun p => {s | (s ∈ c p ∧ (⟨true, p, s⟩ : GLit Ag) ∉ h) ∨ (⟨false, p, s⟩ : GLit Ag) ∈ h}

/-! ## Undertaking -/

/-- "An agent `p` has undertaken a contract … with canonical text `T`, in `c` if `c_p` has
`undertake(T)`."
Difference: none. -/
def Undertaken (c : Config Ag) (p : Ag) (T : String) : Prop := undertakeAtom T ∈ c p

/-- The act has `p:undertake(T)` in its head.
"It undertakes the terms of `G` by an act with `p:undertake(T)` in its head."
Difference: none. -/
def Act.Undertakes (W : World TS Ag) (a : Act TS Ag) (p : Ag) (T : String) : Prop :=
  (⟨false, p, undertakeAtom T⟩ : GLit Ag) ∈ a.head W

/-- "An act of `G` is ready in `c`."
"An act of `G` is ready in `c` if:" "Its body holds in `c`, and each literal of its head changes
`c`." "Each of its participants has undertaken `G` in `c`, or undertakes its terms by the act."
"Each agent that it creates is not a person, and has the empty local state in `c`." "For each atom
`p:undertake(T′)` of its head, with `T′` the canonical text of a contract `G′` of `𝒢`, `p` has
undertaken the supercontracts of `G′` in `c` or undertakes their terms by the act.  If `p` neither
guards the act nor is created by it, then `p` is not a person and has undertaken `G` in `c`."
Difference: widening.  Decision 113. -/
structure Ready (W : World TS Ag) (𝒢 : Set (Contract TS)) (c : Config Ag) (a : Act TS Ag) :
    Prop where
  /-- (R1) -/
  body : Holds W (sig 𝒢) c (a.body W)
  changes : ∀ l ∈ a.head W, Changes c l
  /-- (R2) -/
  r2 : ∀ p ∈ a.participants W, Undertaken c p a.contract.text ∨ a.Undertakes W p a.contract.text
  /-- (R3) -/
  r3 : ∀ p ∈ a.created W, ¬ W.person p ∧ c p = ∅
  /-- (R4) -/
  r4 : ∀ p T, a.Undertakes W p T → ∀ K ∈ 𝒢, K.text = T →
    (∀ T' ∈ K.supers, Undertaken c p T' ∨ a.Undertakes W p T') ∧
    (p ∉ a.guards W → p ∉ a.created W → ¬ W.person p ∧ Undertaken c p a.contract.text)

/-! ## Volitions and states -/

/-- "The pair `⟨A ⊢ h⟩` is the volition of an act with participants `A` and head `h`."
Difference: representation.  Decision 3. -/
@[ext] structure Volition (Ag : Type) where
  parts : Set Ag
  head : Set (GLit Ag)

/-- The volition of an act. -/
def Act.volition (W : World TS Ag) (a : Act TS Ag) : Volition Ag :=
  ⟨a.participants W, {l | l ∈ a.head W}⟩

/-- A volition is the volition of an act.
"The pair `⟨A ⊢ h⟩` is the volition of an act with participants `A` and head `h`."
Difference: reading.  Decision 13. -/
def IsVolition (W : World TS Ag) (𝒢 : Set (Contract TS)) (i : Volition Ag) : Prop :=
  ∃ a : Act TS Ag, a.IsAct W 𝒢 ∧ a.volition W = i

/-- "It is a volition over `P` if `A ⊆ P` and the atoms of `h` have only agents of `P`."
Difference: none. -/
def Volition.Over (i : Volition Ag) (P : Set Ag) : Prop :=
  i.parts ⊆ P ∧ ∀ l ∈ i.head, ∀ t ∈ l.atom.args, ∀ q, t.Occurs q → q ∈ P

/-- A configuration with the wills.
"The volitions of `W_p = {i : (p, i) ∈ W}` are willed for `p`."
Difference: representation.  Decision 11. -/
@[ext] structure State (Ag : Type) where
  conf : Config Ag
  wills : Set (Ag × Volition Ag)

/-- "A configuration `c` over `P` with `W` is a state `(c, W)` of `𝒢` over `P`."
"Let `W` be a finite set of pairs `(p, i)` of a person `p ∈ P` and a volition `i = ⟨A ⊢ h⟩` over
`P` with `p ∈ A`."
Difference: reading.  Decisions 11, 13. -/
structure State.IsOver (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (s : State Ag) :
    Prop where
  local_ : ∀ p, IsLocalState (sig 𝒢) (s.conf p)
  outside : ∀ p, p ∉ P → s.conf p = ∅
  finite : s.wills.Finite
  wills : ∀ x ∈ s.wills, x.1 ∈ P ∧ W.person x.1 ∧ IsVolition W 𝒢 x.2 ∧ x.2.Over P ∧ x.1 ∈ x.2.parts

/-- "In the initial state of `𝒢` over `P` each local state is empty and `W` is empty."
Difference: representation.  Decision 11. -/
def State.initial : State Ag := ⟨fun _ => ∅, ∅⟩

/-! ## Transitions -/

/-- The label of a transition.
"The transition by Act takes the act, and transitions that take different acts are different."
Difference: representation.  Decision 104. -/
inductive Label (TS : TypeSystem) (Ag : Type)
  | will (p : Ag) (i : Volition Ag)
  | unwill (p : Ag) (i : Volition Ag)
  | act (a : Act TS Ag)

section Transitions
variable (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag)

/-- "An act may be taken in a state if the premises of Act hold of it."
Difference: none. -/
structure MayBeTaken (s : State Ag) (a : Act TS Ag) : Prop where
  isAct : a.IsAct W 𝒢
  parts : a.participants W ⊆ P
  ready : Ready W 𝒢 s.conf a
  willed : ∀ q ∈ a.guards W, (q, a.volition W) ∈ s.wills

/-- "A transition of `𝒢` over `P` … by one of three rules": Will, Unwill and Act.
"A transition of `𝒢` over `P` is between two states of `𝒢` over `P`, by one of three rules, with
its label on the arrow:"
Difference: widening.  Decisions 13, 104. -/
inductive Step : State Ag → Label TS Ag → State Ag → Prop
  | will {c : Config Ag} {w : Set (Ag × Volition Ag)} {p : Ag} {i : Volition Ag} :
      IsVolition W 𝒢 i → i.Over P → p ∈ i.parts → W.person p → (p, i) ∉ w →
      Step ⟨c, w⟩ (.will p i) ⟨c, insert (p, i) w⟩
  | unwill {c : Config Ag} {w : Set (Ag × Volition Ag)} {p : Ag} {i : Volition Ag} :
      (p, i) ∈ w → Step ⟨c, w⟩ (.unwill p i) ⟨c, w \ {(p, i)}⟩
  | act {s : State Ag} {a : Act TS Ag} : MayBeTaken W 𝒢 P s a →
      Step s (.act a) ⟨produce s.conf (a.head W), {x ∈ s.wills | x.2 ≠ a.volition W}⟩

/-- "A volition is enabled in a state if an act with that volition may be taken in it."
Difference: none. -/
def Enabled (s : State Ag) (i : Volition Ag) : Prop :=
  ∃ a : Act TS Ag, a.volition W = i ∧ MayBeTaken W 𝒢 P s a

/-- "A finite or infinite sequence of transitions of `𝒢` over `P` from the initial state of `𝒢`
over `P` is a run of `𝒢` over `P`."  A finite run is here the sequence that repeats its last
state, with no label from there on.
Difference: representation, widening.  Decisions 14, 15. -/
structure Run where
  state : ℕ → State Ag
  label : ℕ → Option (Label TS Ag)
  init : state 0 = State.initial
  step : ∀ n l, label n = some l → Step W 𝒢 P (state n) l (state (n + 1))
  stop : ∀ n, label n = none → state (n + 1) = state n ∧ label (n + 1) = none

variable {W 𝒢 P}

/-- The run is finite. -/
def Run.Finite (r : Run W 𝒢 P) : Prop := ∃ n, r.label n = none

/-- The run takes the act `a` in its transition `n`. -/
def Run.Takes (r : Run W 𝒢 P) (n : ℕ) (a : Act TS Ag) : Prop := r.label n = some (.act a)

/-- "A run is correct if it has no suffix in every state of which some volition is enabled and in
which no act with that volition is taken; the last state of a finite run is a suffix of it."
Difference: representation.  Decision 14. -/
def Run.Correct (r : Run W 𝒢 P) : Prop :=
  ¬ ∃ i n, (∀ m, n ≤ m → Enabled W 𝒢 P (r.state m) i) ∧
    (∀ m, n ≤ m → ∀ a, r.Takes m a → a.volition W ≠ i)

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
  /-- "If the predicate is functional, at most one of its ground atoms `φ(t₁, …, tₖ, v)` is true
  of `p` for each `t₁, …, tₖ`." -/
  comp_functional : ∀ p (a b : GAtom Ag), (sig 𝒢).computable a.pred → (sig 𝒢).functional a.pred →
    a.pred = b.pred → W.compTrue p a → W.compTrue p b →
    ∀ ts v w, a.args = ts ++ [v] → b.args = ts ++ [w] → v = w

end Grassroots.Calculus
