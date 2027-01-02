/-
Grassroots Contracts Calculus, Section 2.1 (Facts and Parametric Acts), and of Section 2.2 the full
text of a contract.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 081d6300, sections/01a-english.tex.
-/
import Grassroots.Calculus.Syntax

namespace Grassroots.Calculus

/-- "A phrase is a sequence of words and variables.  Its variables are its places, each with a type, the
first over agents."  A word is `inl w`, and the variable that is place `i` is `inr i`, each time that it occurs.
Difference: representation.  Decisions 44, 190. -/
structure Phrase where
  items : List (String ⊕ ℕ)
  deriving DecidableEq

/-- The number of the places of a phrase. -/
def Phrase.places (ph : Phrase) : ℕ := (ph.items.filterMap Sum.getRight?).dedup.length

/-- What is in a place of a fact other than the first.
"It may have 'any' in a place other than the first."  "A name is a word with a type, and a constant is a
number or a word, with a type."
Difference: none. -/
inductive Filler
  | name (v : Var)
  | const (c : Const)
  | any
  deriving DecidableEq

/-- "A fact is a phrase with a name or a constant, of the type of the place, in each of its places."
The first place is over agents, so it has a name.
Difference: representation.  Decision 44. -/
structure Fact where
  phrase : Phrase
  agent : Var
  rest : List Filler

/-- The fact has a filler "in each of its places". -/
def Fact.Full (f : Fact) : Prop := f.rest.length + 1 = f.phrase.places

/-- What declares a phrase `s` defined.  "the phrase `s` is declared defined, with `S` a list of phrases of the vocabulary that are not
defined, with variables or"  "in their places, each with the first place of `s` as its first."  `vars` is the variables of the places of `s`.
Difference: representation.  Decision 44. -/
structure DerivedBy (TS : TypeSystem) where
  vars : List Var
  facts : List Fact
  ty : Var → TS.Ty

/-- "A vocabulary is a finite set of phrases.  A phrase of a vocabulary may be declared reflexive,
persistent, functional, counted, computable or defined.  One place of a functional or counted phrase is its
value, and the value of a counted phrase is a positive integer."
Difference: representation.  Decision 44. -/
structure Vocabulary (TS : TypeSystem) where
  phrases : List Phrase
  reflexive : Phrase → Bool
  persistent : Phrase → Bool
  functional : Phrase → Bool
  counted : Phrase → Bool
  /-- The place that is the value of a functional or counted phrase. -/
  value : Phrase → ℕ
  computable : Phrase → Bool
  derived : Phrase → Option (DerivedBy TS)

/-- "A condition is `s` or 'not `s`', and an effect is `s` or 'no longer `s`', with `s` a fact, without 'any'
in an effect `s`."
Difference: none. -/
structure Effect where
  noLonger : Bool
  fact : Fact

/-- An effect `s` has no `any`. -/
def Effect.Form (e : Effect) : Prop := e.noLonger = false → Filler.any ∉ e.fact.rest

/-- A condition is `s` or 'not `s`'. -/
structure Condition where
  neg : Bool
  fact : Fact

/-- A parametric act without its name: "`P` a list of different names of agents, who guard it, `E` a
nonempty list of effects and `K` a list of conditions", with the type of each name, and the pairs of its
names of agents that are possibly one.
Difference: representation.  Decision 45. -/
structure ActBody (TS : TypeSystem) where
  guards : List Var
  effects : List Effect
  conditions : List Condition
  ty : Var → TS.Ty
  /-- "Two names of agents of an act of `T` are possibly one if the names line declares them so" -/
  one : List (Var × Var) := []

/-- "A sentence '`N`: `P` may jointly `E`, provided `K`.' is a parametric act over a vocabulary if `N`
is a string, its name".
Difference: representation.  Decision 45. -/
structure PAct (TS : TypeSystem) where
  name : String
  body : ActBody TS

/-- An act of a full text, with its origin: "Each act of the full text of `T` has an origin, the name of a
contract and the act as that contract has it."  "The additions of an act are those of its conditions, its
agents and its effects that its origin does not have."  So the act and its origin determine them, and they
are not written.
Difference: reading.  Decision 46. -/
structure OAct (TS : TypeSystem) where
  act : PAct TS
  originContract : String
  originAct : PAct TS

/-- The full text of a contract: its acts, each with its origin, and "The name of `T`, and the full text of
each contract that `T` is a subcontract of."
Difference: representation, reading.  Decisions 46, 48. -/
inductive FullText (TS : TypeSystem) : Type
  | mk (name : String) (acts : List (OAct TS)) (subOf : List (FullText TS))

end Grassroots.Calculus
