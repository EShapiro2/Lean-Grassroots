/-
Grassroots Contracts Calculus, Section 2.1 (Facts and Parametric Acts), and of Section 2.2 the
contract that is its own full text.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5, sections/01a-english.tex.
-/
import Grassroots.Calculus.Syntax

namespace Grassroots.Calculus

/-- "A sequence of words and places whose first place is of an agent is a phrase, as
`x knows y`."  A word is `some w`, and a place is `none`.
Difference: representation.  Decision 44. -/
structure Phrase where
  items : List (Option String)
  deriving DecidableEq

/-- The number of the places of a phrase. -/
def Phrase.places (ph : Phrase) : ℕ := ph.items.count none

/-- "A set of phrases is a vocabulary.  A phrase of a vocabulary may be declared reflexive,
persistent, functional or computable."
Difference: representation.  Decision 44. -/
structure Vocabulary where
  phrases : List Phrase
  reflexive : Phrase → Bool
  persistent : Phrase → Bool
  functional : Phrase → Bool
  computable : Phrase → Bool

/-- "A phrase of the vocabulary with a name in each place is a fact, as `Alice knows Bob`."
"A word with a type is a name", and here a name is a variable, by Section 3.3.  The name in the
first place is of an agent.  With `N = Var`, each other place has a name.  With
`N = Option Var`, "a place of a condition may have 'any' in place of a name", and `none` is
`any`.
Difference: representation.  Decision 44. -/
structure Fact (N : Type) where
  phrase : Phrase
  agent : Var
  rest : List N

/-- The fact has "a name in each place". -/
def Fact.Full {N : Type} (f : Fact N) : Prop := f.rest.length + 1 = f.phrase.places

/-- "An effect is a fact `s` or `no longer s`."
Difference: none. -/
structure Effect where
  noLonger : Bool
  fact : Fact Var

/-- "A condition is a fact `s` or `not s`."
Difference: none. -/
structure Condition where
  neg : Bool
  fact : Fact (Option Var)

/-- A parametric act without its name: "`P` a list of names of agents, who guard it, `E` a list
of effects and `K` a list of conditions", and the type of each name, which "the names line
declares".
Difference: representation.  Decision 45. -/
structure ActBody (TS : TypeSystem) where
  guards : List Var
  effects : List Effect
  conditions : List Condition
  ty : Var → TS.Ty

/-- "A sentence '`N`: `P` may jointly `E`, provided `K`.' is a parametric act, … with `N` its name."
Difference: representation.  Decision 45. -/
structure PAct (TS : TypeSystem) where
  name : String
  body : ActBody TS

/-- An act of a full text, with its name and its origin: "Each act of the full text of `T` has an
origin, a contract and the act as that contract has it."  The contract is by its name, and the
act of the origin is without its name: "The name of a parametric act is a notational
convenience."
Difference: reading.  Decision 46. -/
structure OAct (TS : TypeSystem) where
  name : String
  act : ActBody TS
  originContract : String
  originAct : ActBody TS

/-- "A set of parametric acts, each with an origin, with its vocabulary and the contracts that it
is a subcontract of, is a contract in the grassroots language, and is its own full text."  It has
its name, and the contracts are by their canonical texts.  Its vocabulary is in `Lexicon`.
Difference: representation, reading.  Decisions 46, 48. -/
structure FullText (TS : TypeSystem) where
  name : String
  acts : List (OAct TS)
  subOf : List String

end Grassroots.Calculus
