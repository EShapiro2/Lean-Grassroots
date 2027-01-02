/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 8 (Compiling the Protocol
into vGLP), and the function `τ` of Section 9.
Source: EShapiro2/IVMAT, commit 32623e3, sections/compilation.tex and
sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.Once

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- A message on the network: a message of the protocol, `hello` or `started`.  The message `declined` changes no atom, and
is read as an own input.  Decision 238. -/
inductive NMsg (Ag A : Type)
  | proto (μ : Msg Ag A)
  | hello
  | started

/-- An answer of the person, or a report of the machine. -/
inductive Ans (Ag Vol A : Type)
  | undertake
  | meet (q : Ag)
  | request (i : Vol)
  | cancel (i : Vol)
  /-- The answers to the approval question of a request.  Where the person consented at an earlier act, the agent goal
  writes the `yes`. -/
  | yes (p : Ag) (k : ℕ) (g : A)
  | no (p : Ag) (k : ℕ) (g : A)
  /-- The answers to the approval question of a `hello`. -/
  | yesHello (q : Ag)
  | noHello (q : Ag)
  | report

/-- What the agent goal reads: an answer, also one that it kept, a message with its sender, or an own input, which
changes no atom. -/
inductive Input (Ag Vol A : Type)
  | ans (a : Ans Ag Vol A)
  | msg (q : Ag) (m : NMsg Ag A)
  | own

/-- An agent goal, with its input that it read and did not dispatch, and with the messages that it
sent and that their agent goals have not read.
Difference: representation.  Decision 163. -/
structure AGoal (Ag Atom Vol A : Type) where
  /-- "the atoms of the agent in `M(𝒢)` other than those of `send`" -/
  st : PLoc Ag Atom Vol A
  /-- "the agents that the agent goal sent `hello` to and received `hello` from" -/
  sent : Set Ag
  got : Set Ag
  /-- The acts that are found by the last reports of the machine: "It is found if the last report shows each such atom that
  its head adds."  "An act with two voters or more is found if the machine of the agent reaches each other voter." -/
  found : Set A
  pend : Option (Input Ag Vol A)
  out : List (NMsg Ag A × Ag)

abbrev CConf (Ag Atom Vol A : Type) := Ag → AGoal Ag Atom Vol A

def CConf.initial : CConf Ag Atom Vol A := fun _ => ⟨∅, ∅, ∅, ∅, none, []⟩

/-- What the dispatch of an answer takes, or that it sends an agent `hello`. -/
inductive Take (Ag Atom Vol A : Type)
  | join
  | loc (l : Rule Ag Vol A) (D N : PLoc Ag Atom Vol A)
  | create (g : A)
  | hello (q : Ag)

section
variable [LinearOrder Ag] (S : Sys Ag Atom Vol A)

/-- The act has two voters or more. -/
def Sys.Shared (g : A) : Prop := ∃ y ∈ S.voters g, ∃ z ∈ S.voters g, y ≠ z

/-- "It takes an act with a guard only at an agent that is a person or is operated." -/
def Sys.Willer (x : Ag) : Prop := S.person x ∨ S.operated x

/-- What the dispatch of an answer may take: "It takes an act only if the act is ready at the
agent, and otherwise drops the answer." -/
inductive MayTake (x : Ag) (s : PLoc Ag Atom Vol A) (sent : Set Ag) :
    Ans Ag Vol A → Take Ag Atom Vol A → Prop
  | undertake : S.person x → MayTake x s sent .undertake .join
  | request {i D N} : S.Willer x → .joined ∈ s → Fires S x s (.willing i) D N →
      MayTake x s sent (.request i) (.loc (.willing i) D N)
  | create {g} : S.Willer x → .joined ∈ s → x = S.starter g → x ∈ S.guards g →
      (S.created g).Nonempty → Knows S g x s → Present S x s →
      MayTake x s sent (.request (S.vol g)) (.create g)
  | cancel {i D N} : S.Willer x → .joined ∈ s → Fires S x s (.withdraw i) D N →
      MayTake x s sent (.cancel i) (.loc (.withdraw i) D N)
  | yes {p k g D N} : S.Willer x → .joined ∈ s → .recd (.req p k g) ∈ s → x ∈ S.guards g →
      Fires S x s (.willing (S.vol g)) D N →
      MayTake x s sent (.yes p k g) (.loc (.willing (S.vol g)) D N)
  /-- "sends `q` `hello` and records `q` as sent to, unless it has sent `q` one" -/
  | meet {q} : S.person x → .joined ∈ s → q ≠ x → q ∉ sent → MayTake x s sent (.meet q) (.hello q)
  | yesHello {q} : S.person x → .joined ∈ s → q ≠ x → q ∉ sent →
      MayTake x s sent (.yesHello q) (.hello q)

/-- The dispatch: "The acts that the dispatch of an input takes are computed from the input and
that agent state" (Lemma Inputs).  It may drop an answer whose act is ready: of an answer `yes` it has also a test on the numbers of the
request, which Lean has not.
Difference: widening.  Decision 238. -/
structure Dispatch where
  /-- The acts of the machine: no guard, one agent, and an atom that a machine finds.  "An act with no guard and with
  two voters or more is of the machine too." -/
  mach : Set A
  shared : ∀ g, S.guards g = ∅ → S.Shared g → g ∈ mach
  take : Ag → PLoc Ag Atom Vol A → Set Ag → Ans Ag Vol A → Option (Take Ag Atom Vol A)
  may : ∀ x s h a t, take x s h a = some t → MayTake S x s h a t

open Classical in
/-- There is a dispatch that takes an act on each answer on which it may take one. -/
theorem Dispatch.exists (mach : Set A) (h : ∀ g, S.guards g = ∅ → S.Shared g → g ∈ mach) : 
    ∃ P : Dispatch S, P.mach = mach ∧ ∀ x s h a, P.take x s h a = none → ∀ t, ¬ MayTake S x s h a t :=
  ⟨{ mach := mach
     shared := h
     take := fun x s h a => if e : ∃ t, MayTake S x s h a t then some e.choose else none
     may := by
       intro x s h a t ht
       by_cases e : ∃ t, MayTake S x s h a t
       · rw [dite_eq_left e] at ht; cases ht; exact e.choose_spec
       · rw [dite_eq_right e] at ht; cases ht }, rfl, by
    intro x s h a ht t hm
    simp [dite_eq_left (⟨t, hm⟩ : ∃ t, MayTake S x s h a t)] at ht⟩

variable {S}

/-- The volition of what the dispatch takes. -/
def Take.vol (S : Sys Ag Atom Vol A) (x : Ag) : Take Ag Atom Vol A → Option (PVol Ag Vol A)
  | .join => some (.join x)
  | .loc l _ _ => l.vol x
  | .create g => some (.create x (S.vol g) (S.created g))
  | .hello _ => none

/-- The volition that an agent wills when its agent goal reads an answer: that of the act that the
dispatch takes, or that of the act of Meet by which the agent adds `met(q)`, where the dispatch sends
`q` `hello`. -/
def Take.wills (S : Sys Ag Atom Vol A) (x : Ag) : Take Ag Atom Vol A → Option (PVol Ag Vol A)
  | .hello q => some (.meet x q)
  | t => t.vol S x

def PAtom.IsSend : PAtom Ag Atom Vol A → Prop
  | .send _ _ => True
  | _ => False

/-- "each message that the head has to send" is sent once. -/
structure Sends (N : PLoc Ag Atom Vol A) (L : List (NMsg Ag A × Ag)) : Prop where
  nodup : L.Nodup
  mem : ∀ m y, (m, y) ∈ L ↔ ∃ μ, m = .proto μ ∧ .send μ y ∈ N

/-- "makes the changes of its head in the agent state" -/
def AGoal.make (a : AGoal Ag Atom Vol A) (D N : PLoc Ag Atom Vol A) (L : List (NMsg Ag A × Ag)) :
    AGoal Ag Atom Vol A :=
  { a with st := (a.st \ D) ∪ {b ∈ N | ¬ b.IsSend}, pend := none, out := a.out ++ L }

/-- The own acts that the agent goal puts up: "It puts up Ask of an act of the machine, and the first and the next attempt
of an act with two voters or more, only if the act is found.  It gives up only an act with an open attempt and with two
voters or more that is not found".  The first and the next attempt are those of an agent that sent its last attempt to no
voter.
Difference: reading.  Decision 238. -/
def PutsUp (P : Dispatch S) (x : Ag) (a : AGoal Ag Atom Vol A) : Rule Ag Vol A → Prop
  | .ask g => g ∈ P.mach → g ∈ a.found
  | .attempt k g => S.Shared g → (∀ n y, .sent ⟨x, k, n⟩ y ∉ a.st) → g ∈ a.found
  | .giveUp _ g => S.Shared g ∧ g ∉ a.found
  | _ => True

/-- The transitions of the compiled program that read an input or take an act, by the agent goal
that takes them, and each other transition (`quiet`).  The label is the transition of `M(𝒢)` that the
proof of Theorem (Compilation) has for it, and `none` where the value of `τ` is kept.
Difference: representation.  Decision 163. -/
inductive CStep (P : Dispatch S) : CConf Ag Atom Vol A → Option (PLabel Ag Vol A) →
    CConf Ag Atom Vol A → Prop
  | quiet {c} : CStep P c none c
  | readAns {c x a} : (c x).pend = none →
      CStep P c (((P.take x (c x).st (c x).sent a).bind (Take.wills S x)).map (.will x))
        (Function.update c x { c x with pend := some (.ans a) })
  | readMsg {c x q m L₁ L₂} : (c x).pend = none → (c q).out = L₁ ++ (m, x) :: L₂ →
      CStep P c (match m with | .proto μ => some (.communicate q μ x) | _ => none)
        (fun y => { c y with
        pend := if y = x then some (.msg q m) else (c y).pend
        out := if y = q then L₁ ++ L₂ else (c y).out })
  | readOwn {c x} : (c x).pend = none →
      CStep P c none (Function.update c x { c x with pend := some .own })
  | ownInput {c x} : (c x).pend = some .own →
      CStep P c none (Function.update c x { c x with pend := none })
  /-- "and otherwise drops the answer".  "One answer it keeps."  A kept answer is read again by `readAns`. -/
  | drop {c x a} : (c x).pend = some (.ans a) → a ≠ .report → P.take x (c x).st (c x).sent a = none →
      CStep P c none (Function.update c x { c x with pend := none })
  /-- "The agent goal keeps the last report." -/
  | report {c x F} : (c x).pend = some (.ans .report) →
      CStep P c none (Function.update c x { c x with pend := none, found := F })
  | join {c x a} : (c x).pend = some (.ans a) → P.take x (c x).st (c x).sent a = some .join →
      CStep P c (some (.join x)) (Function.update c x { c x with pend := none, st := insert .joined (c x).st })
  | loc {c x a l D N} : (c x).pend = some (.ans a) →
      P.take x (c x).st (c x).sent a = some (.loc l D N) →
      CStep P c (some (.loc x l)) (Function.update c x ((c x).make D N []))
  | create {c x a g L} : (c x).pend = some (.ans a) →
      P.take x (c x).st (c x).sent a = some (.create g) →
      L.Nodup → (∀ m y, (m, y) ∈ L ↔ m = .started ∧ y ∈ S.created g) →
      CStep P c (some (.create g)) (Function.update c x { c x with
        pend := none
        st := (c x).st ∪ {b | b = .willing (S.vol g) ∨ ∃ z ∈ S.created g, b = .started z}
        out := (c x).out ++ L })
  | hello {c x a q} : (c x).pend = some (.ans a) →
      P.take x (c x).st (c x).sent a = some (.hello q) →
      CStep P c (some (.will x (.meet q x))) (Function.update c x { c x with
        pend := none, sent := insert q (c x).sent, out := (c x).out ++ [(.hello, q)] })
  | dispProto {c x q μ} : (c x).pend = some (.msg q (.proto μ)) →
      CStep P c none (Function.update c x { c x with
        pend := none, st := insert (.recd μ) (c x).st })
  | dispHello {c x q} : (c x).pend = some (.msg q .hello) →
      CStep P c none (Function.update c x { c x with pend := none, got := insert q (c x).got })
  | dispStarted {c x q} : (c x).pend = some (.msg q .started) →
      CStep P c none (Function.update c x { c x with
        pend := none, st := (c x).st ∪ {b | b = .joined ∨ b = .maker q} })
  /-- An own act of a local implication. -/
  | own {c x l D N L} : (c x).pend = none → .joined ∈ (c x).st → l.vol x = none →
      Fires S x (c x).st l D N → PutsUp P x (c x) l → Sends N L →
      CStep P c (some (.loc x l)) (Function.update c x ((c x).make D N L))
  /-- "An agent that has sent `q` a `hello` and received one from `q`, and has no `met(q)`, may
  take Meet". -/
  | meet {c x q} : (c x).pend = none → q ∈ (c x).sent → q ∈ (c x).got → .met q ∉ (c x).st →
      CStep P c (some (.meet x q)) (Function.update c x { c x with st := insert (.met q) (c x).st })

/-! ## The function `τ` -/

/-- A Willing that creates `z` was taken by the agent goal of `y`, and the agent goal of `z` has not
dispatched its `started`. -/
def Starts (c : CConf Ag Atom Vol A) (y z : Ag) : Prop :=
  (.started, z) ∈ (c y).out ∨ (c z).pend = some (.msg y .started)

/-- Definition (The Function τ: Local States).
Difference: representation.  Decision 163. -/
def tauConf (c : CConf Ag Atom Vol A) : PConf Ag Atom Vol A := fun x =>
  {b | b ∈ (c x).st ∨ (∃ μ y, b = .send μ y ∧ (.proto μ, y) ∈ (c x).out) ∨
    (∃ q μ, (c x).pend = some (.msg q (.proto μ)) ∧ b = .recd μ) ∨
    ∃ y, Starts c y x ∧ (b = .joined ∨ b = .maker y)}

/-- Definition (The Function τ: Wills).
Difference: none. -/
def tauWills (P : Dispatch S) (c : CConf Ag Atom Vol A) : Set (Ag × PVol Ag Vol A) :=
  {w | (∃ a t, (c w.1).pend = some (.ans a) ∧ P.take w.1 (c w.1).st (c w.1).sent a = some t ∧
      t.vol S w.1 = some w.2) ∨
    (∃ q, w.2 = .meet w.1 q ∧ .met q ∉ (c w.1).st ∧ (q ∈ (c w.1).sent ∨
      ∃ a, (c w.1).pend = some (.ans a) ∧ P.take w.1 (c w.1).st (c w.1).sent a = some (.hello q))) ∨
    ∃ q, w.2 = .meet q w.1 ∧ q ∈ (c w.1).sent ∧ .met w.1 ∉ (c q).st}

/-- "The function `τ` has for `c` the state `(c′, W′)` of `M(𝒢)` over `P`." -/
def tau (P : Dispatch S) (c : CConf Ag Atom Vol A) : PState Ag Atom Vol A :=
  ⟨tauConf c, tauWills P c⟩

/-- What the agent goals keep. -/
structure CInv (S : Sys Ag Atom Vol A) (c : CConf Ag Atom Vol A) : Prop where
  no_send : ∀ x μ y, .send μ y ∉ (c x).st
  nodup : ∀ x, (c x).out.Nodup
  out_ne : ∀ x m y, (m, y) ∈ (c x).out → y ≠ x
  hello_out : ∀ x q, (.hello, q) ∈ (c x).out → q ∈ (c x).sent
  hello_pend : ∀ x q, (c x).pend = some (.msg q .hello) → x ∈ (c q).sent
  got : ∀ x q, q ∈ (c x).got → x ∈ (c q).sent
  met : ∀ x q, .met q ∈ (c x).st → q ∈ (c x).sent ∧ x ∈ (c q).sent
  sent : ∀ x q, q ∈ (c x).sent → S.person x ∧ .joined ∈ (c x).st ∧ q ≠ x
  starts : ∀ y z, Starts c y z → .joined ∉ (c z).st ∧ ¬ S.person z
  starts_one : ∀ y y' z, Starts c y z → Starts c y' z → y = y'
  starts_once : ∀ y z, (.started, z) ∈ (c y).out → (c z).pend ≠ some (.msg y .started)

end

end Grassroots.IVMAT
