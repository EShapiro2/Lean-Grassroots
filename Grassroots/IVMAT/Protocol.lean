/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 3 (Communicating Agents):
volition-guarded two-phase commit, the mapping of Figure 1.
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi.tex.
-/
import Grassroots.IVMAT.Contracts

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- "The pair `(p, k)` is the name of request `k` by `p`.  The triple `(p, k, a)` is the name of attempt `a` of that
request if `a ≥ 1`, and `(p, k, 0)` is the name of its first answers."
Difference: none. -/
@[ext] structure Att (Ag : Type) where
  by_ : Ag
  num : ℕ
  try_ : ℕ

/-- Definition (Messages).  An act `g` is an act with one of its ground instances.
Difference: none. -/
inductive Msg (Ag A : Type)
  | req (p : Ag) (k : ℕ) (g : A)
  | cancel (p : Ag) (k : ℕ) (g : A)
  | att (e : Att Ag) (g : A)
  | abort (e : Att Ag)
  | retry (e : Att Ag)
  | commit (e : Att Ag) (g : A)
  | ready (e : Att Ag) (x : Ag)
  | yes (e : Att Ag) (x : Ag)
  | no (e : Att Ag) (x : Ag)

/-- The atoms of `M(𝒢)`: the renamed atoms of the contracts of `𝒢`, the undertaking of `M(𝒢)`, and the atoms of
Definitions (Atoms of the Protocol) and (Atoms of a Request).  The volition of `asked(k, a, g, i)` is that of `g`, so
`asked` has no `i` here.  The `b` of `busy(e, g, b)` is a volition or `none`.
Difference: representation.  Decision 235. -/
inductive PAtom (Ag Atom Vol A : Type)
  | app (a : Atom)
  /-- `undertake(T)` for the canonical text `T` of `M(𝒢)` -/
  | joined
  | willing (i : Vol)
  | met (y : Ag)
  | started (z : Ag)
  | maker (y : Ag)
  | recd (μ : Msg Ag A)
  | send (μ : Msg Ag A) (y : Ag)
  | count (k : ℕ)
  | asked (k a : ℕ) (g : A)
  | sent (e : Att Ag) (y : Ag)
  | waits (e : Att Ag) (y : Ag)
  | tick (n : ℕ)
  | line (e : Att Ag) (g : A) (n : ℕ)
  | busy (e : Att Ag) (g : A) (b : Option Vol)
  | voted (e : Att Ag) (g : A)
  | again (e : Att Ag) (g : A)

abbrev PLoc (Ag Atom Vol A : Type) := Set (PAtom Ag Atom Vol A)

/-- The atoms of the contracts of `𝒢` in a local state of `M(𝒢)`. -/
def PLoc.app (s : PLoc Ag Atom Vol A) : Set Atom := {a | PAtom.app a ∈ s}

/-- The implications of `M(𝒢)` that have one agent, by their rules. -/
inductive Rule (Ag Vol A : Type)
  | willing (i : Vol)
  | withdraw (i : Vol)
  | ask (g : A)
  | consent (e : Att Ag) (g : A)
  | cancel (k : ℕ) (g : A)
  | giveUp (k : ℕ) (g : A)
  | attempt (k : ℕ) (g : A)
  | lineUp (e : Att Ag)
  | voteYes (e : Att Ag) (g : A)
  | voteNo (e : Att Ag)
  | commit (e : Att Ag) (g : A)
  | abort (e : Att Ag) (g : A)
  | closeCommit (e : Att Ag) (g : A)
  | closeAbort (e : Att Ag)
  | closeRetry (e : Att Ag)
  | closeCancel (p : Ag) (k : ℕ)
  | clear (μ : Msg Ag A)

section
variable [LinearOrder Ag] (S : Sys Ag Atom Vol A)

/-- "Each initiator of `C` that guards `C` is a proposer of its acts" and "If `C` has no guard, one initiator that is a
voter is the proposer." -/
def IsProposer (g : A) (p : Ag) : Prop :=
  p ∈ S.guards g ∧ p ∈ S.initiators g ∨ S.guards g = ∅ ∧ p = S.proposer g

/-- "`x` is present is `x:person` or `x:undertook(_)`". -/
def Present (x : Ag) (s : PLoc Ag Atom Vol A) : Prop :=
  S.person x ∨ ∃ a, S.undertaking a ∧ .app a ∈ s

/-- `B°_x` -/
def Knows (g : A) (x : Ag) (s : PLoc Ag Atom Vol A) : Prop :=
  S.condOther g x s.app ∧ ∀ z ∈ S.unnamed g x, .met z ∈ s

/-- "`x` is ready is `B_x` and, if `x` is a guard of `C`, `x:willing(i)` or `x:busy(_, _, i)`".  "`x` is not ready" is its
negation: it has one implication for the complement of each literal of `B_x`, and one for the two literals of the will. -/
def IsReady (g : A) (x : Ag) (s : PLoc Ag Atom Vol A) : Prop :=
  S.cond g x s.app ∧ (x ∈ S.guards g → .willing (S.vol g) ∈ s ∨ ∃ e g', .busy e g' (some (S.vol g)) ∈ s)

/-- "In an atom `x:busy(e, g, b)`, `b` is `i` if `x` is a guard of `g` other than `p`, and is the constant `none`
otherwise." -/
noncomputable def bindOf (g : A) (x : Ag) (e : Att Ag) : Option Vol :=
  open Classical in if x ∈ S.guards g ∧ x ≠ e.by_ then some (S.vol g) else none

/-- "`e` is first at `x`, in an implication with `x:line(e, g, m)`, is `¬x:ahead(_, m, g)`": no attempt of an act that
conflicts with `g` at `x` has an earlier place. -/
def IsFirst (g : A) (x : Ag) (s : PLoc Ag Atom Vol A) (m : ℕ) : Prop :=
  ∀ e' g' m', .line e' g' m' ∈ s → m' < m → ¬ S.conflict g' g x

/-- It has no request of its own of an act with the volition `i`. -/
def NoReq (i : Vol) (s : PLoc Ag Atom Vol A) : Prop := ∀ k a g, .asked k a g ∈ s → S.vol g ≠ i

/-- `x_1`, for the voters `x_1, …, x_n` of `g` in the order of their public keys. -/
def FirstVoter (g : A) (y : Ag) : Prop := y ∈ S.voters g ∧ ∀ z ∈ S.voters g, y ≤ z

/-- `y` is `x_j` and `z` is `x_{j+1}`. -/
def NextVoter (g : A) (y z : Ag) : Prop := z ∈ S.voters g ∧ y < z ∧ ∀ u ∈ S.voters g, y < u → z ≤ u

/-- "An atom `x:send(μ, x)` in a head stands for `x:rec(μ)`." -/
def sendTo (x : Ag) (μ : Msg Ag A) (y : Ag) : PAtom Ag Atom Vol A := if y = x then .recd μ else .send μ y

/-- "`p` clears `e`" -/
def clears (e : Att Ag) : PLoc Ag Atom Vol A :=
  {b | (∃ y, b = .sent e y ∨ b = .waits e y ∨ b = .recd (.yes e y) ∨ b = .recd (.no e y) ∨
      ∃ a, b = .recd (.ready ⟨e.by_, e.num, a⟩ y)) ∨
    ∃ g, b = .recd (.att e g) ∨ (∃ m, b = .line e g m) ∨ ∃ v, b = .busy e g v}

/-- The message `μ` to each other guard of `g`. -/
def toGuards (g : A) (x : Ag) (μ : Msg Ag A) : PLoc Ag Atom Vol A :=
  {b | ∃ y ∈ S.guards g, y ≠ x ∧ b = .send μ y}

/-- "with the attempt at `x_j`": `p` sent `e` to `x_j`, and not to `x_{j+1}`. -/
def IsAt (g : A) (s : PLoc Ag Atom Vol A) (e : Att Ag) (y : Ag) : Prop :=
  y ∈ S.voters g ∧ .sent e y ∈ s ∧ ∀ z, NextVoter S g y z → .sent e z ∉ s

/-- The head of Cancel with the attempt at `x_j`, and of the giving up. -/
def cancelHead (g : A) (x : Ag) (k a : ℕ) (y : Ag) : PLoc Ag Atom Vol A :=
  toGuards S g x (.cancel x k g) ∪ {b | ∃ z ∈ S.voters g, z ≠ x ∧ z ≤ y ∧ b = .send (.abort ⟨x, k, a⟩) z}

/-- The test of the vote no.  In 32623e3 the voter is not ready.  The text on the vote that waits for Udi's yes takes
the test out, and then this definition goes. -/
def VoteNoTest (g : A) (x : Ag) (s : PLoc Ag Atom Vol A) : Prop := ¬ IsReady S g x s

/-- `Fires S x s l D N`: an implication of the rule `l` has a ground instance whose one agent is
`x`, whose body holds in the local state `s` of `x`, and whose head removes `D` and adds `N`.  The
implications are those of Figure 1 and of the paragraphs More implications and An act that creates an agent.
Difference: representation.  Decision 235. -/
inductive Fires (x : Ag) (s : PLoc Ag Atom Vol A) :
    Rule Ag Vol A → PLoc Ag Atom Vol A → PLoc Ag Atom Vol A → Prop
  /-- Willing, its first implication; not of an act that creates an agent. -/
  | willing {g} : x ∈ S.guards g → S.created g = ∅ → Knows S g x s → Present S x s → NoReq S (S.vol g) s →
      Fires x s (.willing (S.vol g)) ∅ {.willing (S.vol g)}
  | willingReq {g p k} : x ∈ S.guards g → .recd (.req p k g) ∈ s → Present S x s → NoReq S (S.vol g) s →
      Fires x s (.willing (S.vol g)) ∅ {.willing (S.vol g)}
  /-- "A guard who withdraws may will the act again", if it started the agents that the act creates. -/
  | willingAgain {g} : x ∈ S.guards g → S.created g ≠ ∅ → x = S.starter g → Knows S g x s →
      (∀ z ∈ S.created g, .started z ∈ s) → Present S x s → NoReq S (S.vol g) s →
      Fires x s (.willing (S.vol g)) ∅ {.willing (S.vol g)}
  | withdraw {g} : x ∈ S.guards g → .willing (S.vol g) ∈ s →
      Fires x s (.withdraw (S.vol g)) {.willing (S.vol g)} ∅
  /-- Ask.  An agent with no atom of `count` has the number `0`. -/
  | ask {g k} : IsProposer S g x → S.firstTerm g → (.count k ∈ s ∨ k = 0 ∧ ∀ k', .count k' ∉ s) → IsReady S g x s →
      (∀ k a, .asked k a g ∉ s) → (∀ p k, .recd (.req p k g) ∉ s) →
      Fires x s (.ask g) {.count k} ({.asked (k + 1) 0 g, .count (k + 1)} ∪ toGuards S g x (.req x (k + 1) g))
  | consent {g p k} : x ∈ S.guards g → x ≠ p → .recd (.req p k g) ∈ s → IsReady S g x s →
      .recd (.ready ⟨p, k, 0⟩ x) ∉ s →
      Fires x s (.consent ⟨p, k, 0⟩ g) ∅ {.recd (.ready ⟨p, k, 0⟩ x), .send (.ready ⟨p, k, 0⟩ x) p}
  | consentAgain {g e} : x ∈ S.voters g → x ≠ e.by_ → .again e g ∈ s → IsReady S g x s →
      Fires x s (.consent e g) {.again e g} {.send (.ready e x) e.by_}
  /-- Cancel, with no attempt. -/
  | cancel {g k a} : .asked k a g ∈ s → ¬ IsReady S g x s → (∀ y, .sent ⟨x, k, a⟩ y ∉ s) →
      (∀ y, .waits ⟨x, k, a⟩ y ∉ s) →
      Fires x s (.cancel k g) ({.asked k a g} ∪ clears ⟨x, k, a⟩) (toGuards S g x (.cancel x k g))
  /-- Cancel, while it waits for `x_j`. -/
  | cancelWaits {g k a y} : .asked k a g ∈ s → ¬ IsReady S g x s → (∀ y, .sent ⟨x, k, a⟩ y ∉ s) →
      y ∈ S.voters g → y ≠ x → .waits ⟨x, k, a⟩ y ∈ s →
      Fires x s (.cancel k g) ({.asked k a g} ∪ clears ⟨x, k, a⟩)
        (toGuards S g x (.cancel x k g) ∪ {.send (.cancel x k g) y})
  /-- Cancel, with the attempt at `x_j`. -/
  | cancelAt {g k a y} : .asked k a g ∈ s → ¬ IsReady S g x s → IsAt S g s ⟨x, k, a⟩ y →
      Fires x s (.cancel k g) ({.asked k a g} ∪ clears ⟨x, k, a⟩) (cancelHead S g x k a y)
  /-- "Cancel with the attempt at `x_j` is there also with no test that `p` is not ready." -/
  | giveUp {g k a y} : .asked k a g ∈ s → IsAt S g s ⟨x, k, a⟩ y →
      Fires x s (.giveUp k g) ({.asked k a g} ∪ clears ⟨x, k, a⟩) (cancelHead S g x k a y)
  /-- Attempt, the first. -/
  | attempt {g k y} : .asked k 0 g ∈ s → IsReady S g x s →
      (∀ z ∈ S.guards g, z ≠ x → .recd (.ready ⟨x, k, 0⟩ z) ∈ s) → FirstVoter S g y →
      Fires x s (.attempt k g) ({.asked k 0 g} ∪ {b | ∃ z ∈ S.guards g, z ≠ x ∧ b = .recd (.ready ⟨x, k, 0⟩ z)})
        {.asked k 1 g, .sent ⟨x, k, 1⟩ y, sendTo x (.att ⟨x, k, 1⟩ g) y}
  /-- Attempt, the next, after a vote no of `x_j`. -/
  | attemptNext {g k a y z} : .asked k a g ∈ s → IsReady S g x s → z ∈ S.voters g → .waits ⟨x, k, a⟩ z ∈ s →
      .recd (.ready ⟨x, k, a⟩ z) ∈ s → FirstVoter S g y →
      Fires x s (.attempt k g) {.asked k a g, .waits ⟨x, k, a⟩ z, .recd (.ready ⟨x, k, a⟩ z)}
        {.asked k (a + 1) g, .sent ⟨x, k, a + 1⟩ y, sendTo x (.att ⟨x, k, a + 1⟩ g) y}
  /-- Attempt, to the next voter. -/
  | attemptOn {g k a y z} : .asked k a g ∈ s → IsReady S g x s → y ∈ S.voters g → .sent ⟨x, k, a⟩ y ∈ s →
      .recd (.yes ⟨x, k, a⟩ y) ∈ s → NextVoter S g y z → .sent ⟨x, k, a⟩ z ∉ s →
      Fires x s (.attempt k g) ∅ {.sent ⟨x, k, a⟩ z, sendTo x (.att ⟨x, k, a⟩ g) z}
  /-- Line up.  An agent with no atom of `tick` has the number `0`. -/
  | lineUp {g e m} : x ∈ S.voters g → .recd (.att e g) ∈ s → (.tick m ∈ s ∨ m = 0 ∧ ∀ m', .tick m' ∉ s) →
      Fires x s (.lineUp e) {.recd (.att e g), .tick m} {.line e g m, .tick (m + 1)}
  | voteYes {g e m} : x ∈ S.voters g → .line e g m ∈ s → IsReady S g x s → .busy e g (bindOf S g x e) ∉ s →
      IsFirst S g x s m →
      Fires x s (.voteYes e g) ∅ {.busy e g (bindOf S g x e), sendTo x (.yes e x) e.by_}
  | voteNo {g e m} : x ∈ S.voters g → x ≠ e.by_ → .line e g m ∈ s → VoteNoTest S g x s →
      .busy e g (bindOf S g x e) ∉ s → IsFirst S g x s m →
      Fires x s (.voteNo e) {.line e g m} {.voted e g, .send (.no e x) e.by_}
  /-- Decide, the commit. -/
  | commit {g k a} : .asked k a g ∈ s → (x ∈ S.guards g → .willing (S.vol g) ∈ s) →
      .busy ⟨x, k, a⟩ g (bindOf S g x ⟨x, k, a⟩) ∈ s → (∀ y ∈ S.voters g, .recd (.yes ⟨x, k, a⟩ y) ∈ s) →
      S.condHead g x s.app →
      Fires x s (.commit ⟨x, k, a⟩ g)
        (.app '' S.del g x s.app ∪ {b | x ∈ S.guards g ∧ b = .willing (S.vol g)} ∪ {.asked k a g} ∪ clears ⟨x, k, a⟩)
        (.app '' S.add g x s.app ∪ {b | ∃ y ∈ S.parts g, y ≠ x ∧ b = .send (.commit ⟨x, k, a⟩ g) y})
  /-- Decide, the abort for a vote no of `x_j`. -/
  | abort {g k a y} : .asked k a g ∈ s → y ∈ S.voters g → y ≠ x → .sent ⟨x, k, a⟩ y ∈ s →
      .recd (.no ⟨x, k, a⟩ y) ∈ s →
      Fires x s (.abort ⟨x, k, a⟩ g) (clears ⟨x, k, a⟩)
        ({.waits ⟨x, k, a⟩ y, .send (.retry ⟨x, k, a⟩) y} ∪
          {b | ∃ z ∈ S.voters g, z ≠ x ∧ z < y ∧ b = .send (.abort ⟨x, k, a⟩) z})
  /-- Close, the commit, of a voter.  The atom of `willing` is removed if it is there. -/
  | closeVoter {g e m} : x ∈ S.voters g → x ≠ e.by_ → .recd (.commit e g) ∈ s → .line e g m ∈ s →
      .busy e g (bindOf S g x e) ∈ s → S.condHead g x s.app →
      Fires x s (.closeCommit e g)
        (.app '' S.del g x s.app ∪ {.willing (S.vol g), .line e g m, .busy e g (bindOf S g x e), .recd (.commit e g)} ∪
          {b | (∃ g', b = .recd (.req e.by_ e.num g')) ∨ ∃ a, b = .recd (.ready ⟨e.by_, e.num, a⟩ x)})
        (.app '' S.add g x s.app)
  | closeRecipient {g e} : x ∈ S.parts g → x ∉ S.voters g → .recd (.commit e g) ∈ s →
      Fires x s (.closeCommit e g) (.app '' S.del g x s.app ∪ {.recd (.commit e g)}) (.app '' S.add g x s.app)
  /-- Close, the abort: with the attempt in the record, in line, or after the vote no. -/
  | closeAbort {g e} : x ∈ S.voters g → x ≠ e.by_ → .recd (.abort e) ∈ s →
      (.recd (.att e g) ∈ s ∨ (∃ m, .line e g m ∈ s) ∨ .voted e g ∈ s) →
      Fires x s (.closeAbort e)
        ({.recd (.abort e)} ∪ {b | ∃ g', b = .recd (.att e g') ∨ (∃ m, b = .line e g' m) ∨ (∃ v, b = .busy e g' v) ∨
          b = .voted e g'}) ∅
  /-- Close, the abort with which `x` is asked again. -/
  | closeRetry {g e} : x ∈ S.voters g → x ≠ e.by_ → .recd (.retry e) ∈ s → .voted e g ∈ s →
      Fires x s (.closeRetry e) {.recd (.retry e), .voted e g} {.again e g}
  /-- Close, the cancellation. -/
  | closeCancel {g p k} : x ∈ S.voters g → x ≠ p → .recd (.cancel p k g) ∈ s → (∀ a g', .voted ⟨p, k, a⟩ g' ∉ s) →
      (x ∈ S.guards g → .recd (.req p k g) ∈ s) →
      Fires x s (.closeCancel p k)
        ({.recd (.cancel p k g)} ∪ {b | (∃ g', b = .recd (.req p k g')) ∨
          ∃ a, b = .recd (.ready ⟨p, k, a⟩ x) ∨ ∃ g', b = .again ⟨p, k, a⟩ g'}) ∅
  /-- "A vote on an attempt by an agent `p`, in the record of `p` with no atom `sent` of that attempt, is removed by a
  local implication of `p`." -/
  | clearVote {μ e y} : e.by_ = x → (μ = .yes e y ∨ μ = .no e y) → .recd μ ∈ s → (∀ z, .sent e z ∉ s) →
      Fires x s (.clear μ) {.recd μ} ∅
  /-- "So is an answer to a request of `p` for which `p` does not wait: `p` has no request with its number, or the
  request has a later attempt." -/
  | clearAnswer {e y} : e.by_ = x → .recd (.ready e y) ∈ s →
      ((∀ a g, .asked e.num a g ∉ s) ∨ ∃ a g, .asked e.num a g ∈ s ∧ e.try_ < a) →
      Fires x s (.clear (.ready e y)) {.recd (.ready e y)} ∅

/-- The volitions of the implications of `M(𝒢)` that have a guard. -/
inductive PVol (Ag Vol A : Type)
  | join (x : Ag)
  | willing (x : Ag) (i : Vol)
  /-- Of the Willing by which `y` starts the agents `Z`: `y` is willing `i`, has started each agent
  of `Z`, and is the maker of each, and each undertakes `M(𝒢)`. -/
  | create (y : Ag) (i : Vol) (Z : Set Ag)
  | withdraw (x : Ag) (i : Vol)
  | meet (x y : Ag)

/-- A state of `M(𝒢)` over `P`. -/
@[ext] structure PState (Ag Atom Vol A : Type) where
  conf : Ag → PLoc Ag Atom Vol A
  wills : Set (Ag × PVol Ag Vol A)

def PState.initial : PState Ag Atom Vol A := ⟨fun _ => ∅, ∅⟩

inductive PLabel (Ag Vol A : Type)
  | will (x : Ag) (v : PVol Ag Vol A)
  | unwill (x : Ag) (v : PVol Ag Vol A)
  | join (x : Ag)
  | meet (x y : Ag)
  /-- The Willing that creates the agents of the act `g`. -/
  | create (g : A)
  | communicate (x : Ag) (μ : Msg Ag A) (y : Ag)
  | loc (x : Ag) (l : Rule Ag Vol A)

/-- The volition of the implication of a rule, if the implication has a guard. -/
def Rule.vol (x : Ag) : Rule Ag Vol A → Option (PVol Ag Vol A)
  | .willing i => some (.willing x i)
  | .withdraw i => some (.withdraw x i)
  | _ => none

/-- "`i` a volition over `P` of an act that `p` guards", of the implications of `M(𝒢)` that have a
guard: the implied undertaking, Willing, Withdraw and Meet.
Difference: representation.  Decision 162. -/
inductive PVol.Of (S : Sys Ag Atom Vol A) (x : Ag) : PVol Ag Vol A → Prop
  | join : PVol.Of S x (.join x)
  | willing {g} : x ∈ S.guards g → PVol.Of S x (.willing x (S.vol g))
  | create {g} : x = S.starter g → x ∈ S.guards g → (S.created g).Nonempty →
      PVol.Of S x (.create x (S.vol g) (S.created g))
  | withdraw {g} : x ∈ S.guards g → PVol.Of S x (.withdraw x (S.vol g))
  | meet {y} : x ≠ y → PVol.Of S x (.meet x y)
  | met {y} : x ≠ y → PVol.Of S x (.meet y x)

/-- The transitions of `M(𝒢)` over `P` (Definition Runs of the Protocol): Will, Unwill, and Act by
the implied undertaking of `M(𝒢)`, by Meet, by the Willing that creates agents, by Communicate and by
each implication of one agent.  Each participant has undertaken `M(𝒢)` (R2).
Difference: representation.  Decision 119. -/
inductive PStep : PState Ag Atom Vol A → PLabel Ag Vol A → PState Ag Atom Vol A → Prop
  | will {c w x v} : v.Of S x → (S.person x ∨ S.operated x ∧ (c x).Nonempty) → (x, v) ∉ w →
      PStep ⟨c, w⟩ (.will x v) ⟨c, insert (x, v) w⟩
  | unwill {c w x v} : (x, v) ∈ w → PStep ⟨c, w⟩ (.unwill x v) ⟨c, w \ {(x, v)}⟩
  | join {c w x} : S.person x → (x, .join x) ∈ w →
      PStep ⟨c, w⟩ (.join x) ⟨Function.update c x (insert .joined (c x)), {z ∈ w | z.2 ≠ .join x}⟩
  | meet {c w x y} : S.person x → S.person y → x ≠ y → .joined ∈ c x → .joined ∈ c y →
      (x, .meet x y) ∈ w → (y, .meet x y) ∈ w →
      PStep ⟨c, w⟩ (.meet x y)
        ⟨Function.update c x (insert (.met y) (c x)), {z ∈ w | z.2 ≠ .meet x y}⟩
  | create {c w g x} : x = S.starter g → x ∈ S.guards g → (S.created g).Nonempty →
      Knows S g x (c x) → Present S x (c x) → .joined ∈ c x → x ∉ S.created g →
      (∀ z ∈ S.created g, ¬ S.person z ∧ c z = ∅) → (x, .create x (S.vol g) (S.created g)) ∈ w →
      PStep ⟨c, w⟩ (.create g)
        ⟨fun y => c y ∪ {b | y = x ∧ (b = .willing (S.vol g) ∨ ∃ z ∈ S.created g, b = .started z)} ∪
            {b | y ∈ S.created g ∧ (b = .joined ∨ b = .maker x)}, {z ∈ w | z.2 ≠ .create x (S.vol g) (S.created g)}⟩
  | communicate {c w x μ y} : x ≠ y → .joined ∈ c x → .joined ∈ c y → .send μ y ∈ c x →
      PStep ⟨c, w⟩ (.communicate x μ y)
        ⟨Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)), w⟩
  | loc {c w x l D N} : .joined ∈ c x → Fires S x (c x) l D N →
      (∀ v, l.vol x = some v → (x, v) ∈ w) →
      PStep ⟨c, w⟩ (.loc x l)
        ⟨Function.update c x ((c x \ D) ∪ N), {z ∈ w | some z.2 ≠ l.vol x}⟩

/-- A state of a run of `M(𝒢)` over `P`. -/
inductive PReach : PState Ag Atom Vol A → Prop
  | init : PReach .initial
  | step {s l s'} : PReach s → PStep S s l s' → PReach s'

end

end Grassroots.IVMAT
