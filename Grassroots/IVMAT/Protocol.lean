/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 3 (Communicating Agents):
volition-guarded two-phase commit, the mapping of Figure 1.
Source: EShapiro2/IVMAT, commit 48e5add, sections/cvgi.tex.
-/
import Grassroots.IVMAT.Contracts

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- "A triple `r = (p, k, a)` of an agent `p` and numbers `k, a ≥ 1` is the name of attempt `a` of
proposal `k` by `p`."
Difference: none. -/
@[ext] structure Att (Ag : Type) where
  by_ : Ag
  num : ℕ
  try_ : ℕ

/-- "It is older than `(p′, k′, a′)` if `k < k′`, or `k = k′` and the public key of `p` is smaller
than that of `p′`."  The order of `Ag` is that of the public keys.
Difference: none. -/
def Att.Older [LT Ag] (r r' : Att Ag) : Prop :=
  r.num < r'.num ∨ r.num = r'.num ∧ r.by_ < r'.by_

/-- The messages.  An act `g` is the name `N` with the values `t`. -/
inductive Msg (Ag A : Type)
  | att (r : Att Ag) (g : A)
  | yes (r : Att Ag) (g : A) (x : Ag)
  | no (r : Att Ag) (g : A) (x : Ag)
  | unwilling (r : Att Ag) (x : Ag)
  | wound (r : Att Ag) (x : Ag)
  | retract (r : Att Ag) (x : Ag)
  | abort (r : Att Ag)
  | commit (r : Att Ag) (g : A)

/-- The atoms of `𝒢^P`: those of the contracts of `𝒢`, with `undertook(T)` for `undertake(T)`, the
undertaking of `𝒢^P`, and the atoms of the protocol.
Difference: representation.  Decision 118. -/
inductive PAtom (Ag Atom Vol A : Type)
  | app (a : Atom)
  /-- `undertake(T)` for the canonical text `T` of `𝒢^P` -/
  | joined
  | willing (i : Vol)
  | met (y : Ag)
  | started (z : Ag)
  | maker (y : Ag)
  | count (k : ℕ)
  | prop (k a : ℕ) (g : A)
  | recd (μ : Msg Ag A)
  | send (μ : Msg Ag A) (y : Ag)
  | busy (r : Att Ag)
  | voted (r : Att Ag)
  | heard (r : Att Ag) (g : A)
  | refused (g : A) (r : Att Ag) (x : Ag)
  | declined (g : A) (r : Att Ag) (x : Ag)
  /-- "the agent took no transaction since its vote no on `e`, or since it removed the proposal of
  `e` with a refusal" -/
  | unchanged (r : Att Ag)

abbrev PLoc (Ag Atom Vol A : Type) := Set (PAtom Ag Atom Vol A)

/-- The atoms of the contracts of `𝒢` in a local state of `𝒢^P`. -/
def PLoc.app (s : PLoc Ag Atom Vol A) : Set Atom := {a | PAtom.app a ∈ s}

/-- The implications of `𝒢^P` that have one agent, by their rules. -/
inductive Rule (Ag Vol A : Type)
  | willing (i : Vol)
  | withdraw (i : Vol)
  | propose (g : A)
  | attempt (k : ℕ)
  | voteYes (r : Att Ag)
  | voteNo (r : Att Ag)
  | voteUnwilling (r : Att Ag)
  | commit (r : Att Ag) (g : A)
  | abort (r : Att Ag) (g : A)
  | closeCommit (r : Att Ag) (g : A)
  | closeAbort (r : Att Ag)
  | wound (r : Att Ag)
  | drop (k : ℕ)
  | giveUp (r : Att Ag) (g : A)
  | dropGiveUp (k : ℕ) (g : A)
  | retract (r : Att Ag)
  | clear (μ : Msg Ag A)

section
variable [LinearOrder Ag] (S : Sys Ag Atom Vol A)

/-- "`r` is first at `x` if `x` has in its record no older attempt, and has no proposal whose first attempt is
older, of an act that conflicts with that of `r` at `x`." -/
def First (g : A) (x : Ag) (s : PLoc Ag Atom Vol A) (r : Att Ag) : Prop :=
  (∀ (r' : Att Ag) g', .recd (.att r' g') ∈ s → S.conflict g' g x → ¬ r'.Older r) ∧
  (∀ k a g', .prop k a g' ∈ s → S.conflict g' g x → ¬ (⟨x, k, 1⟩ : Att Ag).Older r)

/-- "A voter is free if it agreed to no attempt of an act that conflicts with `g` at it." -/
def Free (g : A) (x : Ag) (s : PLoc Ag Atom Vol A) : Prop :=
  ∀ (r : Att Ag) g', .busy r ∈ s → .recd (.att r g') ∈ s → ¬ S.conflict g' g x

/-- An agent that agreed to no attempt is free. -/
theorem free_of {S : Sys Ag Atom Vol A} {g : A} {x : Ag} {s : PLoc Ag Atom Vol A}
    (h : ∀ r : Att Ag, .busy r ∉ s) : Free S g x s := fun r _ hr => absurd hr (h r)

/-- "`x` is present is `x:person` or `x:undertook(_)`". -/
def Present (x : Ag) (s : PLoc Ag Atom Vol A) : Prop :=
  S.person x ∨ ∃ a, S.undertaking a ∧ .app a ∈ s

/-- `B°_x` -/
def Knows (g : A) (x : Ag) (s : PLoc Ag Atom Vol A) : Prop :=
  S.condOther g x s.app ∧ ∀ z ∈ S.unnamed g x, .met z ∈ s

/-- "Each guard of `C` is a proposer of its acts" and "If `C` has no guard, its proposer is an
initiator of `C`." -/
def IsProposer (g : A) (p : Ag) : Prop :=
  p ∈ S.guards g ∨ S.guards g = ∅ ∧ p = S.proposer g

/-- `Fires S x s l D N`: an implication of the rule `l` has a ground instance whose one agent is
`x`, whose body holds in the local state `s` of `x`, and whose head removes `D` and adds `N`.  The
implications are those of Figure 1 and of the paragraph More implications.
Difference: representation.  Decision 119. -/
inductive Fires (x : Ag) (s : PLoc Ag Atom Vol A) :
    Rule Ag Vol A → PLoc Ag Atom Vol A → PLoc Ag Atom Vol A → Prop
  /-- Willing, its first implication; not of an act that creates an agent. -/
  | willing {g} : x ∈ S.guards g → S.created g = ∅ → Knows S g x s →
      (∀ g' r y, S.vol g' = S.vol g → .declined g' r y ∉ s) → Present S x s →
      Fires x s (.willing (S.vol g)) ∅ {.willing (S.vol g)}
  | willingAtt {g r} : x ∈ S.guards g → .recd (.att r g) ∈ s →
      (∀ g' r y, S.vol g' = S.vol g → .declined g' r y ∉ s) → Present S x s →
      Fires x s (.willing (S.vol g)) ∅ {.willing (S.vol g)}
  | willingHeard {g r} : x ∈ S.guards g → .heard r g ∈ s →
      (∀ g' r y, S.vol g' = S.vol g → .declined g' r y ∉ s) → Present S x s →
      Fires x s (.willing (S.vol g)) ∅ {.willing (S.vol g)}
  /-- The starter of the agents that an act creates is willing the act again. -/
  | willingAgain {g} : x ∈ S.guards g → S.created g ≠ ∅ → x = S.starter g → Knows S g x s →
      (∀ z ∈ S.created g, .started z ∈ s) →
      (∀ g' r y, S.vol g' = S.vol g → .declined g' r y ∉ s) → Present S x s →
      Fires x s (.willing (S.vol g)) ∅ {.willing (S.vol g)}
  | withdraw {g} : x ∈ S.guards g → .willing (S.vol g) ∈ s →
      Fires x s (.withdraw (S.vol g)) {.willing (S.vol g)} ∅
  /-- Propose.  An agent with no atom of `count` has the number `0`. -/
  | propose {g k} : IsProposer S g x → (.count k ∈ s ∨ k = 0 ∧ ∀ k', .count k' ∉ s) →
      (x ∈ S.guards g → .willing (S.vol g) ∈ s ∨ ∃ r' g', .busy r' ∈ s ∧ .recd (.att r' g') ∈ s ∧
        x ∈ S.guards g' ∧ S.vol g' = S.vol g) →
      (x ∈ S.initiators g ∧ S.condInit g x s.app ∨ x ∉ S.initiators g ∧ ∃ r, .heard r g ∈ s) →
      (S.guards g = ∅ → S.cond g x s.app ∨ ¬ Free S g x s) →
      (∀ k a, .prop k a g ∉ s) → (∀ r y, .refused g r y ∉ s) → (∀ r y, .declined g r y ∉ s) →
      Fires x s (.propose g) {.count k} {.prop (k + 1) 0 g, .count (k + 1)}
  | attempt {g k a} : .prop k a g ∈ s → (x ∈ S.guards g → .willing (S.vol g) ∈ s) →
      S.cond g x s.app → Free S g x s → First S g x s ⟨x, k, a + 1⟩ →
      Fires x s (.attempt k) {.prop k a g}
        ({.recd (.att ⟨x, k, a + 1⟩ g), .busy ⟨x, k, a + 1⟩, .prop k (a + 1) g} ∪
          {b | ∃ y ∈ S.voters g, y ≠ x ∧ b = .send (.att ⟨x, k, a + 1⟩ g) y})
  | voteYes {g r} : x ∈ S.voters g → x ≠ r.by_ → .recd (.att r g) ∈ s →
      (x ∈ S.guards g → .willing (S.vol g) ∈ s) → S.cond g x s.app → Free S g x s → First S g x s r →
      Fires x s (.voteYes r) ∅
        {.recd (.yes r g x), .busy r, .send (.yes r g x) r.by_}
  | voteNo {g r} : x ∈ S.voters g → x ≠ r.by_ → .recd (.att r g) ∈ s →
      (x ∈ S.guards g → .willing (S.vol g) ∈ s) → ¬ S.cond g x s.app → Free S g x s → First S g x s r →
      Fires x s (.voteNo r) {.recd (.att r g)}
        {.recd (.no r g x), .voted r, .unchanged r, .send (.no r g x) r.by_}
  | voteUnwilling {g r} : x ∈ S.guards g → x ≠ r.by_ → .recd (.att r g) ∈ s →
      .willing (S.vol g) ∉ s → Free S g x s →
      Fires x s (.voteUnwilling r) {.recd (.att r g)}
        {.voted r, .heard r g, .send (.unwilling r x) r.by_}
  /-- Decide, the commit.  The atom of `willing` is removed if it is there. -/
  | commit {g r} : r.by_ = x → .recd (.att r g) ∈ s → .busy r ∈ s → .prop r.num r.try_ g ∈ s →
      (x ∈ S.guards g → .willing (S.vol g) ∈ s) →
      (∀ y ∈ S.voters g, y ≠ x → .recd (.yes r g y) ∈ s) → S.condHead g x s.app →
      Fires x s (.commit r g)
        (.app '' S.del g x s.app ∪ {.willing (S.vol g), .recd (.att r g), .busy r,
          .prop r.num r.try_ g} ∪ {b | ∃ y ∈ S.voters g, y ≠ x ∧ b = .recd (.yes r g y)} ∪
          Set.range .unchanged)
        (.app '' S.add g x s.app ∪ {b | ∃ y ∈ S.parts g, y ≠ x ∧ b = .send (.commit r g) y})
  | abortNo {g r y} : r.by_ = x → .recd (.att r g) ∈ s → .busy r ∈ s →
      .prop r.num r.try_ g ∈ s → .recd (.no r g y) ∈ s →
      Fires x s (.abort r g)
        {.recd (.no r g y), .recd (.att r g), .busy r, .prop r.num r.try_ g}
        ({.refused g r y} ∪ {b | ∃ z ∈ S.voters g, z ≠ x ∧ b = .send (.abort r) z})
  | abortUnwilling {g r y} : r.by_ = x → .recd (.att r g) ∈ s → .busy r ∈ s →
      .prop r.num r.try_ g ∈ s → .recd (.unwilling r y) ∈ s →
      Fires x s (.abort r g)
        {.recd (.unwilling r y), .recd (.att r g), .busy r, .prop r.num r.try_ g}
        ({.declined g r y} ∪ {b | ∃ z ∈ S.voters g, z ≠ x ∧ b = .send (.abort r) z})
  | abortWithdrawal {g r} : r.by_ = x → x ∈ S.guards g → .recd (.att r g) ∈ s → .busy r ∈ s →
      .prop r.num r.try_ g ∈ s → .willing (S.vol g) ∉ s →
      Fires x s (.abort r g) {.recd (.att r g), .busy r, .prop r.num r.try_ g}
        {b | ∃ z ∈ S.voters g, z ≠ x ∧ b = .send (.abort r) z}
  | abortWound {g r y z} : r.by_ = x → .recd (.att r g) ∈ s → .busy r ∈ s →
      .recd (.wound r y) ∈ s → z ∈ S.voters g → z ≠ x → .recd (.yes r g z) ∉ s →
      (∀ y, .recd (.no r g y) ∉ s) → (∀ y, .recd (.unwilling r y) ∉ s) →
      Fires x s (.abort r g) {.recd (.wound r y), .recd (.att r g), .busy r}
        {b | ∃ z ∈ S.voters g, z ≠ x ∧ b = .send (.abort r) z}
  /-- "If `C` has no guard and a vote yes is yet to arrive, `p` may also give up the act". -/
  | giveUp {g r z} : r.by_ = x → S.guards g = ∅ → .recd (.att r g) ∈ s → .busy r ∈ s →
      .prop r.num r.try_ g ∈ s → z ∈ S.voters g → z ≠ x → .recd (.yes r g z) ∉ s →
      Fires x s (.giveUp r g) {.recd (.att r g), .busy r, .prop r.num r.try_ g}
        {b | ∃ z ∈ S.voters g, z ≠ x ∧ b = .send (.abort r) z}
  /-- Close, the commit, of a voter.  It removes also its wound of the attempt, and the atom of
  `willing` if it is there. -/
  | closeVoter {g r} : x ∈ S.voters g → x ≠ r.by_ → .recd (.commit r g) ∈ s → .recd (.att r g) ∈ s →
      .recd (.yes r g x) ∈ s → .busy r ∈ s → S.condHead g x s.app →
      Fires x s (.closeCommit r g)
        (.app '' S.del g x s.app ∪ {.willing (S.vol g), .recd (.att r g), .recd (.yes r g x), .busy r,
          .recd (.commit r g), .recd (.wound r x)} ∪ Set.range .unchanged) (.app '' S.add g x s.app)
  | closeRecipient {g r} : x ∈ S.parts g → x ∉ S.voters g → .recd (.commit r g) ∈ s →
      Fires x s (.closeCommit r g) (.app '' S.del g x s.app ∪ {.recd (.commit r g)} ∪ Set.range .unchanged)
        (.app '' S.add g x s.app)
  | closeAbort {g r} : x ∈ S.voters g → x ≠ r.by_ → .recd (.abort r) ∈ s → .recd (.att r g) ∈ s →
      .recd (.yes r g x) ∈ s → .busy r ∈ s →
      Fires x s (.closeAbort r)
        {.recd (.att r g), .recd (.yes r g x), .busy r, .recd (.abort r), .recd (.wound r x)} ∅
  | closeAbortFree {g r} : x ∈ S.voters g → x ≠ r.by_ → .recd (.abort r) ∈ s → .recd (.att r g) ∈ s → .busy r ∉ s →
      Fires x s (.closeAbort r) {.recd (.att r g), .recd (.abort r)} ∅
  | closeAbortVoted {r} : x ≠ r.by_ → .recd (.abort r) ∈ s → .voted r ∈ s →
      Fires x s (.closeAbort r) {.voted r, .recd (.abort r)} ∅
  /-- Wound, with an older attempt in the record, or with an older proposal.  There is no message
  if the attempt is of the agent. -/
  | wound {r' g'} : .busy r' ∈ s → .recd (.att r' g') ∈ s → .recd (.wound r' x) ∉ s →
      ((∃ (r : Att Ag) (g : A), x ∈ S.voters g ∧ .recd (.att r g) ∈ s ∧ r.Older r' ∧ S.conflict g g' x) ∨
        ∃ k a g, .prop k a g ∈ s ∧ (⟨x, k, 1⟩ : Att Ag).Older r' ∧ S.conflict g g' x) →
      Fires x s (.wound r') ∅
        ({.recd (.wound r' x)} ∪ {b | r'.by_ ≠ x ∧ b = .send (.wound r' x) r'.by_})
  | dropUnwilling {g k a} : .prop k a g ∈ s → x ∈ S.guards g → .willing (S.vol g) ∉ s → Free S g x s →
      Fires x s (.drop k) {.prop k a g} ∅
  | dropNo {g k a} : .prop k a g ∈ s → (x ∈ S.guards g → .willing (S.vol g) ∈ s) →
      ¬ S.cond g x s.app → Free S g x s → First S g x s ⟨x, k, a + 1⟩ →
      Fires x s (.drop k) {.prop k a g}
        {.refused g ⟨x, k, a + 1⟩ x, .unchanged ⟨x, k, a + 1⟩}
  /-- Drop, the giving up. -/
  | dropGiveUp {g k a} : .prop k a g ∈ s → S.guards g = ∅ → .recd (.att ⟨x, k, a⟩ g) ∉ s →
      Fires x s (.dropGiveUp k g) {.prop k a g} ∅
  | retract {g r} : x ∈ S.voters g → x ≠ r.by_ → .recd (.no r g x) ∈ s →
      (S.cond g x s.app ∨ .unchanged r ∉ s ∧ ¬ Free S g x s) →
      Fires x s (.retract r) {.recd (.no r g x)} {.send (.retract r x) r.by_}
  | retracted {g r y} : r.by_ = x → .recd (.retract r y) ∈ s → .refused g r y ∈ s →
      Fires x s (.retract r) {.refused g r y, .recd (.retract r y)} ∅
  | retractOwn {g r} : r.by_ = x → .refused g r x ∈ s →
      (S.cond g x s.app ∨ .unchanged r ∉ s ∧ ¬ Free S g x s) →
      Fires x s (.retract r) {.refused g r x} ∅
  | retractDecline {g r y} : r.by_ = x → .declined g r y ∈ s → .willing (S.vol g) ∉ s →
      Fires x s (.retract r) {.declined g r y} ∅
  /-- "A vote or a wound on an attempt by an agent `p`, in the record of `p` with no such attempt,
  is removed by a local implication of `p`." -/
  | clear {μ r} : r.by_ = x → ((∃ g y, μ = .yes r g y ∨ μ = .no r g y) ∨
      ∃ y, μ = .unwilling r y ∨ μ = .wound r y) → .recd μ ∈ s → (∀ g, .recd (.att r g) ∉ s) →
      Fires x s (.clear μ) {.recd μ} ∅

/-- The volitions of the implications of `𝒢^P` that have a guard. -/
inductive PVol (Ag Vol A : Type)
  | join (x : Ag)
  | willing (x : Ag) (i : Vol)
  /-- Of the Willing by which `y` starts the agents `Z`: `y` is willing `i`, has started each agent
  of `Z`, and is the maker of each, and each undertakes `𝒢^P`. -/
  | create (y : Ag) (i : Vol) (Z : Set Ag)
  | withdraw (x : Ag) (i : Vol)
  | meet (x y : Ag)

/-- A state of `𝒢^P` over `P`. -/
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

/-- "`i` a volition over `P` of an act that `p` guards", of the implications of `𝒢^P` that have a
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

/-- The transitions of `𝒢^P` over `P` (Definition Runs of the Protocol): Will, Unwill, and Act by
the implied undertaking of `𝒢^P`, by Meet, by the Willing that creates agents, by Communicate and by
each implication of one agent.  Each participant has undertaken `𝒢^P` (R2).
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

/-- A state of a run of `𝒢^P` over `P`. -/
inductive PReach : PState Ag Atom Vol A → Prop
  | init : PReach .initial
  | step {s l s'} : PReach s → PStep S s l s' → PReach s'

end

end Grassroots.IVMAT
