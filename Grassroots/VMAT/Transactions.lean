/-
Volition-Guarded Multiagent Atomic Transactions, Section 2.1: Agents, People, Machines,
Volition-Guarded Transactions and Volitional Transactions.
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/transition-systems.tex.
-/
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

namespace Grassroots.VMAT

/-! The agents `Π` are a type `Ag`.  The machine states are a type `S`, and its `default` is the
initial state `s₀`.  A function of `S^Q` is a function on `Ag` with `s₀` at each agent that is not
in `Q`. -/

variable {Ag S : Type} [Inhabited S]

/-- A member of `St^Q`: a state of `St` at each agent of `Q`, and the initial state elsewhere. -/
def ConfigOver {S : Type} [Inhabited S] (Q : Set Ag) (St : Set S) (c : Ag → S) : Prop :=
  (∀ p, p ∈ Q → c p ∈ St) ∧ ∀ p, p ∉ Q → c p = default

/-- "A machine transaction over participants `Q` is a pair `d → d' ∈ (S^Q)²` such that `d ≠ d'`."
"When referring to a particular set of agents `P ⊂ Π` we assume `P` to be nonempty and finite."
Difference: representation, reading.  Decisions 57, 58. -/
@[ext] structure MTrans (Ag S : Type) [Inhabited S] where
  parts : Set Ag
  src : Ag → S
  tgt : Ag → S
  finite : parts.Finite
  nonempty : parts.Nonempty
  src_out : ∀ p, p ∉ parts → src p = default
  tgt_out : ∀ p, p ∉ parts → tgt p = default
  ne : src ≠ tgt

/-- The machine transaction is over the machine states `St`. -/
def MTrans.Over (t : MTrans Ag S) (St : Set S) : Prop :=
  ∀ p, p ∈ t.parts → t.src p ∈ St ∧ t.tgt p ∈ St

/-- "It is unary if `|Q| = 1`."
Difference: none. -/
def MTrans.Unary (t : MTrans Ag S) : Prop := ∃ p, t.parts = {p}

/-- "A volition-guarded multiagent atomic transaction over `t` … is a pair `(t, Q')` where
`Q' ⊆ Q` is its guard."
Difference: none. -/
@[ext] structure VGTrans (Ag S : Type) [Inhabited S] where
  trans : MTrans Ag S
  guard : Set Ag
  guard_sub : guard ⊆ trans.parts

/-- "It is unguarded if `Q' = ∅` and guarded otherwise."
Difference: none. -/
def VGTrans.Unguarded (g : VGTrans Ag S) : Prop := g.guard = ∅

/-- The equivalence class `[t]`.
"We write `[t]` for the equivalence class of `t` under `∼`."
Difference: none. -/
def cls (r : MTrans Ag S → MTrans Ag S → Prop) (t : MTrans Ag S) : Set (MTrans Ag S) :=
  {t' | r t t'}

/-- The classes `M/∼`. -/
def classes (r : MTrans Ag S → MTrans Ag S → Prop) (M : Set (MTrans Ag S)) :
    Set (Set (MTrans Ag S)) := {K | ∃ t, t ∈ M ∧ K = cls r t}

/-- "`(M/∼)_p` denotes the classes in `M/∼` in which `p` is a participant."
Difference: none. -/
def classesOf (r : MTrans Ag S → MTrans Ag S → Prop) (M : Set (MTrans Ag S)) (p : Ag) :
    Set (Set (MTrans Ag S)) := {K | ∃ t, t ∈ M ∧ p ∈ t.parts ∧ K = cls r t}

/-- "A transaction equivalence is an equivalence relation `∼` on `M` such that `t ∼ t'` implies
`t` and `t'` have the same participants, and `M/∼` is countable."
Difference: representation.  Decision 58. -/
structure TransEquiv (M : Set (MTrans Ag S)) (r : MTrans Ag S → MTrans Ag S → Prop) : Prop where
  mem : ∀ t t', r t t' → t ∈ M ∧ t' ∈ M
  refl : ∀ t, t ∈ M → r t t
  symm : ∀ t t', r t t' → r t' t
  trans : ∀ t t' t'', r t t' → r t' t'' → r t t''
  parts : ∀ t t', r t t' → t.parts = t'.parts
  countable : (classes r M).Countable

theorem TransEquiv.cls_eq {M : Set (MTrans Ag S)} {r : MTrans Ag S → MTrans Ag S → Prop}
    (h : TransEquiv M r) {t t' : MTrans Ag S} (htt : r t t') : cls r t = cls r t' := by
  ext u
  exact ⟨fun hu => h.trans _ _ _ (h.symm _ _ htt) hu, fun hu => h.trans _ _ _ htt hu⟩

theorem TransEquiv.rel_of_cls_eq {M : Set (MTrans Ag S)} {r : MTrans Ag S → MTrans Ag S → Prop}
    (h : TransEquiv M r) {t t' : MTrans Ag S} (ht' : t' ∈ M) (he : cls r t = cls r t') :
    r t t' := by
  have : t' ∈ cls r t' := h.refl t' ht'
  rw [← he] at this
  exact this

/-- "An agent state is a pair `(V, m) ∈ 𝒜 = 2^{M/∼} × S` where `V` is its volitional state and
`m ∈ S` its machine state.  The initial agent state is `(∅, s₀)`."
Difference: representation.  Decision 57. -/
abbrev AState (Ag S : Type) [Inhabited S] : Type := Set (Set (MTrans Ag S)) × S

/-- The agents with their agent states. -/
abbrev AConfig (Ag S : Type) [Inhabited S] : Type := Ag → AState Ag S

theorem default_astate : (default : AState Ag S) = (∅, default) := rfl

/-- The machine configuration `c^m`. -/
def mach (c : AConfig Ag S) : Ag → S := fun p => (c p).2

/-- "An agent configuration `c` over `P`, `S`, `M`, and `∼` is a member `c ∈ 𝒜^P` in which
`c^v_p ⊆ (M/∼)_p` for every `p ∈ P`."
Difference: none. -/
structure IsAgentConfig (P : Set Ag) (St : Set S) (M : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) (c : AConfig Ag S) : Prop where
  outside : ∀ p, p ∉ P → c p = default
  vol : ∀ p, p ∈ P → (c p).1 ⊆ classesOf r M p
  mach : ∀ p, p ∈ P → (c p).2 ∈ St

/-- "`p` wills a class `[t]` in `c` if `[t] ∈ c^v_p`."
Difference: none. -/
def Wills (r : MTrans Ag S → MTrans Ag S → Prop) (c : AConfig Ag S) (p : Ag) (t : MTrans Ag S) :
    Prop := cls r t ∈ (c p).1

section Volitional
variable (P : Set Ag) (St : Set S) (M : Set (MTrans Ag S)) (r : MTrans Ag S → MTrans Ag S → Prop)

/-- Definition (Volitional Transaction), 1: "A volition change of agent `p ∈ P` is a pair
`c → c'` of agent configurations over `P`, `S`, `M`, and `∼` such that … `c^v_p ≠ c'^v_p`,
`c^m_p = c'^m_p`, and `c_r = c'_r` for every `r ∈ P ∖ {p}`."
Difference: none. -/
structure VolitionChange (p : Ag) (c c' : AConfig Ag S) : Prop where
  src : IsAgentConfig P St M r c
  tgt : IsAgentConfig P St M r c'
  mem : p ∈ P
  vol : (c p).1 ≠ (c' p).1
  mach : (c p).2 = (c' p).2
  others : ∀ q, q ≠ p → c q = c' q

/-- Definition (Volitional Transaction), 2: "A volitional machine transaction induced by a
volition-guarded transaction `(t, Q')`, for some `t = (d → d') ∈ M` over `Q' ⊆ Q ⊆ P`, is a pair
`c → c'` of agent configurations over `P`, `S`, `M`, and `∼` such that `[t] ∈ c^v_q` for every
`q ∈ Q'`; `c^m_p = d_p` and `c'^m_p = d'_p` for every `p ∈ Q`; `c^m_p = c'^m_p` for every
`p ∈ P ∖ Q`; and `c'^v_p = c^v_p ∖ {[t]}` for every `p ∈ P`."
Difference: none. -/
structure VolMachTrans (g : VGTrans Ag S) (c c' : AConfig Ag S) : Prop where
  src : IsAgentConfig P St M r c
  tgt : IsAgentConfig P St M r c'
  mem : g.trans ∈ M
  parts : g.trans.parts ⊆ P
  willed : ∀ q, q ∈ g.guard → cls r g.trans ∈ (c q).1
  pre : ∀ p, p ∈ g.trans.parts → (c p).2 = g.trans.src p
  post : ∀ p, p ∈ g.trans.parts → (c' p).2 = g.trans.tgt p
  others : ∀ p, p ∈ P → p ∉ g.trans.parts → (c p).2 = (c' p).2
  vol : ∀ p, p ∈ P → (c' p).1 = (c p).1 \ {cls r g.trans}

/-- Definition (Volitional Transaction), 3: "A volitional transaction is a volition change or a
volitional machine transaction."
"Given agents `P`, states `S`, machine transactions `M` over `P` and `S`, and equivalence `∼` on
`M`:"
Difference: none. -/
def VolTrans (c c' : AConfig Ag S) : Prop :=
  (∃ p, VolitionChange P St M r p c c') ∨ ∃ g, VolMachTrans P St M r g c c'

end Volitional

/-- "A volition-guarded if-then-else transaction over a single participant `p ∈ Π` is a triple
`s → s' ; s''` guarded by `p`, with `s, s', s'' ∈ S`, `s ≠ s'` and `s ≠ s''`."
Difference: none. -/
@[ext] structure ITE (Ag S : Type) where
  p : Ag
  s : S
  s' : S
  s'' : S
  ne' : s ≠ s'
  ne'' : s ≠ s''

open Classical in
/-- The unary machine transaction `s → s'` of `p`. -/
noncomputable def unary (p : Ag) (s s' : S) (h : s ≠ s') : MTrans Ag S where
  parts := {p}
  src := fun q => if q = p then s else default
  tgt := fun q => if q = p then s' else default
  finite := Set.finite_singleton p
  nonempty := Set.singleton_nonempty p
  src_out := fun q hq => by simp at hq; simp [hq]
  tgt_out := fun q hq => by simp at hq; simp [hq]
  ne := fun he => h (by simpa using congrFun he p)

@[simp] theorem unary_parts (p : Ag) (s s' : S) (h : s ≠ s') : (unary p s s' h).parts = {p} := rfl
@[simp] theorem unary_src (p : Ag) (s s' : S) (h : s ≠ s') : (unary p s s' h).src p = s := by
  simp [unary]
@[simp] theorem unary_tgt (p : Ag) (s s' : S) (h : s ≠ s') : (unary p s s' h).tgt p = s' := by
  simp [unary]

/-- "The unary machine transaction `s → s'` is its then-branch."
Difference: none. -/
noncomputable def ITE.thenB (i : ITE Ag S) : MTrans Ag S := unary i.p i.s i.s' i.ne'

/-- "And `s → s''` its else-branch."
Difference: none. -/
noncomputable def ITE.elseB (i : ITE Ag S) : MTrans Ag S := unary i.p i.s i.s'' i.ne''

/-- "The then-branch, taken when `p` wills it, is the unary volition-guarded transaction
`(s → s', {p})`."
Difference: none. -/
noncomputable def ITE.thenG (i : ITE Ag S) : VGTrans Ag S :=
  ⟨i.thenB, {i.p}, by simp [ITE.thenB]⟩

/-- Definition (Else Transaction): "an else transaction induced by a volition-guarded
if-then-else transaction `s → s' ; s''` guarded by `p ∈ P`, with `s → s' ∈ M`, is a pair `c → c'`
of agent configurations over `P`, `S`, `M`, and `∼` such that `[s → s'] ∉ c^v_p`; `c^m_p = s` and
`c'^m_p = s''`; `c^m_q = c'^m_q` for every `q ∈ P ∖ {p}`; and `c'^v_q = c^v_q` for every
`q ∈ P`."
Difference: none. -/
structure ElseTrans (P : Set Ag) (St : Set S) (M : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) (i : ITE Ag S) (c c' : AConfig Ag S) : Prop where
  src : IsAgentConfig P St M r c
  tgt : IsAgentConfig P St M r c'
  mem : i.p ∈ P
  thenMem : i.thenB ∈ M
  notWilled : cls r i.thenB ∉ (c i.p).1
  pre : (c i.p).2 = i.s
  post : (c' i.p).2 = i.s''
  others : ∀ q, q ∈ P → q ≠ i.p → (c q).2 = (c' q).2
  vol : ∀ q, q ∈ P → (c' q).1 = (c q).1

end Grassroots.VMAT
