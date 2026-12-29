/-
Grassroots Contracts Calculus, Section 3.2, Proposition (Volition-guarded transactions).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 48c7f75,
sections/01b-contract-object.tex and sections/appendix-grassroots-proofs.tex; and
EShapiro2/Grassroots-atomic-transactions, commit 9a2957b, which `Grassroots/VMAT` follows.
-/
import Grassroots.Calculus.Projections
import Grassroots.Calculus.Destutter
import Grassroots.VMAT.VolitionalProtocols

namespace Grassroots.Calculus

open Grassroots.VMAT

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-! ## The transactions that the acts induce -/

/-- "The machine state of an agent has a local state and a finite sequence of volitions.  Its
initial machine state has the initial local state and the empty sequence."
Difference: none. -/
abbrev MState (Ag : Type) := LocalState Ag × List (Volition Ag)

/-- "An act with participants `A`, guards `Q` and volition `i` that is ready in a configuration `d`
over `A` induces the volition-guarded transactions guarded by `Q` that change the local states of `A`
from `d` to the configuration that its head produces from `d`, and add `i` at the end of the sequence
of each agent of `A`."
Difference: representation.  Decision 73. -/
structure InducesT (W : World TS Ag) (𝒢 : Set (Contract TS)) (a : Act TS Ag)
    (g : VGTrans Ag (MState Ag)) : Prop where
  isAct : a.IsAct W 𝒢
  parts : g.trans.parts = a.participants W
  local_ : ∀ p, IsLocalState (sig 𝒢) (g.trans.src p).1
  ready : Ready W 𝒢 (fun p => (g.trans.src p).1) a
  tgt : ∀ p ∈ a.participants W, g.trans.tgt p =
    (produce (fun p => (g.trans.src p).1) (a.head W) p, (g.trans.src p).2 ++ [a.volition W])
  guard : g.guard = a.guards W

/-- "Let `R` be the set of the volition-guarded transactions that the acts of the contracts of `𝒢`
induce."
Difference: representation.  Decision 73. -/
def vgSpec (W : World TS Ag) (𝒢 : Set (Contract TS)) : VSpec Ag (MState Ag) where
  vg := {g | ∃ a, InducesT W 𝒢 a g}
  ite := ∅

/-- "And `∼` the equivalence of the transactions that acts with the same volition induce."
Difference: reading.  Decision 75. -/
def sameVol (W : World TS Ag) (𝒢 : Set (Contract TS)) (t t' : MTrans Ag (MState Ag)) : Prop :=
  ∃ a a' g g', InducesT W 𝒢 a g ∧ InducesT W 𝒢 a' g' ∧ g.trans = t ∧ g'.trans = t' ∧
    a.volition W = a'.volition W

/-- "For `P ⊂ Π`, let `S(P)` be the set of the machine states whose atoms and volitions have only
agents of `P`."
Difference: reading.  Decision 74. -/
def localStates (𝒢 : Set (Contract TS)) : LocalStates Ag (MState Ag) where
  S := fun P => {m | IsLocalState (sig 𝒢) m.1 ∧ (∀ q, Records m.1 q → q ∈ P) ∧ ∀ i ∈ m.2, i.Over P}
  init := fun _ => ⟨⟨Set.finite_empty, fun _ h => h.elim, fun _ h => h.elim⟩,
    fun _ ⟨_, h, _⟩ => h.elim, fun _ h => absurd h List.not_mem_nil⟩
  mono := fun _ _ hPP' _ hs => ⟨hs.1, fun q hq => hPP' (hs.2.1 q hq), fun i hi =>
    ⟨(hs.2.2 i hi).1.trans hPP', fun l hl t ht q hq => hPP' ((hs.2.2 i hi).2 l hl t ht q hq)⟩⟩

open Classical in
/-- "A transaction of `R` over `A` has one volition, the last of the sequence of each agent of `A`
after it." -/
noncomputable def volOf (t : MTrans Ag (MState Ag)) : Volition Ag :=
  (t.tgt t.nonempty.some).2.getLastD ⟨∅, ∅⟩

theorem InducesT.volition {a : Act TS Ag} {g : VGTrans Ag (MState Ag)}
    (h : InducesT W 𝒢 a g) : a.volition W = volOf g.trans := by
  have hp : g.trans.nonempty.some ∈ a.participants W := h.parts ▸ g.trans.nonempty.some_mem
  simp [volOf, h.tgt _ hp]

theorem InducesT.volOf_parts {a : Act TS Ag} {g : VGTrans Ag (MState Ag)}
    (h : InducesT W 𝒢 a g) : (volOf g.trans).parts = g.trans.parts := by
  rw [← h.volition]; exact h.parts.symm

theorem mem_TR {t : MTrans Ag (MState Ag)} :
    t ∈ (vgSpec W 𝒢).TR ↔ ∃ a g, InducesT W 𝒢 a g ∧ g.trans = t := by
  constructor
  · rintro ⟨g, ⟨a, ha⟩, rfl⟩
    exact ⟨a, g, ha, rfl⟩
  · rintro ⟨a, g, ha, rfl⟩
    exact ⟨g, ⟨a, ha⟩, rfl⟩

theorem sameVol_iff {t t' : MTrans Ag (MState Ag)} :
    sameVol W 𝒢 t t' ↔ t ∈ (vgSpec W 𝒢).TR ∧ t' ∈ (vgSpec W 𝒢).TR ∧ volOf t = volOf t' := by
  constructor
  · rintro ⟨a, a', g, g', hg, hg', rfl, rfl, hv⟩
    exact ⟨mem_TR.2 ⟨a, g, hg, rfl⟩, mem_TR.2 ⟨a', g', hg', rfl⟩,
      by rw [← hg.volition, ← hg'.volition, hv]⟩
  · rintro ⟨ht, ht', hv⟩
    obtain ⟨a, g, hg, rfl⟩ := mem_TR.1 ht
    obtain ⟨a', g', hg', rfl⟩ := mem_TR.1 ht'
    exact ⟨a, a', g, g', hg, hg', rfl, rfl, by rw [hg.volition, hg'.volition, hv]⟩

/-- "So `∼` is an equivalence of the machine transactions of `R`, two equivalent transactions have
the same participants, and its classes are countably many, as the volitions are." -/
theorem sameVol_equiv (W : World TS Ag) (𝒢 : Set (Contract TS)) :
    TransEquiv (vgSpec W 𝒢).TR (sameVol W 𝒢) where
  mem := fun _ _ h => ⟨(sameVol_iff.1 h).1, (sameVol_iff.1 h).2.1⟩
  refl := fun _ ht => sameVol_iff.2 ⟨ht, ht, rfl⟩
  symm := fun _ _ h => sameVol_iff.2 ⟨(sameVol_iff.1 h).2.1, (sameVol_iff.1 h).1,
    (sameVol_iff.1 h).2.2.symm⟩
  trans := fun _ _ _ h h' => sameVol_iff.2 ⟨(sameVol_iff.1 h).1, (sameVol_iff.1 h').2.1,
    (sameVol_iff.1 h).2.2.trans (sameVol_iff.1 h').2.2⟩
  parts := by
    rintro _ _ ⟨a, a', g, g', hg, hg', rfl, rfl, hv⟩
    rw [hg.parts, hg'.parts]; exact congrArg Volition.parts hv
  countable := by
    have := W.countable
    refine ((countable_finite_volitions (Ag := Ag)).image
      (fun i => {t | t ∈ (vgSpec W 𝒢).TR ∧ volOf t = i})).mono ?_
    rintro K ⟨t, ht, rfl⟩
    obtain ⟨a, g, hg, rfl⟩ := mem_TR.1 ht
    refine ⟨volOf g.trans, ?_, ?_⟩
    · rw [← hg.volition]
      exact IsVolition.finite ⟨a, hg.isAct, rfl⟩
    · ext t'
      constructor
      · rintro ⟨ht', hv⟩
        exact sameVol_iff.2 ⟨ht, ht', hv.symm⟩
      · intro h
        exact ⟨(sameVol_iff.1 h).2.1, (sameVol_iff.1 h).2.2.symm⟩

/-! ## The protocol -/

/-- "Each participant of such an act gets the volition of the act at the end of its sequence." -/
theorem InducesT.moves {a : Act TS Ag} {g : VGTrans Ag (MState Ag)}
    (h : InducesT W 𝒢 a g) {p : Ag} (hp : p ∈ g.trans.parts) :
    g.trans.src p ≠ g.trans.tgt p := by
  rw [h.tgt p (h.parts ▸ hp)]
  intro heq
  have := congrArg (fun m => m.2.length) heq
  simp at this

theorem not_mem_ite {SF : LocalStates Ag (MState Ag)} {Q : Set Ag} {i : ITE Ag (MState Ag)} :
    i ∉ ((vgSpec W 𝒢).restrictTo SF Q).ite := by
  intro h
  exact h.1

/-- What the volitional transactions-based protocol assumes holds of `R`, `S` and `∼`: "Two
machine transactions of `𝓕(P)` of different classes, each induced by an act with no guard, have
disjoint `P`-closures." -/
theorem vg_valid (Q : Set Ag) :
    ((vgSpec W 𝒢).restrictTo (localStates 𝒢) Q).Valid ((localStates 𝒢).S Q) (vgSpec W 𝒢).TR
      (sameVol W 𝒢) Q where
  init := (localStates 𝒢).init Q
  over := by
    rintro g ⟨-, P', -, hP', hov⟩ p hp
    exact ⟨(localStates 𝒢).mono _ _ hP' (hov p hp).1, (localStates 𝒢).mono _ _ hP' (hov p hp).2⟩
  overIte := fun i hi => (not_mem_ite hi).elim
  thenMem := fun i hi => (not_mem_ite hi).elim
  sub := VSpec.restrictTo_TR_sub
  equiv := sameVol_equiv W 𝒢
  a := by
    rintro g ⟨-, P', h1, h2, -⟩
    exact h1.trans h2
  aIte := fun i hi => (not_mem_ite hi).elim
  b := fun i hi => (not_mem_ite hi).elim
  c := fun i hi => (not_mem_ite hi).elim
  d := by
    rintro u t u' t' (⟨g, hg, hung, rfl, rfl⟩ | ⟨i, hi, -⟩) (⟨g', hg', hung', rfl, rfl⟩ | ⟨i', hi', -⟩)
      hn x hx hx'
    · obtain ⟨a, ha⟩ := hg.1
      obtain ⟨a', ha'⟩ := hg'.1
      have hparts : g.trans.parts = g'.trans.parts := by
        ext p
        constructor
        · intro hp
          by_contra hp'
          apply ha.moves hp
          rw [← (hx.2.2.2.1 p hp).1, ← (hx.2.2.2.1 p hp).2]
          exact hx'.2.2.2.2 p (hx.1 hp) hp'
        · intro hp
          by_contra hp'
          apply ha'.moves hp
          rw [← (hx'.2.2.2.1 p hp).1, ← (hx'.2.2.2.1 p hp).2]
          exact hx.2.2.2.2 p (hx'.1 hp) hp'
      have heq : g.trans = g'.trans := by
        apply MTrans.ext hparts
        · funext p
          by_cases hp : p ∈ g.trans.parts
          · rw [← (hx.2.2.2.1 p hp).1, ← (hx'.2.2.2.1 p (hparts ▸ hp)).1]
          · rw [g.trans.src_out p hp, g'.trans.src_out p (hparts ▸ hp)]
        · funext p
          by_cases hp : p ∈ g.trans.parts
          · rw [← (hx.2.2.2.1 p hp).2, ← (hx'.2.2.2.1 p (hparts ▸ hp)).2]
          · rw [g.trans.tgt_out p hp, g'.trans.tgt_out p (hparts ▸ hp)]
      exact hn (heq ▸ (sameVol_equiv W 𝒢).refl _ ⟨g, hg.1, rfl⟩)
    · exact (not_mem_ite hi').elim
    · exact (not_mem_ite hi).elim
    · exact (not_mem_ite hi).elim

/-- `R`, `S` and `∼` are as Definition (Volitional Transactions-Based Protocol) assumes. -/
theorem vgPSpec (W : World TS Ag) (𝒢 : Set (Contract TS)) : VPSpec (localStates 𝒢) (vgSpec W 𝒢) (sameVol W 𝒢) := ⟨vg_valid⟩

/-- "Let `𝓕` be the volitional transactions-based protocol over `R`, `S` and `∼`."
Difference: representation.  Decision 73. -/
noncomputable def vgProtocol (W : World TS Ag) (𝒢 : Set (Contract TS)) : Protocol Ag (AState Ag (MState Ag)) :=
  vProtocol (localStates 𝒢) (vgSpec W 𝒢) (sameVol W 𝒢) (vgPSpec W 𝒢)

/-! ## The agent configurations of a run -/

/-- "If the acts with a volition induce any transactions, these constitute the class of the
volition."
Difference: reading.  Decision 75. -/
def clsOfVol (W : World TS Ag) (𝒢 : Set (Contract TS)) (i : Volition Ag) :
    Set (MTrans Ag (MState Ag)) :=
  {t | ∃ a g, InducesT W 𝒢 a g ∧ g.trans = t ∧ a.volition W = i}

theorem volOf_of_mem {i : Volition Ag} {t : MTrans Ag (MState Ag)}
    (ht : t ∈ clsOfVol W 𝒢 i) : volOf t = i := by
  obtain ⟨a, g, hg, rfl, rfl⟩ := ht
  exact hg.volition.symm

theorem clsOfVol_eq_cls {i : Volition Ag} {t : MTrans Ag (MState Ag)}
    (ht : t ∈ clsOfVol W 𝒢 i) : clsOfVol W 𝒢 i = cls (sameVol W 𝒢) t := by
  have hv := volOf_of_mem ht
  obtain ⟨a, g, hg, rfl, rfl⟩ := ht
  ext t'
  constructor
  · rintro ⟨a', g', hg', rfl, hv'⟩
    exact ⟨a, a', g, g', hg, hg', rfl, rfl, hv'.symm⟩
  · intro h
    obtain ⟨-, ht', hvv⟩ := sameVol_iff.1 h
    obtain ⟨a', g', hg', rfl⟩ := mem_TR.1 ht'
    exact ⟨a', g', hg', rfl, by rw [hg'.volition, ← hvv, hv]⟩

/-- "Two volitions have no transaction in common." -/
theorem clsOfVol_inj {i i' : Volition Ag} {t : MTrans Ag (MState Ag)}
    (ht : t ∈ clsOfVol W 𝒢 i) (h : clsOfVol W 𝒢 i = clsOfVol W 𝒢 i') : i = i' := by
  have h1 := volOf_of_mem ht
  rw [h] at ht
  rw [← h1, volOf_of_mem ht]

/-- "A class is over `P` if it has a transaction with participants in `P` and local states in
`S(P)`."
Difference: reading.  Decision 75. -/
def OverP (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (i : Volition Ag) : Prop :=
  ∃ t, t ∈ clsOfVol W 𝒢 i ∧ t ∈ ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR

/-- The volitions of the acts taken before a state, of each agent. -/
abbrev Past (Ag : Type) := Ag → List (Volition Ag)

open Classical in
/-- An act adds its volition at the end of the sequence of each participant. -/
noncomputable def Past.act (W : World TS Ag) (e : Past Ag) (a : Act TS Ag) : Past Ag :=
  fun p => if p ∈ a.participants W then e p ++ [a.volition W] else e p

open Classical in
/-- The volitions of the acts taken before the state after a transition with label `l`. -/
noncomputable def Past.next (W : World TS Ag) (e : Past Ag) : Label TS Ag → Past Ag
  | .act a => e.act W a
  | _ => e

/-- "the volitions of the acts taken before it with this agent as a participant, in their order" -/
noncomputable def Run.past (r : Run W 𝒢 P) : ℕ → Past Ag
  | 0 => fun _ => []
  | n + 1 => match r.label n with
    | some l => (r.past n).next W l
    | none => r.past n

theorem Run.past_some (r : Run W 𝒢 P) {n : ℕ} {l : Label TS Ag} (h : r.label n = some l) :
    r.past (n + 1) = (r.past n).next W l := by simp only [Run.past, h]

theorem Run.past_none (r : Run W 𝒢 P) {n : ℕ} (h : r.label n = none) :
    r.past (n + 1) = r.past n := by simp only [Run.past, h]

/-- "The agent configuration of a state of a run of `𝒢` over `P` has the local state of each agent
and the volitions of the acts taken before it with this agent as a participant, in their order, as
its machine state, and the classes over `P` of the volitions willed for it as its volitional state."
Difference: representation.  Decision 73. -/
def acfg (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (e : Past Ag) (s : State Ag) :
    AConfig Ag (MState Ag) :=
  fun p => ({K | ∃ i, (p, i) ∈ s.wills ∧ OverP W 𝒢 P i ∧ K = clsOfVol W 𝒢 i}, s.conf p, e p)

/-- "The agent configurations of a run of `𝒢` over `P` are those of its states, in their order,
with consecutive equal ones taken once."
Difference: reading.  Decision 76. -/
noncomputable def Run.agentConfigs (r : Run W 𝒢 P) : ℕ → Option (AConfig Ag (MState Ag)) :=
  once (fun n => acfg W 𝒢 P (r.past n) (r.state n))

/-- A state of a run, with the volitions of the acts taken before it: it is a state of `𝒢` over
`P`, "the machine states of each state of the run are in `S(P)`", and those of the agents outside
`P` are initial. -/
def Good (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (e : Past Ag) (s : State Ag) :
    Prop :=
  s.IsOver W 𝒢 P ∧ (∀ p, (s.conf p, e p) ∈ (localStates 𝒢).S P) ∧ ∀ p, p ∉ P → e p = []

section Setting
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- An implication of a contract of `𝒢` in `𝒢` has Deletion (W2). -/
theorem Contract.ImpIn.w2 {G : Contract TS} {C : Imp TS} (hG : G ∈ 𝒢) (h : G.ImpIn C) :
    C.W2 := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · intro l hl hneg
    simp only [impliedUndertaking, List.mem_singleton] at hl
    subst hl
    exact absurd hneg (by simp [undLit])
  · intro l hl hneg
    rcases mem_withUndertakings_head.1 hl with h1 | ⟨x, -, -, T, -, rfl⟩
    · exact ((hS.wf G hG).imps n hn).w2 l h1 hneg
    · exact absurd hneg (by simp [undLit])

/-- "The volition of each act that the run takes is over `P`."  An atom that the head adds has only
agents of `P`, by Agent provenance.  An atom that the head removes is in a local state, by
Deletion. -/
theorem MayBeTaken.volition_over {s : State Ag} {a : Act TS Ag} (hm : MayBeTaken W 𝒢 P s a)
    (hrec : ∀ p ∈ P, ∀ q, Records (s.conf p) q → q ∈ P) : (a.volition W).Over P := by
  refine ⟨hm.parts, fun l hl t ht q hq => ?_⟩
  cases hneg : l.neg with
  | false => exact Act.head_agents hS hm.isAct hm.ready.body hm.parts hrec l hl hneg t ht q hq
  | true =>
    obtain ⟨l0, hl0, rfl⟩ := Act.mem_head.1 hl
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    have hb := Contract.ImpIn.w2 hS hm.isAct.mem hm.isAct.impIn l0 hl0 hneg
    have hmem := (Act.mem_body (W := W)).2 ⟨_, hb, rfl⟩
    have htrue := (hm.ready.body _ hmem).1 rfl
    have hpP : W.agentOf (a.val l0.agent) ∈ P := hm.parts ⟨l0.agent, Or.inl ⟨l0, hl0, rfl⟩, rfl⟩
    obtain ⟨v, hv, hqv⟩ := Tm.occurs_bind.1 hq
    have hocc : (Tm.bind (bodyVal a.val) (Tm.map some t0)).Occurs (some q) :=
      Tm.occurs_bind.2 ⟨some v, Tm.occurs_map_of_occurs hv, Tm.occurs_map_of_occurs hqv⟩
    rcases TrueAt.records hS (Act.head_primitive hS hm.isAct hl) htrue
      (List.mem_map_of_mem (List.mem_map_of_mem ht0)) hocc with hr | rfl
    · exact hrec _ hpP q hr
    · exact hpP

/-- The machine states stay in `S(P)`. -/
theorem Good.next {e : Past Ag} {s s' : State Ag} {l : Label TS Ag} (hg : Good W 𝒢 P e s)
    (h : Step W 𝒢 P s l s') : Good W 𝒢 P (e.next W l) s' := by
  classical
  have hov' := h.isOver hS hg.1
  cases h with
  | will _ _ _ _ _ => exact ⟨hov', hg.2⟩
  | unwill _ => exact ⟨hov', hg.2⟩
  | @act s a hm =>
    have hrec : ∀ p ∈ P, ∀ q, Records (s.conf p) q → q ∈ P := fun p _ => (hg.2.1 p).2.1
    have hvo := hm.volition_over hS hrec
    refine ⟨hov', fun p => ⟨hov'.local_ p, ?_, ?_⟩, ?_⟩
    · by_cases hp : p ∈ P
      · exact Act.records_produce hS hm.isAct hm.ready.body hm.parts hrec p hp
      · have : produce s.conf (a.head W) p = ∅ := hov'.outside p hp
        rintro q ⟨A, hA, -⟩
        rw [show (produce s.conf (a.head W) p, _).1 = _ from this] at hA
        exact hA.elim
    · intro i hi
      by_cases hp : p ∈ a.participants W
      · simp only [Past.next, Past.act, hp, ite_true, List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | rfl
        · exact (hg.2.1 p).2.2 i hi
        · exact hvo
      · simp only [Past.next, Past.act, hp, ite_false] at hi
        exact (hg.2.1 p).2.2 i hi
    · intro p hp
      have hpa : p ∉ a.participants W := fun h => hp (hm.parts h)
      simp only [Past.next, Past.act, hpa, ite_false]
      exact hg.2.2 p hp

/-- "By Lemma (Records), with `P` for `V` and for `U`, the local states of each state of a run of
`𝒢` over `P` are in `S(P)`." -/
theorem Run.good (r : Run W 𝒢 P) (n : ℕ) : Good W 𝒢 P (r.past n) (r.state n) := by
  induction n with
  | zero =>
    have hov := Run.isOver hS r 0
    refine ⟨hov, fun p => ?_, fun _ _ => rfl⟩
    rw [r.init]
    exact (localStates 𝒢).init P
  | succ n ih =>
    cases hl : r.label n with
    | none =>
      rw [(r.stop n hl).1]
      simpa only [Run.past, hl] using ih
    | some l =>
      simpa only [Run.past, hl] using ih.next hS (r.step n l hl)

omit hS in
/-- "So the agent configuration of the state is an agent configuration of `𝓕(P)`." -/
theorem acfg_agentConfig {e : Past Ag} {s : State Ag} (hg : Good W 𝒢 P e s) :
    IsAgentConfig P ((localStates 𝒢).S P) ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR
      (sameVol W 𝒢) (acfg W 𝒢 P e s) := by
  refine ⟨?_, ?_, fun p _ => hg.2.1 p⟩
  · intro p hp
    apply Prod.ext
    · show {K | ∃ i, (p, i) ∈ s.wills ∧ OverP W 𝒢 P i ∧ K = clsOfVol W 𝒢 i} = ∅
      ext K
      constructor
      · rintro ⟨i, hw, -, -⟩
        exact (hp (hg.1.wills _ hw).1).elim
      · intro h; exact h.elim
    · exact Prod.ext (hg.1.outside p hp) (hg.2.2 p hp)
  · rintro p _ K ⟨i, hw, ⟨t, ht, htR⟩, rfl⟩
    refine ⟨t, htR, ?_, clsOfVol_eq_cls ht⟩
    have : t.parts = i.parts := by
      obtain ⟨a, g, hI, rfl, rfl⟩ := ht
      exact hI.parts
    rw [this]
    exact (hg.1.wills _ hw).2.2.2.2

omit hS in
/-- "A transition by Will or by Unwill of a volition whose class is over `P` is a volition change
of its agent, since two volitions have no transaction in common.  A transition by Will or by
Unwill of any other volition changes no agent configuration." -/
theorem acfg_will {e : Past Ag} {c : Config Ag} {w : Set (Ag × Volition Ag)} {p : Ag} {i : Volition Ag}
    (hn : (p, i) ∉ w) (hg : Good W 𝒢 P e ⟨c, w⟩) (hg' : Good W 𝒢 P e ⟨c, insert (p, i) w⟩) :
    acfg W 𝒢 P e ⟨c, w⟩ = acfg W 𝒢 P e ⟨c, insert (p, i) w⟩ ∨
      (VolitionChange P ((localStates 𝒢).S P) ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR
          (sameVol W 𝒢) p (acfg W 𝒢 P e ⟨c, w⟩) (acfg W 𝒢 P e ⟨c, insert (p, i) w⟩) ∧
        VolitionChange P ((localStates 𝒢).S P) ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR
          (sameVol W 𝒢) p (acfg W 𝒢 P e ⟨c, insert (p, i) w⟩) (acfg W 𝒢 P e ⟨c, w⟩)) := by
  by_cases hov : OverP W 𝒢 P i
  · right
    have hpP : p ∈ P := (hg'.1.wills (p, i) (Set.mem_insert _ _)).1
    have hvol : (acfg W 𝒢 P e ⟨c, w⟩ p).1 ≠ (acfg W 𝒢 P e ⟨c, insert (p, i) w⟩ p).1 := by
      intro heq
      have hin : clsOfVol W 𝒢 i ∈ (acfg W 𝒢 P e ⟨c, insert (p, i) w⟩ p).1 :=
        ⟨i, Set.mem_insert _ _, hov, rfl⟩
      rw [← heq] at hin
      obtain ⟨i', hw', -, hK⟩ := hin
      obtain ⟨t, ht, -⟩ := hov
      rw [clsOfVol_inj ht hK] at hn
      exact hn hw'
    have hoth : ∀ q, q ≠ p → acfg W 𝒢 P e ⟨c, w⟩ q = acfg W 𝒢 P e ⟨c, insert (p, i) w⟩ q := by
      intro q hq
      apply Prod.ext
      · show {K | ∃ i', (q, i') ∈ w ∧ _ ∧ _} = {K | ∃ i', (q, i') ∈ insert (p, i) w ∧ _ ∧ _}
        ext K
        constructor
        · rintro ⟨i', hw', h2⟩
          exact ⟨i', Set.mem_insert_of_mem _ hw', h2⟩
        · rintro ⟨i', hw', h2⟩
          rcases hw' with heq | hw'
          · exact absurd (Prod.mk.inj heq).1 hq
          · exact ⟨i', hw', h2⟩
      · rfl
    exact ⟨⟨acfg_agentConfig hg, acfg_agentConfig hg', hpP, hvol, rfl, hoth⟩,
      ⟨acfg_agentConfig hg', acfg_agentConfig hg, hpP, hvol.symm, rfl,
        fun q hq => (hoth q hq).symm⟩⟩
  · left
    funext q
    apply Prod.ext
    · show {K | ∃ i', (q, i') ∈ w ∧ _ ∧ _} = {K | ∃ i', (q, i') ∈ insert (p, i) w ∧ _ ∧ _}
      ext K
      constructor
      · rintro ⟨i', hw', h2⟩
        exact ⟨i', Set.mem_insert_of_mem _ hw', h2⟩
      · rintro ⟨i', hw', h2⟩
        rcases hw' with heq | hw'
        · rw [(Prod.mk.inj heq).2] at h2
          exact absurd h2.1 hov
        · exact ⟨i', hw', h2⟩
    · rfl

/-- An act has a participant, since its head is not empty. -/
theorem act_nonempty {a : Act TS Ag} (ha : a.IsAct W 𝒢) : (a.participants W).Nonempty := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (Contract.ImpIn.form hS ha.mem ha.impIn).1
  exact ⟨W.agentOf (a.val l.agent), l.agent, Or.inl ⟨l, hl, rfl⟩, rfl⟩

open Classical in
/-- The volition-guarded transaction that an act induces from a configuration in which it is ready,
and from the sequences of volitions of its participants. -/
noncomputable def mkTrans (a : Act TS Ag) (c : Config Ag) (e : Past Ag) (ha : a.IsAct W 𝒢) :
    VGTrans Ag (MState Ag) where
  trans :=
    { parts := a.participants W
      src := fun p => if p ∈ a.participants W then (c p, e p) else default
      tgt := fun p => if p ∈ a.participants W then
        (produce c (a.head W) p, e p ++ [a.volition W]) else default
      finite := (IsVolition.finite ⟨a, ha, rfl⟩).1
      nonempty := act_nonempty hS ha
      src_out := fun p hp => by simp only [hp, ite_false]
      tgt_out := fun p hp => by simp only [hp, ite_false]
      ne := by
        intro heq
        obtain ⟨p, hp⟩ := act_nonempty hS ha
        have h1 := congrArg (fun m => m.2.length) (congrFun heq p)
        simp [hp] at h1 }
  guard := a.guards W
  guard_sub := Act.guards_subset (Contract.ImpIn.form hS ha.mem ha.impIn)

/-- The transaction of `mkTrans` is one that the act induces. -/
theorem mkTrans_induces {a : Act TS Ag} {c : Config Ag} {e : Past Ag} (ha : a.IsAct W 𝒢)
    (hl : ∀ p, IsLocalState (sig 𝒢) (c p)) (hr : Ready W 𝒢 c a) :
    InducesT W 𝒢 a (mkTrans hS a c e ha) := by
  have hsrc : ∀ p ∈ a.participants W, (mkTrans hS a c e ha).trans.src p = (c p, e p) :=
    fun p hp => by simp only [mkTrans, hp, ite_true]
  refine ⟨ha, rfl, fun p => ?_, hr.congr (fun p hp => (congrArg Prod.fst (hsrc p hp)).symm),
    fun p hp => ?_, rfl⟩
  · by_cases hp : p ∈ a.participants W
    · rw [hsrc p hp]; exact hl p
    · rw [(mkTrans hS a c e ha).trans.src_out p hp]
      exact ⟨Set.finite_empty, fun _ h => h.elim, fun _ h => h.elim⟩
  · have h1 : (mkTrans hS a c e ha).trans.tgt p =
        (produce c (a.head W) p, e p ++ [a.volition W]) := by simp only [mkTrans, hp, ite_true]
    rw [h1, hsrc p hp]
    exact Prod.ext (produce_congr (c := c)
      (d := fun p => ((mkTrans hS a c e ha).trans.src p).1)
      (congrArg Prod.fst (hsrc p hp)).symm) rfl

/-- "A transition by Act takes an act that is ready in `c` and whose volition is willed for each of
its guards.  The act induces the transaction of `𝓕(P)` from `c` over its participants, whose class
is willed for its guards, and the transition is the volitional machine transaction that this
transaction induces." -/
theorem acfg_act {e : Past Ag} {s : State Ag} {a : Act TS Ag} (hm : MayBeTaken W 𝒢 P s a)
    (hg : Good W 𝒢 P e s)
    (hg' : Good W 𝒢 P (e.act W a) ⟨produce s.conf (a.head W), {x ∈ s.wills | x.2 ≠ a.volition W}⟩) :
    ∃ t, t ∈ clsOfVol W 𝒢 (a.volition W) ∧
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).Induces P ((localStates 𝒢).S P) (sameVol W 𝒢) t
        (acfg W 𝒢 P e s,
          acfg W 𝒢 P (e.act W a) ⟨produce s.conf (a.head W), {x ∈ s.wills | x.2 ≠ a.volition W}⟩) := by
  classical
  have hInd : InducesT W 𝒢 a (mkTrans hS a s.conf e hm.isAct) :=
    mkTrans_induces hS hm.isAct hg.1.local_ hm.ready
  have hsrc : ∀ p ∈ a.participants W,
      (mkTrans hS a s.conf e hm.isAct).trans.src p = (s.conf p, e p) :=
    fun p hp => by simp only [mkTrans, hp, ite_true]
  have htgt : ∀ p ∈ a.participants W, (mkTrans hS a s.conf e hm.isAct).trans.tgt p =
      (produce s.conf (a.head W) p, e.act W a p) :=
    fun p hp => by simp only [mkTrans, Past.act, hp, ite_true]
  have hgR : mkTrans hS a s.conf e hm.isAct ∈ ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).vg :=
    ⟨⟨a, hInd⟩, P, hm.parts, subset_rfl, fun p hp =>
      ⟨by rw [hsrc p hp]; exact hg.2.1 p, by rw [htgt p hp]; exact hg'.2.1 p⟩⟩
  have htcls : (mkTrans hS a s.conf e hm.isAct).trans ∈ clsOfVol W 𝒢 (a.volition W) :=
    ⟨a, _, hInd, rfl, rfl⟩
  have hcls := (clsOfVol_eq_cls htcls).symm
  have htR : (mkTrans hS a s.conf e hm.isAct).trans ∈
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR := ⟨_, hgR, rfl⟩
  refine ⟨_, htcls, Or.inl ⟨_, hgR, rfl, ⟨acfg_agentConfig hg, acfg_agentConfig hg', htR,
    hm.parts, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro q hq
    rw [hcls]
    exact ⟨a.volition W, hm.willed q hq, ⟨_, htcls, htR⟩, rfl⟩
  · intro p hp
    exact (hsrc p hp).symm
  · intro p hp
    exact (htgt p hp).symm
  · intro p _ hp
    have hp : p ∉ a.participants W := hp
    exact Prod.ext (produce_of_not_participant hp).symm
      (by simp only [acfg, Past.act, hp, ite_false])
  · intro p _
    rw [hcls]
    ext K
    constructor
    · rintro ⟨i, hw, hov, rfl⟩
      refine ⟨⟨i, hw.1, hov, rfl⟩, ?_⟩
      intro heq
      obtain ⟨t, ht, -⟩ := hov
      exact hw.2 (clsOfVol_inj ht heq)
    · rintro ⟨⟨i, hw, hov, rfl⟩, hne⟩
      refine ⟨i, ⟨hw, fun heq => hne ?_⟩, hov, rfl⟩
      show clsOfVol W 𝒢 i = clsOfVol W 𝒢 (a.volition W)
      rw [show i = a.volition W from heq]

theorem acfg_act' {e : Past Ag} {s s' : State Ag} {a : Act TS Ag} (h : Step W 𝒢 P s (.act a) s')
    (hg : Good W 𝒢 P e s) (hg' : Good W 𝒢 P (e.act W a) s') :
    ∃ t, t ∈ clsOfVol W 𝒢 (a.volition W) ∧
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).Induces P ((localStates 𝒢).S P) (sameVol W 𝒢) t
        (acfg W 𝒢 P e s, acfg W 𝒢 P (e.act W a) s') := by
  cases h with
  | act hm => exact acfg_act hS hm hg hg'

/-- A transition of `𝒢` over `P` that changes the agent configuration is a transition of
`𝓕(P)`. -/
theorem step_T {e : Past Ag} {s s' : State Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s')
    (hg : Good W 𝒢 P e s) (hg' : Good W 𝒢 P (e.next W l) s') (hne : acfg W 𝒢 P e s ≠ acfg W 𝒢 P (e.next W l) s') :
    (acfg W 𝒢 P e s, acfg W 𝒢 P (e.next W l) s') ∈ ((vgProtocol W 𝒢).sys P).T := by
  cases h with
  | @will c w p i hv ho hp hpers hn =>
    rcases acfg_will hn hg hg' with heq | ⟨hvc, -⟩
    · exact absurd heq hne
    · exact Or.inl ⟨_, hvc⟩
  | @unwill c w p i hw =>
    have hins : insert (p, i) (w \ {(p, i)}) = w := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hw]
    have hn : (p, i) ∉ w \ {(p, i)} := fun h => h.2 rfl
    have hg0 : Good W 𝒢 P e ⟨c, insert (p, i) (w \ {(p, i)})⟩ := by rw [hins]; exact hg
    rcases acfg_will hn hg' hg0 with heq | ⟨-, hvc⟩
    · rw [hins] at heq
      exact absurd heq.symm hne
    · rw [hins] at hvc
      exact Or.inl ⟨_, hvc⟩
  | act hm =>
    obtain ⟨t, -, hind⟩ := acfg_act hS hm hg hg'
    exact Or.inr ⟨t, hind⟩

omit hS in
/-- "A class over `P` is enabled in the agent configuration of `e` if and only if its volition is
enabled in `e`, both being that an act with the volition is ready and it is willed for its
guards": the part that the proof uses. -/
theorem enabled_of_classEnabled {e : Past Ag} {s : State Ag} {i : Volition Ag}
    {t₀ : MTrans Ag (MState Ag)} (ht₀ : t₀ ∈ clsOfVol W 𝒢 i)
    (h : ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).ClassEnabledIn (sameVol W 𝒢) t₀
      (acfg W 𝒢 P e s)) : Enabled W 𝒢 P s i := by
  rcases h with ⟨g, hgR, hrel, hen⟩ | ⟨j, hj, -⟩
  · obtain ⟨a', hI⟩ := hgR.1
    have hvol : a'.volition W = i := by
      rw [hI.volition, ← (sameVol_iff.1 hrel).2.2, volOf_of_mem ht₀]
    refine ⟨a', hvol, hI.isAct, ?_, ?_, ?_⟩
    · rw [← hI.parts]
      obtain ⟨-, P', h1, h2, -⟩ := hgR
      exact h1.trans h2
    · exact hI.ready.congr
        (fun p hp => (congrArg Prod.fst (hen.1 p (by rw [hI.parts]; exact hp))).symm)
    · intro q hq
      obtain ⟨i', hw', -, hK⟩ := hen.2 q (by rw [hI.guard]; exact hq)
      have hmem : g.trans ∈ clsOfVol W 𝒢 i' := by
        rw [← hK]
        exact (sameVol_equiv W 𝒢).refl _ ⟨g, hgR.1, rfl⟩
      have : i' = a'.volition W := by rw [← volOf_of_mem hmem, hI.volition]
      rw [← this]
      exact hw'
  · exact (not_mem_ite hj).elim

/-- Proposition (Volition-guarded transactions), the first part: "The agent configurations of each
run of `𝒢` over `P` are a safe run of `𝓕(P)`."
Difference: widening.  Decisions 15, 77.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `(vgProtocol W 𝒢).sys P` is
`𝓕(P)`, and `r.agentConfigs` is the sequence of the agent configurations of `r`, by decision 76. 
`IsRun` and `Safe` are a run and a safe run of a transition system, of the VMAT paper.  The Lean
statement assumes that `𝒢` is well-formed. -/
theorem volition_guarded_safe (r : Run W 𝒢 P) :
    ((vgProtocol W 𝒢).sys P).IsRun r.agentConfigs ∧ ((vgProtocol W 𝒢).sys P).Safe r.agentConfigs := by
  have hstepT : ∀ n, acfg W 𝒢 P (r.past (n + 1)) (r.state (n + 1)) ≠ acfg W 𝒢 P (r.past n) (r.state n) →
      (acfg W 𝒢 P (r.past n) (r.state n), acfg W 𝒢 P (r.past (n + 1)) (r.state (n + 1))) ∈ ((vgProtocol W 𝒢).sys P).T := by
    intro n hne
    rcases hl : r.label n with _ | l
    · exact absurd (by rw [(r.stop n hl).1, r.past_none hl]) hne
    · have hp := r.past_some hl
      have hg' := r.good hS (n + 1)
      rw [hp] at hg' hne ⊢
      exact step_T hS (r.step n l hl) (r.good hS n) hg' (fun h => hne h.symm)
  refine ⟨⟨⟨once_closed _, by rw [Run.agentConfigs, once_zero]; simp, ?_⟩, ?_⟩, ?_⟩
  · intro k c hc
    obtain ⟨m, -, rfl⟩ := once_some hc
    exact (acfg_agentConfig (r.good hS m)).mem_agentStates
  · show once _ 0 = some _
    rw [once_zero]
    congr 1
    funext p
    show acfg W 𝒢 P (r.past 0) (r.state 0) p = default
    rw [r.init]
    apply Prod.ext
    · show {K | ∃ i, (p, i) ∈ (State.initial : State Ag).wills ∧ _ ∧ _} = ∅
      ext K
      constructor
      · rintro ⟨i, hw, -⟩
        exact absurd hw (by simp [State.initial])
      · intro h; exact h.elim
    · rfl
  · intro k c c' hk hk'
    obtain ⟨m, hm, rfl⟩ := once_some hk
    obtain ⟨m', hm', rfl⟩ := once_some hk'
    obtain ⟨hlt, hne, heq⟩ := blockStart_succ hm hm'
    obtain ⟨n, rfl⟩ : ∃ n, m' = n + 1 := ⟨m' - 1, by omega⟩
    have hnm : acfg W 𝒢 P (r.past n) (r.state n) = acfg W 𝒢 P (r.past m) (r.state m) := heq n (by omega) (by omega)
    show (acfg W 𝒢 P (r.past m) (r.state m), acfg W 𝒢 P (r.past (n + 1)) (r.state (n + 1))) ∈ _
    rw [← hnm]
    exact hstepT n (by rw [hnm]; exact hne)

/-- Proposition (Volition-guarded transactions), the second part: "and those of each correct run
of `𝒢` over `P` are a correct run of `𝓕(P)`."
Difference: widening.  Decisions 15, 77.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `(vgProtocol W 𝒢).sys P` is
`𝓕(P)`, and `r.agentConfigs` is the sequence of the agent configurations of `r`, by decision 76. 
`IsRun` and `Correct` are a run and a correct run of a transition system, of the VMAT paper.  The Lean
statement assumes that `𝒢` is well-formed. -/
theorem volition_guarded_correct (r : Run W 𝒢 P) (hc : r.Correct) :
    ((vgProtocol W 𝒢).sys P).IsRun r.agentConfigs ∧
      ((vgProtocol W 𝒢).sys P).Correct r.agentConfigs := by
  obtain ⟨hrun, hsafe⟩ := volition_guarded_safe hS r
  refine ⟨hrun, hsafe, ?_⟩
  rintro ⟨x, ⟨t₀, t₀', hx, -, -⟩, n₀, hn₀, hen, hno⟩
  obtain ⟨c₀, hc₀⟩ := Option.ne_none_iff_exists'.1 hn₀
  obtain ⟨m₀, hm₀, -⟩ := once_some hc₀
  obtain ⟨a₀, g₀, hI₀, rfl⟩ := mem_TR.1 (VSpec.restrictTo_TR_sub hx.mem_TR)
  have ht₀ : g₀.trans ∈ clsOfVol W 𝒢 (a₀.volition W) := ⟨a₀, g₀, hI₀, rfl, rfl⟩
  apply hc
  refine ⟨a₀.volition W, m₀, ?_, ?_⟩
  · intro m hm
    obtain ⟨k, mk, hk, hbk, hmk, heq⟩ := block_cover hm₀ m hm
    have hone : r.agentConfigs k = some (acfg W 𝒢 P (r.past m) (r.state m)) := by
      simp only [Run.agentConfigs, once, hbk, Option.map_some]
      rw [heq m hmk le_rfl]
    have hce := hen k _ hk hone
    exact enabled_of_classEnabled ht₀
      ((enabled_classes_sys (vg_valid P) (acfg_agentConfig (r.good hS m)) hx).2 hce)
  · intro m hm a hT hvol
    have hp : r.past (m + 1) = (r.past m).act W a := r.past_some hT
    have hg' := r.good hS (m + 1)
    rw [hp] at hg'
    obtain ⟨t, htc, hind⟩ := acfg_act' hS (r.step m _ hT) (r.good hS m) hg'
    rw [← hp] at hind
    have hne : acfg W 𝒢 P (r.past (m + 1)) (r.state (m + 1)) ≠ acfg W 𝒢 P (r.past m) (r.state m) :=
      fun h => hind.mach_ne h.symm
    obtain ⟨k, mk, hk, hbk, hmk, heq⟩ := block_cover hm₀ m hm
    have hone : r.agentConfigs k = some (acfg W 𝒢 P (r.past m) (r.state m)) := by
      simp only [Run.agentConfigs, once, hbk, Option.map_some]
      rw [heq m hmk le_rfl]
    have hone' : r.agentConfigs (k + 1) = some (acfg W 𝒢 P (r.past (m + 1)) (r.state (m + 1))) := by
      simp only [Run.agentConfigs, once, block_step hbk hmk heq hne, Option.map_some]
    refine hno k _ _ hk hone hone' ⟨g₀.trans, t, hx, hind, ?_⟩
    rw [hvol, clsOfVol_eq_cls ht₀] at htc
    exact htc

end Setting

end Grassroots.Calculus
