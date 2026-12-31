/-
Grassroots Contracts Calculus, Section 3.2, Proposition (Volition-guarded transactions).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit b0fd3ecf,
sections/01b-contract-object.tex and sections/appendix-grassroots-proofs.tex; and
EShapiro2/Grassroots-atomic-transactions, commit 9a2957b, which `Grassroots/VMAT` follows.
-/
import Grassroots.Calculus.Projections
import Grassroots.Calculus.Destutter
import Grassroots.Calculus.Countable
import Grassroots.VMAT.VolitionalProtocols

namespace Grassroots.Calculus

open Grassroots.VMAT

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- The volitions of the acts are countably many, as the acts are. -/
theorem countable_volitions (hS : ContractSet.WellFormed 𝒢) (W : World TS Ag) :
    {i : Volition TS Ag | ∃ a : Act TS Ag, a.IsAct W 𝒢 ∧ a.volition W (sig 𝒢) = i}.Countable := by
  have := W.countable
  refine (Set.countable_range fun x : String × ℕ × List (Tm Ag) =>
    (actOf 𝒢 x).volition W (sig 𝒢)).mono ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨x, hx⟩ := exists_actOf hS ha
  exact ⟨x, (hx.volition _).symm⟩

theorem Act.volition_finite (S : Sig TS) (a : Act TS Ag) :
    (a.volition W S).parts.Finite ∧ (a.volition W S).head.Finite := by
  refine ⟨?_, List.finite_toSet (a.head W S)⟩
  exact (a.imp.agents_finite.image (fun x => W.agentOf (a.val x))).subset
    (fun p ⟨x, hx, h⟩ => ⟨x, hx, h⟩)

/-! ## The transactions that the acts induce -/

/-- "The machine state of an agent has a local state and a finite sequence of volitions.  Its
initial machine state has the initial local state and the empty sequence."
Difference: none. -/
abbrev MState (TS : TypeSystem) (Ag : Type) := LocalState Ag × List (Volition TS Ag)

/-- "Let an act with participants `A`, guards `Q` and volition `i` be ready in a configuration `d` over
`A`.  It induces the volition-guarded transactions guarded by `Q` that do two things.  They change the
local states of `A` from `d` to the configuration that its head produces from `d`.  They add `i` at the
end of the sequence of each agent of `A`."
Difference: representation.  Decision 73. -/
structure InducesT (W : World TS Ag) (𝒢 : Set (Contract TS)) (a : Act TS Ag)
    (g : VGTrans Ag (MState TS Ag)) : Prop where
  isAct : a.IsAct W 𝒢
  parts : g.trans.parts = a.participants W
  local_ : ∀ p, IsLocalState (sig 𝒢) (g.trans.src p).1
  ready : Ready W 𝒢 (fun p => (g.trans.src p).1) a
  tgt : ∀ p ∈ a.participants W, g.trans.tgt p =
    (produce (sig 𝒢) (fun p => (g.trans.src p).1) (a.head W (sig 𝒢)) p, (g.trans.src p).2 ++ [a.volition W (sig 𝒢)])
  guard : g.guard = a.guards W

/-- "Let `R` be the set of the volition-guarded transactions that the acts of the contracts of `𝒢`
induce."
Difference: representation.  Decision 73. -/
def vgSpec (W : World TS Ag) (𝒢 : Set (Contract TS)) : VSpec Ag (MState TS Ag) where
  vg := {g | ∃ a, InducesT W 𝒢 a g}
  ite := ∅

/-- "And `∼` the equivalence of the transactions that acts with the same volition induce."
Difference: reading.  Decision 75. -/
def sameVol (W : World TS Ag) (𝒢 : Set (Contract TS)) (t t' : MTrans Ag (MState TS Ag)) : Prop :=
  ∃ a a' g g', InducesT W 𝒢 a g ∧ InducesT W 𝒢 a' g' ∧ g.trans = t ∧ g'.trans = t' ∧
    a.volition W (sig 𝒢) = a'.volition W (sig 𝒢)

/-- "For `P ⊂ Π`, let `S(P)` be the set of the machine states whose atoms and volitions have only
agents of `P`."
Difference: reading.  Decision 74. -/
def localStates (𝒢 : Set (Contract TS)) : LocalStates Ag (MState TS Ag) where
  S := fun P => {m | IsLocalState (sig 𝒢) m.1 ∧ (∀ q, Records m.1 q → q ∈ P) ∧ ∀ i ∈ m.2, i.Over P}
  init := fun _ => ⟨⟨Set.finite_empty, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩,
    fun _ ⟨_, h, _⟩ => h.elim, fun _ h => absurd h List.not_mem_nil⟩
  mono := fun _ _ hPP' _ hs => ⟨hs.1, fun q hq => hPP' (hs.2.1 q hq), fun i hi =>
    ⟨(hs.2.2 i hi).1.trans hPP', fun l hl t ht q hq => hPP' ((hs.2.2 i hi).2 l hl t ht q hq)⟩⟩

open Classical in
/-- "A transaction of `R` over `A` has one volition, the last of the sequence of each agent of `A`
after it." -/
noncomputable def volOf (t : MTrans Ag (MState TS Ag)) : Volition TS Ag :=
  (t.tgt t.nonempty.some).2.getLastD ⟨(⟨"", "", [], [], []⟩ : Contract TS).impliedUndertaking, ∅, ∅⟩

theorem InducesT.volition {a : Act TS Ag} {g : VGTrans Ag (MState TS Ag)}
    (h : InducesT W 𝒢 a g) : a.volition W (sig 𝒢) = volOf g.trans := by
  have hp : g.trans.nonempty.some ∈ a.participants W := h.parts ▸ g.trans.nonempty.some_mem
  simp [volOf, h.tgt _ hp]

theorem InducesT.volOf_parts {a : Act TS Ag} {g : VGTrans Ag (MState TS Ag)}
    (h : InducesT W 𝒢 a g) : (volOf g.trans).parts = g.trans.parts := by
  rw [← h.volition]; exact h.parts.symm

theorem mem_TR {t : MTrans Ag (MState TS Ag)} :
    t ∈ (vgSpec W 𝒢).TR ↔ ∃ a g, InducesT W 𝒢 a g ∧ g.trans = t := by
  constructor
  · rintro ⟨g, ⟨a, ha⟩, rfl⟩
    exact ⟨a, g, ha, rfl⟩
  · rintro ⟨a, g, ha, rfl⟩
    exact ⟨g, ⟨a, ha⟩, rfl⟩

theorem sameVol_iff {t t' : MTrans Ag (MState TS Ag)} :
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
theorem sameVol_equiv (hS : ContractSet.WellFormed 𝒢) (W : World TS Ag) :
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
    refine ((countable_volitions hS W).image
      (fun i => {t | t ∈ (vgSpec W 𝒢).TR ∧ volOf t = i})).mono ?_
    rintro K ⟨t, ht, rfl⟩
    obtain ⟨a, g, hg, rfl⟩ := mem_TR.1 ht
    refine ⟨volOf g.trans, ?_, ?_⟩
    · exact ⟨a, hg.isAct, hg.volition⟩
    · ext t'
      constructor
      · rintro ⟨ht', hv⟩
        exact sameVol_iff.2 ⟨ht, ht', hv.symm⟩
      · intro h
        exact ⟨(sameVol_iff.1 h).2.1, (sameVol_iff.1 h).2.2.symm⟩

/-! ## The protocol -/

/-- "Each participant of such an act gets the volition of the act at the end of its sequence." -/
theorem InducesT.moves {a : Act TS Ag} {g : VGTrans Ag (MState TS Ag)}
    (h : InducesT W 𝒢 a g) {p : Ag} (hp : p ∈ g.trans.parts) :
    g.trans.src p ≠ g.trans.tgt p := by
  rw [h.tgt p (h.parts ▸ hp)]
  intro heq
  have := congrArg (fun m => m.2.length) heq
  simp at this

theorem not_mem_ite {SF : LocalStates Ag (MState TS Ag)} {Q : Set Ag} {i : ITE Ag (MState TS Ag)} :
    i ∉ ((vgSpec W 𝒢).restrictTo SF Q).ite := by
  intro h
  exact h.1

/-- What the volitional transactions-based protocol assumes holds of `R`, `S` and `∼`: "Two
machine transactions of `𝓕(P)` of different classes, each induced by an act with no guard, have
disjoint `P`-closures." -/
theorem vg_valid (hS : ContractSet.WellFormed 𝒢) (Q : Set Ag) :
    ((vgSpec W 𝒢).restrictTo (localStates 𝒢) Q).Valid ((localStates 𝒢).S Q) (vgSpec W 𝒢).TR
      (sameVol W 𝒢) Q where
  init := (localStates 𝒢).init Q
  over := by
    rintro g ⟨-, P', -, hP', hov⟩ p hp
    exact ⟨(localStates 𝒢).mono _ _ hP' (hov p hp).1, (localStates 𝒢).mono _ _ hP' (hov p hp).2⟩
  overIte := fun i hi => (not_mem_ite hi).elim
  thenMem := fun i hi => (not_mem_ite hi).elim
  sub := VSpec.restrictTo_TR_sub
  equiv := sameVol_equiv hS W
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
      exact hn (heq ▸ (sameVol_equiv hS W).refl _ ⟨g, hg.1, rfl⟩)
    · exact (not_mem_ite hi').elim
    · exact (not_mem_ite hi).elim
    · exact (not_mem_ite hi).elim

/-- `R`, `S` and `∼` are as Definition (Volitional Transactions-Based Protocol) assumes. -/
theorem vgPSpec (hS : ContractSet.WellFormed 𝒢) (W : World TS Ag) : VPSpec (localStates 𝒢) (vgSpec W 𝒢) (sameVol W 𝒢) := ⟨vg_valid hS⟩

/-- "Let `𝓕` be the volitional transactions-based protocol over `R`, `S` and `∼`."
Difference: representation.  Decision 73. -/
noncomputable def vgProtocol (hS : ContractSet.WellFormed 𝒢) (W : World TS Ag) : Protocol Ag (AState Ag (MState TS Ag)) :=
  vProtocol (localStates 𝒢) (vgSpec W 𝒢) (sameVol W 𝒢) (vgPSpec hS W)

/-! ## The agent configurations of a run -/

/-- "If the acts with a volition induce any transactions, these constitute the class of the
volition."
Difference: reading.  Decision 75. -/
def clsOfVol (W : World TS Ag) (𝒢 : Set (Contract TS)) (i : Volition TS Ag) :
    Set (MTrans Ag (MState TS Ag)) :=
  {t | ∃ a g, InducesT W 𝒢 a g ∧ g.trans = t ∧ a.volition W (sig 𝒢) = i}

theorem volOf_of_mem {i : Volition TS Ag} {t : MTrans Ag (MState TS Ag)}
    (ht : t ∈ clsOfVol W 𝒢 i) : volOf t = i := by
  obtain ⟨a, g, hg, rfl, rfl⟩ := ht
  exact hg.volition.symm

theorem clsOfVol_eq_cls {i : Volition TS Ag} {t : MTrans Ag (MState TS Ag)}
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
theorem clsOfVol_inj {i i' : Volition TS Ag} {t : MTrans Ag (MState TS Ag)}
    (ht : t ∈ clsOfVol W 𝒢 i) (h : clsOfVol W 𝒢 i = clsOfVol W 𝒢 i') : i = i' := by
  have h1 := volOf_of_mem ht
  rw [h] at ht
  rw [← h1, volOf_of_mem ht]

/-- "A class is over `P` if it has a transaction with participants in `P` and machine states in
`S(P)`."
Difference: reading.  Decision 75. -/
def OverP (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (i : Volition TS Ag) : Prop :=
  ∃ t, t ∈ clsOfVol W 𝒢 i ∧ t ∈ ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR

/-- The volitions of the acts taken before a state, of each agent. -/
abbrev Past (TS : TypeSystem) (Ag : Type) := Ag → List (Volition TS Ag)

open Classical in
/-- An act adds its volition at the end of the sequence of each participant. -/
noncomputable def Past.act (W : World TS Ag) (𝒢 : Set (Contract TS)) (e : Past TS Ag) (a : Act TS Ag) : Past TS Ag :=
  fun p => if p ∈ a.participants W then e p ++ [a.volition W (sig 𝒢)] else e p

open Classical in
/-- The volitions of the acts taken before the state after a transition with label `l`. -/
noncomputable def Past.next (W : World TS Ag) (𝒢 : Set (Contract TS)) (e : Past TS Ag) : Label TS Ag → Past TS Ag
  | .act a => e.act W 𝒢 a
  | _ => e

/-- For each agent, the volitions of the acts taken before the state with the agent as a participant, in
their order. -/
noncomputable def Run.past (r : Run W 𝒢 P) : ℕ → Past TS Ag
  | 0 => fun _ => []
  | n + 1 => match r.label n with
    | some l => (r.past n).next W 𝒢 l
    | none => r.past n

theorem Run.past_some (r : Run W 𝒢 P) {n : ℕ} {l : Label TS Ag} (h : r.label n = some l) :
    r.past (n + 1) = (r.past n).next W 𝒢 l := by simp only [Run.past, h]

theorem Run.past_none (r : Run W 𝒢 P) {n : ℕ} (h : r.label n = none) :
    r.past (n + 1) = r.past n := by simp only [Run.past, h]

/-- "The agent configuration of a state of a run of `𝒢` over `P` has a machine state and a
volitional state for each agent.  The machine state has the local state of the agent and, in their
order, the volitions of the acts taken before with the agent as a participant.  The volitional state has
the classes over `P` of the volitions willed for the agent."
Difference: representation.  Decision 73. -/
def acfg (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (e : Past TS Ag) (s : State TS Ag) :
    AConfig Ag (MState TS Ag) :=
  fun p => ({K | ∃ i, (p, i) ∈ s.wills ∧ OverP W 𝒢 P i ∧ K = clsOfVol W 𝒢 i}, s.conf p, e p)

/-- "The agent configurations of a run of `𝒢` over `P` are those of its states, in their order,
with consecutive equal ones taken once."
Difference: reading.  Decision 76. -/
noncomputable def Run.agentConfigs (r : Run W 𝒢 P) : ℕ → Option (AConfig Ag (MState TS Ag)) :=
  once (fun n => acfg W 𝒢 P (r.past n) (r.state n))

/-- A state of a run, with the volitions of the acts taken before it: it is a state of `𝒢` over
`P`, "the machine states of each state of the run are in `S(P)`", and those of the agents outside
`P` are initial. -/
def Good (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (e : Past TS Ag) (s : State TS Ag) :
    Prop :=
  s.IsOver W 𝒢 P ∧ (∀ p, (s.conf p, e p) ∈ (localStates 𝒢).S P) ∧ ∀ p, p ∉ P → e p = []

section Setting
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- "The volition of each act that the run takes is over `P`."  The volition of an act with a guard is
willed, and so is over `P`.  An agent variable of an act with no guard is an initiator of it, or
occurs in a primitive body atom of its initiator, by Initiator. -/
theorem MayBeTaken.volition_over {s : State TS Ag} {a : Act TS Ag} (hm : MayBeTaken W 𝒢 P s a)
    (hov : s.IsOver W 𝒢 P)
    (hrec : ∀ p ∈ P, ∀ q, Records (s.conf p) q → q ∈ P) : (a.volition W (sig 𝒢)).Over P := by
  have hwf := hm.isAct.impIn.wf hS hm.isAct.mem
  by_cases hg : a.imp.guards = []
  · refine ⟨hm.parts, fun l hl t ht q hq => ?_⟩
    obtain ⟨l0, hl0, rfl, -⟩ := Act.mem_head.1 hl
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    obtain ⟨v, hv, hqv⟩ := occurs_bodyVal hq
    have hvv := Act.occurs_vars (Or.inl hl0) ht0 hv
    obtain ⟨x, ⟨hx, hgiv⟩, -⟩ := hwf.w7
    have hinc : TS.includesAgent (a.imp.ty v) := by
      by_contra hinc
      exact W.no_agent _ hinc _ (hm.isAct.wellTyped v hvv) q hqv
    have hxP : W.agentOf (a.val x) ∈ P := hm.parts ⟨x, hx, rfl⟩
    by_cases hvx : v = x
    · subst hvx
      rw [Act.val_agent hwf.form hm.isAct.wellTyped hx] at hqv
      rw [Tm.occurs_leaf.1 hqv]; exact hxP
    · cases hgiv v hvv hvx with
      | @body l' t' _ hl' ht' hv' =>
        obtain ⟨h1, h2, h3, h4⟩ := hl'
        have htrue := (hm.ready.body _ (Act.mem_body.2 ⟨l', h1, rfl⟩)).1 h2
        have hocc : (Tm.bind (bodyVal a.val) t').Occurs (some q) :=
          Tm.occurs_bind.2 ⟨some v, hv', Tm.occurs_map_of_occurs hqv⟩
        have hr := TrueAt.records hS (s := (a.bodyLit W l').atom) h4 htrue
          (List.mem_map_of_mem ht') hocc
        rw [show (a.bodyLit W l').agent = W.agentOf (a.val x) by rw [← h3]; rfl] at hr
        rcases hr with hr | rfl
        · exact hrec _ hxP q hr
        · exact hxP
      | head h => rw [hg] at h; exact absurd h List.not_mem_nil
      | comp _ _ _ _ _ _ h _ h' => exact absurd hinc (h v h')
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hg
    exact (hov.wills _ (hm.willed _ ⟨x, hx, rfl⟩)).2.2.2

/-- The machine states stay in `S(P)`. -/
theorem Good.next {e : Past TS Ag} {s s' : State TS Ag} {l : Label TS Ag} (hg : Good W 𝒢 P e s)
    (h : Step W 𝒢 P s l s') : Good W 𝒢 P (e.next W 𝒢 l) s' := by
  classical
  have hov' := h.isOver hS hg.1
  cases h with
  | will _ _ _ _ => exact ⟨hov', hg.2⟩
  | unwill _ => exact ⟨hov', hg.2⟩
  | @act s a hm =>
    have hrec : ∀ p ∈ P, ∀ q, Records (s.conf p) q → q ∈ P := fun p _ => (hg.2.1 p).2.1
    have hvo := hm.volition_over hS hg.1 hrec
    refine ⟨hov', fun p => ⟨hov'.local_ p, ?_, ?_⟩, ?_⟩
    · by_cases hp : p ∈ P
      · exact Act.records_produce hS hm.isAct hm.ready.body hm.parts hrec p hp
      · have : produce (sig 𝒢) s.conf (a.head W (sig 𝒢)) p = ∅ := hov'.outside p hp
        rintro q ⟨A, hA, -⟩
        rw [show (produce (sig 𝒢) s.conf (a.head W (sig 𝒢)) p, _).1 = _ from this] at hA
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

/-- By Lemma (Records), the machine states of each state of a run of `𝒢` over `P` are in `S(P)`. -/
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

/-- "So the agent configuration of the state is an agent configuration of `𝓕(P)`." -/
theorem acfg_agentConfig {e : Past TS Ag} {s : State TS Ag} (hg : Good W 𝒢 P e s) :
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
    exact (hg.1.wills _ hw).2.2.1.mem_parts hS

/-- "A transition by Will or by Unwill of a volition whose class is over `P` is a volition change
of its agent, since two volitions have no transaction in common.  A transition by Will or by
Unwill of any other volition changes no agent configuration." -/
theorem acfg_will {e : Past TS Ag} {c : Config Ag} {w : Set (Ag × Volition TS Ag)} {p : Ag} {i : Volition TS Ag}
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
    exact ⟨⟨acfg_agentConfig hS hg, acfg_agentConfig hS hg', hpP, hvol, rfl, hoth⟩,
      ⟨acfg_agentConfig hS hg', acfg_agentConfig hS hg, hpP, hvol.symm, rfl,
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
noncomputable def mkTrans (a : Act TS Ag) (c : Config Ag) (e : Past TS Ag) (ha : a.IsAct W 𝒢) :
    VGTrans Ag (MState TS Ag) where
  trans :=
    { parts := a.participants W
      src := fun p => if p ∈ a.participants W then (c p, e p) else default
      tgt := fun p => if p ∈ a.participants W then
        (produce (sig 𝒢) c (a.head W (sig 𝒢)) p, e p ++ [a.volition W (sig 𝒢)]) else default
      finite := (Act.volition_finite (sig 𝒢) a).1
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
theorem mkTrans_induces {a : Act TS Ag} {c : Config Ag} {e : Past TS Ag} (ha : a.IsAct W 𝒢)
    (hl : ∀ p, IsLocalState (sig 𝒢) (c p)) (hr : Ready W 𝒢 c a) :
    InducesT W 𝒢 a (mkTrans hS a c e ha) := by
  have hsrc : ∀ p ∈ a.participants W, (mkTrans hS a c e ha).trans.src p = (c p, e p) :=
    fun p hp => by simp only [mkTrans, hp, ite_true]
  refine ⟨ha, rfl, fun p => ?_, hr.congr (fun p hp => (congrArg Prod.fst (hsrc p hp)).symm),
    fun p hp => ?_, rfl⟩
  · by_cases hp : p ∈ a.participants W
    · rw [hsrc p hp]; exact hl p
    · rw [(mkTrans hS a c e ha).trans.src_out p hp]
      exact ⟨Set.finite_empty, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  · have h1 : (mkTrans hS a c e ha).trans.tgt p =
        (produce (sig 𝒢) c (a.head W (sig 𝒢)) p, e p ++ [a.volition W (sig 𝒢)]) := by simp only [mkTrans, hp, ite_true]
    rw [h1, hsrc p hp]
    exact Prod.ext (produce_congr _ (c := c)
      (d := fun p => ((mkTrans hS a c e ha).trans.src p).1)
      (congrArg Prod.fst (hsrc p hp)).symm) rfl

/-- "A transition by Act takes an act that is ready in `c` and whose volition is willed for each of
its guards.  The act induces the transaction of `𝓕(P)` from `c` over its participants, whose class
is willed for its guards, and the transition is the volitional machine transaction that this
transaction induces." -/
theorem acfg_act {e : Past TS Ag} {s : State TS Ag} {a : Act TS Ag} (hm : MayBeTaken W 𝒢 P s a)
    (hg : Good W 𝒢 P e s)
    (hg' : Good W 𝒢 P (e.act W 𝒢 a) ⟨produce (sig 𝒢) s.conf (a.head W (sig 𝒢)), {x ∈ s.wills | x.2 ≠ a.volition W (sig 𝒢)}⟩) :
    ∃ t, t ∈ clsOfVol W 𝒢 (a.volition W (sig 𝒢)) ∧
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).Induces P ((localStates 𝒢).S P) (sameVol W 𝒢) t
        (acfg W 𝒢 P e s,
          acfg W 𝒢 P (e.act W 𝒢 a) ⟨produce (sig 𝒢) s.conf (a.head W (sig 𝒢)), {x ∈ s.wills | x.2 ≠ a.volition W (sig 𝒢)}⟩) := by
  classical
  have hInd : InducesT W 𝒢 a (mkTrans hS a s.conf e hm.isAct) :=
    mkTrans_induces hS hm.isAct hg.1.local_ hm.ready
  have hsrc : ∀ p ∈ a.participants W,
      (mkTrans hS a s.conf e hm.isAct).trans.src p = (s.conf p, e p) :=
    fun p hp => by simp only [mkTrans, hp, ite_true]
  have htgt : ∀ p ∈ a.participants W, (mkTrans hS a s.conf e hm.isAct).trans.tgt p =
      (produce (sig 𝒢) s.conf (a.head W (sig 𝒢)) p, e.act W 𝒢 a p) :=
    fun p hp => by simp only [mkTrans, Past.act, hp, ite_true]
  have hgR : mkTrans hS a s.conf e hm.isAct ∈ ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).vg :=
    ⟨⟨a, hInd⟩, P, hm.parts, subset_rfl, fun p hp =>
      ⟨by rw [hsrc p hp]; exact hg.2.1 p, by rw [htgt p hp]; exact hg'.2.1 p⟩⟩
  have htcls : (mkTrans hS a s.conf e hm.isAct).trans ∈ clsOfVol W 𝒢 (a.volition W (sig 𝒢)) :=
    ⟨a, _, hInd, rfl, rfl⟩
  have hcls := (clsOfVol_eq_cls htcls).symm
  have htR : (mkTrans hS a s.conf e hm.isAct).trans ∈
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR := ⟨_, hgR, rfl⟩
  refine ⟨_, htcls, Or.inl ⟨_, hgR, rfl, ⟨acfg_agentConfig hS hg, acfg_agentConfig hS hg', htR,
    hm.parts, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro q hq
    rw [hcls]
    exact ⟨a.volition W (sig 𝒢), hm.willed q hq, ⟨_, htcls, htR⟩, rfl⟩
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
      show clsOfVol W 𝒢 i = clsOfVol W 𝒢 (a.volition W (sig 𝒢))
      rw [show i = a.volition W (sig 𝒢) from heq]

theorem acfg_act' {e : Past TS Ag} {s s' : State TS Ag} {a : Act TS Ag} (h : Step W 𝒢 P s (.act a) s')
    (hg : Good W 𝒢 P e s) (hg' : Good W 𝒢 P (e.act W 𝒢 a) s') :
    ∃ t, t ∈ clsOfVol W 𝒢 (a.volition W (sig 𝒢)) ∧
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).Induces P ((localStates 𝒢).S P) (sameVol W 𝒢) t
        (acfg W 𝒢 P e s, acfg W 𝒢 P (e.act W 𝒢 a) s') := by
  cases h with
  | act hm => exact acfg_act hS hm hg hg'

/-- A transition of `𝒢` over `P` that changes the agent configuration is a transition of
`𝓕(P)`. -/
theorem step_T {e : Past TS Ag} {s s' : State TS Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s')
    (hg : Good W 𝒢 P e s) (hg' : Good W 𝒢 P (e.next W 𝒢 l) s') (hne : acfg W 𝒢 P e s ≠ acfg W 𝒢 P (e.next W 𝒢 l) s') :
    (acfg W 𝒢 P e s, acfg W 𝒢 P (e.next W 𝒢 l) s') ∈ ((vgProtocol hS W).sys P).T := by
  cases h with
  | @will c w p i hv ho hpers hn =>
    rcases acfg_will hS hn hg hg' with heq | ⟨hvc, -⟩
    · exact absurd heq hne
    · exact Or.inl ⟨_, hvc⟩
  | @unwill c w p i hw =>
    have hins : insert (p, i) (w \ {(p, i)}) = w := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hw]
    have hn : (p, i) ∉ w \ {(p, i)} := fun h => h.2 rfl
    have hg0 : Good W 𝒢 P e ⟨c, insert (p, i) (w \ {(p, i)})⟩ := by rw [hins]; exact hg
    rcases acfg_will hS hn hg' hg0 with heq | ⟨-, hvc⟩
    · rw [hins] at heq
      exact absurd heq.symm hne
    · rw [hins] at hvc
      exact Or.inl ⟨_, hvc⟩
  | act hm =>
    obtain ⟨t, -, hind⟩ := acfg_act hS hm hg hg'
    exact Or.inr ⟨t, hind⟩

/-- Proposition (Volition-guarded transactions), "The agent configurations of each
run of `𝒢` over `P` are a safe run of `𝓕(P)`."
Difference: widening.  Decisions 15, 77.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `(vgProtocol hS W).sys P` is
`𝓕(P)`, and `r.agentConfigs` is the sequence of the agent configurations of `r`, by decision 76. 
`IsRun` and `Safe` are a run and a safe run of a transition system, of the VMAT paper.  The Lean
statement assumes that `𝒢` is well-formed. -/
theorem volition_guarded_safe (r : Run W 𝒢 P) :
    ((vgProtocol hS W).sys P).IsRun r.agentConfigs ∧ ((vgProtocol hS W).sys P).Safe r.agentConfigs := by
  have hstepT : ∀ n, acfg W 𝒢 P (r.past (n + 1)) (r.state (n + 1)) ≠ acfg W 𝒢 P (r.past n) (r.state n) →
      (acfg W 𝒢 P (r.past n) (r.state n), acfg W 𝒢 P (r.past (n + 1)) (r.state (n + 1))) ∈ ((vgProtocol hS W).sys P).T := by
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
    exact (acfg_agentConfig hS (r.good hS m)).mem_agentStates
  · show once _ 0 = some _
    rw [once_zero]
    congr 1
    funext p
    show acfg W 𝒢 P (r.past 0) (r.state 0) p = default
    rw [r.init]
    apply Prod.ext
    · show {K | ∃ i, (p, i) ∈ (State.initial : State TS Ag).wills ∧ _ ∧ _} = ∅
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

end Setting

end Grassroots.Calculus
