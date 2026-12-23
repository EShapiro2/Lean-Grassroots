/-
Grassroots Contracts Calculus, Section 3.2, Proposition (Volition-guarded transactions).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5,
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

/-- "An act with participants `A` and guards `Q` that is ready in a configuration `d` over `A`
induces the volition-guarded transaction `d → d'` guarded by `Q`, with `d'` the configuration that
its head produces from `d`."
Difference: representation.  Decision 73. -/
structure InducesT (W : World TS Ag) (𝒢 : Set (Contract TS)) (a : Act TS Ag)
    (g : VGTrans Ag (LocalState Ag)) : Prop where
  isAct : a.IsAct W 𝒢
  parts : g.trans.parts = a.participants W
  local_ : ∀ p, IsLocalState (sig 𝒢) (g.trans.src p)
  ready : Ready W 𝒢 g.trans.src a
  tgt : g.trans.tgt = produce g.trans.src (a.head W)
  guard : g.guard = a.guards W

/-- "Let `R` be the set of the volition-guarded transactions that the acts of the contracts of `𝒢`
induce."
Difference: representation.  Decision 73. -/
def vgSpec (W : World TS Ag) (𝒢 : Set (Contract TS)) : VSpec Ag (LocalState Ag) where
  vg := {g | ∃ a, InducesT W 𝒢 a g}
  ite := ∅

/-- "And `∼` the equivalence of the transactions that acts with the same volition induce."
Difference: reading.  Decision 75. -/
def sameVol (W : World TS Ag) (𝒢 : Set (Contract TS)) (t t' : MTrans Ag (LocalState Ag)) : Prop :=
  ∃ a a' g g', InducesT W 𝒢 a g ∧ InducesT W 𝒢 a' g' ∧ g.trans = t ∧ g'.trans = t' ∧
    a.volition W = a'.volition W

/-- "For `P ⊂ Π`, let `S(P)` be the set of the local states whose atoms have only agents of
`P`."
Difference: reading.  Decision 74. -/
def localStates (𝒢 : Set (Contract TS)) : LocalStates Ag (LocalState Ag) where
  S := fun P => {s | IsLocalState (sig 𝒢) s ∧ ∀ q, Records s q → q ∈ P}
  init := fun _ => ⟨⟨Set.finite_empty, fun _ h => h.elim, fun _ h => h.elim⟩,
    fun _ ⟨_, h, _⟩ => h.elim⟩
  mono := fun _ _ hPP' _ hs => ⟨hs.1, fun q hq => hPP' (hs.2 q hq)⟩

/-- The volition that a machine transaction has: "The literals of the head of an act that induces
it are the atoms that `d'` adds to `d` and the negations of the atoms that it removes … and its
participants are `A`." -/
def volOf (t : MTrans Ag (LocalState Ag)) : Volition Ag where
  parts := t.parts
  head := {l | (l.neg = false ∧ l.atom ∈ t.tgt l.agent ∧ l.atom ∉ t.src l.agent) ∨
    (l.neg = true ∧ l.atom ∈ t.src l.agent ∧ l.atom ∉ t.tgt l.agent)}

/-- "A transaction `d → d'` of `R` over `A` has one volition." -/
theorem InducesT.volition {a : Act TS Ag} {g : VGTrans Ag (LocalState Ag)}
    (h : InducesT W 𝒢 a g) : a.volition W = volOf g.trans := by
  apply Volition.ext
  · exact h.parts.symm
  · ext l
    obtain ⟨neg, p, s⟩ := l
    constructor
    · intro hl
      have hl' : (⟨neg, p, s⟩ : GLit Ag) ∈ a.head W := hl
      have hc := h.ready.changes _ hl'
      cases neg
      · refine Or.inl ⟨rfl, ?_, hc.1 rfl⟩
        rw [h.tgt]
        exact Or.inr hl'
      · refine Or.inr ⟨rfl, hc.2 rfl, ?_⟩
        rw [h.tgt]
        rintro (⟨-, hn⟩ | hf)
        · exact hn hl'
        · exact (h.ready.changes _ hf).1 rfl (hc.2 rfl)
    · rintro (⟨hneg, hin, hnot⟩ | ⟨hneg, hin, hnot⟩)
      · dsimp only at hneg hin hnot
        subst hneg
        rw [h.tgt] at hin
        rcases hin with ⟨h1, -⟩ | hf
        · exact absurd h1 hnot
        · exact hf
      · dsimp only at hneg hin hnot
        subst hneg
        rw [h.tgt] at hnot
        by_contra hl
        exact hnot (Or.inl ⟨hin, hl⟩)

theorem mem_TR {t : MTrans Ag (LocalState Ag)} :
    t ∈ (vgSpec W 𝒢).TR ↔ ∃ a g, InducesT W 𝒢 a g ∧ g.trans = t := by
  constructor
  · rintro ⟨g, ⟨a, ha⟩, rfl⟩
    exact ⟨a, g, ha, rfl⟩
  · rintro ⟨a, g, ha, rfl⟩
    exact ⟨g, ⟨a, ha⟩, rfl⟩

theorem sameVol_iff {t t' : MTrans Ag (LocalState Ag)} :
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
  parts := fun _ _ h => congrArg Volition.parts (sameVol_iff.1 h).2.2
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

section Setting
variable (hS : Setting W 𝒢)
include hS

theorem Contract.ImpIn.w5 {G : Contract TS} {C : Imp TS} (hG : G ∈ 𝒢) (h : G.ImpIn C) :
    C.W5 := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · intro hg
    simp [Contract.impliedUndertaking] at hg
  · intro hg x hx
    rw [Contract.withUndertakings_agents] at hx
    obtain ⟨l, hl, hlx⟩ := ((hS.wf.wf G hG).imps n hn).w5 hg x hx
    exact ⟨l, Contract.mem_withUndertakings_head.2 (Or.inl hl), hlx⟩

/-- "Each participant of such an act has a head literal, which changes its local state." -/
theorem InducesT.moves {a : Act TS Ag} {g : VGTrans Ag (LocalState Ag)}
    (h : InducesT W 𝒢 a g) (hg : g.guard = ∅) {p : Ag} (hp : p ∈ g.trans.parts) :
    g.trans.src p ≠ g.trans.tgt p := by
  have hnil : a.imp.guards = [] := by
    by_contra hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have : W.agentOf (a.val x) ∈ a.guards W := ⟨x, hx, rfl⟩
    rw [← h.guard, hg] at this
    exact this
  rw [h.parts] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨l, hl, rfl⟩ := Contract.ImpIn.w5 hS h.isAct.mem h.isAct.impIn hnil x hx
  have hmem : a.headLit W l ∈ (volOf g.trans).head := by
    rw [← h.volition]
    exact Act.mem_head.2 ⟨l, hl, rfl⟩
  intro heq
  rcases hmem with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact h2 (by rw [show g.trans.src (a.headLit W l).agent = g.trans.tgt (a.headLit W l).agent
      from heq]; exact h1)
  · exact h2 (by rw [← show g.trans.src (a.headLit W l).agent = g.trans.tgt (a.headLit W l).agent
      from heq]; exact h1)

omit hS in
theorem not_mem_ite {SF : LocalStates Ag (LocalState Ag)} {Q : Set Ag} {i : ITE Ag (LocalState Ag)} :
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
          apply ha.moves hS hung hp
          rw [← (hx.2.2.2.1 p hp).1, ← (hx.2.2.2.1 p hp).2]
          exact hx'.2.2.2.2 p (hx.1 hp) hp'
        · intro hp
          by_contra hp'
          apply ha'.moves hS hung' hp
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
theorem vgPSpec : VPSpec (localStates 𝒢) (vgSpec W 𝒢) (sameVol W 𝒢) := ⟨vg_valid hS⟩

end Setting

/-- "Let `𝓕` be the volitional transactions-based protocol over `R`, `S` and `∼`."
Difference: representation.  Decision 73. -/
noncomputable def vgProtocol (hS : Setting W 𝒢) : Protocol Ag (AState Ag (LocalState Ag)) :=
  vProtocol (localStates 𝒢) (vgSpec W 𝒢) (sameVol W 𝒢) (vgPSpec hS)

/-! ## The agent configurations of a run -/

/-- "If the acts with a volition induce any transactions, these constitute the class of the
volition."
Difference: reading.  Decision 75. -/
def clsOfVol (W : World TS Ag) (𝒢 : Set (Contract TS)) (i : Volition Ag) :
    Set (MTrans Ag (LocalState Ag)) :=
  {t | ∃ a g, InducesT W 𝒢 a g ∧ g.trans = t ∧ a.volition W = i}

theorem volOf_of_mem {i : Volition Ag} {t : MTrans Ag (LocalState Ag)}
    (ht : t ∈ clsOfVol W 𝒢 i) : volOf t = i := by
  obtain ⟨a, g, hg, rfl, rfl⟩ := ht
  exact hg.volition.symm

theorem clsOfVol_eq_cls {i : Volition Ag} {t : MTrans Ag (LocalState Ag)}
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
theorem clsOfVol_inj {i i' : Volition Ag} {t : MTrans Ag (LocalState Ag)}
    (ht : t ∈ clsOfVol W 𝒢 i) (h : clsOfVol W 𝒢 i = clsOfVol W 𝒢 i') : i = i' := by
  have h1 := volOf_of_mem ht
  rw [h] at ht
  rw [← h1, volOf_of_mem ht]

/-- "A class is over `P` if it has a transaction with participants in `P` and local states in
`S(P)`."
Difference: reading.  Decision 75. -/
def OverP (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (i : Volition Ag) : Prop :=
  ∃ t, t ∈ clsOfVol W 𝒢 i ∧ t ∈ ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR

/-- "The agent configuration of a state of `𝒢` over `P` has the local state of each agent as its
machine state, and the classes over `P` of the volitions willed for it as its volitional
state."
Difference: representation.  Decision 73. -/
def acfg (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (s : State Ag) :
    AConfig Ag (LocalState Ag) :=
  fun p => ({K | ∃ i, (p, i) ∈ s.wills ∧ OverP W 𝒢 P i ∧ K = clsOfVol W 𝒢 i}, s.conf p)

/-- "The agent configurations of a run of `𝒢` over `P` are those of its states, in their order,
with consecutive equal ones taken once."
Difference: reading.  Decision 76. -/
noncomputable def Run.agentConfigs (r : Run W 𝒢 P) : ℕ → Option (AConfig Ag (LocalState Ag)) :=
  once (fun n => acfg W 𝒢 P (r.state n))

/-- A state of a run: it is a state of `𝒢` over `P`, and its local states are in `S(P)`. -/
def Good (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) (s : State Ag) : Prop :=
  s.IsOver W 𝒢 P ∧ ∀ p, s.conf p ∈ (localStates 𝒢).S P

section Setting
variable (hS : Setting W 𝒢)
include hS

/-- "By Lemma (Records), with `P` for `V` and for `U`, the local states of each state of a run of
`𝒢` over `P` are in `S(P)`." -/
theorem Run.good (r : Run W 𝒢 P) (n : ℕ) : Good W 𝒢 P (r.state n) := by
  have hov := Run.isOver hS.wf r n
  refine ⟨hov, fun p => ⟨hov.local_ p, ?_⟩⟩
  by_cases hp : p ∈ P
  · exact records hS.wf r P n (fun m _ a ha => Or.inl (r.mayBeTaken ha).parts) p hp
  · rw [hov.outside p hp]
    rintro q ⟨_, h, _⟩
    exact h.elim

omit hS in
/-- "So the agent configuration of the state is an agent configuration of `𝓕(P)`." -/
theorem acfg_agentConfig {s : State Ag} (hg : Good W 𝒢 P s) :
    IsAgentConfig P ((localStates 𝒢).S P) ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR
      (sameVol W 𝒢) (acfg W 𝒢 P s) := by
  refine ⟨?_, ?_, fun p _ => hg.2 p⟩
  · intro p hp
    apply Prod.ext
    · show {K | ∃ i, (p, i) ∈ s.wills ∧ OverP W 𝒢 P i ∧ K = clsOfVol W 𝒢 i} = ∅
      ext K
      constructor
      · rintro ⟨i, hw, -, -⟩
        exact (hp (hg.1.wills _ hw).1).elim
      · intro h; exact h.elim
    · exact hg.1.outside p hp
  · rintro p _ K ⟨i, hw, ⟨t, ht, htR⟩, rfl⟩
    refine ⟨t, htR, ?_, clsOfVol_eq_cls ht⟩
    have : t.parts = i.parts := congrArg Volition.parts (volOf_of_mem ht)
    rw [this]
    exact (hg.1.wills _ hw).2.2.2.2

omit hS in
/-- "A transition by Will or by Unwill of a volition whose class is over `P` is a volition change
of its agent, since two volitions have no transaction in common.  A transition by Will or by
Unwill of any other volition changes no agent configuration." -/
theorem acfg_will {c : Config Ag} {w : Set (Ag × Volition Ag)} {p : Ag} {i : Volition Ag}
    (hn : (p, i) ∉ w) (hg : Good W 𝒢 P ⟨c, w⟩) (hg' : Good W 𝒢 P ⟨c, insert (p, i) w⟩) :
    acfg W 𝒢 P ⟨c, w⟩ = acfg W 𝒢 P ⟨c, insert (p, i) w⟩ ∨
      (VolitionChange P ((localStates 𝒢).S P) ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR
          (sameVol W 𝒢) p (acfg W 𝒢 P ⟨c, w⟩) (acfg W 𝒢 P ⟨c, insert (p, i) w⟩) ∧
        VolitionChange P ((localStates 𝒢).S P) ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR
          (sameVol W 𝒢) p (acfg W 𝒢 P ⟨c, insert (p, i) w⟩) (acfg W 𝒢 P ⟨c, w⟩)) := by
  by_cases hov : OverP W 𝒢 P i
  · right
    have hpP : p ∈ P := (hg'.1.wills (p, i) (Set.mem_insert _ _)).1
    have hvol : (acfg W 𝒢 P ⟨c, w⟩ p).1 ≠ (acfg W 𝒢 P ⟨c, insert (p, i) w⟩ p).1 := by
      intro heq
      have hin : clsOfVol W 𝒢 i ∈ (acfg W 𝒢 P ⟨c, insert (p, i) w⟩ p).1 :=
        ⟨i, Set.mem_insert _ _, hov, rfl⟩
      rw [← heq] at hin
      obtain ⟨i', hw', -, hK⟩ := hin
      obtain ⟨t, ht, -⟩ := hov
      rw [clsOfVol_inj ht hK] at hn
      exact hn hw'
    have hoth : ∀ q, q ≠ p → acfg W 𝒢 P ⟨c, w⟩ q = acfg W 𝒢 P ⟨c, insert (p, i) w⟩ q := by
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

/-- The volition-guarded transaction that an act induces from a configuration over its
participants in which it is ready. -/
noncomputable def mkTrans (a : Act TS Ag) (d : Config Ag) (ha : a.IsAct W 𝒢)
    (hd : ∀ p, p ∉ a.participants W → d p = ∅) (hr : Ready W 𝒢 d a) :
    VGTrans Ag (LocalState Ag) where
  trans :=
    { parts := a.participants W
      src := d
      tgt := produce d (a.head W)
      finite := (IsVolition.finite ⟨a, ha, rfl⟩).1
      nonempty := by
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _
          (Contract.ImpIn.form hS.wf ha.mem ha.impIn).1
        exact ⟨W.agentOf (a.val l.agent), l.agent, Or.inl ⟨l, hl, rfl⟩, rfl⟩
      src_out := hd
      tgt_out := fun p hp => by rw [produce_of_not_participant hp]; exact hd p hp
      ne := by
        intro heq
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _
          (Contract.ImpIn.form hS.wf ha.mem ha.impIn).1
        have key : ∀ L : GLit Ag, L ∈ a.head W → False := by
          rintro ⟨neg, p, s⟩ hmem
          have hc := hr.changes _ hmem
          cases neg
          · apply hc.1 rfl
            show s ∈ d p
            rw [heq]
            exact Or.inr hmem
          · have h1 : s ∈ d p := hc.2 rfl
            rw [heq] at h1
            rcases h1 with ⟨-, hn⟩ | hf
            · exact hn hmem
            · exact (hr.changes _ hf).1 rfl (hc.2 rfl)
        exact key _ (Act.mem_head.2 ⟨l, hl, rfl⟩) }
  guard := a.guards W
  guard_sub := Act.guards_subset (Contract.ImpIn.form hS.wf ha.mem ha.impIn)

/-- "A transition by Act takes an act that is ready in `c` and whose volition is willed for each of
its guards.  The act induces the transaction of `𝓕(P)` from `c` over its participants, whose class
is willed for its guards, and the transition is the volitional machine transaction that this
transaction induces." -/
theorem acfg_act {s : State Ag} {a : Act TS Ag} (hm : MayBeTaken W 𝒢 P s a)
    (hg : Good W 𝒢 P s)
    (hg' : Good W 𝒢 P ⟨produce s.conf (a.head W), {x ∈ s.wills | x.2 ≠ a.volition W}⟩) :
    ∃ t, t ∈ clsOfVol W 𝒢 (a.volition W) ∧
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).Induces P ((localStates 𝒢).S P) (sameVol W 𝒢) t
        (acfg W 𝒢 P s,
          acfg W 𝒢 P ⟨produce s.conf (a.head W), {x ∈ s.wills | x.2 ≠ a.volition W}⟩) := by
  classical
  have hdA : ∀ p, p ∈ a.participants W → restrict (a.participants W) s.conf p = s.conf p :=
    fun p hp => by simp [restrict, hp]
  have hdout : ∀ p, p ∉ a.participants W → restrict (a.participants W) s.conf p = ∅ :=
    fun p hp => by simp only [restrict, hp, ↓reduceIte]; rfl
  have hr : Ready W 𝒢 (restrict (a.participants W) s.conf) a :=
    hm.ready.congr (fun p hp => (hdA p hp).symm)
  have hloc : ∀ p, IsLocalState (sig 𝒢) (restrict (a.participants W) s.conf p) := by
    intro p
    by_cases hp : p ∈ a.participants W
    · rw [hdA p hp]; exact hg.1.local_ p
    · rw [hdout p hp]; exact ⟨Set.finite_empty, fun _ h => h.elim, fun _ h => h.elim⟩
  have hInd : InducesT W 𝒢 a (mkTrans hS a _ hm.isAct hdout hr) :=
    ⟨hm.isAct, rfl, hloc, hr, rfl, rfl⟩
  have htgt : ∀ p, p ∈ a.participants W →
      (mkTrans hS a _ hm.isAct hdout hr).trans.tgt p = produce s.conf (a.head W) p :=
    fun p hp => produce_congr (hdA p hp)
  have hgR : mkTrans hS a _ hm.isAct hdout hr ∈
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).vg :=
    ⟨⟨a, hInd⟩, P, hm.parts, subset_rfl, fun p hp =>
      ⟨by show restrict (a.participants W) s.conf p ∈ _; rw [hdA p hp]; exact hg.2 p,
        by rw [htgt p hp]; exact hg'.2 p⟩⟩
  have htcls : (mkTrans hS a _ hm.isAct hdout hr).trans ∈ clsOfVol W 𝒢 (a.volition W) :=
    ⟨a, _, hInd, rfl, rfl⟩
  have hcls := (clsOfVol_eq_cls htcls).symm
  have htR : (mkTrans hS a _ hm.isAct hdout hr).trans ∈
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).TR := ⟨_, hgR, rfl⟩
  refine ⟨_, htcls, Or.inl ⟨_, hgR, rfl, ⟨acfg_agentConfig hg, acfg_agentConfig hg', htR,
    hm.parts, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro q hq
    rw [hcls]
    exact ⟨a.volition W, hm.willed q hq, ⟨_, htcls, htR⟩, rfl⟩
  · intro p hp
    exact (hdA p hp).symm
  · intro p hp
    exact (htgt p hp).symm
  · intro p _ hp
    exact (produce_of_not_participant hp).symm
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

theorem acfg_act' {s s' : State Ag} {a : Act TS Ag} (h : Step W 𝒢 P s (.act a) s')
    (hg : Good W 𝒢 P s) (hg' : Good W 𝒢 P s') :
    ∃ t, t ∈ clsOfVol W 𝒢 (a.volition W) ∧
      ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).Induces P ((localStates 𝒢).S P) (sameVol W 𝒢) t
        (acfg W 𝒢 P s, acfg W 𝒢 P s') := by
  cases h with
  | act hm => exact acfg_act hS hm hg hg'

/-- A transition of `𝒢` over `P` that changes the agent configuration is a transition of
`𝓕(P)`. -/
theorem step_T {s s' : State Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s')
    (hg : Good W 𝒢 P s) (hg' : Good W 𝒢 P s') (hne : acfg W 𝒢 P s ≠ acfg W 𝒢 P s') :
    (acfg W 𝒢 P s, acfg W 𝒢 P s') ∈ ((vgProtocol hS).sys P).T := by
  cases h with
  | @will c w p i hv ho hp hpers hn =>
    rcases acfg_will hn hg hg' with heq | ⟨hvc, -⟩
    · exact absurd heq hne
    · exact Or.inl ⟨_, hvc⟩
  | @unwill c w p i hw =>
    have hins : insert (p, i) (w \ {(p, i)}) = w := by
      rw [Set.insert_diff_singleton, Set.insert_eq_of_mem hw]
    have hn : (p, i) ∉ w \ {(p, i)} := fun h => h.2 rfl
    have hg0 : Good W 𝒢 P ⟨c, insert (p, i) (w \ {(p, i)})⟩ := by rw [hins]; exact hg
    rcases acfg_will hn hg' hg0 with heq | ⟨-, hvc⟩
    · rw [hins] at heq
      exact absurd heq.symm hne
    · rw [hins] at hvc
      exact Or.inl ⟨_, hvc⟩
  | act hm =>
    obtain ⟨t, -, hind⟩ := acfg_act hS hm hg hg'
    exact Or.inr ⟨t, hind⟩

/-- "A class over `P` is enabled in the agent configuration of `e` if and only if its volition is
enabled in `e`, both being that an act with the volition is ready and it is willed for its
guards": the part that the proof uses. -/
theorem enabled_of_classEnabled {s : State Ag} {i : Volition Ag}
    {t₀ : MTrans Ag (LocalState Ag)} (ht₀ : t₀ ∈ clsOfVol W 𝒢 i)
    (h : ((vgSpec W 𝒢).restrictTo (localStates 𝒢) P).ClassEnabledIn (sameVol W 𝒢) t₀
      (acfg W 𝒢 P s)) : Enabled W 𝒢 P s i := by
  rcases h with ⟨g, hgR, hrel, hen⟩ | ⟨j, hj, -⟩
  · obtain ⟨a', hI⟩ := hgR.1
    have hvol : a'.volition W = i := by
      rw [hI.volition, ← (sameVol_iff.1 hrel).2.2, volOf_of_mem ht₀]
    refine ⟨a', hvol, hI.isAct, ?_, ?_, ?_⟩
    · rw [← hI.parts]
      obtain ⟨-, P', h1, h2, -⟩ := hgR
      exact h1.trans h2
    · exact hI.ready.congr (fun p hp => (hen.1 p (by rw [hI.parts]; exact hp)).symm)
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
Difference: widening, narrowing.  Decisions 15, 77.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `(vgProtocol hS).sys P` is
`𝓕(P)`, and `r.agentConfigs` is the sequence of the agent configurations of `r`, by decision 76. 
`IsRun` and `Safe` are a run and a safe run of a transition system, of the VMAT paper.  By
decision 77 the Lean statement assumes `Setting W 𝒢`. -/
theorem volition_guarded_safe (r : Run W 𝒢 P) :
    ((vgProtocol hS).sys P).IsRun r.agentConfigs ∧ ((vgProtocol hS).sys P).Safe r.agentConfigs := by
  have hstepT : ∀ n, acfg W 𝒢 P (r.state (n + 1)) ≠ acfg W 𝒢 P (r.state n) →
      (acfg W 𝒢 P (r.state n), acfg W 𝒢 P (r.state (n + 1))) ∈ ((vgProtocol hS).sys P).T := by
    intro n hne
    rcases hl : r.label n with _ | l
    · exact absurd (by rw [(r.stop n hl).1]) hne
    · exact step_T hS (r.step n l hl) (r.good hS n) (r.good hS (n + 1)) (fun h => hne h.symm)
  refine ⟨⟨⟨once_closed _, by rw [Run.agentConfigs, once_zero]; simp, ?_⟩, ?_⟩, ?_⟩
  · intro k c hc
    obtain ⟨m, -, rfl⟩ := once_some hc
    exact (acfg_agentConfig (r.good hS m)).mem_agentStates
  · show once _ 0 = some _
    rw [once_zero]
    congr 1
    funext p
    show acfg W 𝒢 P (r.state 0) p = default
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
    have hnm : acfg W 𝒢 P (r.state n) = acfg W 𝒢 P (r.state m) := heq n (by omega) (by omega)
    show (acfg W 𝒢 P (r.state m), acfg W 𝒢 P (r.state (n + 1))) ∈ _
    rw [← hnm]
    exact hstepT n (by rw [hnm]; exact hne)

/-- Proposition (Volition-guarded transactions), the second part: "and those of each correct run
of `𝒢` over `P` are a correct run of `𝓕(P)`."
Difference: widening, narrowing.  Decisions 15, 77.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `(vgProtocol hS).sys P` is
`𝓕(P)`, and `r.agentConfigs` is the sequence of the agent configurations of `r`, by decision 76. 
`IsRun` and `Correct` are a run and a correct run of a transition system, of the VMAT paper.  By
decision 77 the Lean statement assumes `Setting W 𝒢`. -/
theorem volition_guarded_correct (r : Run W 𝒢 P) (hc : r.Correct) :
    ((vgProtocol hS).sys P).IsRun r.agentConfigs ∧
      ((vgProtocol hS).sys P).Correct r.agentConfigs := by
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
    have hone : r.agentConfigs k = some (acfg W 𝒢 P (r.state m)) := by
      simp only [Run.agentConfigs, once, hbk, Option.map_some]
      rw [heq m hmk le_rfl]
    have hce := hen k _ hk hone
    exact enabled_of_classEnabled hS ht₀
      ((enabled_classes_sys (vg_valid hS P) (acfg_agentConfig (r.good hS m)) hx).2 hce)
  · intro m hm a hT hvol
    obtain ⟨t, htc, hind⟩ := acfg_act' hS (r.step m _ hT) (r.good hS m) (r.good hS (m + 1))
    have hne : acfg W 𝒢 P (r.state (m + 1)) ≠ acfg W 𝒢 P (r.state m) :=
      fun h => hind.mach_ne h.symm
    obtain ⟨k, mk, hk, hbk, hmk, heq⟩ := block_cover hm₀ m hm
    have hone : r.agentConfigs k = some (acfg W 𝒢 P (r.state m)) := by
      simp only [Run.agentConfigs, once, hbk, Option.map_some]
      rw [heq m hmk le_rfl]
    have hone' : r.agentConfigs (k + 1) = some (acfg W 𝒢 P (r.state (m + 1))) := by
      simp only [Run.agentConfigs, once, block_step hbk hmk heq hne, Option.map_some]
    refine hno k _ _ hk hone hone' ⟨g₀.trans, t, hx, hind, ?_⟩
    rw [hvol, clsOfVol_eq_cls ht₀] at htc
    exact htc

end Setting

end Grassroots.Calculus
