/-
Volition-Guarded Multiagent Atomic Transactions, Section 2.2: Definition (Volitional Multiagent
Transition System), Definition (Enabled), Lemma (Enabled Classes).
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/transition-systems.tex.
-/
import Grassroots.VMAT.Closure

namespace Grassroots.VMAT

variable {Ag S : Type} [Inhabited S]

/-- "A set of volition-guarded transactions and volition-guarded if-then-else transactions."
Difference: representation.  Decision 62. -/
structure VSpec (Ag S : Type) [Inhabited S] where
  vg : Set (VGTrans Ag S)
  ite : Set (ITE Ag S)

namespace VSpec
variable (R : VSpec Ag S)

/-- "`T_R := {t : (t, Q') ∈ R for some Q'}`, the underlying machine transactions."
Difference: none. -/
def TR : Set (MTrans Ag S) := {t | ∃ g, g ∈ R.vg ∧ g.trans = t}

/-- `u` is "the machine transaction of an unguarded transaction in `R` or an else-branch", and
`t` is a transaction of its class: `u`, or the then-branch. -/
def Free (u t : MTrans Ag S) : Prop :=
  (∃ g, g ∈ R.vg ∧ g.Unguarded ∧ g.trans = u ∧ t = u) ∨
    ∃ i, i ∈ R.ite ∧ i.elseB = u ∧ i.thenB = t

/-- What Definition (Volitional Multiagent Transition System) assumes of `R`, the machine states
`S`, the equivalence `∼` and the agents `P`.  The equivalence is of a set `M` of machine
transactions that has `T_R`.
"Let `P ⊂ Π` be agents and `S` machine states with initial state `s₀`."
Difference: reading.  Decision 62. -/
structure Valid (St : Set S) (M : Set (MTrans Ag S)) (r : MTrans Ag S → MTrans Ag S → Prop)
    (P : Set Ag) : Prop where
  init : default ∈ St
  over : ∀ g, g ∈ R.vg → g.trans.Over St
  overIte : ∀ i, i ∈ R.ite → i.s ∈ St ∧ i.s' ∈ St ∧ i.s'' ∈ St
  /-- "That includes the then-branch `(s → s', {p})` of every volition-guarded if-then-else
  transaction `s → s' ; s''` guarded by `p` in `R`." -/
  thenMem : ∀ i, i ∈ R.ite → i.thenG ∈ R.vg
  sub : R.TR ⊆ M
  equiv : TransEquiv M r
  /-- (a) "every participant of every transaction in `R` is in `P`". -/
  a : ∀ g, g ∈ R.vg → g.trans.parts ⊆ P
  aIte : ∀ i, i ∈ R.ite → i.p ∈ P
  /-- (b) "no else-branch is in `T_R`". -/
  b : ∀ i, i ∈ R.ite → i.elseB ∉ R.TR
  /-- (c) "volition-guarded if-then-else transactions with the same else-branch have
  `∼`-equivalent then-branches, whose class is the class of the else-branch". -/
  c : ∀ i, i ∈ R.ite → ∀ j, j ∈ R.ite → i.elseB = j.elseB → r i.thenB j.thenB
  /-- (d) "two machine transactions of different classes, each the machine transaction of an
  unguarded transaction in `R` or an else-branch, have disjoint `P`-closures". -/
  d : ∀ u t u' t', R.Free u t → R.Free u' t' → ¬ r t t' →
    ∀ x, x ∈ closure St u P → x ∉ closure St u' P

/-- "`𝒜 := 2^{T_R/∼} × S` is the agent state space."
Difference: none. -/
def agentStates (St : Set S) (r : MTrans Ag S → MTrans Ag S → Prop) : Set (AState Ag S) :=
  {a | a.1 ⊆ classes r R.TR ∧ a.2 ∈ St}

/-- The transition `x` is a volitional machine transaction or an else transaction with the
inducing machine transaction `t`: "the inducing machine transaction of a volitional machine
transaction induced by `(t, Q')` is `t` and that of an else transaction is the then-branch
`s → s'` of its volition-guarded if-then-else transaction."
Difference: none. -/
def Induces (P : Set Ag) (St : Set S) (r : MTrans Ag S → MTrans Ag S → Prop) (t : MTrans Ag S)
    (x : AConfig Ag S × AConfig Ag S) : Prop :=
  (∃ g, g ∈ R.vg ∧ g.trans = t ∧ VolMachTrans P St R.TR r g x.1 x.2) ∨
    ∃ i, i ∈ R.ite ∧ i.thenB = t ∧ ElseTrans P St R.TR r i x.1 x.2

end VSpec

section Lemmas
variable {R : VSpec Ag S} {St : Set S} {M : Set (MTrans Ag S)}
  {r : MTrans Ag S → MTrans Ag S → Prop} {P : Set Ag}

theorem IsAgentConfig.mach_over {M : Set (MTrans Ag S)} {c : AConfig Ag S}
    (h : IsAgentConfig P St M r c) : ConfigOver P St (Grassroots.VMAT.mach c) :=
  ⟨fun p hp => h.mach p hp, fun p hp => by
    show (c p).2 = default
    rw [h.outside p hp]; rfl⟩

theorem IsAgentConfig.mem_agentStates {c : AConfig Ag S} (h : IsAgentConfig P St R.TR r c) :
    ConfigOver P (R.agentStates St r) c := by
  refine ⟨fun p hp => ⟨?_, h.mach p hp⟩, h.outside⟩
  rintro K hK
  obtain ⟨t, ht, -, rfl⟩ := h.vol p hp hK
  exact ⟨t, ht, rfl⟩

theorem VolMachTrans.mem_closure {M : Set (MTrans Ag S)} {g : VGTrans Ag S}
    {c c' : AConfig Ag S} (h : VolMachTrans P St M r g c c') :
    (mach c, mach c') ∈ closure St g.trans P :=
  ⟨h.parts, h.src.mach_over, h.tgt.mach_over, fun q hq => ⟨h.pre q hq, h.post q hq⟩,
    fun p hp hq => h.others p hp hq⟩

theorem ElseTrans.mem_closure {M : Set (MTrans Ag S)} {i : ITE Ag S} {c c' : AConfig Ag S}
    (h : ElseTrans P St M r i c c') :
    (mach c, mach c') ∈ closure St i.elseB P := by
  refine ⟨?_, h.src.mach_over, h.tgt.mach_over, ?_, ?_⟩
  · intro q hq
    have : q = i.p := by simpa [ITE.elseB] using hq
    rw [this]; exact h.mem
  · intro q hq
    have : q = i.p := by simpa [ITE.elseB] using hq
    subst this
    exact ⟨by simpa [ITE.elseB, mach] using h.pre, by simpa [ITE.elseB, mach] using h.post⟩
  · intro q hq hn
    have : q ≠ i.p := by simpa [ITE.elseB] using hn
    exact h.others q hq this

theorem VSpec.Induces.mem_TR {t : MTrans Ag S} {x : AConfig Ag S × AConfig Ag S}
    (h : R.Induces P St r t x) : t ∈ R.TR := by
  rcases h with ⟨g, hg, rfl, -⟩ | ⟨i, -, rfl, he⟩
  · exact ⟨g, hg, rfl⟩
  · exact he.thenMem

theorem VSpec.Induces.mach_ne {t : MTrans Ag S} {x : AConfig Ag S × AConfig Ag S}
    (h : R.Induces P St r t x) : x.1 ≠ x.2 := by
  intro he
  rcases h with ⟨g, -, -, hv⟩ | ⟨i, -, -, hv⟩
  · exact closure_ne hv.mem_closure (by rw [he])
  · exact closure_ne hv.mem_closure (by rw [he])

/-- "A step induced by a guarded transaction `(t, Q')`, `Q' ≠ ∅`, removes `[t]` from the
volitional state of each guard, which held it; a step of another class removes another class." -/
theorem VolMachTrans.rel_of_guard (he : TransEquiv M r) {N : Set (MTrans Ag S)}
    {g : VGTrans Ag S} {c c' : AConfig Ag S} (h : VolMachTrans P St N r g c c') {q : Ag}
    (hq : q ∈ g.guard) {t' : MTrans Ag S} (ht' : t' ∈ M)
    (hvol : (c' q).1 = (c q).1 \ {cls r t'}) : r g.trans t' := by
  have hqP : q ∈ P := h.parts (g.guard_sub hq)
  have hw := h.willed q hq
  have h1 : cls r g.trans ∉ (c' q).1 := by
    rw [h.vol q hqP]
    exact fun hh => hh.2 rfl
  rw [hvol] at h1
  have : cls r g.trans = cls r t' := by
    by_contra hne
    exact h1 ⟨hw, hne⟩
  exact he.rel_of_cls_eq ht' this

/-- "An else transaction removes none, so neither is that step." -/
theorem VolMachTrans.not_of_guard {N : Set (MTrans Ag S)} {g : VGTrans Ag S}
    {c c' : AConfig Ag S} (h : VolMachTrans P St N r g c c') {q : Ag} (hq : q ∈ g.guard)
    (hvol : (c' q).1 = (c q).1) : False := by
  have hqP : q ∈ P := h.parts (g.guard_sub hq)
  have hw := h.willed q hq
  rw [← hvol, h.vol q hqP] at hw
  exact hw.2 rfl

/-- The inducing machine transactions of a transition are of one class. -/
theorem VSpec.Induces.unique (hv : R.Valid St M r P) {t t' : MTrans Ag S}
    {x : AConfig Ag S × AConfig Ag S} (h : R.Induces P St r t x) (h' : R.Induces P St r t' x) :
    r t t' := by
  have he := hv.equiv
  have htM := hv.sub h.mem_TR
  have ht'M := hv.sub h'.mem_TR
  -- two transactions of `Free` with the transition in the closure of each
  have hfree : ∀ u u', R.Free u t → R.Free u' t' → (mach x.1, mach x.2) ∈ closure St u P →
      (mach x.1, mach x.2) ∈ closure St u' P → r t t' := by
    intro u u' hu hu' hx hx'
    by_contra hn
    exact hv.d u t u' t' hu hu' hn _ hx hx'
  rcases h with ⟨g, hg, rfl, hm⟩ | ⟨i, hi, rfl, hm⟩
  · rcases h' with ⟨g', hg', rfl, hm'⟩ | ⟨i', hi', rfl, hm'⟩
    · by_cases hgd : g.guard = ∅
      · by_cases hgd' : g'.guard = ∅
        · exact hfree _ _ (Or.inl ⟨g, hg, hgd, rfl, rfl⟩) (Or.inl ⟨g', hg', hgd', rfl, rfl⟩)
            (hm.mem_closure) (hm'.mem_closure)
        · obtain ⟨q, hq⟩ := Set.ne_empty_iff_nonempty.1 hgd'
          exact he.symm _ _ (hm'.rel_of_guard he hq htM
            (hm.vol q (hm'.parts (g'.guard_sub hq))))
      · obtain ⟨q, hq⟩ := Set.ne_empty_iff_nonempty.1 hgd
        exact hm.rel_of_guard he hq ht'M (hm'.vol q (hm.parts (g.guard_sub hq)))
    · by_cases hgd : g.guard = ∅
      · exact hfree _ _ (Or.inl ⟨g, hg, hgd, rfl, rfl⟩) (Or.inr ⟨i', hi', rfl, rfl⟩)
          (hm.mem_closure) (hm'.mem_closure)
      · obtain ⟨q, hq⟩ := Set.ne_empty_iff_nonempty.1 hgd
        exact (hm.not_of_guard hq (hm'.vol q (hm.parts (g.guard_sub hq)))).elim
  · rcases h' with ⟨g', hg', rfl, hm'⟩ | ⟨i', hi', rfl, hm'⟩
    · by_cases hgd' : g'.guard = ∅
      · exact hfree _ _ (Or.inr ⟨i, hi, rfl, rfl⟩) (Or.inl ⟨g', hg', hgd', rfl, rfl⟩)
          (hm.mem_closure) (hm'.mem_closure)
      · obtain ⟨q, hq⟩ := Set.ne_empty_iff_nonempty.1 hgd'
        exact (hm'.not_of_guard hq (hm.vol q (hm'.parts (g'.guard_sub hq)))).elim
    · exact hfree _ _ (Or.inr ⟨i, hi, rfl, rfl⟩) (Or.inr ⟨i', hi', rfl, rfl⟩)
        (hm.mem_closure) (hm'.mem_closure)

end Lemmas

/-- Definition (Volitional Multiagent Transition System): "the volitional multiagent transition
system induced by `(S, R, ∼)` over `P` is the multiagent transition system `(𝒜^P, c₀, T_V, ∼_V)`",
with `c₀^v_p = ∅` and `c₀^m_p = s₀`; `T_V` the volition changes, the volitional machine
transactions induced by the volition-guarded transactions of `R`, and the else transactions
induced by the if-then-else transactions of `R`; and `∼_V` that "relates two volitional machine
transactions or else transactions whenever their inducing machine transactions are
`∼`-equivalent".
"`c₀ ∈ 𝒜^P` is the initial agent configuration, with `c₀^v_p = ∅` and `c₀^m_p = s₀` for every
`p ∈ P`"  "`T_V` consists of all transitions `e → e' ∈ (𝒜^P)²` of one of three forms"
Difference: representation.  Decision 62. -/
def vmSys (R : VSpec Ag S) (St : Set S) (M : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) (P : Set Ag) (hv : R.Valid St M r P) :
    TransSys (AConfig Ag S) where
  states := {c | ConfigOver P (R.agentStates St r) c}
  init := fun _ => default
  init_mem := ⟨fun _ _ => ⟨by rw [default_astate]; exact Set.empty_subset _, hv.init⟩,
    fun _ _ => rfl⟩
  T := {x | (∃ p, VolitionChange P St R.TR r p x.1 x.2) ∨ ∃ t, R.Induces P St r t x}
  T_states := by
    rintro x (⟨p, h⟩ | ⟨t, ⟨g, -, -, h⟩ | ⟨i, -, -, h⟩⟩)
    · exact ⟨h.src.mem_agentStates, h.tgt.mem_agentStates⟩
    · exact ⟨h.src.mem_agentStates, h.tgt.mem_agentStates⟩
    · exact ⟨h.src.mem_agentStates, h.tgt.mem_agentStates⟩
  T_ne := by
    rintro x (⟨p, h⟩ | ⟨t, h⟩)
    · intro he
      exact h.vol (by rw [he])
    · exact h.mach_ne
  rel := fun x y => ∃ t t', R.Induces P St r t x ∧ R.Induces P St r t' y ∧ r t t'
  rel_T := by
    rintro x y ⟨t, t', hx, hy, -⟩
    exact ⟨Or.inr ⟨t, hx⟩, Or.inr ⟨t', hy⟩⟩
  symm := by
    rintro x y ⟨t, t', hx, hy, h⟩
    exact ⟨t', t, hy, hx, hv.equiv.symm _ _ h⟩
  trans := by
    rintro x y z ⟨t, t', hx, hy, h⟩ ⟨u, u', hy', hz, h'⟩
    exact ⟨t, u', hx, hz, hv.equiv.trans _ _ _ h (hv.equiv.trans _ _ _ (hy.unique hv hy') h')⟩
  countable := by
    refine (hv.equiv.countable.image
      (fun K => {y | ∃ t', t' ∈ K ∧ R.Induces P St r t' y})).mono ?_
    rintro K ⟨x, ⟨t, t', hx, hx', htt⟩, rfl⟩
    refine ⟨cls r t, ⟨t, hv.sub hx.mem_TR, rfl⟩, ?_⟩
    ext y
    constructor
    · rintro ⟨u, hu, hy⟩
      exact ⟨t, u, hx, hy, hu⟩
    · rintro ⟨u, u', hxu, hy, huu⟩
      exact ⟨u', hv.equiv.trans _ _ _ (hx.unique hv hxu) huu, hy⟩

theorem vmSys_isMultiagent (R : VSpec Ag S) (St : Set S) (M : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) (P : Set Ag) (hv : R.Valid St M r P) :
    IsMultiagent (vmSys R St M r P hv) P (R.agentStates St r) := ⟨rfl, rfl⟩

/-! ## Definition (Enabled) -/

/-- "The volition-guarded transaction `(t, Q')` is machine-enabled in agent configuration `c` over
`P` if `c^m_p = d_p` for every `p ∈ Q`."
Difference: none. -/
def VGTrans.MachineEnabled (g : VGTrans Ag S) (c : AConfig Ag S) : Prop :=
  ∀ p, p ∈ g.trans.parts → (c p).2 = g.trans.src p

/-- "And enabled if in addition `[t] ∈ c^v_q` for every `q ∈ Q'`."
Difference: none. -/
def VGTrans.Enabled (r : MTrans Ag S → MTrans Ag S → Prop) (g : VGTrans Ag S)
    (c : AConfig Ag S) : Prop :=
  g.MachineEnabled c ∧ ∀ q, q ∈ g.guard → cls r g.trans ∈ (c q).1

/-- "The else-branch of a volition-guarded if-then-else transaction `s → s' ; s''` guarded by `p`
is enabled in `c` if `c^m_p = s` and `[s → s'] ∉ c^v_p`."
Difference: none. -/
def ITE.ElseEnabled (r : MTrans Ag S → MTrans Ag S → Prop) (i : ITE Ag S) (c : AConfig Ag S) :
    Prop := (c i.p).2 = i.s ∧ cls r i.thenB ∉ (c i.p).1

/-- "An equivalence class `[t]` is enabled in `c` if some volition-guarded transaction `(t', Q')`
with `t' ∈ [t]` is enabled in `c`, or the else-branch of some volition-guarded if-then-else
transaction with then-branch `t' ∈ [t]` is enabled in `c`."
Difference: none. -/
def VSpec.ClassEnabledIn (R : VSpec Ag S) (r : MTrans Ag S → MTrans Ag S → Prop)
    (t : MTrans Ag S) (c : AConfig Ag S) : Prop :=
  (∃ g, g ∈ R.vg ∧ r t g.trans ∧ g.Enabled r c) ∨
    ∃ i, i ∈ R.ite ∧ r t i.thenB ∧ i.ElseEnabled r c

section Enabled
variable {R : VSpec Ag S} {St : Set S} {M : Set (MTrans Ag S)}
  {r : MTrans Ag S → MTrans Ag S → Prop} {P : Set Ag}

open Classical in
/-- "`c` is the source of a volitional machine transaction induced by `(t', Q')` if and only if
`(t', Q')` is enabled in `c`": the target. -/
theorem VGTrans.Enabled.exists_target (hv : R.Valid St M r P) {c : AConfig Ag S}
    (hc : IsAgentConfig P St R.TR r c) {g : VGTrans Ag S} (hg : g ∈ R.vg) (h : g.Enabled r c) :
    ∃ c', VolMachTrans P St R.TR r g c c' := by
  refine ⟨fun p => if p ∈ P then ((c p).1 \ {cls r g.trans},
    if p ∈ g.trans.parts then g.trans.tgt p else (c p).2) else default, hc, ⟨?_, ?_, ?_⟩,
    ⟨g, hg, rfl⟩, hv.a g hg, h.2, h.1, ?_, ?_, ?_⟩
  · intro p hp; simp [hp]
  · intro p hp; simp only [hp, ite_true]
    exact fun K hK => hc.vol p hp hK.1
  · intro p hp; simp only [hp, ite_true]
    split_ifs with hq
    · exact (hv.over g hg p hq).2
    · exact hc.mach p hp
  · intro p hp
    simp [hv.a g hg hp, hp]
  · intro p hp hq
    simp [hp, hq]
  · intro p hp
    simp [hp]

open Classical in
/-- "`c` is the source of an else transaction induced by `s → s' ; s''` guarded by `p` if and
only if its else-branch is enabled in `c`": the target. -/
theorem ITE.ElseEnabled.exists_target (hv : R.Valid St M r P) {c : AConfig Ag S}
    (hc : IsAgentConfig P St R.TR r c) {i : ITE Ag S} (hi : i ∈ R.ite) (h : i.ElseEnabled r c) :
    ∃ c', ElseTrans P St R.TR r i c c' := by
  have hp := hv.aIte i hi
  refine ⟨fun q => if q = i.p then ((c q).1, i.s'') else c q, hc, ⟨?_, ?_, ?_⟩, hp,
    ⟨i.thenG, hv.thenMem i hi, rfl⟩, h.2, h.1, ?_, ?_, ?_⟩
  · intro q hq
    have : q ≠ i.p := fun he => hq (he ▸ hp)
    simp [this, hc.outside q hq]
  · intro q hq
    by_cases he : q = i.p
    · simp only [he, ite_true]; exact hc.vol i.p hp
    · simp only [he, ite_false]; exact hc.vol q hq
  · intro q hq
    by_cases he : q = i.p
    · simp only [he, ite_true]; exact (hv.overIte i hi).2.2
    · simp only [he, ite_false]; exact hc.mach q hq
  · simp
  · intro q _ hne
    simp [hne]
  · intro q _
    by_cases he : q = i.p
    · simp [he]
    · simp [he]

/-- Lemma (Enabled Classes): "Let `c` be an agent configuration of the volitional multiagent
transition system induced by `(S, R, ∼)` over `P`, and `t ∈ T_R`.  Then `[t]` is enabled in `c`
(Definition (Enabled)) if and only if the liveness class of the transitions whose inducing machine
transaction is in `[t]` is enabled in `c` (Definition (Transition System))."
Difference: widening, reading.  Decision 63.
Implies: `hv` is what Definition (Volitional Multiagent Transition System) assumes, and `hc` that
`c` is an agent configuration of the system.  `R.ClassEnabledIn r t c` is that `[t]` is enabled in
`c` by Definition (Enabled).  The right side is, by decision 63, that `c` is the source of a
transition whose inducing machine transaction `t'` is in `[t]`.  The Lean statement does not
assume `t ∈ T_R`. -/
theorem enabled_classes (hv : R.Valid St M r P) {c : AConfig Ag S}
    (hc : IsAgentConfig P St R.TR r c) (t : MTrans Ag S) :
    R.ClassEnabledIn r t c ↔ ∃ c' t', r t t' ∧ R.Induces P St r t' (c, c') := by
  constructor
  · rintro (⟨g, hg, htg, h⟩ | ⟨i, hi, hti, h⟩)
    · obtain ⟨c', hc'⟩ := h.exists_target hv hc hg
      exact ⟨c', g.trans, htg, Or.inl ⟨g, hg, rfl, hc'⟩⟩
    · obtain ⟨c', hc'⟩ := h.exists_target hv hc hi
      exact ⟨c', i.thenB, hti, Or.inr ⟨i, hi, rfl, hc'⟩⟩
  · rintro ⟨c', t', htt, ⟨g, hg, rfl, h⟩ | ⟨i, hi, rfl, h⟩⟩
    · exact Or.inl ⟨g, hg, htt, h.pre, h.willed⟩
    · exact Or.inr ⟨i, hi, htt, h.pre, h.notWilled⟩

/-- Lemma (Enabled Classes), of the liveness class of a transition `x` with the inducing machine
transaction `t`. -/
theorem enabled_classes_sys (hv : R.Valid St M r P) {c : AConfig Ag S}
    (hc : IsAgentConfig P St R.TR r c) {t : MTrans Ag S} {x : AConfig Ag S × AConfig Ag S}
    (hx : R.Induces P St r t x) :
    R.ClassEnabledIn r t c ↔ (vmSys R St M r P hv).ClassEnabled x c := by
  rw [enabled_classes hv hc]
  constructor
  · rintro ⟨c', t', htt, h⟩
    exact ⟨c', t, t', hx, h, htt⟩
  · rintro ⟨c', t1, t2, h1, h2, h12⟩
    exact ⟨c', t2, hv.equiv.trans _ _ _ (hx.unique hv h1) h12, h2⟩

end Enabled

end Grassroots.VMAT
