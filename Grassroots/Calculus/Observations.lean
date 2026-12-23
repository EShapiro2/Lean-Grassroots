/-
Grassroots Contracts Calculus, Section 3.2: Observations (Consent), (First act) and Lemma
(Functional predicates).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Basic

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-! ## Transitions and runs -/

theorem Step.mayBeTaken {s s' : State Ag} {a : Act TS Ag} (h : Step W 𝒢 P s (.act a) s') :
    MayBeTaken W 𝒢 P s a ∧
      s' = ⟨produce s.conf (a.head W), {x ∈ s.wills | x.2 ≠ a.volition W}⟩ := by
  cases h with
  | act h => exact ⟨h, rfl⟩

/-- "An act changes the local states of its participants only", and Will and Unwill change no
local state. -/
theorem Step.conf_eq {s s' : State Ag} {l : Label TS Ag} {p : Ag} (h : Step W 𝒢 P s l s')
    (hp : ∀ a, l = .act a → p ∉ a.participants W) : s'.conf p = s.conf p := by
  cases h with
  | will => rfl
  | unwill => rfl
  | act h => exact produce_of_not_participant (hp _ rfl)

theorem Step.wills_person {s s' : State Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s')
    (hs : ∀ x ∈ s.wills, W.person x.1) : ∀ x ∈ s'.wills, W.person x.1 := by
  cases h with
  | will _ _ _ hp _ =>
    intro x hx
    rcases hx with rfl | hx
    · exact hp
    · exact hs x hx
  | unwill => exact fun x hx => hs x hx.1
  | act h => exact fun x hx => hs x hx.1

namespace Run
variable (r : Run W 𝒢 P)

/-- Induction on the states of a run. -/
theorem induction {Inv : State Ag → Prop} (h0 : Inv State.initial)
    (hstep : ∀ n l, r.label n = some l → Inv (r.state n) → Inv (r.state (n + 1))) :
    ∀ n, Inv (r.state n) := by
  intro n
  induction n with
  | zero => rw [r.init]; exact h0
  | succ n ih =>
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih
    | some l => exact hstep n l hl ih

/-- "Only persons have a will." -/
theorem wills_person (n : ℕ) : ∀ x ∈ (r.state n).wills, W.person x.1 :=
  r.induction (Inv := fun s => ∀ x ∈ s.wills, W.person x.1) (fun _ hx => absurd hx (by simp [State.initial]))
    (fun n l hl ih => (r.step n l hl).wills_person ih) n

theorem mayBeTaken {n : ℕ} {a : Act TS Ag} (h : r.Takes n a) :
    MayBeTaken W 𝒢 P (r.state n) a := (r.step n _ h).mayBeTaken.1

/-- The local state of an agent is empty before the first act of the run with that agent as a
participant. -/
theorem conf_empty {p : Ag} {n : ℕ}
    (h : ∀ m, m < n → ∀ b, r.Takes m b → p ∉ b.participants W) : (r.state n).conf p = ∅ := by
  induction n with
  | zero => rw [r.init]; rfl
  | succ n ih =>
    have ih' := ih (fun m hm => h m (Nat.lt_succ_of_lt hm))
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih'
    | some l =>
      rw [(r.step n l hl).conf_eq (fun b hb => h n (Nat.lt_succ_self n) b (by subst hb; exact hl))]
      exact ih'

/-- Observation (Local state).  "Let `p ∈ P`, and let `t` and `t'` be the transitions of a run
that take two consecutive acts of the activity of `p` in it."  "The local state of `p` after `t`
is its local state before `t'`."  Here `t` is transition `n` and `t'` is transition `n'`, and no
transition between them takes an act with the participant `p`.
Difference: widening.  Decisions 15, 105.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  Let `t` be transition `n`
and `t'` transition `n'` of the run.  The two acts are consecutive in the activity of `p`, so
`n < n'` and no transition between the two takes an act with the participant `p`.  The state
after `t` is `r.state (n + 1)` and the state before `t'` is `r.state n'`. -/
theorem local_state {p : Ag} {n n' : ℕ} (hn : n < n')
    (h : ∀ m, n < m → m < n' → ∀ b, r.Takes m b → p ∉ b.participants W) :
    (r.state n').conf p = (r.state (n + 1)).conf p := by
  induction n' with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hk | hk
    · have ih' := ih hk (fun m h1 h2 => h m h1 (Nat.lt_succ_of_lt h2))
      cases hl : r.label k with
      | none => rw [(r.stop k hl).1]; exact ih'
      | some l =>
        rw [(r.step k l hl).conf_eq
          (fun b hb => h k hk (Nat.lt_succ_self k) b (by subst hb; exact hl))]
        exact ih'
    · subst hk; rfl

end Run

/-! ## Observation (Consent) -/

/-- Observation (Consent).  "Let a run of `𝒢` over `P` take an act with a participant `p`.  If
`p` is a person, it guards the act or has undertaken its contract when the act is taken."
Difference: widening.  Decision 15.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `r.Takes n a` is that
transition `n` of the run takes the act `a`.  The act is taken in the state `r.state n`, and
`Undertaken (r.state n).conf p a.contract.text` is that `p` has undertaken the contract of the act
in the configuration of that state. -/
theorem consent (r : Run W 𝒢 P) {n : ℕ} {a : Act TS Ag} (h : r.Takes n a) {p : Ag}
    (hp : p ∈ a.participants W) (pers : W.person p) :
    p ∈ a.guards W ∨ Undertaken (r.state n).conf p a.contract.text := by
  have hm := r.mayBeTaken h
  rcases hm.ready.r2 p hp with hu | hu
  · exact Or.inr hu
  · by_contra hcon
    push Not at hcon
    have h4 := (hm.ready.r4 p _ hu _ hm.isAct.mem rfl).2
    by_cases hc : p ∈ a.created W
    · exact (hm.ready.r3 p hc).1 pers
    · exact (h4 hcon.1 hc).1 pers

/-! ## Observation (First act) -/

/-- Observation (First act).  "The first act of the run with the participant `p` is guarded by
`p` if `p` is a person, and creates `p` otherwise."
Difference: widening.  Decision 15.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `r.Takes n a` with `hfirst`
is that `a` is the first act of the run with the participant `p`: no earlier transition takes an
act with the participant `p`. -/
theorem first_act (r : Run W 𝒢 P) {n : ℕ} {a : Act TS Ag} (h : r.Takes n a) {p : Ag}
    (hp : p ∈ a.participants W)
    (hfirst : ∀ m, m < n → ∀ b, r.Takes m b → p ∉ b.participants W) :
    (W.person p → p ∈ a.guards W) ∧ (¬ W.person p → p ∈ a.created W) := by
  have hm := r.mayBeTaken h
  have hempty := r.conf_empty hfirst
  have hnot : ∀ T, ¬ Undertaken (r.state n).conf p T := by
    intro T hT
    simp only [Undertaken, hempty] at hT
    exact hT
  have hu : a.Undertakes W p a.contract.text := (hm.ready.r2 p hp).resolve_left (hnot _)
  have h4 := (hm.ready.r4 p _ hu _ hm.isAct.mem rfl).2
  have hor : p ∈ a.guards W ∨ p ∈ a.created W := by
    by_contra hcon
    push Not at hcon
    exact hnot _ (h4 hcon.1 hcon.2).2
  constructor
  · intro pers
    exact hor.resolve_right (fun hc => (hm.ready.r3 p hc).1 pers)
  · intro npers
    exact hor.resolve_left (fun hg => npers (r.wills_person n _ (hm.willed p hg)))

/-! ## Lemma (Functional predicates) -/

theorem forall₂_isInstance_append {α β : Type} (f : β → Tm (Option α)) (g : β → Tm α)
    (h : ∀ t, Tm.IsInstance (f t) (g t)) {x : Tm (Option α)} {y : Tm α} (hxy : Tm.IsInstance x y) :
    ∀ ts : List β, List.Forall₂ Tm.IsInstance (ts.map f ++ [x]) (ts.map g ++ [y])
  | [] => List.Forall₂.cons hxy List.Forall₂.nil
  | t :: ts => List.Forall₂.cons (h t) (forall₂_isInstance_append f g h hxy ts)

section Functional
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- Each literal of the head of an act is of a primitive predicate. -/
theorem Act.head_primitive {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag} (hl : l ∈ a.head W) :
    (sig 𝒢).primitive l.atom.pred := by
  obtain ⟨l0, hl0, rfl⟩ := Act.mem_head.1 hl
  rcases ha.impIn.head_cases hl0 with ⟨n, hn, -, hl0n⟩ | ⟨x, T, rfl⟩
  · exact ((hS.wf _ ha.mem).imps n hn).w1.1 l0 hl0n
  · exact Or.inr (Or.inl rfl)

theorem MayBeTaken.produce_functional_aux {s : State Ag} {a : Act TS Ag}
    (h : MayBeTaken W 𝒢 P s a) {p : Ag} {A B : GAtom Ag}
    (hA : (⟨false, p, A⟩ : GLit Ag) ∈ a.head W) (hB : B ∈ produce s.conf (a.head W) p)
    (hf : (sig 𝒢).functional A.pred) (hpred : A.pred = B.pred) {ts : List (Tm Ag)} {v w : Tm Ag}
    (hAa : A.args = ts ++ [v]) (hBa : B.args = ts ++ [w]) : v = w := by
  obtain ⟨l0, hl0, e0⟩ := Act.mem_head.1 hA
  have hG := h.isAct.mem
  have hform := Contract.ImpIn.form hS hG h.isAct.impIn
  rcases h.isAct.impIn.head_cases hl0 with ⟨n, hn, himp, hl0n⟩ | ⟨x, T, rfl⟩
  swap
  · exfalso
    apply sig_not_functional_undertake hS
    have e : Pred.undertake = A.pred := congrArg (fun l : GLit Ag => l.atom.pred) e0
    rw [e]; exact hf
  have hwf := (hS.wf _ hG).imps n hn
  have e_neg : l0.neg = false := congrArg (fun l : GLit Ag => l.neg) e0
  have e_ag : W.agentOf (a.val l0.agent) = p := congrArg (fun l : GLit Ag => l.agent) e0
  have e_pred : l0.atom.pred = A.pred := congrArg (fun l : GLit Ag => l.atom.pred) e0
  have e_args : l0.atom.args.map (Tm.bind a.val) = A.args :=
    congrArg (fun l : GLit Ag => l.atom.args) e0
  have hf0 : (sig 𝒢).functional l0.atom.pred := by rw [e_pred]; exact hf
  obtain ⟨huniq, ts0, v0, hargs0, hbody⟩ := hwf.w3 l0 hl0n e_neg hf0
  have hA' : ts0.map (Tm.bind a.val) ++ [Tm.bind a.val v0] = ts ++ [v] := by
    rw [← hAa, ← e_args, hargs0]; simp
  obtain ⟨hts, -⟩ := append_singleton_inj hA'
  rcases hB with ⟨hB1, -⟩ | hB2
  · exfalso
    by_cases hc : n.imp.Creates l0.agent
    · have hcr : p ∈ a.created W :=
        ⟨l0.agent, by rw [himp]; exact Contract.withUndertakings_creates.2 hc, e_ag⟩
      rw [(h.ready.r3 p hcr).2] at hB1
      exact hB1
    · have hb' : a.bodyLit W ⟨true, l0.agent,
          ⟨l0.atom.pred, ts0.map (Tm.map some) ++ [Tm.leaf none]⟩⟩ ∈ a.body W :=
        Act.mem_body.2 ⟨_, by rw [himp]; exact hbody hc, rfl⟩
      apply (h.ready.body _ hb').2 rfl
      refine Or.inl ⟨hwf.w1.1 l0 hl0n, B, Or.inl ?_, ?_, ?_⟩
      · show B ∈ s.conf (W.agentOf (a.val l0.agent))
        rw [e_ag]; exact hB1
      · show l0.atom.pred = B.pred
        rw [e_pred, hpred]
      · show List.Forall₂ Tm.IsInstance
          ((ts0.map (Tm.map some) ++ [Tm.leaf none]).map (Tm.bind (bodyVal a.val))) B.args
        rw [hBa, ← hts]
        simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
        refine forall₂_isInstance_append _ _ (fun t => ?_) (by
          simp only [Tm.bind_leaf, bodyVal]; exact Tm.isInstance_anon _) ts0
        simp only [Function.comp, bind_bodyVal_map_some]
        exact Tm.isInstance_map_some _
  · obtain ⟨l1, hl1, e1⟩ := Act.mem_head.1 hB2
    have e1_neg : l1.neg = false := congrArg (fun l : GLit Ag => l.neg) e1
    have e1_ag : W.agentOf (a.val l1.agent) = p := congrArg (fun l : GLit Ag => l.agent) e1
    have e1_pred : l1.atom.pred = B.pred := congrArg (fun l : GLit Ag => l.atom.pred) e1
    have hl1n : l1 ∈ n.imp.head := by
      rw [himp] at hl1
      rcases Contract.mem_withUndertakings_head.1 hl1 with h1 | ⟨x, -, -, T, -, rfl⟩
      · exact h1
      · exfalso
        apply sig_not_functional_undertake hS
        have e : Pred.undertake = B.pred := e1_pred
        rw [e, ← hpred]; exact hf
    have hag : l1.agent = l0.agent :=
      Act.agent_inj hform h.isAct.wellTyped h.isAct.proper (Or.inl ⟨l1, hl1, rfl⟩)
        (Or.inl ⟨l0, hl0, rfl⟩) (e1_ag.trans e_ag.symm)
    have e10 : l1 = l0 := huniq l1 hl1n e1_neg hag (by rw [e1_pred, e_pred, hpred])
    subst e10
    have hAB : A = B := congrArg (fun l : GLit Ag => l.atom) (e0.symm.trans e1)
    subst hAB
    rw [hAa] at hBa
    exact (append_singleton_inj hBa).2

/-- Lemma (Functional predicates).  "Let an act be taken in a state with configuration `c`, and
let its head produce `c'` from `c`.  Let `φ` be a functional primitive predicate.  Each local
state of `c'` has at most one atom `φ(t₁, …, tₖ, v)` for each `t₁, …, tₖ`."  Here `c'` has
local states: each is finite, of primitive atoms, and such.
Difference: widening.  Decision 15.
Implies: `MayBeTaken W 𝒢 P s a` is that the act may be taken in the state `s`, whose configuration
`s.conf` is `c`, and `produce s.conf (a.head W)` is `c'`.  The local state of `p` in `c` is a
local state (`hl`), as each local state of a state of `𝒢` is.  A local state of Lean
(`IsLocalState`) has at most one atom of each functional predicate for each `t₁, …, tₖ`.  The Lean
statement has also that the local state of `c'` is finite and of primitive atoms. -/
theorem MayBeTaken.produce_isLocalState {s : State Ag} {a : Act TS Ag}
    (h : MayBeTaken W 𝒢 P s a) {p : Ag} (hl : IsLocalState (sig 𝒢) (s.conf p)) :
    IsLocalState (sig 𝒢) (produce s.conf (a.head W) p) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsub : produce s.conf (a.head W) p ⊆
        s.conf p ∪ (fun l : GLit Ag => l.atom) '' {l | l ∈ a.head W} := by
      rintro x (⟨h1, -⟩ | h2)
      · exact Or.inl h1
      · exact Or.inr ⟨_, h2, rfl⟩
    exact ((hl.finite.union ((List.finite_toSet _).image _))).subset hsub
  · rintro x (⟨h1, -⟩ | h2)
    · exact hl.primitive x h1
    · exact Act.head_primitive hS h.isAct h2
  · intro A hA B hB hf hpred ts v w hAa hBa
    rcases hA with ⟨hA1, hA1'⟩ | hA2
    · rcases hB with ⟨hB1, -⟩ | hB2
      · exact hl.functional A hA1 B hB1 hf hpred ts v w hAa hBa
      · exact (h.produce_functional_aux hS hB2 (Or.inl ⟨hA1, hA1'⟩) (hpred ▸ hf)
          hpred.symm hBa hAa).symm
    · exact h.produce_functional_aux hS hA2 hB hf hpred hAa hBa

/-- A transition of `𝒢` over `P` is between two states of `𝒢` over `P`. -/
theorem Step.isOver {s s' : State Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s')
    (hs : s.IsOver W 𝒢 P) : s'.IsOver W 𝒢 P := by
  cases h with
  | will hv ho hp hpers hn =>
    refine ⟨hs.local_, hs.outside, hs.finite.insert _, ?_⟩
    rintro x (rfl | hx)
    · exact ⟨ho.1 hp, hpers, hv, ho, hp⟩
    · exact hs.wills x hx
  | unwill hm =>
    exact ⟨hs.local_, hs.outside, hs.finite.subset Set.sdiff_subset, fun x hx => hs.wills x hx.1⟩
  | act h =>
    refine ⟨fun p => h.produce_isLocalState hS (hs.local_ p), ?_,
      hs.finite.subset (Set.sep_subset _ _), fun x hx => hs.wills x hx.1⟩
    intro p hp
    show produce s.conf (Act.head W _) p = ∅
    rw [produce_of_not_participant (fun hpp => hp (h.parts hpp))]
    exact hs.outside p hp

/-- Each state of a run of `𝒢` over `P` is a state of `𝒢` over `P`. -/
theorem Run.isOver (r : Run W 𝒢 P) (n : ℕ) : (r.state n).IsOver W 𝒢 P := by
  refine r.induction (Inv := fun s => s.IsOver W 𝒢 P) ?_ (fun n l hl ih => (r.step n l hl).isOver hS ih) n
  refine ⟨fun p => ⟨Set.finite_empty, ?_, ?_⟩, fun _ _ => rfl, Set.finite_empty, ?_⟩
  · intro a ha; exact absurd ha (by simp [State.initial])
  · intro a ha; exact absurd ha (by simp [State.initial])
  · intro x hx; exact absurd hx (by simp [State.initial])

end Functional

end Grassroots.Calculus
