/-
Grassroots Contracts Calculus, Section 3.2: Observations (Consent), (First act) and Lemma
(Functional predicates).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 8fec415b, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Truth

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-! ## Transitions and runs -/

theorem Step.mayBeTaken {s s' : State TS Ag} {a : Act TS Ag} (h : Step W 𝒢 P s (.act a) s') :
    MayBeTaken W 𝒢 P s a ∧
      s' = ⟨produce (sig 𝒢) s.conf (a.head W (sig 𝒢)), {x ∈ s.wills | x.2 ≠ a.volition W (sig 𝒢)}⟩ := by
  cases h with
  | act h => exact ⟨h, rfl⟩

/-- "An act changes the local states of its participants only", and Will and Unwill change no
local state. -/
theorem Step.conf_eq {s s' : State TS Ag} {l : Label TS Ag} {p : Ag} (h : Step W 𝒢 P s l s')
    (hp : ∀ a, l = .act a → p ∉ a.participants W) : s'.conf p = s.conf p := by
  cases h with
  | will => rfl
  | unwill => rfl
  | act h => exact produce_of_not_participant (hp _ rfl)

/-- A volition is willed for persons and for operated agents. -/
theorem Step.wills_kind {s s' : State TS Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s')
    (hs : ∀ x ∈ s.wills, W.person x.1 ∨ W.operated x.1) :
    ∀ x ∈ s'.wills, W.person x.1 ∨ W.operated x.1 := by
  cases h with
  | will _ _ hp _ =>
    intro x hx
    rcases hx with rfl | hx
    · exact hp.imp id And.left
    · exact hs x hx
  | unwill => exact fun x hx => hs x hx.1
  | act h => exact fun x hx => hs x hx.1

/-- Before an agent has a local state that is not empty, a volition is willed for it only if it is a
person. -/
theorem Step.wills_person {s s' : State TS Ag} {l : Label TS Ag} {p : Ag} (h : Step W 𝒢 P s l s')
    (hp : s.conf p = ∅) (hs : ∀ i, (p, i) ∈ s.wills → W.person p) :
    ∀ i, (p, i) ∈ s'.wills → W.person p := by
  cases h with
  | will _ _ hq _ =>
    intro i hx
    rcases hx with h | hx
    · cases h
      exact hq.resolve_right (fun h => h.2 hp)
    · exact hs i hx
  | unwill => exact fun i hx => hs i hx.1
  | act h => exact fun i hx => hs i hx.1

namespace Run
variable (r : Run W 𝒢 P)

/-- Induction on the states of a run. -/
theorem induction {Inv : State TS Ag → Prop} (h0 : Inv State.initial)
    (hstep : ∀ n l, r.label n = some l → Inv (r.state n) → Inv (r.state (n + 1))) :
    ∀ n, Inv (r.state n) := by
  intro n
  induction n with
  | zero => rw [r.init]; exact h0
  | succ n ih =>
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih
    | some l => exact hstep n l hl ih

/-- "a person, or operated" -/
theorem wills_kind (n : ℕ) : ∀ x ∈ (r.state n).wills, W.person x.1 ∨ W.operated x.1 :=
  r.induction (Inv := fun s => ∀ x ∈ s.wills, W.person x.1 ∨ W.operated x.1)
    (fun _ hx => absurd hx (by simp [State.initial]))
    (fun n l hl ih => (r.step n l hl).wills_kind ih) n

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

/-- A volition is willed for an agent before the first act with that agent as a participant only if
the agent is a person. -/
theorem wills_person {p : Ag} {n : ℕ}
    (h : ∀ m, m < n → ∀ b, r.Takes m b → p ∉ b.participants W) :
    ∀ i, (p, i) ∈ (r.state n).wills → W.person p := by
  induction n with
  | zero => rw [r.init]; exact fun i hi => absurd hi (by simp [State.initial])
  | succ n ih =>
    have h' : ∀ m, m < n → ∀ b, r.Takes m b → p ∉ b.participants W :=
      fun m hm => h m (Nat.lt_succ_of_lt hm)
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih h'
    | some l => exact (r.step n l hl).wills_person (r.conf_empty h') (ih h')

/-- Observation (Local state), not in the paper since a5251bff.  Let `p ∈ P`, and let `t` and `t'` be the transitions of a run
that take two consecutive acts of the activity of `p` in it.  The local state of `p` after `t`
is its local state before `t'`.  Here `t` is transition `n` and `t'` is transition `n'`, and no
transition between them takes an act with the participant `p`.
Decisions 15, 105.
A run of the paper is a run of Lean, by decisions 14 and 15.  Let `t` be transition `n`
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

theorem Run.after_stop {P : Set Ag} (r : Run W 𝒢 P) {j : ℕ} (h : r.label j = none) :
    ∀ k, j ≤ k → r.state k = r.state j ∧ r.label k = none := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨rfl, h⟩
  | succ k _ ih =>
    obtain ⟨h1, h2⟩ := r.stop k ih.2
    exact ⟨h1.trans ih.1, h2⟩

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
  have hu : a.Undertakes W (sig 𝒢) p a.contract.text := (hm.ready.r2 p hp).resolve_left (hnot _)
  have h4 := (hm.ready.r4 p _ hu _ hm.isAct.mem rfl).2
  have hor : p ∈ a.guards W ∨ p ∈ a.created W := by
    by_contra hcon
    push Not at hcon
    exact hnot _ (h4 hcon.1 hcon.2).2
  constructor
  · intro pers
    exact hor.resolve_right (fun hc => (hm.ready.r3 p hc).1 pers)
  · intro npers
    exact hor.resolve_left (fun hg => npers (r.wills_person hfirst _ (hm.willed p hg)))

/-! ## Lemma (Functional predicates) -/

section Functional
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- The case of a functional predicate of which the act adds the atom `A`.  Of the body only the conditions on `p` hold,
and an agent that the act creates has no atom of a functional predicate. -/
theorem Act.produce_functional_aux {c : Config Ag} {a : Act TS Ag} (h : a.IsAct W 𝒢) {p : Ag}
    (hcond : ∀ l ∈ a.body W, l.agent = p → l.neg = true → ¬ TrueAt W (sig 𝒢) c p l.atom)
    (hcr : p ∈ a.created W → ∀ b ∈ c p, ¬ (sig 𝒢).functional b.pred) {A B : GAtom Ag}
    (hA : (⟨false, p, A.up⟩ : GLit Ag) ∈ a.head W (sig 𝒢))
    (hB : B ∈ produce (sig 𝒢) c (a.head W (sig 𝒢)) p)
    (hf : (sig 𝒢).functional A.pred) (hpred : A.pred = B.pred) {ts : List (Tm Ag)} {v w : Tm Ag}
    (hAa : A.args = ts ++ [v]) (hBa : B.args = ts ++ [w]) : v = w := by
  have hncA : ¬ (sig 𝒢).counted A.pred := fun hc => sig_counted_not_functional hS hc hf
  have hG := h.mem
  have hform := h.impIn.form hS hG
  obtain ⟨l0, hl0, e0⟩ := Act.mem_head_merged hform h.wellTyped hA
  have hwf := h.wf
  have e_neg : l0.neg = false := congrArg (fun l : GLit Ag => l.neg) e0
  have e_ag : W.agentOf (a.val l0.agent) = p := congrArg (fun l : GLit Ag => l.agent) e0
  have e_pred : l0.atom.pred = A.pred := congrArg (fun l : GLit Ag => l.atom.pred) e0
  have e_args : l0.atom.args.map (Tm.bind (bodyVal a.val)) = A.args.map (Tm.map some) :=
    congrArg (fun l : GLit Ag => l.atom.args) e0
  obtain ⟨huniq, ts0, v0, hargs0, hbody⟩ := hwf.w3.1 l0 hl0 e_neg (by rw [e_pred]; exact hf)
  have hts : ts0.map (Tm.bind (bodyVal a.val)) = ts.map (Tm.map some) := by
    rw [hargs0, hAa] at e_args
    simp only [List.map_append, List.map_cons, List.map_nil] at e_args
    exact (append_singleton_inj e_args).1
  have hpat : ∀ B : GAtom Ag, A.pred = B.pred → B.args = ts ++ [w] → Atom.IsInstance
      (a.bodyLit W ⟨true, l0.agent, ⟨l0.atom.pred, ts0 ++ [Tm.leaf none]⟩⟩).atom B := by
    intro B hpred hBa
    refine ⟨e_pred.trans hpred, ?_⟩
    simp only [Act.bodyLit, List.map_append, List.map_cons, List.map_nil, hts, hBa]
    refine forall₂_append (List.forall₂_map_left_iff.2
      (List.forall₂_same.2 (fun t _ => Tm.isInstance_map_some t))) ?_
    simpa [bodyVal] using Tm.isInstance_anon _
  rcases hB with ⟨hB1, -⟩ | ⟨l, h1, h2, h3, h4, -⟩ | ⟨l, -, -, -, D, -, n, m, hc, rfl⟩
  · exfalso
    rcases hB1 with ⟨hB1, hB2⟩ | ⟨l, -, -, -, D, -, n, m, hc, -, rfl⟩
    · by_cases hc : (a.merged (sig 𝒢)).Creates l0.agent
      · have hcr' : p ∈ a.created W := e_ag ▸ Act.created_merged h.creates hc
        exact hcr hcr' B hB1 (hpred ▸ hf)
      · rcases hbody hc with hb | hb
        · have hb' : a.bodyLit W ⟨true, l0.agent, ⟨l0.atom.pred, ts0 ++ [Tm.leaf none]⟩⟩ ∈
              a.body W := Act.mem_body_merged.2 ⟨_, hb, rfl⟩
          exact hcond _ hb' e_ag rfl (trueAt_of_mem (A := B) (hwf.w1.1 l0 hl0) hB1 (hpat B hpred hBa))
        · obtain ⟨g, hg, hg', -⟩ := Imp.mem_merge_head.1 hb
          have hb' : a.bodyLit W ⟨true, l0.agent, ⟨l0.atom.pred, ts0 ++ [Tm.leaf none]⟩⟩ ∈
              a.head W (sig 𝒢) := by
            refine Act.mem_head.2 ⟨g, hg, ?_, fun h => by cases h.1⟩
            rw [← hg', Act.bodyLit_ren]
          exact (hB2 _ hb' rfl e_ag).1 (hpat B hpred hBa)
    · exact hncA (hpred ▸ hc.2.1 ▸ hc.1)
  · obtain ⟨n, q, s'⟩ := l
    simp only at h2 h3 h4
    subst h2 h3 h4
    obtain ⟨l1, hl1, e1⟩ := Act.mem_head_merged hform h.wellTyped h1
    have e1_neg : l1.neg = false := congrArg (fun l : GLit Ag => l.neg) e1
    have e1_ag : W.agentOf (a.val l1.agent) = q := congrArg (fun l : GLit Ag => l.agent) e1
    have e1_pred : l1.atom.pred = B.pred := congrArg (fun l : GLit Ag => l.atom.pred) e1
    have hag : l1.agent = l0.agent := Act.agent_inj hform h.wellTyped
      (Or.inl ⟨l1, hl1, rfl⟩) (Or.inl ⟨l0, hl0, rfl⟩) (e1_ag.trans e_ag.symm)
    have e10 : l1 = l0 := huniq l1 hl1 e1_neg hag (by rw [e1_pred, e_pred, hpred])
    subst e10
    have hAB : A = B := Atom.up_injective (congrArg (fun l : GLit Ag => l.atom) (e0.symm.trans e1))
    subst hAB
    rw [hAa] at hBa
    exact (append_singleton_inj hBa).2
  · exact absurd (hpred ▸ hc.2.1 ▸ hc.1) hncA

/-- A counted predicate has at most one atom `φ(t₁, …, tₖ, n)` for each `t₁, …, tₖ` in the local
state that is left when the head has removed its atoms. -/
theorem Act.remove_counted {a : Act TS Ag} (ha : a.IsAct W 𝒢) {p : Ag} {s : LocalState Ag}
    (hl : IsLocalState (sig 𝒢) s) {A : GAtom Ag} (hA : A ∈ remove (sig 𝒢) (a.head W (sig 𝒢)) p s)
    (hc : (sig 𝒢).counted A.pred) :
    (∃ m : ℤ, 0 < m ∧ A.args = A.args.dropLast ++ [Tm.const (.int m)]) ∧
    ∀ B ∈ remove (sig 𝒢) (a.head W (sig 𝒢)) p s, A.pred = B.pred →
      A.args.dropLast = B.args.dropLast → A = B := by
  have hform : ∀ D ∈ s, (sig 𝒢).counted D.pred → ∃ m : ℤ, 0 < m ∧
      D.args = D.args.dropLast ++ [Tm.const (.int m)] := by
    intro D hD hc
    obtain ⟨ts, m, hm, h⟩ := hl.counted D hD hc
    exact ⟨m, hm, by simp [h]⟩
  have huniq : ∀ D ∈ s, ∀ E ∈ s, (sig 𝒢).counted D.pred → D.pred = E.pred →
      D.args.dropLast = E.args.dropLast → D = E := by
    intro D hD E hE hc hp hk
    obtain ⟨m, -, h1⟩ := hform D hD hc
    obtain ⟨m', -, h2⟩ := hform E hE (hp ▸ hc)
    have := hl.functional D hD E hE (Or.inr hc) hp _ _ _ h1 (by rw [hk]; exact h2)
    obtain ⟨p1, a1⟩ := D
    obtain ⟨p2, a2⟩ := E
    simp only at hp hk h1 h2 this ⊢
    subst hp
    rw [h1, h2, hk, this]
  have hmix : ∀ A B, (A ∈ s ∧ ∀ l ∈ a.head W (sig 𝒢), l.neg = true → l.agent = p →
      ¬ Atom.IsInstance l.atom A ∧ ∀ n m, ¬ CountsAt (sig 𝒢) l.atom A n m) →
      (∃ l ∈ a.head W (sig 𝒢), l.neg = true ∧ l.agent = p ∧ ∃ b ∈ s, ∃ n m,
        CountsAt (sig 𝒢) l.atom b n m ∧ n < m ∧ B = b.setLast (m - n)) →
      (sig 𝒢).counted A.pred → A.pred = B.pred → A.args.dropLast = B.args.dropLast → False := by
    rintro A B ⟨h1, h2⟩ ⟨l, g1, g2, g3, D, hD, n, m, hcn, -, rfl⟩ hc hp hk
    have := huniq A h1 D hD hc hp (by simpa [Atom.setLast] using hk)
    subst this
    exact (h2 l g1 g2 g3).2 n m hcn
  constructor
  · rcases hA with ⟨h1, -⟩ | ⟨l, -, -, -, D, hD, n, m, hcn, hlt, rfl⟩
    · exact hform A h1 hc
    · exact ⟨m - n, by omega, by simp [Atom.setLast]⟩
  · intro B hB hp hk
    rcases hA with hA | hA
    · rcases hB with hB | hB
      · exact huniq A hA.1 B hB.1 hc hp hk
      · exact (hmix A B hA hB hc hp hk).elim
    · rcases hB with hB | hB
      · exact (hmix B A hB hA (hp ▸ hc) hp.symm hk.symm).elim
      · obtain ⟨l, g1, g2, g3, D, hD, n, m, hcn, -, rfl⟩ := hA
        obtain ⟨l', g1', g2', g3', D', hD', n', m', hcn', -, rfl⟩ := hB
        have := huniq D hD D' hD' hc hp (by simpa [Atom.setLast] using hk)
        subst this
        obtain ⟨i1, i2, i3, i4⟩ := countsAt_iff.1 hcn
        obtain ⟨j1, j2, j3, j4⟩ := countsAt_iff.1 hcn'
        have := Act.counted_unique hS ha g1 g1' (g2.trans g2'.symm) (g3.trans g3'.symm)
          (i2.symm.trans j2) i1 i3 j3
        subst this
        have e1 := (append_singleton_inj (i3.symm.trans j3)).2
        have e2 := (append_singleton_inj (i4.symm.trans j4)).2
        injection e1 with e1; injection e1 with e1
        injection e2 with e2; injection e2 with e2
        rw [e1, e2]

/-- The local state that the head of an act produces has at most one atom `φ(t₁, …, tₖ, n)` of a
counted predicate `φ` for each `t₁, …, tₖ`, with `n` a positive integer. -/
theorem Act.produce_counted {a : Act TS Ag} (ha : a.IsAct W 𝒢) {p : Ag} {c : Config Ag}
    (hl : IsLocalState (sig 𝒢) (c p)) {A : GAtom Ag}
    (hA : A ∈ produce (sig 𝒢) c (a.head W (sig 𝒢)) p) (hc : (sig 𝒢).counted A.pred) :
    (∃ m : ℤ, 0 < m ∧ A.args = A.args.dropLast ++ [Tm.const (.int m)]) ∧
    ∀ B ∈ produce (sig 𝒢) c (a.head W (sig 𝒢)) p, A.pred = B.pred →
      A.args.dropLast = B.args.dropLast → A = B := by
  set h := a.head W (sig 𝒢) with hh
  set R := remove (sig 𝒢) h p (c p) with hR
  have hpos : ∀ l ∈ h, l.neg = false → ∀ D : GAtom Ag, ∀ n m, CountsAt (sig 𝒢) l.atom D n m →
      0 < n := by
    intro l h1 h2 D n m hcn
    obtain ⟨i1, i2, i3, i4⟩ := countsAt_iff.1 hcn
    obtain ⟨l0, hl0, rfl, -⟩ := Act.mem_head.1 h1
    obtain ⟨ts, u, e, h3⟩ := Act.lit_counted hS ha (Or.inl hl0) i1
    have := (append_singleton_inj (e.symm.trans i3)).2
    subst this
    rcases h3 with h3 | ⟨k, hk, h3⟩
    · cases h3
    · cases h3; exact hk
  -- a literal of the head that adds an atom, with the counted form of the atom
  have hself : ∀ l ∈ h, l.neg = false → ∀ D : GAtom Ag, l.atom = D.up →
      (sig 𝒢).counted D.pred → ∃ n, CountsAt (sig 𝒢) l.atom D n n := by
    intro l h1 h2 D h3 hcD
    obtain ⟨l0, hl0, h4, -⟩ := Act.mem_head.1 h1
    have hcl : (sig 𝒢).counted l.atom.pred := by rw [h3]; exact hcD
    obtain ⟨ts, u, e, h5⟩ := Act.lit_counted hS ha (Or.inl hl0) (by rw [← h4] at hcl; exact hcl)
    rw [h4, h3] at e
    have hne : D.args ≠ [] := by
      intro h; simp [Atom.up, h] at e
    have hD := (List.dropLast_append_getLast hne).symm
    have e' : D.args.dropLast.map (Tm.map some) ++ [Tm.map some (D.args.getLast hne)] =
        ts ++ [u] := by
      rw [← e]
      conv_rhs => rw [Atom.up, hD]
      simp
    have hu := (append_singleton_inj e').2
    rcases h5 with rfl | ⟨n, -, rfl⟩
    · obtain ⟨_, -, h⟩ := Tm.map_eq_leaf.1 hu
      cases h
    · have hlast : D.args.getLast hne = Tm.const (.int n) := by
        apply Tm.map_some_injective
        rw [hu]; simp [Tm.map]
      rw [hlast] at hD
      refine ⟨n, countsAt_iff.2 ⟨hcl, by rw [h3]; rfl, ?_, hD⟩⟩
      rw [h3]
      show D.args.map (Tm.map some) = _
      conv_lhs => rw [hD]
      simp [Tm.map]
  -- the three ways in which an atom is in the local state
  have hkey : ∀ D : GAtom Ag, (sig 𝒢).counted D.pred → D ∈ produce (sig 𝒢) c h p →
      (∃ m : ℤ, 0 < m ∧ D.args = D.args.dropLast ++ [Tm.const (.int m)]) := by
    intro D hcD hD
    rcases hD with ⟨h1, -⟩ | ⟨l, h1, h2, h3, h4, -⟩ | ⟨l, h1, h2, h3, E, hE, n, m, hcn, rfl⟩
    · exact (Act.remove_counted hS ha hl h1 hcD).1
    · obtain ⟨n, hn⟩ := hself l h1 h2 D h4 hcD
      exact ⟨n, hpos l h1 h2 D n n hn, (countsAt_iff.1 hn).2.2.2⟩
    · obtain ⟨k, hk, h5⟩ := (Act.remove_counted hS ha hl hE hcD).1
      have := (append_singleton_inj (h5.symm.trans (countsAt_iff.1 hcn).2.2.2)).2
      injection this with this; injection this with this
      have := hpos l h1 h2 E n m hcn
      exact ⟨m + n, by omega, by simp [Atom.setLast]⟩
  have hmove : ∀ {l : GLit Ag} {D E : GAtom Ag} {n m : ℤ}, CountsAt (sig 𝒢) l.atom D n m →
      D.pred = E.pred → D.args.dropLast = E.args.dropLast →
      (∃ k : ℤ, 0 < k ∧ E.args = E.args.dropLast ++ [Tm.const (.int k)]) →
      ∃ k, CountsAt (sig 𝒢) l.atom E n k := by
    rintro l D E n m h1 h2 h3 ⟨k, -, h4⟩
    obtain ⟨i1, i2, i3, i4⟩ := countsAt_iff.1 h1
    exact ⟨k, countsAt_iff.2 ⟨i1, h2 ▸ i2, by rw [← h3]; exact i3, h4⟩⟩
  have hsame : ∀ {l l' : GLit Ag} {D E : GAtom Ag} {n m n' m' : ℤ}, l ∈ h → l' ∈ h →
      l.neg = false → l'.neg = false → l.agent = p → l'.agent = p →
      CountsAt (sig 𝒢) l.atom D n m → CountsAt (sig 𝒢) l'.atom E n' m' → D.pred = E.pred →
      D.args.dropLast = E.args.dropLast → l = l' ∧ n = n' := by
    intro l l' D E n m n' m' h1 h1' h2 h2' h3 h3' hcn hcn' hp hk
    obtain ⟨i1, i2, i3, -⟩ := countsAt_iff.1 hcn
    obtain ⟨-, j2, j3, -⟩ := countsAt_iff.1 hcn'
    rw [← hk] at j3
    have := Act.counted_unique hS ha h1 h1' (h2.trans h2'.symm) (h3.trans h3'.symm)
      (i2.symm.trans (hp.trans j2)) i1 i3 j3
    subst this
    have e1 := (append_singleton_inj (i3.symm.trans j3)).2
    injection e1 with e1; injection e1 with e1
    exact ⟨rfl, e1⟩
  -- no atom that stays has the arguments of an atom that is added
  have hstay : ∀ D E : GAtom Ag, (sig 𝒢).counted D.pred → D.pred = E.pred →
      D.args.dropLast = E.args.dropLast →
      (D ∈ R ∧ ∀ l ∈ h, l.neg = false → l.agent = p → ∀ n m, ¬ CountsAt (sig 𝒢) l.atom D n m) →
      ((∃ l ∈ h, l.neg = false ∧ l.agent = p ∧ l.atom = E.up ∧
        ((sig 𝒢).counted E.pred → ∀ b ∈ R, ∀ n m, ¬ CountsAt (sig 𝒢) l.atom b n m)) ∨
      ∃ l ∈ h, l.neg = false ∧ l.agent = p ∧ ∃ b ∈ R, ∃ n m, CountsAt (sig 𝒢) l.atom b n m ∧
        E = b.setLast (m + n)) → False := by
    rintro D E hcD hp hk ⟨h1, h2⟩ (⟨l, g1, g2, g3, g4, -⟩ | ⟨l, g1, g2, g3, F, hF, n, m, hcn, rfl⟩)
    · obtain ⟨n, hn⟩ := hself l g1 g2 E g4 (hp ▸ hcD)
      obtain ⟨k, hk'⟩ := hmove hn hp.symm hk.symm (Act.remove_counted hS ha hl h1 hcD).1
      exact h2 l g1 g2 g3 n k hk'
    · obtain ⟨k, hk'⟩ := hmove hcn hp.symm (by simpa [Atom.setLast] using hk.symm)
        (Act.remove_counted hS ha hl h1 hcD).1
      exact h2 l g1 g2 g3 n k hk'
  have hnew : ∀ D E : GAtom Ag, (sig 𝒢).counted D.pred → D.pred = E.pred →
      D.args.dropLast = E.args.dropLast →
      (∃ l ∈ h, l.neg = false ∧ l.agent = p ∧ l.atom = D.up ∧
        ((sig 𝒢).counted D.pred → ∀ b ∈ R, ∀ n m, ¬ CountsAt (sig 𝒢) l.atom b n m)) →
      (∃ l ∈ h, l.neg = false ∧ l.agent = p ∧ ∃ b ∈ R, ∃ n m, CountsAt (sig 𝒢) l.atom b n m ∧
        E = b.setLast (m + n)) → False := by
    rintro D E hcD hp hk ⟨l, g1, g2, g3, g4, g5⟩ ⟨l', g1', g2', g3', F, hF, n, m, hcn, rfl⟩
    obtain ⟨n', hn'⟩ := hself l g1 g2 D g4 hcD
    obtain ⟨rfl, rfl⟩ := hsame g1 g1' g2 g2' g3 g3' hn' hcn hp (by simpa [Atom.setLast] using hk)
    exact g5 hcD F hF _ _ hcn
  refine ⟨hkey A hc hA, fun B hB hp hk => ?_⟩
  have hc' : (sig 𝒢).counted B.pred := hp ▸ hc
  rcases hA with hA | hA | hA
  · rcases hB with hB | hB
    · exact (Act.remove_counted hS ha hl hA.1 hc).2 B hB.1 hp hk
    · exact (hstay A B hc hp hk hA hB).elim
  · rcases hB with hB | hB | hB
    · exact (hstay B A hc' hp.symm hk.symm hB (Or.inl hA)).elim
    · obtain ⟨l, g1, g2, g3, g4, -⟩ := hA
      obtain ⟨l', g1', g2', g3', g4', -⟩ := hB
      obtain ⟨n, hn⟩ := hself l g1 g2 A g4 hc
      obtain ⟨n', hn'⟩ := hself l' g1' g2' B g4' hc'
      obtain ⟨rfl, -⟩ := hsame g1 g1' g2 g2' g3 g3' hn hn' hp hk
      exact Atom.up_injective (g4.symm.trans g4')
    · exact (hnew A B hc hp hk hA hB).elim
  · rcases hB with hB | hB | hB
    · exact (hstay B A hc' hp.symm hk.symm hB (Or.inr hA)).elim
    · exact (hnew B A hc' hp.symm hk.symm hB hA).elim
    · obtain ⟨l, g1, g2, g3, D, hD, n, m, hcn, rfl⟩ := hA
      obtain ⟨l', g1', g2', g3', D', hD', n', m', hcn', rfl⟩ := hB
      have hk' : D.args.dropLast = D'.args.dropLast := by simpa [Atom.setLast] using hk
      obtain ⟨rfl, rfl⟩ := hsame g1 g1' g2 g2' g3 g3' hcn hcn' hp hk'
      have := (Act.remove_counted hS ha hl hD hc).2 D' hD' hp hk'
      subst this
      have e2 := (append_singleton_inj ((countsAt_iff.1 hcn).2.2.2.symm.trans
        (countsAt_iff.1 hcn').2.2.2)).2
      injection e2 with e2; injection e2 with e2
      rw [e2]

omit hS in
/-- The local state that a head produces is finite. -/
theorem produce_finite {S : Sig TS} {c : Config Ag} {h : List (GLit Ag)} {p : Ag}
    (hc : (c p).Finite) : (produce S c h p).Finite := by
  have key : ∀ (s : LocalState Ag), s.Finite → ∀ f : ℤ → ℤ → ℤ,
      {A : GAtom Ag | ∃ l ∈ h, ∃ b ∈ s, ∃ n m, CountsAt S l.atom b n m ∧
        A = b.setLast (f n m)}.Finite := by
    intro s hs f
    classical
    let g : GLit Ag × GAtom Ag → GAtom Ag := fun x =>
      if h : ∃ A, ∃ n m, CountsAt S x.1.atom x.2 n m ∧ A = x.2.setLast (f n m) then
        Classical.choose h else x.2
    refine ((List.finite_toSet (h.flatMap fun l => hs.toFinset.toList.map (l, ·))).image g).subset ?_
    rintro A ⟨l, hl, b, hb, h0⟩
    refine ⟨(l, b), by simpa using ⟨hl, hb⟩, ?_⟩
    have hex : ∃ A, ∃ n m, CountsAt S l.atom b n m ∧ A = b.setLast (f n m) := ⟨A, h0⟩
    have hg : g (l, b) = Classical.choose hex := by simp only [g, hex, dite_true]
    rw [hg]
    obtain ⟨n, m, h1, h2⟩ := Classical.choose_spec hex
    obtain ⟨n', m', h1', h2'⟩ := h0
    rw [h2, h2']
    obtain ⟨-, -, i3, i4⟩ := countsAt_iff.1 h1
    obtain ⟨-, -, j3, j4⟩ := countsAt_iff.1 h1'
    have e1 := (append_singleton_inj (i3.symm.trans j3)).2
    have e2 := (append_singleton_inj (i4.symm.trans j4)).2
    injection e1 with e1; injection e1 with e1
    injection e2 with e2; injection e2 with e2
    rw [e1, e2]
  have h1 : (remove S h p (c p)).Finite := by
    refine (hc.union (key (c p) hc (fun n m => m - n))).subset ?_
    rintro A (⟨h1, -⟩ | ⟨l, h1, -, -, b, hb, n, m, h2, -, h3⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨l, h1, b, hb, n, m, h2, h3⟩
  refine ((h1.union (key _ h1 (fun n m => m + n))).union (((List.finite_toSet h).image
    (fun l => l.atom)).preimage (Atom.up_injective.injOn))).subset ?_
  rintro A (⟨h2, -⟩ | ⟨l, h2, -, -, h3, -⟩ | ⟨l, h2, -, -, b, hb, n, m, h3, h4⟩)
  · exact Or.inl (Or.inl h2)
  · exact Or.inr ⟨l, h2, h3⟩
  · exact Or.inl (Or.inr ⟨l, h2, b, hb, n, m, h3, h4⟩)

/-- The head of an act produces a local state at `p` from a local state, if the conditions of the body on `p` hold, and an
agent that the act creates has no atom of a functional predicate. -/
theorem Act.produce_isLocalState {c : Config Ag} {a : Act TS Ag} (h : a.IsAct W 𝒢) {p : Ag}
    (hb : ∀ l ∈ a.body W, l.agent = p → l.neg = true → ¬ TrueAt W (sig 𝒢) c p l.atom)
    (hcr : p ∈ a.created W → ∀ b ∈ c p, ¬ (sig 𝒢).functional b.pred) (hl : IsLocalState (sig 𝒢) (c p)) :
    IsLocalState (sig 𝒢) (produce (sig 𝒢) c (a.head W (sig 𝒢)) p) := by
  refine ⟨produce_finite hl.finite, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_produce hx with ⟨B, hB, rfl | ⟨-, m, rfl⟩⟩ | h2
    · exact hl.primitive _ hB
    · exact hl.primitive B hB
    · exact Act.head_primitive hS h h2
  · intro A hA B hB hf hpred ts v w hAa hBa
    rcases hf with hf | hf
    · rcases mem_produce hA with ⟨D, hD, rfl | ⟨hc, m, rfl⟩⟩ | hA2
      · rcases mem_produce hB with ⟨E, hE, rfl | ⟨hc, m, rfl⟩⟩ | hB2
        · exact hl.functional _ hD _ hE (Or.inl hf) hpred ts v w hAa hBa
        · exact absurd (hpred ▸ hf) (sig_counted_not_functional hS hc)
        · exact (Act.produce_functional_aux hS h hb hcr hB2 hA (hpred ▸ hf) hpred.symm hBa hAa).symm
      · exact absurd hf (sig_counted_not_functional hS hc)
      · exact Act.produce_functional_aux hS h hb hcr hA2 hB hf hpred hAa hBa
    · have := (Act.produce_counted hS h hl hA hf).2 B hB hpred (by simp [hAa, hBa])
      subst this
      exact (append_singleton_inj (hAa.symm.trans hBa)).2
  · intro A hA hc
    obtain ⟨m, hm, h1⟩ := (Act.produce_counted hS h hl hA hc).1
    exact ⟨_, m, hm, h1⟩

/-- Lemma (Functional predicates).  "Let an act be taken in a state with configuration `c`, and
let its head produce `c'` from `c`.  Let `φ` be a functional primitive predicate.  Each local
state of `c'` has at most one atom `φ(t₁, …, tₖ, v)` for each `t₁, …, tₖ`."  Here `c'` has
local states: each is finite, of primitive atoms, and such.
Difference: widening.  Decision 15.
Implies: `MayBeTaken W 𝒢 P s a` is that the act may be taken in the state `s`, whose configuration
`s.conf` is `c`, and `produce (sig 𝒢) s.conf (a.head W (sig 𝒢))` is `c'`.  The local state of `p` in
`c` is a local state (`hl`), as each local state of a state of `𝒢` is.  A local state of Lean
(`IsLocalState`) has at most one atom of each functional predicate for each `t₁, …, tₖ`.  The Lean
statement has also that the local state of `c'` is finite and of primitive atoms, and that the same
holds of each counted predicate. -/
theorem MayBeTaken.produce_isLocalState {s : State TS Ag} {a : Act TS Ag}
    (h : MayBeTaken W 𝒢 P s a) {p : Ag} (hl : IsLocalState (sig 𝒢) (s.conf p)) :
    IsLocalState (sig 𝒢) (produce (sig 𝒢) s.conf (a.head W (sig 𝒢)) p) :=
  Act.produce_isLocalState hS h.isAct (fun l hl hag hn ht => (h.ready.body l hl).2 hn (hag ▸ ht))
    (fun hc b hb => by rw [(h.ready.r3 p hc).2] at hb; exact absurd hb id) hl

/-- A transition of `𝒢` over `P` is between two states of `𝒢` over `P`. -/
theorem Step.isOver {s s' : State TS Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s')
    (hs : s.IsOver W 𝒢 P) : s'.IsOver W 𝒢 P := by
  cases h with
  | will hv ho hp hn =>
    refine ⟨hs.local_, hs.outside, hs.finite.insert _, ?_⟩
    rintro x (rfl | hx)
    · obtain ⟨a, ha, rfl, hg⟩ := id hv
      exact ⟨ho.1 (Act.guards_subset (ha.impIn.form hS ha.mem) hg), hp.imp id And.left, hv, ho⟩
    · exact hs.wills x hx
  | unwill hm =>
    exact ⟨hs.local_, hs.outside, hs.finite.subset Set.sdiff_subset, fun x hx => hs.wills x hx.1⟩
  | act h =>
    refine ⟨fun p => h.produce_isLocalState hS (hs.local_ p), ?_,
      hs.finite.subset (Set.sep_subset _ _), fun x hx => hs.wills x hx.1⟩
    intro p hp
    show produce (sig 𝒢) s.conf (Act.head W _ (sig 𝒢)) p = ∅
    rw [produce_of_not_participant (fun hpp => hp (h.parts hpp))]
    exact hs.outside p hp

/-- Each state of a run of `𝒢` over `P` is a state of `𝒢` over `P`. -/
theorem Run.isOver (r : Run W 𝒢 P) (n : ℕ) : (r.state n).IsOver W 𝒢 P := by
  refine r.induction (Inv := fun s => s.IsOver W 𝒢 P) ?_ (fun n l hl ih => (r.step n l hl).isOver hS ih) n
  refine ⟨fun p => ⟨Set.finite_empty, ?_, ?_, ?_⟩, fun _ _ => rfl, Set.finite_empty, ?_⟩
  · intro a ha; exact absurd ha (by simp [State.initial])
  · intro a ha; exact absurd ha (by simp [State.initial])
  · intro a ha; exact absurd ha (by simp [State.initial])
  · intro x hx; exact absurd hx (by simp [State.initial])

end Functional

end Grassroots.Calculus
