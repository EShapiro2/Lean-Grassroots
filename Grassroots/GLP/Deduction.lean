/-
GLP, Section 2.2: Proposition (Monotonicity), repaired; Proposition (cGLP Computation is
Deduction); and that Reduce needs no condition of acyclicity.
Source: EShapiro2/GLP-ICLP-2026, commit 23f5421, sections/glp.tex and appendix-proofs.tex.
-/
import Grassroots.GLP.Semantics

namespace Grassroots.GLP

/-! ### Reduce is enabled as long as a clause matches -/

theorem Match.ren (ρ : Nat → Nat) {A H : Term} {g h : Asg} (M : Match A H g h) :
    ∃ g' h', Match A (H.bind (renV ρ)) g' h' := by
  induction M with
  | gw x t ht =>
    refine ⟨_, _, .gw x _ ?_⟩
    cases t with
    | var v => cases v with
      | w n => exact ht
      | r n => trivial
    | _ => trivial
  | hw y t ht => exact ⟨_, _, .hw (ρ y) t ht⟩
  | nil => exact ⟨_, _, .nil⟩
  | fn f _ ih => obtain ⟨_, _, m⟩ := ih; exact ⟨_, _, .fn f m⟩
  | pair _ _ i₁ i₂ =>
    obtain ⟨_, _, m₁⟩ := i₁; obtain ⟨_, _, m₂⟩ := i₂; exact ⟨_, _, .pair m₁ m₂⟩

theorem Match.of_ren (ρ : Nat → Nat) : ∀ {A H : Term} {g h : Asg},
    Match A (H.bind (renV ρ)) g h → ∃ g' h', Match A H g' h' := by
  intro A H
  induction H generalizing A with
  | var v =>
    intro g h M
    cases v with
    | w n =>
      simp only [Term.bind, renV] at M
      cases M with
      | gw _ _ ht => exact ht.elim
      | hw _ _ ht => exact ⟨_, _, .hw n A ht⟩
    | r n =>
      simp only [Term.bind, renV] at M
      cases M with
      | gw x _ _ => exact ⟨_, _, .gw x _ trivial⟩
  | nil =>
    intro g h M
    simp only [Term.bind] at M
    cases M with
    | gw x _ _ => exact ⟨_, _, .gw x _ trivial⟩
    | nil => exact ⟨_, _, .nil⟩
  | fn f a ih =>
    intro g h M
    simp only [Term.bind] at M
    cases M with
    | gw x _ _ => exact ⟨_, _, .gw x _ trivial⟩
    | fn _ M => obtain ⟨_, _, m⟩ := ih M; exact ⟨_, _, .fn f m⟩
  | pair t u i₁ i₂ =>
    intro g h M
    simp only [Term.bind] at M
    cases M with
    | gw x _ _ => exact ⟨_, _, .gw x _ trivial⟩
    | pair M₁ M₂ =>
      obtain ⟨_, _, m₁⟩ := i₁ M₁; obtain ⟨_, _, m₂⟩ := i₂ M₂; exact ⟨_, _, .pair m₁ m₂⟩

/-- Whether a term matches a head does not depend on the names of the variables of the head. -/
theorem tmatch_ren (ρ : Nat → Nat) (A H : Term) :
    tmatch A (H.bind (renV ρ)) = none ↔ tmatch A H = none := by
  constructor <;> intro h
  · cases e : tmatch A H with
    | none => rfl
    | some m => obtain ⟨_, _, M⟩ := (Match.of_tmatch e).ren ρ; rw [M.to_tmatch] at h; cases h
  · cases e : tmatch A (H.bind (renV ρ)) with
    | none => rfl
    | some m => obtain ⟨_, _, M⟩ := (Match.of_tmatch e).of_ren; rw [M.to_tmatch] at h; cases h

theorem Term.bound (t : Term) : ∃ N, ∀ v : Var, N ≤ v.name → t.occ v = 0 := by
  induction t with
  | var u =>
    refine ⟨u.name + 1, fun v h => ?_⟩
    simp only [Term.occ]; split
    · rename_i e; subst e; omega
    · rfl
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | fn f a ih => exact ih
  | pair t u i₁ i₂ =>
    obtain ⟨N₁, h₁⟩ := i₁; obtain ⟨N₂, h₂⟩ := i₂
    exact ⟨N₁ + N₂, fun v h => by simp only [Term.occ]; rw [h₁ v (by omega), h₂ v (by omega)]⟩

theorem occs_bound (G : List Term) : ∃ N, ∀ v : Var, N ≤ v.name → occs v G = 0 := by
  induction G with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons t G ih =>
    obtain ⟨N₁, h₁⟩ := t.bound; obtain ⟨N₂, h₂⟩ := ih
    exact ⟨N₁ + N₂, fun v h => by simp only [occs]; rw [h₁ v (by omega), h₂ v (by omega)]⟩

theorem occA_bound (s : Asg) : ∃ N, ∀ v : Var, N ≤ v.name → occA v s = 0 ∧ doms v.name s = 0 := by
  induction s with
  | nil => exact ⟨0, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons p s ih =>
    obtain ⟨m, t⟩ := p
    obtain ⟨N₁, h₁⟩ := t.bound; obtain ⟨N₂, h₂⟩ := ih
    refine ⟨N₁ + N₂ + m + 1, fun v h => ?_⟩
    have := h₁ v (by omega); have := h₂ v (by omega)
    have : m ≠ v.name := by omega
    simp only [occA, doms]; simp_all

/-- A renaming apart exists. -/
theorem fresh_exists (C : Clause) (c : Config) : ∃ ρ : Nat → Nat, (∀ i j, ρ i = ρ j → i = j) ∧
    Fresh (C.ren ρ) c := by
  obtain ⟨N₁, h₁⟩ := occs_bound c.goals
  obtain ⟨N₂, h₂⟩ := occA_bound c.sub
  refine ⟨(· + (N₁ + N₂)), by intro i j h; simpa using h, ?_⟩
  intro v hv
  have : N₁ + N₂ ≤ v.name := by
    apply Classical.byContradiction; intro hlt
    have e : ∀ n, n + (N₁ + N₂) ≠ v.name := by intro n; omega
    have hb : ∀ B : List Term, occs v (B.map (Term.bind (renV (· + (N₁ + N₂))))) = 0 := by
      intro B
      induction B with
      | nil => rfl
      | cons t B ih => simp only [List.map, occs, ih, occ_ren_out v e]
    exact hv (by simp only [Clause.occ, Clause.ren, occ_ren_out v e, hb])
  exact ⟨(h₂ v (by omega)).2, h₁ _ (show N₁ ≤ v.name by omega),
    h₁ _ (show N₁ ≤ v.name by omega), (h₂ (.w v.name) (show N₂ ≤ v.name by omega)).1,
    (h₂ (.r v.name) (show N₂ ≤ v.name by omega)).1⟩

/-- The unit goal matches the head of a clause of the program. -/
def Matches (P : List Clause) (A : Term) : Prop := ∃ C ∈ P, tmatch A C.head ≠ none

/-- A unit goal can be reduced if and only if it matches the head of a clause, in each
configuration that has it.
Difference: none.  Decision 119. -/
theorem reduce_enabled {P : List Clause} {A : Term} (G₁ G₂ : List Term) (σ : Asg)
    (h : Matches P A) :
    ∃ B σ', Reduce P ⟨G₁ ++ A :: G₂, σ⟩ ⟨G₁ ++ (B ++ G₂), σ'⟩ := by
  have split : ∃ P₁ C P₂, P = P₁ ++ C :: P₂ ∧ (∀ C' ∈ P₁, tmatch A C'.head = none) ∧
      tmatch A C.head ≠ none := by
    clear G₁ G₂ σ
    induction P with
    | nil => obtain ⟨C, h, _⟩ := h; cases h
    | cons D P ih =>
      cases e : tmatch A D.head with
      | some m => exact ⟨[], D, P, rfl, by simp, by simp [e]⟩
      | none =>
        obtain ⟨C, hC, hm⟩ := h
        rcases List.mem_cons.1 hC with rfl | hC
        · exact absurd e hm
        · obtain ⟨P₁, C', P₂, rfl, h₁, h₂⟩ := ih ⟨C, hC, hm⟩
          exact ⟨D :: P₁, C', P₂, rfl, by simpa [e] using h₁, h₂⟩
  obtain ⟨P₁, C, P₂, eP, h₁, h₂⟩ := split
  obtain ⟨ρ, inj, fr⟩ := fresh_exists C ⟨G₁ ++ A :: G₂, σ⟩
  cases e : tmatch A (C.ren ρ).head with
  | none => exact absurd ((tmatch_ren ρ A C.head).1 e) h₂
  | some m => exact ⟨_, _, .mk G₁ G₂ A σ P₁ P₂ C ρ m eP
      (fun C' hC' _ ρ' => (tmatch_ren ρ' A C'.head).2 (h₁ C' hC')) inj fr e⟩

/-- Proposition (Monotonicity), repaired: if a unit goal can be reduced, then each instance of it
that Communicate makes can be reduced.  With Reduce without acyclicity, "if a goal `A` can be
reduced now (with a writers mgu), it can always be reduced in the future" holds.
Difference: reading.  Decision 127. -/
theorem monotonicity {P : List Clause} {A : Term} (h : Matches P A) {s : Asg}
    (hs : ∀ p ∈ s, p.2.NotWriter) : Matches P (A.bind s.onR) := by
  obtain ⟨C, hC, hm⟩ := h
  refine ⟨C, hC, ?_⟩
  cases e : tmatch A C.head with
  | none => exact absurd e hm
  | some m =>
    obtain ⟨_, _, M⟩ := (Match.of_tmatch e).instantiate hs
    simp [M.to_tmatch]

/-! ### Communicate terminates, with no condition of acyclicity -/

/-- `n` transitions Communicate. -/
inductive Comms : Nat → Config → Config → Prop where
  | nil (c) : Comms 0 c c
  | cons {n c c' c''} : Communicate c c' → Comms n c' c'' → Comms (n + 1) c c''

theorem InvL.comms {n : Nat} {c c' : Config} (r : Comms n c c') : ∀ {live : Asg}, InvL c live →
    ∃ live', InvL c' live' ∧ live.length = live'.length + n := by
  induction r with
  | nil c => intro live i; exact ⟨live, i, rfl⟩
  | cons s _ ih =>
    intro live i
    obtain ⟨l, i, e⟩ := i.communicate s
    obtain ⟨l', i, e'⟩ := ih i
    exact ⟨l', i, by omega⟩

/-- No assigned reader is in the goal: Communicate is not enabled. -/
def Config.Normal (c : Config) : Prop := ∀ n, doms n c.sub ≠ 0 → occs (.r n) c.goals = 0

/-- From each configuration of a run finitely many Communicate transitions lead to one in which no
Communicate is enabled; the number of them is bounded.  The reductions of the run may be cyclic, so
no circular term comes to a goal.
Difference: none.  Decision 127. -/
theorem communicate_terminates {c : Config} (i : Inv c) :
    (∃ N, ∀ n c', Comms n c c' → n ≤ N) ∧ ∃ n c', Comms n c c' ∧ c'.Normal := by
  obtain ⟨live, i⟩ := i
  constructor
  · refine ⟨live.length, fun n c' r => ?_⟩
    obtain ⟨l, _, e⟩ := i.comms r; omega
  · generalize hk : live.length = k
    induction k using Nat.strongRecOn generalizing c live with
    | _ k ih =>
      by_cases hn : c.Normal
      · exact ⟨0, c, .nil c, hn⟩
      · simp only [Config.Normal, Classical.not_forall] at hn
        obtain ⟨n, hd, ho⟩ := hn
        obtain ⟨G, σ⟩ := c
        obtain ⟨T, hT⟩ : ∃ T, (n, T) ∈ σ := by
          clear i ho hk ih
          simp only at hd
          induction σ with
          | nil => exact absurd rfl hd
          | cons p σ ih =>
            obtain ⟨m, t⟩ := p
            by_cases e : m = n
            · subst e; exact ⟨t, by simp⟩
            · simp only [doms, e, ite_false, Nat.zero_add] at hd
              obtain ⟨T, h⟩ := ih hd; exact ⟨T, by simp [h]⟩
        have s := Communicate.mk G σ n T hT ho
        obtain ⟨l, i', e⟩ := i.communicate s
        obtain ⟨m, c', r, hc⟩ := ih l.length (by omega) l i' rfl
        exact ⟨m + 1, c', .cons s r, hc⟩

/-! ### Computation is deduction -/

/-- "`/?` … replaces every reader by its paired writer", and then the substitution `θ`. -/
def Term.inst (θ : Nat → Term) (t : Term) : Term := t.bind fun v => θ v.name

/-- The unit goals that follow from the unit goals `Γ` by the clauses of `P/?`: "a logical
consequence", by the instances of the clauses. -/
inductive Proves (P : List Clause) (Γ : List Term) : Term → Prop where
  | hyp {t} : t ∈ Γ → Proves P Γ t
  | clause (C : Clause) (θ : Nat → Term) : C ∈ P → (∀ B ∈ C.body, Proves P Γ (B.inst θ)) →
      Proves P Γ (C.head.inst θ)

theorem Proves.trans {P : List Clause} {Γ Δ : List Term} (h : ∀ t ∈ Γ, Proves P Δ t) {t : Term}
    (p : Proves P Γ t) : Proves P Δ t := by
  induction p with
  | hyp ht => exact h _ ht
  | clause C θ hC _ ih => exact .clause C θ hC ih

theorem Proves.mono {P P' : List Clause} (h : ∀ C ∈ P, C ∈ P') {Γ : List Term} {t : Term}
    (p : Proves P Γ t) : Proves P' Γ t := by
  induction p with
  | hyp ht => exact .hyp ht
  | clause C θ hC _ ih => exact .clause C θ (h C hC) ih

/-- `θ` solves the assignments: `Xθ = Tθ` for each `X? := T`. -/
def Solves (θ : Nat → Term) (s : Asg) : Prop := ∀ p ∈ s, θ p.1 = p.2.inst θ

theorem inst_bind {θ : Nat → Term} {s : Asg} (h : Solves θ s) (t : Term) :
    (t.bind s.onR).inst θ = t.inst θ := by
  induction t with
  | var v =>
    cases v with
    | w n => rfl
    | r n =>
      simp only [Term.bind, Asg.onR, Term.inst]
      cases e : look s n with
      | none => rfl
      | some T => exact (h _ (look_mem e)).symm
  | nil => rfl
  | fn f a ih => simp only [Term.bind, Term.inst] at ih ⊢; rw [ih]
  | pair t u i₁ i₂ => simp only [Term.bind, Term.inst] at i₁ i₂ ⊢; rw [i₁, i₂]

theorem inst_ren {θ : Nat → Term} {ρ : Nat → Nat} (t : Term) :
    (t.bind (renV ρ)).inst θ = t.inst fun n => θ (ρ n) := by
  induction t with
  | var v => cases v <;> rfl
  | nil => rfl
  | fn f a ih => simp only [Term.bind, Term.inst] at ih ⊢; rw [ih]
  | pair t u i₁ i₂ => simp only [Term.bind, Term.inst] at i₁ i₂ ⊢; rw [i₁, i₂]

theorem inst_congr {θ θ' : Nat → Term} {t : Term} (h : ∀ v, t.occ v ≠ 0 → θ v.name = θ' v.name) :
    t.inst θ = t.inst θ' := by
  induction t with
  | var v => exact h v (by simp [Term.occ])
  | nil => rfl
  | fn f a ih => simp only [Term.bind, Term.inst] at ih ⊢; rw [ih h]
  | pair t u i₁ i₂ =>
    simp only [Term.bind, Term.inst] at i₁ i₂ ⊢
    rw [i₁ fun v hv => h v (by simp only [Term.occ]; omega),
      i₂ fun v hv => h v (by simp only [Term.occ]; omega)]

/-- Matching gives equal instances under each solution of the assignments. -/
theorem Match.inst_eq {θ : Nat → Term} {A H : Term} {g h : Asg} (M : Match A H g h)
    (hg : Solves θ g) (hh : Solves θ h) : A.inst θ = H.inst θ := by
  induction M with
  | gw x t _ => exact hg (x, t) (by simp)
  | hw y t _ => exact (hh (y, t) (by simp)).symm
  | nil => rfl
  | fn f _ ih =>
    have := ih hg hh
    simp only [Term.inst, Term.bind] at this ⊢; rw [this]
  | pair _ _ i₁ i₂ =>
    have a := i₁ (fun p hp => hg p (by simp [hp])) (fun p hp => hh p (by simp [hp]))
    have b := i₂ (fun p hp => hg p (by simp [hp])) (fun p hp => hh p (by simp [hp]))
    simp only [Term.inst, Term.bind] at a b ⊢; rw [a, b]

theorem occs_mem {v : Var} {t : Term} : ∀ {B : List Term}, t ∈ B → occs v B = 0 → t.occ v = 0
  | t' :: B, h, h' => by
    simp only [occs] at h'
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · exact occs_mem h (by omega)

theorem occA_mem {v : Var} {p : Nat × Term} : ∀ {s : Asg}, p ∈ s → occA v s = 0 → p.2.occ v = 0
  | (n, t) :: s, h, h' => by
    simp only [occA] at h'
    rcases List.mem_cons.1 h with rfl | h
    · simp only; omega
    · exact occA_mem h (by omega)

/-- One transition: under a solution of the assignments after it, the goal before it follows from
the goal after it. -/
theorem Reduce.proves {P : List Clause} (hP : ∀ C ∈ P, C.SO) {c c' : Config} (s : Reduce P c c')
    {θ : Nat → Term} (hθ : Solves θ c'.sub) :
    ∀ t ∈ c.goals, Proves P (c'.goals.map (Term.inst θ)) (t.inst θ) := by
  classical
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, eP, _, inj, fr, hm⟩ := s
  have M := Match.of_tmatch hm
  have so := (hP C (by simp [eP])).ren inj
  intro t ht
  simp only [List.mem_append, List.mem_cons] at ht
  have out : t ∈ G₁ ∨ t ∈ G₂ → Proves P ((G₁ ++ ((C.ren ρ).body.map (Term.bind m.head.onR) ++
      G₂)).map (Term.inst θ)) (t.inst θ) := fun h => .hyp (List.mem_map.2 ⟨t, by
    rcases h with h | h <;> simp [h], rfl⟩)
  rcases ht with ht | rfl | ht
  · exact out (.inl ht)
  rotate_left
  · exact out (.inr ht)
  -- `θ` with the values of the head's writers
  let θ' : Nat → Term := fun n => match look m.head n with
    | some T => T.inst θ
    | none => θ n
  have hd : ∀ n T, (n, T) ∈ m.head → (C.ren ρ).occ (.w n) ≠ 0 := by
    intro n T h
    have a := M.dom_le n; have b := doms_pos h
    simp only [Clause.occ]
    have := (M.dom_le n); omega
  -- the terms of the head's writers are of `t`, and `t` has no variable of the clause
  have tt : ∀ v, t.occ v ≠ 0 → θ v.name = θ' v.name := by
    intro v hv
    simp only [θ']
    cases e : look m.head v.name with
    | none => rfl
    | some T =>
      have f := fr _ (hd _ _ (look_mem e))
      simp only [occs_append, occs, Var.name] at f
      cases v <;> simp only at f hv <;> omega
  have hocc : ∀ p ∈ m.head, ∀ v, p.2.occ v ≠ 0 → t.occ v ≠ 0 := by
    intro p hp v hv h0
    have a := (M.occ_le v).1
    exact hv (occA_mem hp (by omega))
  have hs : Solves θ' m.head := by
    intro p hp
    have once : doms p.1 m.head ≤ 1 := by
      have := M.dom_le p.1; have := so (.w p.1); simp only [Clause.occ] at this; omega
    have e : look m.head p.1 = some p.2 := look_of_mem hp once
    have : θ' p.1 = p.2.inst θ := by simp only [θ', e]
    rw [this]
    exact inst_congr fun v hv => tt v (hocc p hp v hv)
  -- the variables of the clause that the body and the terms of the goal's writers have
  have nohead : ∀ u : Term, (u.bind m.head.onR).inst θ = u.inst θ' ∨
      ∃ n, look m.head n ≠ none ∧ u.occ (.w n) ≠ 0 := by
    intro u
    by_cases h : ∃ n, look m.head n ≠ none ∧ u.occ (.w n) ≠ 0
    · exact .inr h
    · left
      have h' : ∀ n, look m.head n ≠ none → u.occ (.w n) = 0 := fun n hn =>
        Classical.byContradiction fun hc => h ⟨n, hn, hc⟩
      clear h
      induction u with
      | var v =>
        cases v with
        | w n =>
          simp only [Term.bind, Asg.onR, Term.inst, θ', Var.name]
          cases e : look m.head n with
          | none => rfl
          | some T => exact absurd (h' n (by simp [e])) (by simp [Term.occ])
        | r n =>
          simp only [Term.bind, Asg.onR, Term.inst, θ', Var.name]
          cases e : look m.head n <;> rfl
      | nil => rfl
      | fn f a ih => have := ih h'; simp only [Term.bind, Term.inst] at this ⊢; rw [this]
      | pair t u i₁ i₂ =>
        have a := i₁ fun n hn => by have := h' n hn; simp only [Term.occ] at this; omega
        have b := i₂ fun n hn => by have := h' n hn; simp only [Term.occ] at this; omega
        simp only [Term.bind, Term.inst] at a b ⊢; rw [a, b]
  have one : ∀ n, look m.head n ≠ none → occs (.w n) (C.ren ρ).body = 0 ∧
      occA (.w n) m.goal = 0 := by
    intro n hn
    cases e : look m.head n with
    | none => exact absurd e hn
    | some T =>
      have a := M.dom_le n; have b := doms_pos (look_mem e)
      have c := so (.w n); simp only [Clause.occ] at c
      constructor <;> omega
  have hg : Solves θ' m.goal := by
    intro p hp
    have hp' : (p.1, p.2.bind m.head.onR) ∈ m.goal.close m.head := List.mem_map.2 ⟨p, hp, rfl⟩
    have e := hθ _ (List.mem_append_right _ hp')
    simp only at e
    have k : θ p.1 = θ' p.1 := by
      have a := M.dom_le p.1; have b := doms_pos hp
      exact tt (.w p.1) (by omega)
    rw [← k, e]
    rcases nohead p.2 with h | ⟨n, hn, ho⟩
    · exact h
    · exact absurd (occA_mem hp (one n hn).2) ho
  have eq := M.inst_eq hg hs
  rw [inst_congr tt, eq]
  have : (C.ren ρ).head.inst θ' = C.head.inst fun n => θ' (ρ n) := inst_ren _
  rw [this]
  refine .clause C _ (by simp [eP]) fun B hB => ?_
  rw [← inst_ren (θ := θ')]
  have hB' : B.bind (renV ρ) ∈ (C.ren ρ).body := List.mem_map.2 ⟨B, hB, rfl⟩
  rcases nohead (B.bind (renV ρ)) with h | ⟨n, hn, ho⟩
  · rw [← h]
    exact .hyp (List.mem_map.2 ⟨_, by
      simp only [List.mem_append]
      exact .inr (.inl (List.mem_map.2 ⟨_, hB', rfl⟩)), rfl⟩)
  · exact absurd (occs_mem hB' (one n hn).1) ho

theorem Reach.sub_mono {P : List Clause} {c c' : Config} (s : Reduce P c c') :
    ∀ p ∈ c.sub, p ∈ c'.sub := by
  obtain ⟨⟩ := s; intro p hp; simp only at hp ⊢; exact List.mem_append_left _ hp

/-- Proposition (cGLP Computation is Deduction): "Let `(G₀ :- Gₙ)σₙ⋆` be the outcome of a proper
cGLP run. Then `(G₀ :- Gₙ)σₙ⋆/?` is a logical consequence of `P/?`."  For each solution `θ` of the
assignments of the run, so for `σₙ⋆` if `σₙ` is acyclic (`solution_of_acyclic`), and for no other
condition on the reductions.  The clauses need SO.
Difference: widening.  Decision 128. -/
theorem computation_is_deduction {P : List Clause} (hP : ∀ C ∈ P, C.SO) {G₀ : List Term}
    {c : Config} (r : Reach P ⟨G₀, []⟩ c) {θ : Nat → Term} (hθ : Solves θ c.sub) :
    ∀ t ∈ G₀, Proves P (c.goals.map (Term.inst θ)) (t.inst θ) := by
  induction r with
  | init => intro t ht; exact .hyp (List.mem_map.2 ⟨t, ht, rfl⟩)
  | reduce _ s ih =>
    intro t ht
    refine (ih (fun p hp => hθ p (Reach.sub_mono s p hp)) t ht).trans fun u hu => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    exact s.proves hP hθ w hw
  | communicate _ s ih =>
    obtain ⟨G, σ, n, T, hT, hn⟩ := s
    intro t ht
    have e : (G.map (Term.bind (Asg.onR [(n, T)]))).map (Term.inst θ) = G.map (Term.inst θ) := by
      rw [List.map_map]
      refine List.map_congr_left fun u _ => ?_
      exact inst_bind (s := [(n, T)]) (by intro p hp; simp at hp; subst hp; exact hθ _ hT) u
    simp only at hθ ⊢
    rw [e]; exact ih hθ t ht

/-- "acyclic": the readers can be ranked so that each reader has a higher rank than the variables
in the term assigned to it. -/
def AcyclicV (s : Asg) : Prop :=
  ∃ rank : Nat → Nat, ∀ p ∈ s, ∀ v, p.2.occ v ≠ 0 → rank v.name < rank p.1

/-- Acyclic assignments, one for each reader, have a solution: "applied to a fixed point".
Difference: none.  Decision 128. -/
theorem solution_of_acyclic {s : Asg} (a : AcyclicV s) (once : ∀ n, doms n s ≤ 1) :
    ∃ θ, Solves θ s ∧ ∀ n, look s n = none → θ n = .var (.w n) := by
  obtain ⟨rank, hr⟩ := a
  let step (θ : Nat → Term) : Nat → Term := fun n =>
    match look s n with
    | some T => T.inst θ
    | none => .var (.w n)
  let it : Nat → Nat → Term := fun k => Nat.rec (fun n => .var (.w n)) (fun _ θ => step θ) k
  have key : ∀ k n, rank n < k → it k n = it (k + 1) n := by
    intro k
    induction k with
    | zero => intro n h; omega
    | succ k ih =>
      intro n h
      show step (it k) n = step (it (k + 1)) n
      simp only [step]
      cases e : look s n with
      | none => rfl
      | some T =>
        exact inst_congr fun v hv => ih _ (by have := hr _ (look_mem e) v hv; simp only at this; omega)
  have stab : ∀ n j, it (rank n + 1 + j) n = it (rank n + 1) n := by
    intro n j
    induction j with
    | zero => rfl
    | succ j ih => rw [← ih]; exact (key (rank n + 1 + j) n (by omega)).symm
  refine ⟨fun n => it (rank n + 1) n, ?_, ?_⟩
  · intro p hp
    have e : look s p.1 = some p.2 := look_of_mem hp (once _)
    show step (it (rank p.1)) p.1 = _
    simp only [step, e]
    refine inst_congr fun v hv => ?_
    have l := hr p hp v hv
    have := stab v.name (rank p.1 - (rank v.name + 1))
    rw [← this]; congr 1; omega
  · intro n h
    show step (it (rank n)) n = _
    simp only [step, h]

end Grassroots.GLP
