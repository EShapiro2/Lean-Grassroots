/-
GLP, Section Multiagent GLP: Definition (Multiagent GLP), with the transactions Start, Reduce,
Communicate, Cold-call and Input, and the Reduce of the paper with `σ ∪ τ`; Propositions (maGLP SO
Preservation) and (maGLP Computation is Deduction).
Source: EShapiro2/GLP-ICLP-2026, branch revision, commit 55d68af, sections/maglp.tex and
appendix-proofs.tex.
-/
import Grassroots.GLP.Original

namespace Grassroots.GLP

/-! ### One variable replaced by a term -/

/-- The term `T` in the place of the variable `u`. -/
def put (u : Var) (T : Term) (v : Var) : Term := if v = u then T else .var v

theorem onR_put (n : Nat) (T : Term) : Asg.onR [(n, T)] = put (.r n) T := by
  funext v
  cases v with
  | w m => simp [Asg.onR, put]
  | r m =>
    by_cases h : n = m
    · subst h; simp [Asg.onR, put, look]
    · have : m ≠ n := fun e => h e.symm
      simp [Asg.onR, put, look, h, this]

theorem occ_put (u v : Var) (T t : Term) :
    (t.bind (put u T)).occ v + (if v = u then t.occ u else 0) ≤ t.occ v + t.occ u * T.occ v := by
  induction t with
  | var w =>
    by_cases h : w = u
    · subst h
      by_cases h' : v = w
      · subst h'; simp [Term.bind, put, Term.occ]; omega
      · simp [Term.bind, put, Term.occ, h']
    · by_cases h' : v = u
      · subst h'; simp [Term.bind, put, Term.occ, h]
      · simp [Term.bind, put, Term.occ, h, h']
  | nil => simp [Term.bind, Term.occ]
  | fn f a ih => simpa only [Term.bind, Term.occ] using ih
  | pair a b i₁ i₂ =>
    simp only [Term.bind, Term.occ, Nat.add_mul] at *
    split at i₁ <;> rename_i h <;> simp only [h, ite_true, ite_false] at * <;> omega

theorem occs_put (u v : Var) (T : Term) (G : List Term) :
    occs v (G.map (Term.bind (put u T))) + (if v = u then occs u G else 0) ≤
      occs v G + occs u G * T.occ v := by
  induction G with
  | nil => simp [occs]
  | cons t G ih =>
    have := occ_put u v T t
    simp only [List.map, occs, Nat.add_mul]
    split at this <;> rename_i h <;> simp only [h, ite_true, ite_false] at * <;> omega

theorem occA_put (u v : Var) (T : Term) (s : Asg) :
    occA v (s.map fun p => (p.1, p.2.bind (put u T))) + (if v = u then occA u s else 0) ≤
      occA v s + occA u s * T.occ v := by
  induction s with
  | nil => simp [occA]
  | cons p s ih =>
    obtain ⟨n, t⟩ := p
    have := occ_put u v T t
    simp only [List.map, occA, Nat.add_mul]
    split at this <;> rename_i h <;> simp only [h, ite_true, ite_false] at * <;> omega

/-! ### The fixed point moves each term at most once -/

theorem Rw.collect {σ s : Asg} (h : ∀ p ∈ s, ∃ T, (p.1, T) ∈ σ ∧ Rw σ T p.2) {t u : Term}
    (a : Rw s t u) : Rw σ t u := by
  induction a with
  | refl => exact .refl _
  | var hm _ ih =>
    obtain ⟨T, hT, b⟩ := h _ hm
    exact .var hT (b.trans ih)
  | fn f _ ih => exact .fn f ih
  | pair _ _ i₁ i₂ => exact .pair i₁ i₂

theorem Rws.imp {σ s : Asg} (h : ∀ {t u}, Rw s t u → Rw σ t u) {G H : List Term} (a : Rws s G H) :
    Rws σ G H := by
  induction a with
  | nil => exact .nil
  | cons b _ ih => exact .cons (h b) ih

theorem Rws.trans {σ : Asg} {G H K : List Term} (a : Rws σ G H) (b : Rws σ H K) : Rws σ G K := by
  induction a generalizing K with
  | nil => exact b
  | cons h _ ih => cases b with
    | cons h' b => exact .cons (h.trans h') (ih b)

theorem occA_le {v : Var} {p : Nat × Term} : ∀ {s : Asg}, p ∈ s → p.2.occ v ≤ occA v s
  | (n, t) :: s, h => by
    simp only [occA]
    rcases List.mem_cons.1 h with rfl | h
    · simp only; omega
    · have := occA_le (v := v) h; omega

theorem occs_le {v : Var} {t : Term} : ∀ {B : List Term}, t ∈ B → t.occ v ≤ occs v B
  | t' :: B, h => by
    simp only [occs]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := occs_le (v := v) h; omega

theorem doms_map (n : Nat) (f : Term → Term) (s : Asg) :
    doms n (s.map fun p => (p.1, f p.2)) = doms n s := by
  induction s with
  | nil => rfl
  | cons p s ih => simp only [List.map, doms, ih]

/-- "each replacement moves the term of `Y` from its place in `E` to the place of `Y?`, and every
variable still occurs at most once in `E`."  `U` has the terms that were not moved.
Difference: none.  Decision 136. -/
theorem moves : ∀ (k : Nat) (θ : Asg) (L : List Term), θ.length = k → AcyclicV θ →
    (∀ n, doms n θ ≤ 1) → (∀ n, doms n θ ≠ 0 → occs (.r n) L + occA (.r n) θ ≤ 1) →
    ∃ (L' : List Term) (U : Asg), Rws θ L L' ∧ (∀ p ∈ U, ∃ T, (p.1, T) ∈ θ ∧ Rw θ T p.2) ∧
      (∀ n, doms n U ≤ doms n θ) ∧ (∀ v, occs v L' + occA v U ≤ occs v L + occA v θ) ∧
      (∀ n, doms n θ ≠ 0 → occs (.r n) L + occA (.r n) θ = 0 → doms n U ≠ 0) ∧
      (∀ n, doms n θ ≠ 0 → occs (.r n) L' + occA (.r n) U = 0) := by
  intro k
  induction k with
  | zero =>
    intro θ L hk _ _ _
    cases List.length_eq_zero_iff.1 hk
    refine ⟨L, [], ?_, by simp, by simp [doms], by simp, by simp [doms], by simp [doms]⟩
    clear hk
    induction L with
    | nil => exact .nil
    | cons t L ih => exact .cons (.refl _) (ih (by simp [doms]))
  | succ k ih =>
    intro θ L hk ⟨rank, hr⟩ once one
    obtain ⟨⟨x, T⟩, θ', rfl⟩ : ∃ p θ', θ = p :: θ' := by
      cases θ with
      | nil => cases hk
      | cons p θ' => exact ⟨p, θ', rfl⟩
    have hk : θ'.length = k := by simpa using hk
    have xT : ∀ v : Var, v.name = x → T.occ v = 0 := by
      intro v e
      refine Classical.byContradiction fun h => ?_
      have := hr (x, T) (by simp) v h; rw [e] at this; exact absurd this (Nat.lt_irrefl _)
    have once' : ∀ n, doms n θ' ≤ 1 := fun n => by have := once n; simp only [doms] at this; omega
    have sub : ∀ p ∈ θ', p ∈ (x, T) :: θ' := fun p h => List.mem_cons_of_mem _ h
    by_cases h0 : occs (.r x) L + occA (.r x) θ' = 0
    · obtain ⟨L₁, U, a, b, c, d, e, f⟩ := ih θ' (T :: L) hk ⟨rank, fun p hp => hr p (sub p hp)⟩ once'
        (fun n hn => by
          have := one n (by simp only [doms]; omega); simp only [occs, occA] at this ⊢; omega)
      cases a with
      | @cons _ T' _ L' a₁ a₂ =>
      refine ⟨L', (x, T') :: U, a₂.imp (Rw.mono sub), ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨T, by simp, a₁.mono sub⟩
        · obtain ⟨T₂, h₁, h₂⟩ := b p hp; exact ⟨T₂, sub _ h₁, h₂.mono sub⟩
      · intro n; have := c n; simp only [doms]; omega
      · intro v; have := d v; simp only [occs, occA] at this ⊢; omega
      · intro n hn h
        simp only [doms]
        by_cases q : x = n
        · simp [q]
        · have := e n (by simpa [doms, q] using hn) (by simp only [occs, occA] at h ⊢; omega)
          omega
      · intro n hn
        by_cases q : x = n
        · subst q
          have := d (.r x); have := xT (.r x) rfl
          simp only [occs, occA] at *; omega
        · have := f n (by simpa [doms, q] using hn); simp only [occs, occA] at this ⊢; omega
    · have hx : occs (.r x) L + occA (.r x) θ' = 1 := by
        have := one x (by simp [doms]); simp only [occA] at this; omega
      let s := put (.r x) T
      let θ₁ : Asg := θ'.map fun p => (p.1, p.2.bind s)
      have tot : ∀ v, occs v (L.map (Term.bind s)) + occA v θ₁ + (if v = .r x then 1 else 0) ≤
          occs v L + occA v θ' + T.occ v := by
        intro v
        have p₁ := occs_put (.r x) v T L
        have p₂ := occA_put (.r x) v T θ'
        have : occs (.r x) L * T.occ v + occA (.r x) θ' * T.occ v = T.occ v := by
          rw [← Nat.add_mul, hx, Nat.one_mul]
        simp only [s, θ₁]
        split at p₁ <;> rename_i h <;> simp only [h, ite_true, ite_false] at * <;> omega
      have dm : ∀ n, doms n θ₁ = doms n θ' := fun n => doms_map n (Term.bind s) θ'
      have bnd : ∀ (t : Term) v, (t.bind s).occ v ≠ 0 → t.occ v ≠ 0 ∨ (t.occ (.r x) ≠ 0 ∧ T.occ v ≠ 0) := by
        intro t v h
        have := occ_put (.r x) v T t
        by_cases a : t.occ v = 0
        · right
          by_cases b : t.occ (.r x) = 0
          · simp only [b, Nat.zero_mul] at this; simp only [s] at h; omega
          · refine ⟨b, fun c => ?_⟩; simp only [c, Nat.mul_zero] at this; simp only [s] at h; omega
        · exact .inl a
      have rw₁ : ∀ t : Term, Rw ((x, T) :: θ') t (t.bind s) := by
        intro t
        have := Rw.bind (σ := (x, T) :: θ') (s := [(x, T)])
          (by intro p hp; simp at hp; subst hp; exact .var (by simp) (.refl _)) t
        rwa [onR_put] at this
      obtain ⟨L', U, a, b, c, d, e, f⟩ := ih θ₁ (L.map (Term.bind s)) (by simpa [θ₁] using hk)
        ⟨rank, by
          intro p hp v hv
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          rcases bnd _ _ hv with h | ⟨h₁, h₂⟩
          · exact hr q (sub q hq) v h
          · exact Nat.lt_trans (hr (x, T) (by simp) v h₂) (hr q (sub q hq) (.r x) h₁)⟩
        (fun n => by rw [dm]; exact once' n)
        (fun n hn => by
          rw [dm] at hn
          have := one n (by simp only [doms]; omega); have := tot (.r n)
          simp only [occA] at *; omega)
      have col : ∀ {t u}, Rw θ₁ t u → Rw ((x, T) :: θ') t u := fun h => h.collect fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact ⟨q.2, sub _ hq, rw₁ _⟩
      have hL : Rws ((x, T) :: θ') L (L.map (Term.bind s)) := by
        have := Rws.map (σ := (x, T) :: θ') (f := id) (g := Term.bind s) (B := L) fun t _ => rw₁ t
        simpa using this
      refine ⟨L', U, hL.trans (a.imp col), ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨T₂, h₁, h₂⟩ := b p hp
        obtain ⟨q, hq, e⟩ := List.mem_map.1 h₁
        obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
        exact ⟨q.2, by rw [← e₁]; exact sub _ hq, (rw₁ _).trans (col h₂)⟩
      · intro n; have := c n; rw [dm] at this; simp only [doms]; omega
      · intro v; have := d v; have := tot v; simp only [occA]; omega
      · intro n hn h
        by_cases q : x = n
        · subst q; simp only [occA] at h; omega
        · refine e n (by rw [dm]; simpa [doms, q] using hn) ?_
          have := tot (.r n); simp only [occA] at h; omega
      · intro n hn
        by_cases q : x = n
        · subst q
          have := d (.r x); have := tot (.r x); have := xT (.r x) rfl
          simp only [ite_true] at *; omega
        · exact f n (by rw [dm]; simpa [doms, q] using hn)

/-- A term with no writer that has a value comes to its fixed point by values in the place of
readers. -/
theorem Rw.binds {θ : Asg} (hw : ∀ p ∈ θ, ∀ n, doms n θ ≠ 0 → p.2.occ (.w n) = 0) (k : Nat) :
    ∀ {t : Term}, (∀ n, doms n θ ≠ 0 → t.occ (.w n) = 0) → Rw θ t (t.binds θ.full k) := by
  have full : ∀ t : Term, (∀ n, doms n θ ≠ 0 → t.occ (.w n) = 0) → t.bind θ.full = t.bind θ.onR := by
    intro t h
    refine bind_congr fun v hv => ?_
    cases v with
    | r n => rfl
    | w n =>
      have : look θ n = none := look_none.2 (Classical.byContradiction fun e => hv (h n e))
      simp [Asg.full, Asg.onR, Var.name, this]
  induction k with
  | zero => intro t _; exact .refl _
  | succ k ih =>
    intro t h
    rw [Term.binds_succ, full t h]
    refine (Rw.bind (fun p hp => .var hp (.refl _)) t).trans (ih fun n hn => ?_)
    clear full ih
    induction t with
    | var v =>
      cases v with
      | w m => exact h n hn
      | r m =>
        simp only [Term.bind, Asg.onR]
        cases e : look θ m with
        | none => simp [Term.occ]
        | some T => exact hw _ (look_mem e) n hn
    | nil => rfl
    | fn f a i => exact i h
    | pair a b i₁ i₂ =>
      simp only [Term.occ] at h ⊢
      have := i₁ fun n hn => by have := h n hn; omega
      have := i₂ fun n hn => by have := h n hn; omega
      simp only [Term.bind, Term.occ]; omega

theorem Rws.eq {θ : Asg} (once : ∀ n, doms n θ ≤ 1) {f : Term → Term} : ∀ {L L' : List Term},
    Rws θ L L' → (∀ t ∈ L, Rw θ t (f t) ∧ ∀ n, doms n θ ≠ 0 → (f t).occ (.r n) = 0) →
    (∀ n, doms n θ ≠ 0 → occs (.r n) L' = 0) → L' = L.map f := by
  intro L L' a
  induction a with
  | nil => intros; rfl
  | cons b _ ih =>
    intro h h'
    simp only [occs] at h'
    have := h _ (List.mem_cons_self ..)
    rw [List.map, ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) fun n hn => by
        have := h' n hn; omega,
      b.unique once this.1 (fun n hn => by have := h' n hn; omega) this.2]

/-- No variable of the number `n` occurs in the terms. -/
def New (F : List Term) (n : Nat) : Prop := occs (.w n) F = 0 ∧ occs (.r n) F = 0

theorem doms_filter' (q : Nat → Bool) (n : Nat) (s : Asg) :
    doms n (s.filter fun p => q p.1) = if q n then doms n s else 0 := by
  induction s with
  | nil => simp [doms]
  | cons p s ih =>
    obtain ⟨m, t⟩ := p
    by_cases h : m = n
    · subst h; cases e : q m <;> simp [List.filter, e, doms, ih]
    · cases e : q m <;> simp [List.filter, e, doms, ih, h]

theorem occA_filter (q : Nat × Term → Bool) (v : Var) (s : Asg) :
    occA v (s.filter q) ≤ occA v s := by
  induction s with
  | nil => simp [occA]
  | cons p s ih =>
    obtain ⟨m, t⟩ := p
    cases e : q (m, t) <;> simp only [List.filter, e, occA] <;> omega

/-- One Reduce of the unit goal `A`: the variables of the new goals and of the new assignments that
are pending, `live`, are those of `A` and new ones, each at most once.
Difference: none.  Decision 136. -/
theorem OReduce.count {P : List Clause} (hP : ∀ C ∈ P, C.SO) {F : List Term} {A : Term}
    (sA : ∀ v, A.occ v ≤ 1) {σ : Asg} {c : Config} (s : OReduce false P F ⟨[A], σ⟩ c) :
    ∃ new live, c.sub = σ ++ new ∧ (∀ p ∈ live, p ∈ new) ∧
      (∀ n, doms n new ≤ A.occ (.w n)) ∧ (∀ n, doms n live ≤ doms n new) ∧
      (∀ v, occs v c.goals + occA v live ≤ A.occ v ∨
        (occs v c.goals + occA v live ≤ 1 ∧ New F v.name)) ∧
      (∀ n, doms n new ≠ 0 → occs (.w n) c.goals + occA (.w n) live = 0 ∧
        occs (.r n) c.goals + occA (.r n) live = 0 ∧ (doms n live = 0 → A.occ (.r n) ≠ 0)) ∧
      ∀ θ, Solves θ new → Proves P (c.goals.map (Term.inst θ)) (A.inst θ) := by
  generalize hc : (⟨[A], σ⟩ : Config) = c₀ at s
  obtain ⟨G₁, G₂, A', σ', P₁, P₂, C, ρ, m, k, eP, first, inj, fr, fF, hm, ac, dB, dT, acσ⟩ := s
  obtain ⟨rfl, rfl, rfl, rfl⟩ : G₁ = [] ∧ G₂ = [] ∧ A = A' ∧ σ = σ' := by
    simp only [Config.mk.injEq] at hc
    obtain ⟨e, e'⟩ := hc
    cases G₁ with
    | nil => simp at e; exact ⟨rfl, e.2, e.1, e'⟩
    | cons _ _ => simp at e
  have cP : C ∈ P := by rw [eP]; simp
  have so := (hP C cP).ren inj
  have M := Match.of_tmatch hm
  have logic : ∀ θ, Solves θ (m.goal.map fun p =>
      (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k)) → Proves P
      (((C.ren ρ).body.map fun B => B.binds (Asg.full (m.goal ++ m.head)) k).map (Term.inst θ))
      (A.inst θ) := by
    intro θ hθ
    have st : OReduce false P F ⟨[] ++ A :: [], []⟩ _ :=
      .mk [] [] A [] P₁ P₂ C ρ m k eP first inj
        (fun v hv => ⟨rfl, (fr v hv).2.1, (fr v hv).2.2.1, rfl, rfl⟩) fF hm ac dB dT (by
          obtain ⟨rank, hr⟩ := acσ
          exact ⟨rank, fun p hp => hr p (by simp only [Asg.join] at hp ⊢; simp at hp ⊢; exact .inr hp)⟩)
    have := original_computation_is_deduction hP (G₀ := [A]) (fun v => by simpa [occs] using sA v)
      (.reduce .init st) (θ := θ) (by simpa [Asg.join] using hθ) A (by simp)
    simpa using this
  have apart : ∀ u v : Var, u.name = v.name → A.occ u ≠ 0 → (C.ren ρ).occ v = 0 := by
    intro u v e hu
    refine Classical.byContradiction fun h => ?_
    have := fr v h
    rw [← e] at this
    cases u <;> simp only [Var.name, List.nil_append, occs] at this <;> omega
  have E : ∀ v, occs v (C.ren ρ).body + occA v (m.goal ++ m.head) ≤ A.occ v + (C.ren ρ).occ v := by
    intro v; have := M.occ_le v; rw [occA_append]; simp only [Clause.occ]; omega
  have once : ∀ n, doms n (m.goal ++ m.head) ≤ 1 := by
    intro n
    have := M.dom_le n; have a := sA (.w n); have b := so (.w n)
    have := apart (.w n) (.w n) rfl
    rw [doms_append]; simp only [Clause.occ] at *; omega
  have hw : ∀ n, doms n (m.goal ++ m.head) ≠ 0 →
      occs (.w n) (C.ren ρ).body + occA (.w n) (m.goal ++ m.head) = 0 := by
    intro n hn
    have := M.dom_le n; have a := sA (.w n); have b := so (.w n)
    have := apart (.w n) (.w n) rfl
    rw [doms_append] at hn; rw [occA_append]; simp only [Clause.occ] at *; omega
  have hr : ∀ n, occs (.r n) (C.ren ρ).body + occA (.r n) (m.goal ++ m.head) ≤ 1 := by
    intro n
    have := E (.r n); have a := sA (.r n); have b := so (.r n)
    have := apart (.r n) (.r n) rfl; omega
  have dn : ∀ {t : Term}, Done (m.goal ++ m.head) t →
      ∀ n, doms n (m.goal ++ m.head) ≠ 0 → t.occ (.r n) = 0 := by
    intro t h n hn
    exact Classical.byContradiction fun e => hn (look_none.1 (h (.r n) e))
  have hwA : ∀ p ∈ m.goal ++ m.head, ∀ n, doms n (m.goal ++ m.head) ≠ 0 → p.2.occ (.w n) = 0 := by
    intro p hp n hn; have := hw n hn; have := occA_le (v := .w n) hp; omega
  obtain ⟨L', U, a, b, c, d, e, f⟩ :=
    moves _ (m.goal ++ m.head) (C.ren ρ).body rfl ac once fun n _ => hr n
  have eL := a.eq once (f := fun B => B.binds (Asg.full (m.goal ++ m.head)) k)
    (fun B hB => ⟨Rw.binds hwA k fun n hn => by
      have := hw n hn; have := occs_le (v := .w n) hB; omega, dn (dB B hB)⟩)
    (fun n hn => by have := f n hn; omega)
  subst eL
  let q : Nat → Bool := fun n => decide (doms n m.goal ≠ 0)
  have dnew : ∀ n, doms n (m.goal.map fun p =>
      (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k)) = doms n m.goal :=
    fun n => doms_map n _ m.goal
  have dl : ∀ n, doms n (U.filter fun p => q p.1) = if q n then doms n U else 0 :=
    fun n => doms_filter' q n U
  have tot : ∀ v, occA v (U.filter fun p => q p.1) ≤ occA v U := fun v => occA_filter _ v U
  refine ⟨_, U.filter fun p => q p.1, rfl, ?_, ?_, ?_, ?_, ?_,
    fun θ h => by simpa using logic θ h⟩
  · intro p hp
    obtain ⟨hU, hq⟩ := List.mem_filter.1 hp
    have hq : doms p.1 m.goal ≠ 0 := by simpa [q] using hq
    obtain ⟨T, hT, rw₁⟩ := b p hU
    have hg : (p.1, T) ∈ m.goal := by
      rcases List.mem_append.1 hT with h | h
      · exact h
      · have := doms_pos h; have := once p.1; rw [doms_append] at this; omega
    refine List.mem_map.2 ⟨_, hg, ?_⟩
    have := rw₁.unique once (Rw.binds hwA k (hwA _ hT))
      (fun n hn => by have := f n hn; have := occA_le (v := .r n) hU; omega) (dn (dT _ hg))
    simp only [← this]
  · intro n; rw [dnew]; have := M.dom_le n; omega
  · intro n; rw [dnew, dl]
    have := c n; have := once n
    rw [doms_append] at *
    split
    · rename_i h; have : doms n m.goal ≠ 0 := by simpa [q] using h
      omega
    · omega
  · intro v
    have := d v; have := tot v; have := E v
    simp only [List.nil_append, List.append_nil]
    by_cases h : (C.ren ρ).occ v = 0
    · left; omega
    · have h' : A.occ v = 0 := Classical.byContradiction fun e => h (apart v v rfl e)
      have := so v
      exact .inr ⟨by omega, (fF v h).2.1, (fF v h).2.2.1⟩
  · intro n hn
    rw [dnew] at hn
    have hθ : doms n (m.goal ++ m.head) ≠ 0 := by rw [doms_append]; omega
    simp only [List.nil_append, List.append_nil]
    have := d (.w n); have := tot (.w n); have := hw n hθ
    have := tot (.r n); have := f n hθ
    refine ⟨by omega, by omega, fun h0 => ?_⟩
    rw [dl] at h0
    have hq : q n = true := by simpa [q] using hn
    simp only [hq, ite_true] at h0
    have h₁ : ¬ occs (.r n) (C.ren ρ).body + occA (.r n) (m.goal ++ m.head) = 0 :=
      fun h => e n hθ h h0
    have := E (.r n)
    have := apart (.w n) (.r n) rfl (by have := M.dom_le n; omega)
    omega

/-! ### The transition system -/

/-- A unit goal of an agent.  `idle` is `agent(ch(_?,_),ch(_?,_))` of the initial local state, whose
variables occur nowhere else.  "the predicates person/2 and network/2, which do not occur in `M`"
have their own cases.
Difference: representation.  Decision 136. -/
inductive MGoal where
  | idle
  | goal (t : Term)
  | person (s u : Term)
  | network (s n : Term)

def MGoal.terms : MGoal → List Term
  | .idle => []
  | .goal t => [t]
  | .person s u => [s, u]
  | .network s n => [s, n]

def MGoal.bind (s : Var → Term) : MGoal → MGoal
  | .idle => .idle
  | .goal t => .goal (t.bind s)
  | .person t u => .person (t.bind s) (u.bind s)
  | .network t n => .network (t.bind s) (n.bind s)

def gterms (G : List (String × MGoal)) : List Term := G.flatMap fun g => g.2.terms

/-- "local states being triples `(G_p, σ_p, V_p)`, with `(G_p, σ_p)` an asynchronous resolvent", for
all agents in one list, each goal and each assignment with its agent.  In the place of `V_p`, a fresh
variable is one that occurs in no goal and in no assignment of the run so far.  `past` has each
assignment that a transaction of the run added, "the readers substitution `σ_r`"; no transaction reads
it but for renaming apart.
Difference: representation.  Decisions 136 and 138. -/
structure MA where
  goals : List (String × MGoal)
  sub : List (String × (Nat × Term))
  past : Asg

/-- The initial configuration over the agents `P`. -/
def MA.start (P : List String) : MA := ⟨P.map fun p => (p, .idle), [], []⟩

/-- The terms of the goals and of the assignments of the run so far. -/
def MA.seen (m : MA) : List Term := gterms m.goals ++ m.past.flatMap fun p => [.var (.w p.1), p.2]

/-- `σ_p`. -/
def subOf (p : String) (σ : List (String × (Nat × Term))) : Asg :=
  (σ.filter fun e => e.1 = p).map Prod.snd

/-- The goals of `p` "without the goals person and network". -/
def goalsOf (p : String) (G : List (String × MGoal)) : List Term :=
  G.filterMap fun g => match g.2 with
    | .goal t => if g.1 = p then some t else none
    | _ => none

def ch (t u : Term) : Term := .fn "ch" (.pair t (.pair u .nil))

/-- `agent(ch(U?,V),ch(N?,O))`. -/
def agentGoal (U V N O : Nat) : Term :=
  .fn "agent" (.pair (ch (.var (.r U)) (.var (.w V)))
    (.pair (ch (.var (.r N)) (.var (.w O))) .nil))

/-- `[t|u]`. -/
def cell (t u : Term) : Term := .fn "." (.pair t (.pair u .nil))

/-- `msg(q,T)`; an agent is a constant. -/
def msg (d T : Term) : Term := .fn "msg" (.pair d (.pair T .nil))

/-- "`S = [msg(q₁,T₁),…,msg(q_k,T_k),msg(q,T)|S₀]` with `k ≥ 0` and `q₁,…,q_k` ground", and the last
term is `S` "with `msg(q,T)` removed".
Difference: none.  Decision 136. -/
inductive Take (q : String) (T : Term) : Term → Term → Prop where
  | here (S : Term) : Take q T (cell (msg (.fn q .nil) T) S) S
  | there (d T' : Term) {S S' : Term} : (∀ v, d.occ v = 0) → Take q T S S' →
      Take q T (cell (msg d T') S) (cell (msg d T') S')

/-- The paired variable. -/
def Var.mate : Var → Var
  | .w n => .r n
  | .r n => .w n

/-- "`T` with each variable replaced by its paired variable". -/
def Term.dual (T : Term) : Term := T.bind fun v => .var v.mate

/-- `G_q{X? := T}`. -/
def hand (q : String) (x : Nat) (T : Term) (G : List (String × MGoal)) : List (String × MGoal) :=
  G.map fun g => if g.1 = q then (g.1, g.2.bind (put (.r x) T)) else g

/-- "`X` is `U` or the tail of the list `U`". -/
inductive TailOf (x : Nat) : Term → Prop where
  | here : TailOf x (.var (.w x))
  | there (t : Term) {u : Term} : TailOf x u → TailOf x (cell t u)

/-- Definition (Multiagent GLP), the transactions.  In Start, "`U` is the person-to-machine stream of
`p`, and `V` is its machine-to-person stream."  Reduce is stated of the one goal, so the agent is
that of the goal.  A new variable is of no goal and no assignment of the run so far.  Input has not
the condition of a typed `M`, that `T` is of the type of `X`.
Difference: widening.  Decisions 136, 138 and 142. -/
inductive AStep (M : List Clause) : MA → MA → Prop where
  | start (p : String) (G₁ G₂ : List (String × MGoal)) (σ : List (String × (Nat × Term)))
      (past : Asg) (U V N O : Nat) :
      U ≠ V ∧ U ≠ N ∧ U ≠ O ∧ V ≠ N ∧ V ≠ O ∧ N ≠ O →
      (∀ n, n = U ∨ n = V ∨ n = N ∨ n = O → New (MA.seen ⟨G₁ ++ (p, .idle) :: G₂, σ, past⟩) n) →
      AStep M ⟨G₁ ++ (p, .idle) :: G₂, σ, past⟩
        ⟨G₁ ++ (p, .goal (agentGoal U V N O)) :: (p, .person (.var (.r V)) (.var (.w U))) ::
          (p, .network (.var (.r O)) (.var (.w N))) :: G₂, σ, past⟩
  | reduce (p : String) (G₁ G₂ : List (String × MGoal)) (A : Term) (B : List Term)
      (σ : List (String × (Nat × Term))) (past new : Asg) :
      OReduce false M (MA.seen ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩) ⟨[A], subOf p σ⟩
        ⟨B, subOf p σ ++ new⟩ →
      AStep M ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩
        ⟨G₁ ++ (B.map (fun t => (p, .goal t)) ++ G₂), σ ++ new.map (Prod.mk p), past ++ new⟩
  | communicate (p q : String) (G : List (String × MGoal)) (σ₁ σ₂ : List (String × (Nat × Term)))
      (past : Asg) (x : Nat) (T : Term) :
      (∃ g, (q, g) ∈ G ∧ occs (.r x) g.terms ≠ 0) →
      AStep M ⟨G, σ₁ ++ (p, (x, T)) :: σ₂, past⟩ ⟨hand q x T G, σ₁ ++ σ₂, past⟩
  | coldCall (p q : String) (G₁ G₂ H₁ H₂ : List (String × MGoal))
      (σ : List (String × (Nat × Term))) (past : Asg) (S S' T N R : Term) (n n' : Nat) :
      Take q T S S' →
      G₁ ++ (p, .network S' N) :: G₂ = H₁ ++ (q, .network R (.var (.w n))) :: H₂ →
      T.occ (.r n) = 0 →
      New (MA.seen ⟨G₁ ++ (p, .network S N) :: G₂, σ, past⟩) n' →
      AStep M ⟨G₁ ++ (p, .network S N) :: G₂, σ, past⟩
        ⟨H₁ ++ (q, .network R (.var (.w n'))) :: H₂,
          σ ++ [(q, (n, cell (msg (.fn q .nil) T) (.var (.r n'))))],
          past ++ [(n, cell (msg (.fn q .nil) T) (.var (.r n')))]⟩
  | input (p : String) (G₁ G₂ : List (String × MGoal)) (σ : List (String × (Nat × Term)))
      (past : Asg) (s u : Term) (x : Nat) (T : Term) :
      occs (.w x) [s, u] ≠ 0 → T.NotWriter → (∀ v, T.occ v + T.occ v.mate ≤ 1) →
      (∀ v, T.occ v ≠ 0 → New (MA.seen ⟨G₁ ++ (p, .person s u) :: G₂, σ, past⟩) v.name) →
      (TailOf x u → ∃ T' y, T = cell T' (.var (.r y))) →
      AStep M ⟨G₁ ++ (p, .person s u) :: G₂, σ, past⟩
        ⟨G₁ ++ (p, .person (s.bind (put (.w x) T.dual)) (u.bind (put (.w x) T.dual))) :: G₂,
          σ ++ [(p, (x, T))], past ++ [(x, T)]⟩

/-- The runs, each proper. -/
inductive AReach (M : List Clause) (m₀ : MA) : MA → Prop where
  | init : AReach M m₀ m₀
  | step {m m'} : AReach M m₀ m → AStep M m m' → AReach M m₀ m'

/-! ### SO Preservation -/

theorem gterms_append (G H : List (String × MGoal)) : gterms (G ++ H) = gterms G ++ gterms H := by
  simp [gterms]

theorem gterms_cons (p : String) (g : MGoal) (H : List (String × MGoal)) :
    gterms ((p, g) :: H) = g.terms ++ gterms H := by
  simp [gterms]

theorem gterms_goals (p : String) (B : List Term) : gterms (B.map fun t => (p, .goal t)) = B := by
  induction B with
  | nil => rfl
  | cons t B ih => rw [List.map, gterms_cons, ih]; rfl

theorem occA_zero {v : Var} : ∀ {s : Asg}, (∀ p ∈ s, p.2.occ v = 0) → occA v s = 0
  | [], _ => rfl
  | (n, t) :: s, h => by
    have := h (n, t) (by simp)
    have := occA_zero (s := s) fun p hp => h p (by simp [hp])
    simp only [occA] at *; omega

theorem New.seen {m : MA} {v : Var} (h : New m.seen v.name) :
    occs v (gterms m.goals) = 0 ∧ occA v m.past = 0 ∧ doms v.name m.past = 0 := by
  have h' : occs (.w v.name) m.seen = 0 ∧ occs v m.seen = 0 := by
    cases v with
    | w _ => exact ⟨h.1, h.1⟩
    | r _ => exact h
  simp only [MA.seen, occs_append] at h'
  refine ⟨by omega, ?_⟩
  obtain ⟨⟨_, h₁⟩, _, h₂⟩ := (⟨⟨trivial, by omega⟩, trivial, by omega⟩ :
    (True ∧ occs (.w v.name) (m.past.flatMap fun p => [Term.var (.w p.1), p.2]) = 0) ∧
      True ∧ occs v (m.past.flatMap fun p => [Term.var (.w p.1), p.2]) = 0)
  generalize m.past = s at h₁ h₂
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons p s ih =>
    obtain ⟨n, t⟩ := p
    simp only [List.flatMap_cons, occs_append, occs, Term.occ] at h₁ h₂
    obtain ⟨a, b⟩ := ih (by omega) (by omega)
    refine ⟨by simp only [occA]; omega, ?_⟩
    simp only [doms]
    split
    · rename_i e; subst e; simp at h₁
    · omega

/-- The claims of the proof: "every variable occurs at most once in `E`, and that for every assignment
`{X? := T}` added so far, `X` does not occur in `E`, nor does `X?` if the assignment is not pending."
`E` is the goals of all agents and the terms of the pending assignments.  `live` is the list of the
pending assignments of the paper: each is in the `σ_p` of an agent (`pending`), and the reader of
each assignment of the run that is not in the list does not occur in `E` (`reader`).
Difference: none.  Decision 136. -/
structure AInv (m : MA) (live : Asg) : Prop where
  pending : ∀ p ∈ live, ∃ a, (a, p) ∈ m.sub
  added : ∀ e ∈ m.sub, e.2 ∈ m.past
  once : ∀ n, doms n m.past ≤ 1
  onceL : ∀ n, doms n live ≤ 1
  count : ∀ v, occs v (gterms m.goals) + occA v live ≤ 1
  writer : ∀ n, doms n m.past ≠ 0 → occs (.w n) (gterms m.goals) + occA (.w n) live = 0
  reader : ∀ n, doms n m.past ≠ 0 → doms n live = 0 →
    occs (.r n) (gterms m.goals) + occA (.r n) live = 0

theorem AInv.fresh {m : MA} {live : Asg} (i : AInv m live) {v : Var} (h : New m.seen v.name) :
    occs v (gterms m.goals) + occA v live = 0 ∧ doms v.name m.past = 0 := by
  obtain ⟨a, b, c⟩ := h.seen
  refine ⟨?_, c⟩
  have : occA v live = 0 := occA_zero fun p hp => by
    obtain ⟨_, ha⟩ := i.pending p hp
    have := occA_le (v := v) (i.added _ ha); simp only at this; omega
  omega

theorem mem_of_doms {n : Nat} : ∀ {s : Asg}, doms n s ≠ 0 → ∃ T, (n, T) ∈ s
  | (m, t) :: s, h => by
    simp only [doms] at h
    split at h
    · rename_i e; subst e; exact ⟨t, by simp⟩
    · obtain ⟨T, hT⟩ := mem_of_doms (n := n) (s := s) (by omega)
      exact ⟨T, List.mem_cons_of_mem _ hT⟩

/-- The invariant after a transaction that adds the assignments `new`, of them `nl` pending. -/
theorem AInv.next {m : MA} {live : Asg} (i : AInv m live) {G : List (String × MGoal)}
    {new nl : Asg} (p : String) (hl : ∀ q ∈ nl, q ∈ new)
    (one : ∀ n, doms n new ≤ 1) (lone : ∀ n, doms n nl ≤ doms n new)
    (cnt : ∀ v, occs v (gterms G) + occA v nl ≤ occs v (gterms m.goals) ∨
      (occs v (gterms G) + occA v nl ≤ 1 ∧ New m.seen v.name))
    (hn : ∀ n, doms n new ≠ 0 → occs (.w n) (gterms m.goals) ≠ 0 ∧
      occs (.w n) (gterms G) + occA (.w n) nl = 0 ∧
      (doms n nl = 0 → occs (.r n) (gterms G) + occA (.r n) nl + occA (.r n) live = 0)) :
    AInv ⟨G, m.sub ++ new.map (Prod.mk p), m.past ++ new⟩ (live ++ nl) := by
  have old : ∀ n, doms n new ≠ 0 → doms n m.past = 0 := fun n h =>
    Classical.byContradiction fun e => by have := i.writer n e; have := (hn n h).1; omega
  have lp : ∀ n, doms n live ≠ 0 → doms n m.past ≠ 0 := fun n h => by
    obtain ⟨T, hT⟩ := mem_of_doms h
    obtain ⟨a, ha⟩ := i.pending _ hT
    have := doms_pos (i.added _ ha); simp only at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨a, ha⟩ := i.pending q h; exact ⟨a, List.mem_append_left _ ha⟩
    · exact ⟨p, List.mem_append_right _ (List.mem_map.2 ⟨q, hl q h, rfl⟩)⟩
  · intro e he
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ (i.added e h)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h; exact List.mem_append_right _ hq
  · intro n; have := i.once n; have := one n; have := old n
    simp only [doms_append]; omega
  · intro n
    have := i.onceL n; have := one n; have := lone n; have := old n; have := lp n
    simp only [doms_append]; omega
  · intro v
    have := i.count v
    simp only [occA_append]
    rcases cnt v with h | ⟨h, f⟩
    · omega
    · have := (i.fresh f).1; omega
  · intro n h
    simp only [doms_append] at h
    simp only [occA_append]
    by_cases e : doms n new = 0
    · have a := i.writer n (by omega)
      rcases cnt (.w n) with b | ⟨_, f⟩
      · omega
      · have := (i.fresh f).2; simp only [Var.name] at this; omega
    · obtain ⟨a, b, _⟩ := hn n e
      have := i.count (.w n); omega
  · intro n h h'
    simp only [doms_append] at h h'
    simp only [occA_append]
    by_cases e : doms n new = 0
    · have a := i.reader n (by omega) (by omega)
      rcases cnt (.r n) with b | ⟨_, f⟩
      · omega
      · have := (i.fresh f).2; simp only [Var.name] at this; omega
    · have := (hn n e).2.2 (by omega); omega

theorem MGoal.terms_bind (s : Var → Term) (g : MGoal) :
    (g.bind s).terms = g.terms.map (Term.bind s) := by
  cases g <;> rfl

theorem hand_count (q : String) (x : Nat) (T : Term) (v : Var) (G : List (String × MGoal)) :
    occs v (gterms (hand q x T G)) +
        (if v = .r x then occs (.r x) (gterms (G.filter fun g => g.1 = q)) else 0) ≤
      occs v (gterms G) + occs (.r x) (gterms (G.filter fun g => g.1 = q)) * T.occ v := by
  induction G with
  | nil => simp [hand, gterms, occs]
  | cons g G ih =>
    obtain ⟨p, g⟩ := g
    by_cases h : p = q
    · have := occs_put (.r x) v T g.terms
      simp only [hand, List.map, h, ite_true, gterms_cons, occs_append, MGoal.terms_bind,
        List.filter, decide_true, Nat.add_mul] at ih ⊢
      split at this <;> rename_i h' <;> simp only [h', ite_true, ite_false] at * <;> omega
    · simp only [hand, List.map, h, ite_false, gterms_cons, occs_append, List.filter,
        decide_false] at ih ⊢
      omega

theorem gterms_filter (q : String) (v : Var) (G : List (String × MGoal)) :
    occs v (gterms (G.filter fun g => g.1 = q)) ≤ occs v (gterms G) := by
  induction G with
  | nil => simp
  | cons g G ih =>
    obtain ⟨p, g⟩ := g
    by_cases h : p = q <;>
      simp only [h, List.filter, decide_true, decide_false, gterms_cons, occs_append] <;> omega

theorem gterms_pos {q : String} {g : MGoal} {v : Var} : ∀ {G : List (String × MGoal)},
    (q, g) ∈ G → occs v g.terms ≤ occs v (gterms (G.filter fun g => g.1 = q))
  | (p, g') :: G, h => by
    rcases List.mem_cons.1 h with e | h
    · cases e; simp only [List.filter, decide_true, gterms_cons, occs_append]; omega
    · have := gterms_pos (v := v) h
      by_cases h' : p = q <;>
        simp only [h', List.filter, decide_true, decide_false, gterms_cons, occs_append] <;> omega

theorem occ_dual (v : Var) (T : Term) : T.dual.occ v = T.occ v.mate := by
  induction T with
  | var u => cases u <;> cases v <;> simp [Term.dual, Term.bind, Term.occ, Var.mate]
  | nil => rfl
  | fn f a ih => exact ih
  | pair a b i₁ i₂ => simp only [Term.dual, Term.bind, Term.occ] at *; omega

theorem Take.occ {q : String} {T S S' : Term} (h : Take q T S S') (v : Var) :
    S.occ v = S'.occ v + T.occ v := by
  induction h with
  | here => simp only [cell, msg, Term.occ]; omega
  | there d T' hd _ ih => simp only [cell, msg, Term.occ] at *; omega

theorem AInv.step {M : List Clause} (hM : ∀ C ∈ M, C.SO) {m m' : MA} {live : Asg}
    (i : AInv m live) (s : AStep M m m') : ∃ live', AInv m' live' := by
  cases s with
  | start p G₁ G₂ σ past U V N O hd hf =>
    have := i.next (G := G₁ ++ (p, .goal (agentGoal U V N O)) ::
        (p, .person (.var (.r V)) (.var (.w U))) ::
          (p, .network (.var (.r O)) (.var (.w N))) :: G₂) (new := []) (nl := []) p (by simp)
      (by simp [doms]) (by simp) (fun v => by
        by_cases h : v.name = U ∨ v.name = V ∨ v.name = N ∨ v.name = O
        · right
          have f := hf _ h
          have := (i.fresh f).1
          refine ⟨?_, f⟩
          simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs, occA] at this ⊢
          obtain ⟨a, b, c, d, e, g⟩ := hd
          have : (agentGoal U V N O).occ v + (Term.var (.r V)).occ v + (Term.var (.w U)).occ v +
              (Term.var (.r O)).occ v + (Term.var (.w N)).occ v ≤ 1 := by
            cases v <;> simp only [agentGoal, ch, Term.occ, Var.w.injEq, Var.r.injEq, reduceCtorEq,
              ite_false] <;> (repeat' split) <;> omega
          omega
        · left
          have : (agentGoal U V N O).occ v + (Term.var (.r V)).occ v + (Term.var (.w U)).occ v +
              (Term.var (.r O)).occ v + (Term.var (.w N)).occ v = 0 := by
            cases v <;> simp only [Var.name] at h <;>
              simp only [agentGoal, ch, Term.occ, Var.w.injEq, Var.r.injEq, reduceCtorEq,
              ite_false] <;> (repeat' split) <;> omega
          simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs, occA] at this ⊢
          omega)
      (by simp [doms])
    simp only [List.map_nil, List.append_nil] at this
    exact ⟨_, this⟩
  | reduce p G₁ G₂ A B σ past new s =>
    have sA : ∀ v, A.occ v ≤ 1 := fun v => by
      have := i.count v
      simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs] at this; omega
    obtain ⟨new', nl, e, h₁, h₂, h₃, h₄, h₅, _⟩ := s.count hM sA
    cases List.append_cancel_left e
    refine ⟨_, i.next p h₁ (fun n => Nat.le_trans (h₂ n) (sA _)) h₃ (fun v => ?_) fun n hn => ?_⟩
    · have old := i.count v
      simp only [gterms_append, gterms_cons, gterms_goals, occs_append, MGoal.terms, occs]
      rcases h₄ v with h | ⟨h, f⟩
      · left; simp only at h; omega
      · have := (i.fresh f).1
        simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs] at this
        exact .inr ⟨by simp only at h; omega, f⟩
    · obtain ⟨a, b, c⟩ := h₅ n hn
      have := h₂ n
      have w := i.count (.w n); have r := i.count (.r n)
      simp only [gterms_append, gterms_cons, gterms_goals, occs_append, MGoal.terms, occs] at *
      exact ⟨by omega, by omega, fun h => by have := c h; omega⟩
  | communicate p q G σ₁ σ₂ past x T h =>
    obtain ⟨g, hg, ho⟩ := h
    have a := gterms_pos (v := .r x) hg
    have b := gterms_filter q (.r x) G
    have hT := i.added (p, (x, T)) (by simp)
    have c := i.count (.r x)
    simp only at hT c
    have d := doms_pos hT
    have hl : doms x live ≠ 0 := fun h => by
      have := i.reader x (by simp only; omega) h; simp only at this; omega
    obtain ⟨T', hT'⟩ := mem_of_doms hl
    obtain ⟨o, ho'⟩ := i.pending _ hT'
    have e₁ := look_of_mem (i.added _ ho') (i.once x)
    have e₂ := look_of_mem hT (i.once x)
    simp only [e₂, Option.some.injEq] at e₁; subst e₁
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hT'
    have L := i.onceL
    simp only [doms_append, doms] at L
    have key : ∀ v, occs v (gterms (hand q x T G)) + occA v (l₁ ++ l₂) +
        (if v = .r x then 1 else 0) ≤ occs v (gterms G) + occA v (l₁ ++ (x, T) :: l₂) := by
      intro v
      have := hand_count q x T v G
      have : occs (.r x) (gterms (G.filter fun g => g.1 = q)) = 1 := by omega
      simp only [this, Nat.one_mul, occA_append, occA] at *; omega
    refine ⟨l₁ ++ l₂, ?_, ?_, i.once, ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨a, ha⟩ := i.pending r (by simp at hr ⊢; rcases hr with h | h <;> simp [h])
      refine ⟨a, ?_⟩
      rcases List.mem_append.1 ha with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.1 h with e | h
        · cases e
          have := L x; have := doms_pos hr; simp only [doms_append, ite_true] at *; omega
        · exact List.mem_append_right _ h
    · intro e he; exact i.added e (by simp at he ⊢; rcases he with h | h <;> simp [h])
    · intro n; have := L n; simp only [doms_append]; omega
    · intro v; have := key v; have := i.count v; simp only at *; omega
    · intro n hn; have := key (.w n); have := i.writer n hn; simp only at *; omega
    · intro n hn h
      have := key (.r n)
      by_cases q' : n = x
      · subst q'; simp only [ite_true] at this; simp only; omega
      · have hx : ¬ x = n := fun e => q' e.symm
        have := i.reader n hn (by simp only [doms_append, doms, hx, ite_false] at h ⊢; omega)
        simp only at *; omega
  | coldCall p q G₁ G₂ H₁ H₂ σ past S S' T N R n n' ht e _ hf =>
    have f : ∀ v : Var, v.name = n' → _ := fun v h => i.fresh (v := v) (by rw [h]; exact hf)
    have tot : ∀ v, occs v (gterms (G₁ ++ (p, .network S N) :: G₂)) =
        occs v (gterms (H₁ ++ (q, .network R (.var (.w n))) :: H₂)) + T.occ v := by
      intro v
      rw [← e]
      have := ht.occ v
      simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs]; omega
    have nn : n ≠ n' := by
      intro h
      have := (f (.w n) h).1; have := tot (.w n)
      simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs, Term.occ,
        ite_true] at *
      omega
    have val : ∀ v, (cell (msg (.fn q .nil) T) (.var (.r n'))).occ v =
        T.occ v + if Var.r n' = v then 1 else 0 := by
      intro v; simp only [cell, msg, Term.occ]; omega
    refine ⟨_, i.next (new := [(n, _)]) (nl := [(n, _)]) q (fun _ h => h)
      (fun k => by simp only [doms]; split <;> omega) (fun _ => Nat.le_refl _) (fun v => ?_)
      fun k hk => ?_⟩
    · have := tot v
      by_cases h : v.name = n'
      · right
        refine ⟨?_, by rw [h]; exact hf⟩
        have := (f v h).1
        simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs, occA, val] at *
        have : (Term.var (.w n')).occ v + (if Var.r n' = v then 1 else 0) ≤ 1 := by
          cases v <;> simp only [Term.occ, Var.w.injEq, Var.r.injEq, reduceCtorEq, ite_false] <;>
            split <;> omega
        omega
      · left
        have : (Term.var (.w n')).occ v + (if Var.r n' = v then 1 else 0) = 0 := by
          cases v <;> simp only [Var.name] at h <;>
            simp only [Term.occ, Var.w.injEq, Var.r.injEq, reduceCtorEq, ite_false] <;>
            split <;> omega
        simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs, occA, val] at *
        omega
    · have hk : n = k := by
        simp only [doms] at hk; split at hk
        · assumption
        · omega
      subst hk
      have := tot (.w n); have := i.count (.w n)
      have o : (Term.var (.w n)).occ (.w n) = 1 := by simp [Term.occ]
      have o' : (Term.var (.w n')).occ (.w n) = 0 := by
        have : n' ≠ n := fun h => nn h.symm
        simp [Term.occ, this]
      simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs, occA, val, o, o',
        reduceCtorEq, ite_false] at *
      refine ⟨by omega, by omega, fun h => ?_⟩
      simp [doms] at h
  | input p G₁ G₂ σ past s u x T hx hw hT hf _ =>
    have xT : ∀ v : Var, v.name = x → T.occ v = 0 := by
      intro v h
      refine Classical.byContradiction fun e => ?_
      have := (i.fresh (v := .w x) (by have := hf v e; rwa [h] at this)).1
      simp only [gterms_append, gterms_cons, occs_append, MGoal.terms] at this; omega
    have one : occs (.w x) [s, u] = 1 := by
      have := i.count (.w x)
      simp only [gterms_append, gterms_cons, occs_append, MGoal.terms] at this; omega
    have key : ∀ v, occs v [s.bind (put (.w x) T.dual), u.bind (put (.w x) T.dual)] +
        (if v = .w x then 1 else 0) ≤ occs v [s, u] + T.occ v.mate := by
      intro v
      have := occs_put (.w x) v T.dual [s, u]
      rw [one, Nat.one_mul, occ_dual] at this
      exact this
    refine ⟨_, i.next (new := [(x, T)]) (nl := [(x, T)]) p (fun _ h => h)
      (fun k => by simp only [doms]; split <;> omega) (fun _ => Nat.le_refl _) (fun v => ?_)
      fun k hk => ?_⟩
    · have := key v; have := hT v
      by_cases h : T.occ v + T.occ v.mate = 0
      · left
        simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occA] at *; omega
      · right
        have f : New (MA.seen ⟨G₁ ++ (p, .person s u) :: G₂, σ, past⟩) v.name := by
          by_cases h' : T.occ v = 0
          · have := hf v.mate (by omega); cases v <;> exact this
          · exact hf v h'
        have := (i.fresh f).1
        refine ⟨?_, f⟩
        simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occA] at *; omega
    · have hk : x = k := by
        simp only [doms] at hk; split at hk
        · assumption
        · omega
      subst hk
      have := key (.w x); have := i.count (.w x)
      have := xT (.w x) rfl; have := xT (Var.w x).mate rfl
      simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occA, ite_true] at *
      refine ⟨by omega, by omega, fun h => ?_⟩
      simp [doms] at h

theorem AInv.start (P : List String) : AInv (.start P) [] := by
  have : gterms (P.map fun p => (p, MGoal.idle)) = [] := by
    induction P with
    | nil => rfl
    | cons p P ih => rw [List.map, gterms_cons, ih]; rfl
  refine ⟨by simp, by simp [MA.start], by simp [MA.start, doms], by simp [doms], ?_, ?_, ?_⟩ <;>
    simp [MA.start, this, occs, occA, doms]

theorem AReach.inv {M : List Clause} (hM : ∀ C ∈ M, C.SO) {P : List String} {m : MA}
    (r : AReach M (.start P) m) : ∃ live, AInv m live := by
  induction r with
  | init => exact ⟨[], .start P⟩
  | step _ s ih => obtain ⟨_, i⟩ := ih; exact i.step hM s

/-- Proposition (maGLP SO Preservation): "Throughout a maGLP run, every variable occurs at most
once in the goals of all agents and the terms of their pending assignments, taken together."
Difference: none.  Decision 136. -/
theorem original_maglp_so_preservation {M : List Clause} (hM : ∀ C ∈ M, C.SO) {P : List String}
    {m : MA} (r : AReach M (.start P) m) :
    (∃ pending, AInv m pending) ∧ GoalSO (gterms m.goals) := by
  obtain ⟨live, i⟩ := r.inv hM
  exact ⟨⟨live, i⟩, fun v => by have := i.count v; omega⟩

/-! ### Computation is Deduction -/

theorem goalsOf_append (p : String) (G H : List (String × MGoal)) :
    goalsOf p (G ++ H) = goalsOf p G ++ goalsOf p H := by simp [goalsOf]

theorem goalsOf_goals (p : String) (B : List Term) :
    goalsOf p (B.map fun t => (p, MGoal.goal t)) = B := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have : goalsOf p ((p, MGoal.goal b) :: B.map fun t => (p, MGoal.goal t)) =
      b :: goalsOf p (B.map fun t => (p, MGoal.goal t)) := by simp [goalsOf]
    rw [List.map, this, ih]

/-- A value in the place of its reader does not change the instance. -/
theorem goalsOf_hand (a q : String) (x : Nat) (T : Term) {θ : Nat → Term}
    (eq : ∀ t : Term, (t.bind (put (.r x) T)).inst θ = t.inst θ) (G : List (String × MGoal)) :
    (goalsOf a (hand q x T G)).map (Term.inst θ) = (goalsOf a G).map (Term.inst θ) := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    obtain ⟨o, g⟩ := g
    have e : ∀ (h : MGoal) (H : List (String × MGoal)), goalsOf a ((o, h) :: H) =
        goalsOf a [(o, h)] ++ goalsOf a H := fun h H => goalsOf_append a [(o, h)] H
    have e' : hand q x T ((o, g) :: G) =
        (o, if o = q then g.bind (put (.r x) T) else g) :: hand q x T G := by
      simp only [hand, List.map]; split <;> rfl
    rw [e', e _ (hand q x T G), e g G, List.map_append, List.map_append, ih]
    congr 1
    split
    · cases g with
      | goal t => by_cases h : o = a <;> simp [MGoal.bind, goalsOf, h, eq]
      | _ => rfl
    · rfl

theorem AStep.past_mono {M : List Clause} {m m' : MA} (s : AStep M m m') :
    ∀ p ∈ m.past, p ∈ m'.past := by
  cases s <;> intro p hp <;> simp [hp]

theorem AReach.past_mono {M : List Clause} {m m' : MA} (r : AReach M m m') :
    ∀ p ∈ m.past, p ∈ m'.past := by
  induction r with
  | init => exact fun _ h => h
  | step _ s ih => exact fun p h => s.past_mono p (ih p h)

theorem OReduce.ne {comp : Bool} {P : List Clause} {F : List Term} {c c' : Config}
    (s : OReduce comp P F c c') : P ≠ [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, eP, _⟩ := s; simp [eP]

/-- One transaction: each goal of `p` follows from the goals of `p` after it, by clauses of `M`. -/
theorem AStep.proves {M : List Clause} (hM : ∀ C ∈ M, C.SO) {m m' : MA}
    (added : ∀ e ∈ m.sub, e.2 ∈ m.past) (so : M ≠ [] → GoalSO (gterms m.goals)) (s : AStep M m m') {θ : Nat → Term} (hθ : Solves θ m'.past) (a : String) :
    ∀ t ∈ goalsOf a m.goals, Proves M ((goalsOf a m'.goals).map (Term.inst θ)) (t.inst θ) := by
  have keep : ∀ {G : List Term} {t : Term}, t ∈ G → Proves M (G.map (Term.inst θ)) (t.inst θ) :=
    fun h => .hyp (List.mem_map.2 ⟨_, h, rfl⟩)
  cases s with
  | start p G₁ G₂ σ past U V N O _ _ =>
    intro t ht
    refine keep ?_
    simp only [goalsOf, List.filterMap_append, List.filterMap_cons, List.mem_append] at ht ⊢
    rcases ht with h | h
    · exact .inl h
    · right; split <;> simp [h]
  | reduce p G₁ G₂ A B σ past new s =>
    have sA : ∀ v, A.occ v ≤ 1 := fun v => by
      have := so s.ne v
      simp only [gterms_append, gterms_cons, occs_append, MGoal.terms, occs] at this; omega
    obtain ⟨new', nl, e, _, _, _, _, _, l⟩ := s.count hM sA
    cases List.append_cancel_left e
    have l := l θ fun q hq => hθ q (List.mem_append_right _ hq)
    intro t ht
    rw [goalsOf_append] at ht
    simp only [goalsOf_append]
    rcases List.mem_append.1 ht with h | h
    · exact keep (List.mem_append_left _ h)
    · by_cases q : p = a
      · subst q
        rw [goalsOf_goals]
        simp only [goalsOf, List.filterMap_cons, ite_true] at h
        rcases List.mem_cons.1 h with rfl | h
        · refine l.trans fun u hu => .hyp ?_
          simp only [List.map_append, List.mem_append]; exact .inr (.inl hu)
        · exact keep (List.mem_append_right _ (List.mem_append_right _ h))
      · simp only [goalsOf, List.filterMap_cons, q, ite_false] at h
        exact keep (List.mem_append_right _ (List.mem_append_right _ h))
  | communicate p q G σ₁ σ₂ past x T _ =>
    have hT : Solves θ [(x, T)] := by
      intro r hr; simp at hr; subst hr; exact hθ _ (added (p, (x, T)) (by simp))
    have eq : ∀ t : Term, (t.bind (put (.r x) T)).inst θ = t.inst θ := fun t => by
      rw [← onR_put]; exact inst_bind hT t
    intro t ht
    simp only [goalsOf_hand a q x T eq G]; exact keep ht
  | coldCall p q G₁ G₂ H₁ H₂ σ past S S' T N R n n' _ e _ _ =>
    intro t ht
    refine keep ?_
    have e := congrArg (goalsOf a) e
    simp only [goalsOf, List.filterMap_append, List.filterMap_cons] at e ht ⊢
    rw [← e]; exact ht
  | input p G₁ G₂ σ past s u x T _ _ _ _ _ =>
    intro t ht
    refine keep ?_
    simpa only [goalsOf, List.filterMap_append, List.filterMap_cons] using ht

/-- Proposition (maGLP Computation is Deduction): the outcome "of a finite acyclic run `r` is the
tuple, for `p ∈ P`, of `(G_p :- G′_p)σ_r⋆`", and "`(G_p :- G′_p)σ_r⋆/?` is a logical consequence of
`M/?`, for every `p ∈ P`."  `m` is the configuration after Start `p`, or any other of the run, and `m'` the
last.  The run need not be acyclic; its assignments have a solution if they are acyclic
(`original_maglp_solution`).
Difference: widening.  Decision 136. -/
theorem original_maglp_deduction {M : List Clause} (hM : ∀ C ∈ M, C.SO) {P : List String}
    {m m' : MA} (r₀ : AReach M (.start P) m) (r : AReach M m m') {θ : Nat → Term}
    (hθ : Solves θ m'.past) (p : String) :
    ∀ t ∈ goalsOf p m.goals, Proves M ((goalsOf p m'.goals).map (Term.inst θ)) (t.inst θ) := by
  have key : AReach M (.start P) m' ∧
      ∀ t ∈ goalsOf p m.goals, Proves M ((goalsOf p m'.goals).map (Term.inst θ)) (t.inst θ) := by
    induction r with
    | init => exact ⟨r₀, fun t ht => .hyp (List.mem_map.2 ⟨t, ht, rfl⟩)⟩
    | step r s ih =>
      obtain ⟨r', h⟩ := ih fun q hq => hθ q (s.past_mono q hq)
      obtain ⟨_, i⟩ := r'.inv hM
      refine ⟨r'.step s, fun t ht => (h t ht).trans fun u hu => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      exact s.proves hM i.added (fun _ v => by have := i.count v; omega) hθ p w hw
  exact key.2

/-- "`r` is acyclic if `σ_r` is": then its assignments have a solution, "a fixed point".
Difference: none.  Decision 136. -/
theorem original_maglp_solution {M : List Clause} (hM : ∀ C ∈ M, C.SO) {P : List String} {m : MA}
    (r : AReach M (.start P) m) (a : AcyclicV m.past) :
    ∃ θ, Solves θ m.past ∧ ∀ n, look m.past n = none → θ n = .var (.w n) := by
  obtain ⟨_, i⟩ := r.inv hM
  exact solution_of_acyclic a i.once

end Grassroots.GLP
