/-
GLP, Section 2.2 (Operational Semantics): Definition (cGLP Transition System), Proposition
(SO Preservation) and Proposition (Monotonicity), with the corrections of
docs/decisions.md, 114 onward.
Source: EShapiro2/GLP-ICLP-2026, commit 23f5421, sections/glp.tex.
-/
import Grassroots.GLP.Terms

namespace Grassroots.GLP

/-- "A clause `A :- B` has head `A` (a unit goal) and body `B` (a goal)."  `guarded` holds of a
ground instantiation of a guarded clause, without its guards.  A Reduce may pass it over, as its
guard may not succeed.
Difference: representation.  Decisions 114 and 139. -/
structure Clause where
  head : Term
  body : List Term
  guarded : Bool := false
  deriving DecidableEq, Repr

/-- "A GLP renaming is an injective substitution … such that for each `X ∈ 𝒱`: `Xρ ∈ 𝒱` and
`X?ρ = (Xρ)?`", as a function of the numbers of the variables. -/
def renV (ρ : Nat → Nat) : Var → Term
  | .w n => .var (.w (ρ n))
  | .r n => .var (.r (ρ n))

def Clause.ren (C : Clause) (ρ : Nat → Nat) : Clause :=
  ⟨C.head.bind (renV ρ), C.body.map (Term.bind (renV ρ)), C.guarded⟩

/-- How many times a variable occurs in the clause. -/
def Clause.occ (C : Clause) (v : Var) : Nat := C.head.occ v + occs v C.body

/-- "A term, goal, or clause satisfies the single-occurrence (SO) invariant if every variable
occurs in it at most once."
Difference: none. -/
def Clause.SO (C : Clause) : Prop := ∀ v, C.occ v ≤ 1

/-- The SO invariant of a goal.
Difference: none. -/
def GoalSO (G : List Term) : Prop := ∀ v, occs v G ≤ 1

/-- "An asynchronous resolvent over `P` is a pair `(G, σ)`", with `σ` its reader assignments.
Difference: representation.  Decision 116. -/
structure Config where
  goals : List Term
  sub : Asg
  deriving DecidableEq, Repr

/-- The clause has no variable in common with the configuration: with its goal, its assigned
readers and the terms assigned to them.
Difference: widening.  Decision 117. -/
def Fresh (C : Clause) (c : Config) : Prop :=
  ∀ v, C.occ v ≠ 0 → doms v.name c.sub = 0 ∧
    occs (.w v.name) c.goals = 0 ∧ occs (.r v.name) c.goals = 0 ∧
    occA (.w v.name) c.sub = 0 ∧ occA (.r v.name) c.sub = 0

/-- The assignments, with the values of the head's writers in place of their readers. -/
def Asg.close (g h : Asg) : Asg := g.map fun p => (p.1, p.2.bind h.onR)

/-- Reduce, corrected.  The first clause that the unit goal matches; the values of the head's
writers are applied once to the body and to the values of the goal's writers; these are added to
the assignments.  There is no fixed point, no restriction and no composition.
Difference: reading.  Decision 118. -/
inductive Reduce (P : List Clause) : Config → Config → Prop where
  | mk (G₁ G₂ : List Term) (A : Term) (σ : Asg) (P₁ P₂ : List Clause) (C : Clause)
      (ρ : Nat → Nat) (m : MGU) :
      P = P₁ ++ C :: P₂ →
      (∀ C' ∈ P₁, C'.guarded = false → ∀ ρ', tmatch A (C'.ren ρ').head = none) →
      (∀ i j, ρ i = ρ j → i = j) →
      Fresh (C.ren ρ) ⟨G₁ ++ A :: G₂, σ⟩ →
      tmatch A (C.ren ρ).head = some m →
      Reduce P ⟨G₁ ++ A :: G₂, σ⟩
        ⟨G₁ ++ ((C.ren ρ).body.map (Term.bind m.head.onR) ++ G₂), σ ++ m.goal.close m.head⟩

/-- "Communicate: `{X? := T} ∈ σ`, `X? ∈ G`, `G′ = G{X? := T}`, and `σ′ = σ`."
Difference: none. -/
inductive Communicate : Config → Config → Prop where
  | mk (G : List Term) (σ : Asg) (n : Nat) (T : Term) :
      (n, T) ∈ σ → occs (.r n) G ≠ 0 →
      Communicate ⟨G, σ⟩ ⟨G.map (Term.bind (Asg.onR [(n, T)])), σ⟩

/-- The configurations of the runs from `c₀`. -/
inductive Reach (P : List Clause) (c₀ : Config) : Config → Prop where
  | init : Reach P c₀ c₀
  | reduce {c c'} : Reach P c₀ c → Reduce P c c' → Reach P c₀ c'
  | communicate {c c'} : Reach P c₀ c → Communicate c c' → Reach P c₀ c'

/-! ### Renaming -/

theorem occ_ren {ρ : Nat → Nat} (inj : ∀ i j, ρ i = ρ j → i = j) (t : Term) :
    (∀ n, (t.bind (renV ρ)).occ (.w (ρ n)) = t.occ (.w n)) ∧
    (∀ n, (t.bind (renV ρ)).occ (.r (ρ n)) = t.occ (.r n)) := by
  induction t with
  | var v =>
    constructor <;> intro n <;> cases v <;> rename_i k <;>
      by_cases h : k = n <;> simp [Term.bind, renV, Term.occ, h]
    all_goals exact fun e => h (inj _ _ e)
  | nil => simp [Term.bind, Term.occ]
  | fn f a ih => simpa [Term.bind, Term.occ] using ih
  | pair t u i₁ i₂ => simp [Term.bind, Term.occ, i₁, i₂]

theorem occ_ren_out {ρ : Nat → Nat} (v : Var) (h : ∀ n, ρ n ≠ v.name) (t : Term) :
    (t.bind (renV ρ)).occ v = 0 := by
  induction t with
  | var u =>
    cases u <;> cases v <;> simp [Term.bind, renV, Term.occ, Var.name] at h ⊢ <;> exact h _
  | nil => rfl
  | fn f a ih => simpa [Term.bind, Term.occ] using ih
  | pair t u i₁ i₂ => simp [Term.bind, Term.occ, i₁, i₂]

theorem Clause.SO.ren {C : Clause} (h : C.SO) {ρ : Nat → Nat} (inj : ∀ i j, ρ i = ρ j → i = j) :
    (C.ren ρ).SO := by
  have hb : ∀ (B : List Term) (n : Nat),
      occs (.w (ρ n)) (B.map (Term.bind (renV ρ))) = occs (.w n) B ∧
      occs (.r (ρ n)) (B.map (Term.bind (renV ρ))) = occs (.r n) B := by
    intro B n
    induction B with
    | nil => simp [occs]
    | cons t B ih => simp [occs, ih, (occ_ren inj t).1, (occ_ren inj t).2]
  intro v
  by_cases e : ∃ n, ρ n = v.name
  · obtain ⟨n, e⟩ := e
    cases v with
    | w k =>
      simp only [Var.name] at e; subst e
      simpa [Clause.occ, Clause.ren, (occ_ren inj _).1, hb] using h (.w n)
    | r k =>
      simp only [Var.name] at e; subst e
      simpa [Clause.occ, Clause.ren, (occ_ren inj _).2, hb] using h (.r n)
  · have e' : ∀ n, ρ n ≠ v.name := fun n hn => e ⟨n, hn⟩
    have hb' : ∀ B : List Term, occs v (B.map (Term.bind (renV ρ))) = 0 := by
      intro B
      induction B with
      | nil => rfl
      | cons t B ih => simp [occs, ih, occ_ren_out v e']
    simp [Clause.occ, Clause.ren, occ_ren_out v e', hb']

/-! ### SO Preservation -/

theorem occs_map (v : Var) (s : Asg) (B : List Term) :
    occs v (B.map (Term.bind s.onR)) ≤ occs v B + cross v (fun n => occs (.r n) B) s := by
  induction B with
  | nil => simp [occs]
  | cons t B ih =>
    have := occ_bind_onR v s t
    simp only [List.map, occs, cross_add]; omega

theorem occA_close (v : Var) (s g : Asg) :
    occA v (g.close s) ≤ occA v g + cross v (fun n => occA (.r n) g) s := by
  induction g with
  | nil => simp [Asg.close, occA]
  | cons p g ih =>
    obtain ⟨n, t⟩ := p
    have := occ_bind_onR v s t
    simp only [Asg.close, List.map, occA, cross_add] at ih ⊢; omega

theorem doms_close (n : Nat) (s g : Asg) : doms n (g.close s) = doms n g := by
  induction g with
  | nil => rfl
  | cons p g ih => obtain ⟨m, t⟩ := p; simp only [Asg.close, List.map, doms] at ih ⊢; omega

theorem NotWriter.bind {s : Asg} (hs : ∀ p ∈ s, p.2.NotWriter) {t : Term} (ht : t.NotWriter) :
    (t.bind s.onR).NotWriter := by
  cases t with
  | var v =>
    cases v with
    | w n => exact ht
    | r n =>
      simp only [Term.bind, Asg.onR]
      cases e : look s n with
      | none => trivial
      | some T => exact hs _ (look_mem e)
  | _ => trivial

/-- The invariant of a run.  The assignments are in two parts, those whose reader is yet to be
replaced and the others.  Each variable occurs at most once in the goal and in the terms of the
first part, taken together; no reader of the second part occurs there, and no assigned writer. -/
structure InvL (c : Config) (live : Asg) : Prop where
  parts : ∃ dead : Asg, (∀ p, p ∈ c.sub ↔ p ∈ live ∨ p ∈ dead) ∧
    (∀ v, occA v live ≤ occA v c.sub) ∧
    (∀ v, occs v c.goals + occA v live ≤ 1) ∧
    (∀ p ∈ dead, occs (.r p.1) c.goals + occA (.r p.1) live = 0) ∧
    (∀ n, doms n c.sub ≠ 0 → occs (.w n) c.goals + occA (.w n) live = 0)
  once : ∀ n, doms n c.sub ≤ 1
  nonwriter : ∀ p ∈ c.sub, p.2.NotWriter

/-- The invariant, for some first part. -/
def Inv (c : Config) : Prop := ∃ live, InvL c live

theorem Inv.init {G : List Term} (h : GoalSO G) : Inv ⟨G, []⟩ :=
  ⟨[], ⟨[], by simp, by simp, fun v => by simpa [occA] using h v,
    by simp, by simp [doms]⟩,
    by simp [doms], by simp⟩

/-- An assignment whose reader occurs in the goal is of the first part. -/
theorem InvL.mem_live {G : List Term} {σ live : Asg} {n : Nat} {T : Term} (i : InvL ⟨G, σ⟩ live)
    (hT : (n, T) ∈ σ) (hn : occs (.r n) G ≠ 0) : (n, T) ∈ live := by
  obtain ⟨⟨dead, hp, _, _, h2, _⟩, _, _⟩ := i
  rcases (hp _).1 hT with h | h
  · exact h
  · have := h2 _ h; simp only at this; omega

/-- Communicate takes its assignment out of the first part. -/
theorem InvL.communicate_at {G : List Term} {σ l₁ l₂ : Asg} {n : Nat} {T : Term}
    (hn : occs (.r n) G ≠ 0) (i : InvL ⟨G, σ⟩ (l₁ ++ (n, T) :: l₂)) :
    InvL ⟨G.map (Term.bind (Asg.onR [(n, T)])), σ⟩ (l₁ ++ l₂) := by
  obtain ⟨⟨dead, hp, hsub, h1, h2, h3⟩, ho, hw⟩ := i
  simp only at *
  have cr : ∀ v, cross v (fun k => occs (.r k) G) [(n, T)] ≤ T.occ v := by
    intro v
    have a := h1 (.r n)
    have : occs (.r n) G * T.occ v ≤ 1 * T.occ v := Nat.mul_le_mul_right _ (by omega)
    simp only [cross]; omega
  have oG : ∀ v, occs v (G.map (Term.bind (Asg.onR [(n, T)]))) ≤ occs v G + T.occ v := by
    intro v; have := occs_map v [(n, T)] G; have := cr v; omega
  have rn : occs (.r n) (G.map (Term.bind (Asg.onR [(n, T)]))) = 0 := by
    have a := h1 (.r n)
    simp only [occA_append, occA] at a
    have z : T.occ (.r n) = 0 := by omega
    have : ∀ B : List Term, occs (.r n) (B.map (Term.bind (Asg.onR [(n, T)]))) = 0 := by
      intro B
      induction B with
      | nil => rfl
      | cons t B ih =>
        have := occ_bind_onR_self [(n, T)] n (by simp [look]) t
        simp only [cross, z] at this
        simp only [List.map, occs, ih]; omega
    exact this G
  refine ⟨⟨(n, T) :: dead, ?_, ?_, ?_, ?_, ?_⟩, ho, hw⟩
  · intro p; rw [hp p]; simp only [List.mem_append, List.mem_cons]; grind
  · intro v; have := hsub v; simp only [occA_append, occA] at this ⊢; omega
  · intro v; have := h1 v; have := oG v; simp only [occA_append, occA] at *; omega
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | h
    · have a := h1 (.r n); simp only [occA_append, occA] at a ⊢; rw [rn]; omega
    · have := h2 _ h; have := oG (.r p.1); simp only [occA_append, occA] at *; omega
  · intro k hk; have := h3 k hk; have := oG (.w k); simp only [occA_append, occA] at *; omega

theorem InvL.communicate {c c' : Config} {live : Asg} (i : InvL c live) (s : Communicate c c') :
    ∃ live', InvL c' live' ∧ live.length = live'.length + 1 := by
  obtain ⟨G, σ, n, T, hT, hn⟩ := s
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (i.mem_live hT hn)
  exact ⟨l₁ ++ l₂, i.communicate_at hn, by simp; omega⟩

theorem Inv.communicate {c c' : Config} (i : Inv c) (s : Communicate c c') : Inv c' := by
  obtain ⟨_, i⟩ := i; obtain ⟨l, i, _⟩ := i.communicate s; exact ⟨l, i⟩

/-- Reduce adds its assignments to the first part. -/
theorem InvL.reduce {P : List Clause} (hP : ∀ C ∈ P, C.SO) {c c' : Config} {live : Asg}
    (i : InvL c live) (s : Reduce P c c') :
    ∃ new, c'.sub = c.sub ++ new ∧ InvL c' (live ++ new) := by
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, eP, _, inj, fr, hm⟩ := s
  have so : (C.ren ρ).SO := (hP C (by simp [eP])).ren inj
  generalize C.ren ρ = C at so fr hm ⊢
  obtain ⟨⟨dead, hp, hsub, h1, h2, h3⟩, ho, hw⟩ := i
  have M := Match.of_tmatch hm
  generalize m.goal = g at M ⊢
  generalize m.head = h at M ⊢
  clear hm
  simp only [occs_append, occs] at *
  -- the variables of the new goals and of the new terms are of the clause or of `A`
  have key : ∀ v, occs v (C.body.map (Term.bind h.onR)) + occA v (g.close h) ≤
      C.occ v + occA v h := by
    intro v
    have a₁ := occs_map v h C.body
    have a₂ := occA_close v h g
    have a₃ := (M.occ_le v).2
    have a₄ := cross_le v (fun n => occs (.r n) C.body + occA (.r n) g) h (by
      intro p _
      have a := so (.r p.1); have b := (M.occ_le (.r p.1)).2
      simp only [Clause.occ] at a; omega)
    rw [cross_add] at a₄
    simp only [Clause.occ]; omega
  have key' : ∀ v, occs v (C.body.map (Term.bind h.onR)) + occA v (g.close h) ≤
      C.occ v + A.occ v := fun v => by have := key v; have := (M.occ_le v).1; omega
  -- a variable of the clause is not of the configuration
  have fresh : ∀ v, C.occ v ≠ 0 → doms v.name σ = 0 ∧
      occs v G₁ + (A.occ v + occs v G₂) = 0 ∧ occA v σ = 0 := by
    intro v hv
    have := fr v hv
    simp only [occs_append, occs] at this
    cases v <;> simp only [Var.name] at this ⊢ <;> omega
  have domg : ∀ n, doms n g ≠ 0 → A.occ (.w n) = 1 ∧ doms n g = 1 ∧ occA (.w n) h = 0 := by
    intro n hn
    have a := M.dom_le n; have := h1 (.w n); omega
  refine ⟨g.close h, rfl, ⟨dead, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p; simp only [List.mem_append, hp p]; grind
  · intro v; have := hsub v; simp only [occA_append]; omega
  · intro v
    have k := key' v; have a := h1 v; have s := so v; have l := hsub v
    simp only [occs_append, occA_append]
    by_cases hv : C.occ v = 0
    · omega
    · have := fresh v hv; omega
  · intro p hp'
    have k := key' (.r p.1); have a := h2 p hp'
    have hd := doms_pos ((hp p).2 (.inr hp'))
    simp only [occs_append, occA_append]
    by_cases hv : C.occ (.r p.1) = 0
    · omega
    · have := (fresh _ hv).1; simp only [Var.name] at this; omega
  · intro n hn
    simp only [doms_append, doms_close] at hn
    simp only [occs_append, occA_append]
    by_cases hσ : doms n σ = 0
    · have a := domg n (by omega)
      have k := key (.w n); have b := h1 (.w n)
      by_cases hv : C.occ (.w n) = 0
      · omega
      · have := fresh _ hv; omega
    · have a := h3 n hσ; have k := key' (.w n)
      by_cases hv : C.occ (.w n) = 0
      · omega
      · have := (fresh _ hv).1; simp only [Var.name] at this; omega
  · intro n
    simp only [doms_append, doms_close]
    by_cases hσ : doms n σ = 0
    · have a := M.dom_le n; have b := h1 (.w n); omega
    · have a := M.dom_le n; have b := h3 n hσ; have := ho n; omega
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with hp | hp
    · exact hw p hp
    · simp only [Asg.close, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact NotWriter.bind M.notWriter.2 (M.notWriter.1 q hq)

theorem Inv.reduce {P : List Clause} (hP : ∀ C ∈ P, C.SO) {c c' : Config} (i : Inv c)
    (s : Reduce P c c') : Inv c' := by
  obtain ⟨_, i⟩ := i; obtain ⟨_, _, i⟩ := i.reduce hP s; exact ⟨_, i⟩

theorem Inv.reach {P : List Clause} (hP : ∀ C ∈ P, C.SO) {G₀ : List Term} (h₀ : GoalSO G₀)
    {c : Config} (r : Reach P ⟨G₀, []⟩ c) : Inv c := by
  induction r with
  | init => exact .init h₀
  | reduce _ s ih => exact ih.reduce hP s
  | communicate _ s ih => exact ih.communicate s

/-- Proposition (SO Preservation): "If the initial goal `G₀` satisfies SO, then every goal in a
proper cGLP run satisfies SO."  The clauses need SO, and not that a variable occurs exactly if its
pair does; the reductions need not be acyclic.
Difference: widening.  Decision 117. -/
theorem so_preservation {P : List Clause} (hP : ∀ C ∈ P, C.SO) {G₀ : List Term}
    (h₀ : GoalSO G₀) {c : Config} (r : Reach P ⟨G₀, []⟩ c) : GoalSO c.goals := by
  obtain ⟨live, ⟨dead, _, _, h, _, _⟩, _, _⟩ := Inv.reach hP h₀ r
  intro v; have := h v; omega

/-- The readers of a configuration are assigned at most once each, and no term is a writer: `σ` is
a readers substitution. -/
theorem sub_functional {P : List Clause} (hP : ∀ C ∈ P, C.SO) {G₀ : List Term}
    (h₀ : GoalSO G₀) {c : Config} (r : Reach P ⟨G₀, []⟩ c) :
    (∀ n, doms n c.sub ≤ 1) ∧ ∀ p ∈ c.sub, p.2.NotWriter :=
  let ⟨_, i⟩ := Inv.reach hP h₀ r
  ⟨i.once, i.nonwriter⟩

/-! ### Monotonicity -/

/-- A term that matches a head matches it after a reader takes a term that is not a writer. -/
theorem Match.instantiate {A H : Term} {g h : Asg} (M : Match A H g h) {s : Asg}
    (hs : ∀ p ∈ s, p.2.NotWriter) : ∃ g' h', Match (A.bind s.onR) H g' h' := by
  induction M with
  | gw x t ht => exact ⟨_, _, .gw x t ht⟩
  | hw y t ht => exact ⟨_, _, .hw y _ (NotWriter.bind hs ht)⟩
  | nil => exact ⟨_, _, .nil⟩
  | fn f _ ih => obtain ⟨_, _, m⟩ := ih; exact ⟨_, _, .fn f m⟩
  | pair _ _ i₁ i₂ =>
    obtain ⟨_, _, m₁⟩ := i₁; obtain ⟨_, _, m₂⟩ := i₂; exact ⟨_, _, .pair m₁ m₂⟩

/-- Proposition (Monotonicity), of term matching: "if unit goal `A` can reduce with clause `C` at
step `i`, then either an instance of `A` has been reduced by step `j > i`, or an instance of `A`
can still reduce with `C` at step `j`", with "can reduce with `C`" read as "matches the head of
`C`".  Here for one step; the transition Reduce itself is not monotone
(`Faults.lean`, `monotonicity_fails` and `first_clause_changes`).
Difference: reading.  Decision 119. -/
theorem matching_monotone {P : List Clause} {c c' : Config}
    (hw : ∀ p ∈ c.sub, p.2.NotWriter) (s : Reduce P c c' ∨ Communicate c c') {H : Term}
    {i : Nat} {A : Term} (hA : c.goals[i]? = some A) (m : tmatch A H ≠ none) :
    (∃ G₁ G₂, c.goals = G₁ ++ A :: G₂ ∧ G₁.length = i ∧ Reduce P c c') ∨
    ∃ A' ∈ c'.goals, (A' = A ∨ ∃ p ∈ c.sub, A' = A.bind (Asg.onR [p])) ∧ tmatch A' H ≠ none := by
  rcases s with s | s
  · have s' := s
    obtain ⟨G₁, G₂, B, σ, P₁, P₂, C, ρ, m', eP, hf, inj, fr, hm⟩ := s
    simp only at *
    by_cases e : i = G₁.length
    · subst e
      left
      have : B = A := by simpa using hA
      subst this
      exact ⟨G₁, G₂, rfl, rfl, s'⟩
    · right
      refine ⟨A, ?_, .inl rfl, m⟩
      rcases Nat.lt_or_ge i G₁.length with l | l
      · rw [List.getElem?_append_left l] at hA
        simp [List.mem_of_getElem? hA]
      · rw [List.getElem?_append_right l] at hA
        obtain ⟨k, hk⟩ : ∃ k, i - G₁.length = k + 1 := ⟨i - G₁.length - 1, by omega⟩
        rw [hk] at hA
        simp only [List.getElem?_cons_succ] at hA
        simp [List.mem_of_getElem? hA]
  · right
    obtain ⟨G, σ, n, T, hT, hn⟩ := s
    refine ⟨A.bind (Asg.onR [(n, T)]), List.mem_map.2 ⟨A, List.mem_of_getElem? hA, rfl⟩,
      .inr ⟨_, hT, rfl⟩, ?_⟩
    cases e : tmatch A H with
    | none => exact absurd e m
    | some m' =>
      obtain ⟨_, _, M⟩ := (Match.of_tmatch e).instantiate (s := [(n, T)])
        (by simpa using hw _ hT)
      simp [M.to_tmatch]

end Grassroots.GLP
