/-
GLP, Section 2.4: Proposition (cGLP Computation is Deduction) of guarded clauses, with the guards in
the clauses.  Each guard that succeeds in the run is a unit clause of the logic program.  The defined
guards assign writers, as in Definition (GLP Reduction of a Guarded Clause).
Source: EShapiro2/GLP-ICLP-2026, branch revision, commit 9b2cef0, sections/glp.tex, with the sentence
that GLP #24 proposed by mail on 2026-12-31, 07:33 UTC.
-/
import Grassroots.GLP.GuardsFaults

namespace Grassroots.GLP

/-- Definition (Guarded Clause), `H :- G | B`: the head, the guards of `G` that are not defined,
the defined guards `D`, and the body.
Difference: none.  Decision 141. -/
structure FClause where
  head : Term
  tests : List Term
  defs : List Term
  body : List Term

/-- "The guard separator `|` is interpreted logically as a conjunction." -/
def FClause.lp (C : FClause) : Clause := ⟨C.head, C.tests ++ (C.defs ++ C.body), true⟩

/-- A unit clause. -/
def fact (t : Term) : Clause := ⟨t, [], true⟩

/-- The term matching of a defined guard: the guard as it is in the clause, the head of its unit
clause, the renaming of the unit clause, and the writer mgu. -/
structure DMatch where
  guard : Term
  unit : Term
  ren : Nat → Nat
  mgu : MGU

/-- The assignments of the defined guards, `τ̂`. -/
def tauHat : List DMatch → Asg
  | [] => []
  | x :: xs => (x.mgu.goal ++ x.mgu.head) ++ tauHat xs

/-- The restriction of the assignments to the readers of the writers of `A`, each with its fixed
point `(σ̂?)⋆` of `k` applications. -/
def restrict (A : Term) (s : Asg) (k : Nat) : Asg :=
  (s.filter fun p => decide (A.occ (.w p.1) ≠ 0)).map fun p => (p.1, p.2.binds s.full k)

/-- Reduce with the result of Definition (GLP Reduction of a Guarded Clause), `(B, σ̂ ∪ τ̂)`: "`A` and
`H` have a writer mgu `σ̂` and `G(σ̂?)⋆` succeeds with `τ̂`, the union of the writer mgus of the term
matchings of its defined guards, each with its unit clause renamed apart".  `ok c g` is that the guard
`g` succeeds at the configuration `c`.  The last argument is the list of the guards that succeed.
Difference: widening, any clause and not the first one; that `σ̂ ∪ τ̂` has one assignment for each
writer is a condition.  Decision 141. -/
inductive FReduce (ok : Config → Term → Prop) (P : List FClause) :
    Config → Config → List Term → Prop where
  | mk (G₁ G₂ : List Term) (A : Term) (σ : Asg) (C : FClause) (ρ : Nat → Nat) (m : MGU)
      (xs : List DMatch) (s₁ s : Asg) (j k : Nat) :
      C ∈ P →
      (∀ a b, ρ a = ρ b → a = b) →
      Fresh (C.lp.ren ρ) ⟨G₁ ++ A :: G₂, σ⟩ →
      tmatch A (C.head.bind (renV ρ)) = some m →
      s₁ = m.goal ++ m.head →
      -- the guards that are not defined
      (∀ g ∈ C.tests, Done s₁ ((g.bind (renV ρ)).binds s₁.full j)) →
      (∀ g ∈ C.tests, ok ⟨G₁ ++ A :: G₂, σ⟩ ((g.bind (renV ρ)).binds s₁.full j)) →
      -- the defined guards
      C.defs = xs.map DMatch.guard →
      (∀ x ∈ xs, ⟨x.unit, [], [], []⟩ ∈ P ∧ (∀ a b, x.ren a = x.ren b → a = b) ∧
        Fresh ((fact x.unit).ren x.ren) ⟨G₁ ++ A :: G₂, σ⟩ ∧
        Done s₁ ((x.guard.bind (renV ρ)).binds s₁.full j) ∧
        tmatch ((x.guard.bind (renV ρ)).binds s₁.full j) (x.unit.bind (renV x.ren)) =
          some x.mgu) →
      -- the union
      s = s₁ ++ tauHat xs →
      (∀ n, doms n s ≤ 1) →
      AcyclicV s →
      (∀ B ∈ C.body, Done s ((B.bind (renV ρ)).binds s.full k)) →
      (∀ p ∈ s, Done s (p.2.binds s.full k)) →
      AcyclicV (σ ++ restrict A s k) →
      FReduce ok P ⟨G₁ ++ A :: G₂, σ⟩
        ⟨G₁ ++ (C.body.map (fun B => (B.bind (renV ρ)).binds s.full k) ++ G₂),
          σ ++ restrict A s k⟩
        (C.tests.map fun g => (g.bind (renV ρ)).binds s₁.full j)

/-- The configurations of the runs from `(G₀, ∅)`, each with the guards that succeed in the run. -/
inductive FReachG (ok : Config → Term → Prop) (P : List FClause) (G₀ : List Term) :
    Config → List Term → Prop where
  | init : FReachG ok P G₀ ⟨G₀, []⟩ []
  | reduce {c c' L L'} : FReachG ok P G₀ c L → FReduce ok P c c' L' → FReachG ok P G₀ c' (L ++ L')
  | communicate {c c' L} : FReachG ok P G₀ c L → Communicate c c' → FReachG ok P G₀ c' L

/-- `P/?` with each guard that succeeds in the run as a unit clause. -/
def withFacts (P : List FClause) (L : List Term) : List Clause := P.map FClause.lp ++ L.map fact

/-! ### The proof -/

/-- A solution of the assignments gives a term and the term with the values the same instance. -/
theorem inst_binds_of_solves {s : Asg} {θ : Nat → Term} (h : Solves θ s) (k : Nat) (t : Term) :
    (t.binds s.full k).inst θ = t.inst θ := by
  have one : ∀ t : Term, (t.bind s.full).inst θ = t.inst θ := by
    intro t
    induction t with
    | var v =>
      simp only [Term.bind, Asg.full, Term.inst]
      cases e : look s v.name with
      | none => rfl
      | some T => exact (h _ (look_mem e)).symm
    | nil => rfl
    | fn f a ih => simp only [Term.bind, Term.inst] at ih ⊢; rw [ih]
    | pair t u i₁ i₂ => simp only [Term.bind, Term.inst] at i₁ i₂ ⊢; rw [i₁, i₂]
  induction k with
  | zero => rfl
  | succ k ih => show ((t.binds s.full k).bind s.full).inst θ = _; rw [one, ih]

/-- A variable of a term with values is of the term or of a value. -/
theorem occ_binds {s : Asg} (v : Var) (k : Nat) (t : Term) (h : (t.binds s.full k).occ v ≠ 0) :
    t.occ v ≠ 0 ∨ occA v s ≠ 0 := by
  have one : ∀ t : Term, (t.bind s.full).occ v ≠ 0 → t.occ v ≠ 0 ∨ occA v s ≠ 0 := by
    intro t
    induction t with
    | var u =>
      intro h
      simp only [Term.bind, Asg.full] at h
      cases e : look s u.name with
      | none => rw [e] at h; exact .inl h
      | some T => rw [e] at h; exact .inr (occA_pos (look_mem e) h)
    | nil => intro h; exact .inl h
    | fn f a ih => exact ih
    | pair t u i₁ i₂ =>
      intro h
      simp only [Term.bind, Term.occ] at h ⊢
      by_cases e : (t.bind s.full).occ v = 0
      · rcases i₂ (by omega) with q | q
        · left; omega
        · exact .inr q
      · rcases i₁ e with q | q
        · left; omega
        · exact .inr q
  induction k with
  | zero => exact .inl h
  | succ k ih =>
    rcases one _ h with q | q
    · exact ih q
    · exact .inr q

theorem mem_tauHat {p : Nat × Term} : ∀ {xs : List DMatch}, p ∈ tauHat xs ↔
    ∃ x ∈ xs, p ∈ x.mgu.goal ++ x.mgu.head
  | [] => by simp [tauHat]
  | x :: xs => by
    simp only [tauHat, List.mem_append, mem_tauHat (xs := xs), List.mem_cons]
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      · exact ⟨x, .inl rfl, h⟩
      · exact ⟨y, .inr hy, h⟩
    · rintro ⟨y, rfl | hy, h⟩
      · exact .inl h
      · exact .inr ⟨y, hy, h⟩

theorem occs_ne {v : Var} {t : Term} {B : List Term} (h : t ∈ B) (o : t.occ v ≠ 0) :
    occs v B ≠ 0 := fun e => o (occs_mem h e)

/-- "So `(A :- Bμ)κ = (H :- B)μκ`", with a guarded clause: "`Gμκ/?` consists of instances of unit
clauses of `P/?`".
Difference: none but those of `FReduce`.  Decision 141. -/
theorem FReduce.proves {ok : Config → Term → Prop} {P : List FClause} {c c' : Config}
    {L : List Term} (r : FReduce ok P c c' L) {θ : Nat → Term} (hθ : Solves θ c'.sub) :
    Solves θ c.sub ∧
    ∀ t ∈ c.goals, Proves (withFacts P L) (c'.goals.map (Term.inst θ)) (t.inst θ) := by
  obtain ⟨G₁, G₂, A, σ, C, ρ, m, xs, s₁, s, j, k, hC, inj, fr, hm, e₁, _, _, eD, hx, es, once, ac,
    dB, dv, _⟩ := r
  refine ⟨fun p hp => hθ p (List.mem_append_left _ hp), ?_⟩
  have hτ : Solves θ (restrict A s k) := fun p hp => hθ p (List.mem_append_right _ hp)
  have M := Match.of_tmatch hm
  obtain ⟨K, dK⟩ := fixed_point_of_acyclic ac
  -- a variable of the renamed clause does not occur in `A`
  have fA : ∀ v, (C.lp.ren ρ).occ v ≠ 0 → A.occ (.r v.name) = 0 := by
    intro v hv; have := fr v hv; simp only [occs_append, occs] at this; omega
  have cl : ∀ t ∈ C.tests ++ (C.defs ++ C.body), ∀ v, (t.bind (renV ρ)).occ v ≠ 0 →
      (C.lp.ren ρ).occ v ≠ 0 := by
    intro t ht v hv
    have := occs_ne (B := (C.lp.ren ρ).body) (List.mem_map.2 ⟨t, ht, rfl⟩) hv
    simp only [Clause.occ]; omega
  have hd : ∀ v, (C.head.bind (renV ρ)).occ v ≠ 0 → (C.lp.ren ρ).occ v ≠ 0 := by
    intro v hv; simp only [Clause.occ, Clause.ren, FClause.lp]; omega
  -- a writer that has a value and whose reader occurs in `A` is a writer of `A`
  have own : ∀ n T, (n, T) ∈ s → A.occ (.r n) ≠ 0 → A.occ (.w n) ≠ 0 := by
    intro n T hp ha
    apply Classical.byContradiction; intro hw
    rw [es, e₁] at hp
    have a := M.dom_le n
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · have := doms_pos hp; omega
      · have := doms_pos hp; exact ha (fA (.w n) (hd _ (by omega)))
    · obtain ⟨x, hx', hp⟩ := mem_tauHat.1 hp
      obtain ⟨_, _, fu, _, hu⟩ := hx x hx'
      have b := (Match.of_tmatch hu).dom_le n
      rcases List.mem_append.1 hp with hp | hp
      · have := doms_pos hp
        have h : ((x.guard.bind (renV ρ)).binds s₁.full j).occ (.w n) ≠ 0 := by omega
        rcases occ_binds (.w n) j _ h with q | q
        · exact ha (fA (.w n) (cl x.guard (by
            rw [eD]; simp only [List.mem_append]
            exact .inr (.inl (List.mem_map.2 ⟨x, hx', rfl⟩))) _ q))
        · rw [e₁, occA_append] at q
          have o := M.occ_le (.w n)
          exact ha (fA (.w n) (hd _ (by omega)))
      · have := doms_pos hp
        have := fu (.w n) (by simp only [Clause.occ, Clause.ren, fact]; omega)
        simp only [Var.name, occs_append, occs] at this; omega
  -- the substitution `μκ/?`
  let θ' : Nat → Term := fun n => ((Term.var (.w n)).binds s.full K).inst θ
  have step : ∀ p ∈ s, θ' p.1 = (p.2.binds s.full K).inst θ := by
    intro p hp
    have e : look s p.1 = some p.2 := look_of_mem hp (once _)
    have : (Term.var (.w p.1)).binds s.full (K + 1) = p.2.binds s.full K := by
      rw [Term.binds_succ]; simp only [Term.bind, Asg.full, Var.name, e, Option.getD]
    have q : (Term.var (.w p.1)).binds s.full K = p.2.binds s.full K := by
      rw [← this]; exact (dK _).unique (this ▸ dK p.2)
    show Term.inst θ _ = _; rw [q]
  have sol : Solves θ' s := fun p hp => (step p hp).trans (inst_binds dK p.2).symm
  have sol₁ : Solves θ' s₁ := fun p hp => sol p (es ▸ List.mem_append_left _ hp)
  have eA : A.inst θ' = A.inst θ := by
    refine inst_congr fun v hv => ?_
    cases e : look s v.name with
    | none =>
      have : Done s (.var (.w v.name)) := by
        intro u hu; simp only [Term.occ] at hu
        split at hu
        · rename_i q; subst q; exact e
        · exact absurd rfl hu
      show Term.inst θ _ = _; rw [this.binds]; rfl
    | some u =>
      have hp := look_mem e
      have w : A.occ (.w v.name) ≠ 0 := by
        cases v with
        | w n => exact hv
        | r n => exact own n u hp hv
      have := hτ _ (List.mem_map.2 ⟨(v.name, u), List.mem_filter.2 ⟨hp, by simpa using w⟩, rfl⟩)
      rw [step _ hp, show θ v.name = _ from this, (dv _ hp).unique (dK u)]
  have eq := M.inst_eq (θ := θ') (fun p hp => sol₁ p (e₁ ▸ List.mem_append_left _ hp))
    (fun p hp => sol₁ p (e₁ ▸ List.mem_append_right _ hp))
  intro t ht
  simp only [List.mem_append, List.mem_cons] at ht
  rcases ht with ht | rfl | ht
  · exact .hyp (List.mem_map.2 ⟨t, by simp [ht], rfl⟩)
  rotate_left
  · exact .hyp (List.mem_map.2 ⟨t, by simp [ht], rfl⟩)
  rw [← eA, eq, inst_ren]
  refine .clause C.lp _ (List.mem_append_left _ (List.mem_map.2 ⟨C, hC, rfl⟩)) fun B hB => ?_
  rw [← inst_ren (θ := θ')]
  simp only [FClause.lp, List.mem_append] at hB
  rcases hB with hB | hB | hB
  · -- a guard that is not defined is an instance of its unit clause
    rw [← inst_binds_of_solves sol₁ j]
    refine .clause (fact _) θ' (List.mem_append_right _ (List.mem_map.2
      ⟨_, List.mem_map.2 ⟨B, hB, rfl⟩, rfl⟩)) (by simp [fact])
  · -- a defined guard is an instance of its unit clause
    rw [eD] at hB
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hB
    obtain ⟨hU, _, _, _, hu⟩ := hx x hx'
    have sx : ∀ p ∈ x.mgu.goal ++ x.mgu.head, θ' p.1 = p.2.inst θ' := fun p hp =>
      sol p (es ▸ List.mem_append_right _ (mem_tauHat.2 ⟨x, hx', hp⟩))
    rw [← inst_binds_of_solves sol₁ j, (Match.of_tmatch hu).inst_eq (θ := θ')
      (fun p hp => sx p (List.mem_append_left _ hp))
      (fun p hp => sx p (List.mem_append_right _ hp)), inst_ren]
    exact .clause (FClause.lp ⟨x.unit, [], [], []⟩) _
      (List.mem_append_left _ (List.mem_map.2 ⟨_, hU, rfl⟩)) (by simp [FClause.lp])
  · rw [show (B.bind (renV ρ)).inst θ' = _ from inst_binds dK _, (dK _).unique (dB _ hB)]
    exact .hyp (List.mem_map.2 ⟨_, by
      simp only [List.mem_append]; exact .inr (.inl (List.mem_map.2 ⟨B, hB, rfl⟩)), rfl⟩)

/-- "Propositions (cGLP Computation is Deduction) and (maGLP Computation is Deduction) hold for
guarded clauses if the program also has a unit clause for each guard that succeeds in the run", for
cGLP: the outcome is a logical consequence of the clauses with their guards, the unit clauses of the
defined guards, and the guards that succeed in the run.  No condition of SO or SRSW is assumed.
Difference: widening.  Decisions 128 and 141. -/
theorem deduction_with_guards {ok : Config → Term → Prop} {P : List FClause} {G₀ : List Term}
    {c : Config} {L : List Term} (r : FReachG ok P G₀ c L) {θ : Nat → Term}
    (hθ : Solves θ c.sub) :
    ∀ t ∈ G₀, Proves (withFacts P L) (c.goals.map (Term.inst θ)) (t.inst θ) := by
  have up : ∀ {L L' : List Term}, (∀ t ∈ L, t ∈ L') → ∀ C ∈ withFacts P L, C ∈ withFacts P L' := by
    intro L L' h C hC
    rcases List.mem_append.1 hC with hC | hC
    · exact List.mem_append_left _ hC
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hC
      exact List.mem_append_right _ (List.mem_map.2 ⟨t, h t ht, rfl⟩)
  induction r with
  | init => intro t ht; exact .hyp (List.mem_map.2 ⟨t, ht, rfl⟩)
  | reduce _ s ih =>
    intro t ht
    obtain ⟨a, b⟩ := s.proves hθ
    refine ((ih a t ht).mono (up fun t h => List.mem_append_left _ h)).trans fun u hu => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    exact (b w hw).mono (up fun t h => List.mem_append_right _ h)
  | communicate _ s ih =>
    obtain ⟨G, σ, n, T, hT, hn⟩ := s
    intro t ht
    have e : (G.map (Term.bind (Asg.onR [(n, T)]))).map (Term.inst θ) = G.map (Term.inst θ) := by
      rw [List.map_map]
      refine List.map_congr_left fun u _ => ?_
      exact inst_bind (s := [(n, T)]) (by intro p hp; simp at hp; subst hp; exact hθ _ hT) u
    simp only at hθ ⊢
    rw [e]; exact ih hθ t ht

/-- Each guard of the list is a guard that succeeds at a configuration of the run. -/
theorem FReachG.succeeds {ok : Config → Term → Prop} {P : List FClause} {G₀ : List Term}
    {c : Config} {L : List Term} (r : FReachG ok P G₀ c L) :
    ∀ g ∈ L, ∃ c' L', FReachG ok P G₀ c' L' ∧ ok c' g := by
  induction r with
  | init => simp
  | communicate _ _ ih => exact ih
  | reduce r s ih =>
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact ih g hg
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hok, _⟩ := s
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
      exact ⟨_, _, r, hok t ht⟩

/-! ### An example: the fact is necessary -/

namespace Faults

/-- `p(X, Y?) :- integer(X?), Y = X? | true.` and the unit clause `X? = X.` -/
def fP : List FClause :=
  [⟨app "p" [W 0, R 1], [app "integer" [R 0]], [app "=" [W 1, R 0]], []⟩,
    ⟨app "=" [R 0, W 0], [], [], []⟩]

/-- The guard `integer(1)`. -/
def fInt : Term := app "integer" [app "1" []]

/-- The goal `p(1, Z)` has a run to the empty goal, with `Z = 1`, in which `integer(1)` succeeds, and
the defined guard assigns `Y`. -/
theorem f_run : FReachG (fun _ g => g = fInt) fP [app "p" [app "1" [], W 9]]
    ⟨[], [(9, app "1" [])]⟩ [fInt] := by
  refine .reduce (L := []) .init (FReduce.mk [] [] (app "p" [app "1" [], W 9]) []
    ⟨app "p" [W 0, R 1], [app "integer" [R 0]], [app "=" [W 1, R 0]], []⟩ id
    ⟨[(9, R 1)], [(0, app "1" [])]⟩
    [⟨app "=" [W 1, R 0], app "=" [R 0, W 0], (· + 2), ⟨[(1, R 2)], [(2, app "1" [])]⟩⟩]
    [(9, R 1), (0, app "1" [])] [(9, R 1), (0, app "1" []), (1, R 2), (2, app "1" [])] 1 2
    (by simp [fP]) (fun _ _ h => h) (fresh_dec _ _ [.w 0, .r 0, .w 1, .r 1] ?_ (by decide)) rfl rfl
    (fun g hg => done_dec ?_) ?_ rfl ?_ rfl ?_
    (acyclic_dec (fun n => if n = 9 then 3 else if n = 1 then 2 else 1 - n % 2) ?_) (by simp)
    (fun p hp => done_dec ?_) (acyclic_dec (fun _ => 1) (by decide)))
  · intro v hv
    cases v <;> simp [Clause.occ, Clause.ren, FClause.lp, app, Term.bind, renV, Term.occ, occs] at hv ⊢ <;>
      omega
  · revert g; decide
  · intro g hg; simp at hg; subst hg; rfl
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    refine ⟨by simp [fP], by intro i j h; simpa using h,
      fresh_dec _ _ [.w 2, .r 2] ?_ (by decide), done_dec (by decide), rfl⟩
    intro v hv
    cases v <;> simp [Clause.occ, Clause.ren, fact, app, Term.bind, renV, Term.occ, occs] at hv ⊢ <;>
      omega
  · intro n; simp only [doms]; (repeat' split) <;> omega
  · decide
  · revert p; decide

/-- "So from `p(X) :- integer(X?) | true` and `integer(1)`, `p(1)` follows", with the program above:
`p(1, 1)` follows from the clauses and the fact `integer(1)`, and it does not follow from the clauses
without the fact.
Difference: none.  Decision 141. -/
theorem fact_necessary :
    Proves (withFacts fP [fInt]) [] (app "p" [app "1" [], app "1" []]) ∧
    ¬ Proves (withFacts fP []) [] (app "p" [app "1" [], app "1" []]) := by
  constructor
  · exact deduction_with_guards f_run (θ := fun _ => app "1" [])
      (by intro p hp; simp at hp; subst hp; rfl) (app "p" [app "1" [], W 9]) (by simp)
  · -- each unit goal that follows has the functor `p` or `=`, and `integer(1)` has neither
    have no : ∀ t, Proves (withFacts fP []) [] t → ∀ a, t ≠ .fn "integer" a := by
      intro t h
      cases h with
      | hyp h => simp at h
      | clause C θ hC _ =>
        intro a e
        simp only [withFacts, fP, List.map, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hC
        rcases hC with rfl | rfl <;> simp [FClause.lp, app, Term.inst, Term.bind] at e
    intro h
    generalize e : app "p" [app "1" [], app "1" []] = t at h
    cases h with
    | hyp h => simp at h
    | clause C θ hC hB =>
      simp only [withFacts, fP, List.map, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hC
      rcases hC with rfl | rfl
      · exact no _ (hB (app "integer" [R 0]) (by simp [FClause.lp])) _ rfl
      · simp [FClause.lp, app, Term.inst, Term.bind] at e

end Faults

end Grassroots.GLP
