/-
GLP, Section 2.2: Definition (cGLP Transition System), with Reduce as the paper has it: the body
`B(σ̂?)⋆`, and `σ` with the values of this step, each with the others applied in it.  The rule of
`Semantics.lean` is a means of proof: each run of the paper's rule has the goals of a run of it.
Source: EShapiro2/GLP-ICLP-2026, branch revision, commit 55d68af, sections/glp.tex.
-/
import Grassroots.GLP.DGLP
import Grassroots.GLP.TypingSub

namespace Grassroots.GLP

/-! ### The transitions -/

/-- No variable of the term has a value. -/
def Done (s : Asg) (t : Term) : Prop := ∀ v, t.occ v ≠ 0 → look s v.name = none

/-- "`σ ∪ τ`", the assignments `σ` with `τ`, is the case `comp = false`.  With `comp` it is `σ ∘ τ`,
as the paper had it at 23f5421: the values of `τ` are applied in the terms of `σ`.
Difference: none.  Decision 133. -/
def Asg.join (comp : Bool) (σ τ : Asg) : Asg :=
  (if comp then σ.map fun p => (p.1, p.2.bind τ.onR) else σ) ++ τ

/-- "Reduce: there exists unit goal `A ∈ G` such that `C ∈ P` is the first clause for which the
GLP reduction of `A` with `C`, renamed apart from `G` and `σ`, succeeds with result `(B, σ̂)`, `σ̂` is
acyclic, `G′ = (G \ {A}) ∪ B(σ̂?)⋆`, and `σ′ = σ ∪ τ` is acyclic, where `τ` is the restriction of
`(σ̂?)⋆` to the readers of the writers of `A`."  The fixed point is reached at `k` applications.  The clause is
renamed apart from the configuration and from the goal `F`; a proper run has the initial goal as `F`.
Difference: widening, `σ ∪ τ` or `σ ∘ τ` by `comp`.  Decision 133. -/
inductive OReduce (comp : Bool) (P : List Clause) (F : List Term) : Config → Config → Prop where
  | mk (G₁ G₂ : List Term) (A : Term) (σ : Asg) (P₁ P₂ : List Clause) (C : Clause)
      (ρ : Nat → Nat) (m : MGU) (k : Nat) :
      P = P₁ ++ C :: P₂ →
      (∀ C' ∈ P₁, C'.guarded = false → ∀ ρ', tmatch A (C'.ren ρ').head = none) →
      (∀ i j, ρ i = ρ j → i = j) →
      Fresh (C.ren ρ) ⟨G₁ ++ A :: G₂, σ⟩ →
      Fresh (C.ren ρ) ⟨F, []⟩ →
      tmatch A (C.ren ρ).head = some m →
      AcyclicV (m.goal ++ m.head) →
      (∀ B ∈ (C.ren ρ).body, Done (m.goal ++ m.head) (B.binds (Asg.full (m.goal ++ m.head)) k)) →
      (∀ p ∈ m.goal, Done (m.goal ++ m.head) (p.2.binds (Asg.full (m.goal ++ m.head)) k)) →
      AcyclicV (σ.join comp
        (m.goal.map fun p => (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k))) →
      OReduce comp P F ⟨G₁ ++ A :: G₂, σ⟩
        ⟨G₁ ++ ((C.ren ρ).body.map (fun B => B.binds (Asg.full (m.goal ++ m.head)) k) ++ G₂),
          σ.join comp (m.goal.map fun p => (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k))⟩

/-- The configurations of the runs from `(G₀, ∅)`. -/
inductive OReach (comp : Bool) (P : List Clause) (F G₀ : List Term) : Config → Prop where
  | init : OReach comp P F G₀ ⟨G₀, []⟩
  | reduce {c c'} : OReach comp P F G₀ c → OReduce comp P F c c' → OReach comp P F G₀ c'
  | communicate {c c'} : OReach comp P F G₀ c → Communicate c c' → OReach comp P F G₀ c'

/-- The runs of the rule of `Semantics.lean`, with the clauses renamed apart also from `F`. -/
inductive FReach (P : List Clause) (F G₀ : List Term) : Config → Prop where
  | init : FReach P F G₀ ⟨G₀, []⟩
  | reduce {c c'} : FReach P F G₀ c → PReduce P F c c' → FReach P F G₀ c'
  | communicate {c c'} : FReach P F G₀ c → Communicate c c' → FReach P F G₀ c'

theorem FReach.reach {P : List Clause} {F G₀ : List Term} {c : Config} (r : FReach P F G₀ c) :
    Reach P ⟨G₀, []⟩ c := by
  induction r with
  | init => exact .init
  | reduce _ s ih => exact .reduce ih s.reduce
  | communicate _ s ih => exact .communicate ih s

theorem FReach.proper {P : List Clause} {G₀ : List Term} {c : Config} (r : FReach P G₀ G₀ c) :
    PReach P G₀ c := by
  induction r with
  | init => exact .init
  | reduce _ s ih => exact .reduce ih s
  | communicate _ s ih => exact .communicate ih s

/-! ### Values in the place of readers -/

/-- Some readers of the first term have their values in their place in the second, and so on in
the values. -/
inductive Rw (σ : Asg) : Term → Term → Prop where
  | refl (t) : Rw σ t t
  | var {n T u} : (n, T) ∈ σ → Rw σ T u → Rw σ (.var (.r n)) u
  | fn (f) {a b} : Rw σ a b → Rw σ (.fn f a) (.fn f b)
  | pair {t u t' u'} : Rw σ t t' → Rw σ u u' → Rw σ (.pair t u) (.pair t' u')

theorem Rw.trans {σ : Asg} {t u w : Term} (a : Rw σ t u) (b : Rw σ u w) : Rw σ t w := by
  induction a generalizing w with
  | refl => exact b
  | var h _ ih => exact .var h (ih b)
  | fn f _ ih => cases b with
    | refl => exact .fn f (ih (.refl _))
    | fn _ b => exact .fn f (ih b)
  | pair _ _ i₁ i₂ => cases b with
    | refl => exact .pair (i₁ (.refl _)) (i₂ (.refl _))
    | pair b₁ b₂ => exact .pair (i₁ b₁) (i₂ b₂)

theorem Rw.mono {σ σ' : Asg} (h : ∀ p ∈ σ, p ∈ σ') {t u : Term} (a : Rw σ t u) : Rw σ' t u := by
  induction a with
  | refl => exact .refl _
  | var hm _ ih => exact .var (h _ hm) ih
  | fn f _ ih => exact .fn f ih
  | pair _ _ i₁ i₂ => exact .pair i₁ i₂

/-- A substitution for readers, each by a term that its value comes to. -/
theorem Rw.bind {σ s : Asg} (h : ∀ p ∈ s, Rw σ (.var (.r p.1)) p.2) (t : Term) :
    Rw σ t (t.bind s.onR) := by
  induction t with
  | var v =>
    cases v with
    | w n => exact .refl _
    | r n =>
      simp only [Term.bind, Asg.onR]
      cases e : look s n with
      | none => exact .refl _
      | some T => exact h _ (look_mem e)
  | nil => exact .refl _
  | fn f _ ih => exact .fn f ih
  | pair _ _ i₁ i₂ => exact .pair i₁ i₂

theorem Rw.occ {σ : Asg} {t u : Term} (a : Rw σ t u) (v : Var) (h : t.occ v ≠ 0) :
    u.occ v ≠ 0 ∨ doms v.name σ ≠ 0 := by
  induction a with
  | refl => exact .inl h
  | @var n T _ hm _ _ =>
    right
    have := doms_pos hm
    simp only [Term.occ] at h
    split at h
    · rename_i e; subst e; simp only [Var.name]; omega
    · exact absurd rfl h
  | fn f _ ih => exact ih h
  | @pair t u t' u' _ _ i₁ i₂ =>
    simp only [Term.occ] at h ⊢
    by_cases h' : t.occ v = 0
    · rcases i₂ (by omega) with q | q
      · left; omega
      · exact .inr q
    · rcases i₁ h' with q | q
      · left; omega
      · exact .inr q

/-- What the readers become is in a term with no reader that has a value, once. -/
theorem Rw.normal {σ : Asg} {t u : Term} (a : Rw σ t u) (h : ∀ n, doms n σ ≠ 0 → t.occ (.r n) = 0) :
    u = t := by
  induction a with
  | refl => rfl
  | @var n T _ hm _ _ =>
    have := h n (by have := doms_pos hm; omega)
    simp [Term.occ] at this
  | fn f _ ih => rw [ih h]
  | pair _ _ i₁ i₂ =>
    rw [i₁ fun n hn => by have := h n hn; simp only [Term.occ] at this; omega,
      i₂ fun n hn => by have := h n hn; simp only [Term.occ] at this; omega]

/-- "applied to a fixed point": the result does not depend on the order. -/
theorem Rw.unique {σ : Asg} (once : ∀ n, doms n σ ≤ 1) {t a b : Term} (ha : Rw σ t a)
    (hb : Rw σ t b) (na : ∀ n, doms n σ ≠ 0 → a.occ (.r n) = 0)
    (nb : ∀ n, doms n σ ≠ 0 → b.occ (.r n) = 0) : a = b := by
  induction ha generalizing b with
  | refl => exact (hb.normal na).symm
  | @var n T _ hm h ih =>
    cases hb with
    | refl =>
      have := nb n (by have := doms_pos hm; omega)
      simp [Term.occ] at this
    | @var _ T' _ hm' h' =>
      have e := look_of_mem hm (once _); rw [look_of_mem hm' (once _)] at e
      cases e; exact ih h' na nb
  | fn f h ih =>
    cases hb with
    | refl => exact ((Rw.fn f h).normal nb)
    | fn _ h' => rw [ih h' na nb]
  | pair h₁ h₂ i₁ i₂ =>
    cases hb with
    | refl => exact ((Rw.pair h₁ h₂).normal nb)
    | pair h₁' h₂' =>
      rw [i₁ h₁' (fun n hn => by have := na n hn; simp only [Term.occ] at this; omega)
          (fun n hn => by have := nb n hn; simp only [Term.occ] at this; omega),
        i₂ h₂' (fun n hn => by have := na n hn; simp only [Term.occ] at this; omega)
          (fun n hn => by have := nb n hn; simp only [Term.occ] at this; omega)]

/-! ### Values in the place of readers are Communicate transitions -/

/-- A goal with a place for a term. -/
def Ctx (f : Term → List Term) : Prop :=
  (∀ t v, t.occ v ≤ occs v (f t)) ∧
  ∀ t n T, occs (.r n) (f t) ≤ 1 → t.occ (.r n) ≠ 0 →
    (f t).map (Term.bind (Asg.onR [(n, T)])) = f (t.bind (Asg.onR [(n, T)]))

theorem map_bind_id {n : Nat} {T : Term} : ∀ {G : List Term}, occs (.r n) G = 0 →
    G.map (Term.bind (Asg.onR [(n, T)])) = G
  | [], _ => rfl
  | t :: G, h => by
    simp only [occs] at h
    simp only [List.map]
    rw [bind_onR_id' t (by omega), map_bind_id (by omega)]
where
  bind_onR_id' {n : Nat} {T : Term} (t : Term) (h : t.occ (.r n) = 0) :
      t.bind (Asg.onR [(n, T)]) = t := by
    refine bind_var fun v hv => ?_
    cases v with
    | w _ => rfl
    | r m =>
      have : n ≠ m := by intro e; subst e; exact hv h
      simp [Asg.onR, look, this]

theorem Ctx.goal (G₁ G₂ : List Term) : Ctx fun t => G₁ ++ t :: G₂ := by
  constructor
  · intro t v; simp only [occs_append, occs]; omega
  · intro t n T h ht
    simp only [occs_append, occs] at h
    simp only [List.map_append, List.map]
    rw [map_bind_id (by omega), map_bind_id (by omega)]

theorem Ctx.fn {f : Term → List Term} (c : Ctx f) (g : String) : Ctx fun t => f (.fn g t) :=
  ⟨fun t v => c.1 (.fn g t) v, fun t n T h ht => c.2 (.fn g t) n T h ht⟩

theorem Ctx.left {f : Term → List Term} (c : Ctx f) (u : Term) : Ctx fun t => f (.pair t u) := by
  constructor
  · intro t v; have := c.1 (.pair t u) v; simp only [Term.occ] at this ⊢; omega
  · intro t n T h ht
    have a := c.1 (.pair t u) (.r n); simp only [Term.occ] at a h
    have := c.2 (.pair t u) n T h (by simp only [Term.occ]; omega)
    simp only [Term.bind] at this
    rwa [map_bind_id.bind_onR_id' u (by omega)] at this

theorem Ctx.right {f : Term → List Term} (c : Ctx f) (t : Term) : Ctx fun u => f (.pair t u) := by
  constructor
  · intro u v; have := c.1 (.pair t u) v; simp only [Term.occ] at this ⊢; omega
  · intro u n T h ht
    have a := c.1 (.pair t u) (.r n); simp only [Term.occ] at a h
    have := c.2 (.pair t u) n T h (by simp only [Term.occ]; omega)
    simp only [Term.bind] at this
    rwa [map_bind_id.bind_onR_id' t (by omega)] at this

/-- Of a set `R` of configurations that Communicate does not leave, and whose goals satisfy SO. -/
structure Closed (R : Config → Prop) : Prop where
  so : ∀ c, R c → GoalSO c.goals
  step : ∀ c c', R c → Communicate c c' → R c'

theorem Rw.settle {R : Config → Prop} (cl : Closed R) {σ : Asg} {t u : Term} (a : Rw σ t u) :
    ∀ {f : Term → List Term}, Ctx f → R ⟨f t, σ⟩ → R ⟨f u, σ⟩ := by
  induction a with
  | refl => intro f _ h; exact h
  | @var n T u hm _ ih =>
    intro f c h
    refine ih c ?_
    have o := c.1 (.var (.r n)) (.r n)
    simp only [Term.occ, ite_true] at o
    have := cl.step _ _ h (.mk _ _ n T hm (by omega))
    rw [c.2 _ n T (cl.so _ h _) (by simp [Term.occ])] at this
    simpa [Term.bind, Asg.onR, look] using this
  | fn g _ ih => intro f c h; exact ih (c.fn g) h
  | @pair t u t' u' _ _ i₁ i₂ =>
    intro f c h
    exact i₂ (c.right t') (i₁ (c.left u) h)

/-- Lists of terms, one by one. -/
inductive Rws (σ : Asg) : List Term → List Term → Prop where
  | nil : Rws σ [] []
  | cons {t u G H} : Rw σ t u → Rws σ G H → Rws σ (t :: G) (u :: H)

theorem Rws.map {σ : Asg} {f g : Term → Term} : ∀ {B : List Term}, (∀ t ∈ B, Rw σ (f t) (g t)) →
    Rws σ (B.map f) (B.map g)
  | [], _ => .nil
  | t :: B, h => .cons (h t (by simp)) (Rws.map fun t ht => h t (by simp [ht]))

theorem Rws.settle {R : Config → Prop} (cl : Closed R) {σ : Asg} {G H : List Term}
    (a : Rws σ G H) : ∀ G₁ G₂, R ⟨G₁ ++ (G ++ G₂), σ⟩ → R ⟨G₁ ++ (H ++ G₂), σ⟩ := by
  induction a with
  | nil => intro _ _ h; exact h
  | @cons t u G H b _ ih =>
    intro G₁ G₂ h
    have := b.settle cl (Ctx.goal G₁ (G ++ G₂)) h
    have := ih (G₁ ++ [u]) G₂ (by simpa using this)
    simpa using this

theorem FReach.closed {P : List Clause} (hP : ∀ C ∈ P, C.SO) {F G₀ : List Term}
    (h₀ : GoalSO G₀) : Closed (FReach P F G₀) :=
  ⟨fun _ r => so_preservation hP h₀ r.reach, fun _ _ r s => .communicate r s⟩

/-! ### The fixed point of one Reduce -/

theorem Term.binds_succ (s : Var → Term) (k : Nat) (t : Term) :
    t.binds s (k + 1) = (t.bind s).binds s k := by
  induction k with
  | zero => rfl
  | succ k ih => show (t.binds s (k + 1)).bind s = _; rw [ih]; rfl

/-- "`σ` is acyclic if it has one", a fixed point: acyclic assignments reach it on every term at
some number of applications, so the conditions of `OReduce` on `k` can be met.
Difference: none.  Decision 133. -/
theorem fixed_point_of_acyclic {s : Asg} (a : AcyclicV s) :
    ∃ k, ∀ t : Term, Done s (t.binds s.full k) := by
  obtain ⟨rank, hr⟩ := a
  obtain ⟨N, hN⟩ : ∃ N, ∀ p ∈ s, rank p.1 < N := by
    clear hr
    induction s with
    | nil => exact ⟨0, by simp⟩
    | cons p s ih =>
      obtain ⟨N, h⟩ := ih
      refine ⟨N + rank p.1 + 1, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · have := h q hq; omega
  have key : ∀ N, ∀ t : Term, (∀ v, t.occ v ≠ 0 → look s v.name ≠ none → rank v.name < N) →
      Done s (t.binds s.full N) := by
    intro N
    induction N with
    | zero =>
      intro t h v hv
      exact Classical.byContradiction fun e => absurd (h v hv e) (Nat.not_lt_zero _)
    | succ N ih =>
      intro t h
      rw [Term.binds_succ]
      refine ih _ ?_
      induction t with
      | var u =>
        intro v hv hn
        simp only [Term.bind, Asg.full] at hv
        cases e : look s u.name with
        | none =>
          simp only [e, Option.getD, Term.occ] at hv
          split at hv
          · rename_i q; subst q; exact absurd e hn
          · exact absurd rfl hv
        | some T =>
          simp only [e, Option.getD] at hv
          have a := hr _ (look_mem e) v hv
          have b := h u (by simp [Term.occ]) (by simp [e])
          simp only at a; omega
      | nil => intro v hv; exact absurd rfl hv
      | fn f _ i => exact i h
      | pair t u i₁ i₂ =>
        intro v hv hn
        simp only [Term.bind, Term.occ] at hv
        by_cases e : (t.bind s.full).occ v = 0
        · exact i₂ (fun v h' => h v (by simp only [Term.occ]; omega)) v (by omega) hn
        · exact i₁ (fun v h' => h v (by simp only [Term.occ]; omega)) v e hn
  refine ⟨N, fun t => key N t fun v _ hn => ?_⟩
  cases e : look s v.name with
  | none => exact absurd e hn
  | some T => exact hN _ (look_mem e)

/-- What the matching of a goal and of a head renamed apart gives: the values `h` of the writers of
the head and the values `g` of the writers of the goal. -/
structure Apart (g h : Asg) : Prop where
  names : ∀ n, look h n ≠ none → look g n = none
  head : ∀ p ∈ h, ∀ v, p.2.occ v ≠ 0 → look h v.name = none ∧
    ∀ n, v = .w n → look g n = none
  goal : ∀ p ∈ g, ∀ v, p.2.occ v ≠ 0 → look g v.name = none ∧
    ∀ n, v = .w n → look h n = none

/-- No writer of the term has a value. -/
def Open (g h : Asg) (t : Term) : Prop :=
  ∀ n, t.occ (.w n) ≠ 0 → look g n = none ∧ look h n = none

theorem look_append (g h : Asg) (n : Nat) :
    look (g ++ h) n = (look g n).or (look h n) := by
  induction g with
  | nil => simp [look]
  | cons p g ih =>
    obtain ⟨m, t⟩ := p
    simp only [List.cons_append, look]
    split <;> simp [ih]

theorem Open.bind {g h : Asg} (a : Apart g h) {t : Term} (o : Open g h t) :
    Open g h (t.bind (Asg.full (g ++ h))) := by
  induction t with
  | var v =>
    intro n hn
    simp only [Term.bind, Asg.full, look_append] at hn
    cases eg : look g v.name with
    | some T =>
      simp only [eg, Option.or, Option.getD] at hn
      have := a.goal _ (look_mem eg) _ hn
      exact ⟨this.1, this.2 n rfl⟩
    | none =>
      cases eh : look h v.name with
      | some T =>
        simp only [eg, eh, Option.or, Option.getD] at hn
        have := a.head _ (look_mem eh) _ hn
        exact ⟨this.2 n rfl, this.1⟩
      | none => simp only [eg, eh, Option.or, Option.getD] at hn; exact o n hn
  | nil => intro n hn; exact absurd rfl hn
  | fn f _ ih => exact ih o
  | pair t u i₁ i₂ =>
    intro n hn
    simp only [Term.bind, Term.occ] at hn
    by_cases e : (t.bind (Asg.full (g ++ h))).occ (.w n) = 0
    · exact i₂ (fun n h => o n (by simp only [Term.occ]; omega)) n (by omega)
    · exact i₁ (fun n h => o n (by simp only [Term.occ]; omega)) n e

/-- The fixed point of `σ̂?` on a term is reached by the values of the head's writers, applied once,
and then by the values that the marked rule adds to the assignments. -/
theorem Rw.of_binds {g h : Asg} (a : Apart g h) (k : Nat) : ∀ {t : Term}, Open g h t →
    Done (g ++ h) (t.binds (Asg.full (g ++ h)) k) →
    Rw (g.close h) (t.bind h.onR) (t.binds (Asg.full (g ++ h)) k) := by
  -- a term with no reader that a writer of the head has
  have clean : ∀ t : Term, (∀ v, t.occ v ≠ 0 → look h v.name = none) → t.bind h.onR = t := by
    intro t ht
    refine bind_var fun v hv => ?_
    cases v with
    | w _ => rfl
    | r n => have := ht _ hv; simp only [Var.name] at this; simp [Asg.onR, this]
  have one : ∀ {t : Term}, Open g h t →
      Rw (g.close h) (t.bind h.onR) ((t.bind (Asg.full (g ++ h))).bind h.onR) := by
    intro t o
    induction t with
    | var v =>
      cases v with
      | w n =>
        have := o n (by simp [Term.occ])
        simp only [Term.bind, Asg.onR, Asg.full, Var.name, look_append, this.1, this.2,
          Option.or, Option.getD]
        exact .refl _
      | r n =>
        simp only [Term.bind, Asg.full, Var.name, look_append]
        cases eg : look g n with
        | some T =>
          have : look h n = none := by
            cases e : look h n with
            | none => rfl
            | some _ => have := a.names n (by simp [e]); rw [eg] at this; cases this
          simp only [Asg.onR, this, Option.or, Option.getD]
          exact .var (List.mem_map.2 ⟨_, look_mem eg, rfl⟩) (.refl _)
        | none =>
          cases eh : look h n with
          | some T =>
            simp only [Asg.onR, eh, Option.or, Option.getD]
            have := clean T fun v hv => (a.head _ (look_mem eh) v hv).1
            rw [this]; exact .refl _
          | none => simp only [Asg.onR, eh, Option.or, Option.getD, Term.bind]; exact .refl _
    | nil => exact .refl _
    | fn f _ ih => exact .fn f (ih o)
    | pair t u i₁ i₂ =>
      exact .pair (i₁ fun n h => o n (by simp only [Term.occ]; omega))
        (i₂ fun n h => o n (by simp only [Term.occ]; omega))
  induction k with
  | zero =>
    intro t _ d
    have : t.bind h.onR = t := clean t fun v hv => by
      have := d v hv; rw [look_append] at this
      cases e : look g v.name <;> simp [e, Option.or] at this; exact this
    show Rw _ (t.bind h.onR) t
    rw [this]; exact .refl _
  | succ k ih =>
    intro t o d
    rw [Term.binds_succ] at d ⊢
    exact (one o).trans (ih (o.bind a) d)

/-! ### Solutions -/

theorem AcyclicV.close {g h : Asg} (a : AcyclicV (g ++ h)) : AcyclicV (g.close h) := by
  obtain ⟨rank, hr⟩ := a
  refine ⟨rank, fun p hp v hv => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have hq' := hr q (by simp [hq])
  simp only at hv ⊢
  generalize q.2 = t at hv hq'
  induction t with
  | var u =>
    cases u with
    | w n => exact hq' v (by simpa [Term.bind, Asg.onR] using hv)
    | r n =>
      simp only [Term.bind, Asg.onR] at hv
      cases e : look h n with
      | none => simp only [e, Option.getD] at hv; exact hq' v hv
      | some T =>
        simp only [e, Option.getD] at hv
        have a := hr _ (List.mem_append_right g (look_mem e)) v hv
        have b := hq' (.r n) (by simp [Term.occ])
        simp only [Var.name] at b; simp only at a; omega
  | nil => exact absurd rfl hv
  | fn f _ ih => exact ih hv hq'
  | pair t u i₁ i₂ =>
    simp only [Term.bind, Term.occ] at hv
    by_cases e : (t.bind h.onR).occ v = 0
    · exact i₂ (by omega) fun v hv => hq' v (by simp only [Term.occ]; omega)
    · exact i₁ e fun v hv => hq' v (by simp only [Term.occ]; omega)

/-- A solution of the assignments of which some readers have their values in their place is a
solution of the assignments. -/
theorem Solves.back {s : Asg} (a : AcyclicV s) {θ : Nat → Term}
    (h : ∀ p ∈ s, ∃ u, Rw s p.2 u ∧ θ p.1 = u.inst θ) : Solves θ s := by
  obtain ⟨rank, hr⟩ := a
  have key : ∀ N, ∀ p ∈ s, rank p.1 < N → θ p.1 = p.2.inst θ := by
    intro N
    induction N with
    | zero => intro _ _ h; omega
    | succ N ih =>
      intro p hp hN
      obtain ⟨u, this, e⟩ := h p hp
      rw [e]
      have hv : ∀ v, p.2.occ v ≠ 0 → rank v.name < N := fun v hv => by
        have := hr p hp v hv; omega
      generalize p.2 = t at this hv
      clear hp hN h e
      induction this with
      | refl => rfl
      | @var n T u hm _ i =>
        have hn := hv (.r n) (by simp [Term.occ]); simp only [Var.name] at hn
        rw [i fun v hv' => by have := hr _ hm v hv'; simp only [Var.name] at this ⊢; omega]
        exact (ih _ hm hn).symm
      | fn f _ i =>
        have := i hv
        simp only [Term.inst, Term.bind] at this ⊢; rw [this]
      | pair _ _ i₁ i₂ =>
        have a := i₁ fun v h => hv v (by simp only [Term.occ]; omega)
        have b := i₂ fun v h => hv v (by simp only [Term.occ]; omega)
        simp only [Term.inst, Term.bind] at a b ⊢; rw [a, b]
  exact fun p hp => key _ p hp (Nat.lt_succ_self _)

/-! ### The two rules -/

/-- The same readers have values, in the same order, and each value of the second is one of the
first in which some readers have their values. -/
inductive Unf (σ : Asg) : Asg → Asg → Prop where
  | nil : Unf σ [] []
  | cons {n T U s s'} : Rw σ T U → Unf σ s s' → Unf σ ((n, T) :: s) ((n, U) :: s')

theorem Unf.mono {σ σ' : Asg} (h : ∀ p ∈ σ, p ∈ σ') {s s' : Asg} (u : Unf σ s s') :
    Unf σ' s s' := by
  induction u with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.mono h) ih

theorem Unf.append {σ s s' r r' : Asg} (a : Unf σ s s') (b : Unf σ r r') :
    Unf σ (s ++ r) (s' ++ r') := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

theorem Unf.map {σ : Asg} {f g : Nat × Term → Term} : ∀ {s : Asg},
    (∀ p ∈ s, Rw σ (f p) (g p)) →
    Unf σ (s.map fun p => (p.1, f p)) (s.map fun p => (p.1, g p))
  | [], _ => .nil
  | p :: s, h => .cons (h p (by simp)) (Unf.map fun p hp => h p (by simp [hp]))

theorem Unf.map_right {σ : Asg} {f : Term → Term} (hf : ∀ t, Rw σ t (f t)) {s s' : Asg}
    (a : Unf σ s s') : Unf σ s (s'.map fun p => (p.1, f p.2)) := by
  induction a with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.trans (hf _)) ih

theorem Unf.doms {σ s s' : Asg} (a : Unf σ s s') (n : Nat) : doms n s' = doms n s := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [Grassroots.GLP.doms, ih]

theorem Unf.mem {σ s s' : Asg} (a : Unf σ s s') {n : Nat} {U : Term} (h : (n, U) ∈ s') :
    ∃ T, (n, T) ∈ s ∧ Rw σ T U := by
  induction a with
  | nil => cases h
  | cons b _ ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨_, by simp, b⟩
    · obtain ⟨T, h₁, h₂⟩ := ih h; exact ⟨T, by simp [h₁], h₂⟩

theorem Unf.mem' {σ s s' : Asg} (a : Unf σ s s') {n : Nat} {T : Term} (h : (n, T) ∈ s) :
    ∃ U, (n, U) ∈ s' ∧ Rw σ T U := by
  induction a with
  | nil => cases h
  | cons b _ ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨_, by simp, b⟩
    · obtain ⟨T, h₁, h₂⟩ := ih h; exact ⟨T, by simp [h₁], h₂⟩

theorem Unf.look {σ s s' : Asg} (a : Unf σ s s') (n : Nat) :
    (look s n = none ∧ look s' n = none) ∨
    ∃ T U, look s n = some T ∧ look s' n = some U ∧ Rw σ T U := by
  induction a with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons m T U _ _ b _ ih =>
    simp only [Grassroots.GLP.look]
    split
    · exact .inr ⟨T, U, rfl, rfl, b⟩
    · exact ih

theorem Unf.occ {σ s s' : Asg} (a : Unf σ s s') (v : Var) (h : occA v s ≠ 0) :
    occA v s' ≠ 0 ∨ Grassroots.GLP.doms v.name σ ≠ 0 := by
  induction a with
  | nil => exact absurd rfl h
  | @cons n T U _ _ b _ ih =>
    simp only [occA] at h ⊢
    by_cases e : T.occ v = 0
    · rcases ih (by omega) with q | q
      · left; omega
      · exact .inr q
    · rcases b.occ v e with q | q
      · left; omega
      · exact .inr q

/-- The configurations `c` of the paper's rule and `σ` of the marked rule, with the same goals. -/
structure Sim (σ : Asg) (c : Config) : Prop where
  unf : Unf σ σ c.sub
  back : ∀ θ, Solves θ c.sub → Solves θ σ

/-- What the matching gives, of a goal of a configuration. -/
theorem Apart.of_match {A : Term} {C : Clause} {m : MGU} (hm : tmatch A C.head = some m)
    (so : C.SO) (sA : ∀ v, A.occ v ≤ 1)
    (fr : ∀ v, C.occ v ≠ 0 → A.occ (.w v.name) = 0 ∧ A.occ (.r v.name) = 0) :
    Apart m.goal m.head ∧ (∀ B ∈ C.body, Open m.goal m.head B) ∧
      ∀ p ∈ m.goal, Open m.goal m.head p.2 := by
  have M := Match.of_tmatch hm
  generalize m.goal = g at M ⊢
  generalize m.head = h at M ⊢
  have dg : ∀ n, look g n ≠ none → A.occ (.w n) ≠ 0 ∧ occA (.w n) h = 0 := by
    intro n hn
    have a := M.dom_le n; have b := sA (.w n); have := mt look_none.2 hn; omega
  have dh : ∀ n, look h n ≠ none → C.head.occ (.w n) ≠ 0 ∧ occA (.w n) g = 0 ∧
      occs (.w n) C.body = 0 := by
    intro n hn
    have a := M.dom_le n; have b := so (.w n); have := mt look_none.2 hn
    simp only [Clause.occ] at b; omega
  -- no name is of the clause and of the goal
  have ap : ∀ u v : Var, u.name = v.name → C.occ u ≠ 0 → A.occ v ≠ 0 → False := by
    intro u v e hu hv
    have := fr u hu; rw [e] at this
    cases v <;> simp only [Var.name] at this <;> omega
  have hC : ∀ v, C.head.occ v ≠ 0 → C.occ v ≠ 0 := fun v h => by simp only [Clause.occ]; omega
  have N : ∀ {s : Asg} {n : Nat}, ¬ look s n ≠ none → look s n = none := fun h =>
    Classical.byContradiction h
  have A₁ : Apart g h := by
    refine ⟨fun n hn => N fun hg => ?_, fun p hp v hv => ⟨N fun hn => ?_, ?_⟩,
      fun p hp v hv => ⟨N fun hn => ?_, ?_⟩⟩
    · exact ap (.w n) (.w n) rfl (hC _ (dh n hn).1) (dg n hg).1
    · have := (M.occ_le v).1; have := occA_pos hp hv
      exact ap (.w v.name) v rfl (hC _ (dh _ hn).1) (by omega)
    · rintro n rfl; exact N fun hn => absurd (dg n hn).2 (occA_pos hp hv)
    · have := (M.occ_le v).2; have := occA_pos hp hv
      exact ap v (.w v.name) rfl (hC v (by omega)) (dg _ hn).1
    · rintro n rfl; exact N fun hn => absurd (dh n hn).2.1 (occA_pos hp hv)
  refine ⟨A₁, fun B hB n hn => ⟨N fun hg => ?_, N fun hh => ?_⟩, fun p hp n hn => ?_⟩
  · have := occs_pos hB hn
    exact ap (.w n) (.w n) rfl (by simp only [Clause.occ]; omega) (dg n hg).1
  · exact absurd (dh n hh).2.2 (occs_pos hB hn)
  · have := A₁.goal p hp _ hn; exact ⟨this.1, this.2 n rfl⟩

/-- Each run of the paper's rule, with `σ ∘ τ` or with `σ ∪ τ`, has the goals of a run of the
marked rule.
Difference: none.  Decision 133. -/
theorem OReach.marked {comp : Bool} {P : List Clause} (hP : ∀ C ∈ P, C.SO) {F G₀ : List Term}
    (h₀ : GoalSO G₀) {c : Config} (r : OReach comp P F G₀ c) :
    ∃ σ, FReach P F G₀ ⟨c.goals, σ⟩ ∧ Sim σ c := by
  have cl := FReach.closed hP (F := F) h₀
  induction r with
  | init => exact ⟨[], .init, .nil, fun _ h => h⟩
  | communicate _ s ih =>
    obtain ⟨σm, r, S⟩ := ih
    obtain ⟨G, σ, n, U, hU, hn⟩ := s
    refine ⟨σm, ?_, ⟨S.unf, S.back⟩⟩
    obtain ⟨T, hT, hr⟩ := S.unf.mem hU
    have a : Rws σm (G.map id) (G.map (Term.bind (Asg.onR [(n, U)]))) :=
      Rws.map fun t _ => Rw.bind (by intro p hp; simp at hp; subst hp; exact .var hT hr) t
    have := a.settle cl [] [] (by simpa using r)
    simpa using this
  | reduce _ s ih =>
    obtain ⟨σm, r, S⟩ := ih
    obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, k, eP, hf, inj, fr, fr', hm, ac, dB, dg, _⟩ := s
    have U := S.unf
    simp only at U r
    have so : (C.ren ρ).SO := (hP C (by simp [eP])).ren inj
    have frm : Fresh (C.ren ρ) ⟨G₁ ++ A :: G₂, σm⟩ := by
      intro v hv
      obtain ⟨a, b, c, d, e⟩ := fr v hv
      simp only at a b c d e ⊢
      have a' : doms v.name σm = 0 := by rw [← U.doms]; exact a
      refine ⟨a', b, c, ?_, ?_⟩ <;> apply Classical.byContradiction <;> intro h <;>
        rcases U.occ _ h with q | q <;> first | exact q d | exact q e | exact q a'
    have r1 := r.reduce (.mk G₁ G₂ A σm P₁ P₂ C ρ m eP hf inj frm fr' hm)
    have sG := cl.so _ r
    simp only [GoalSO, occs_append, occs] at sG
    obtain ⟨ap, oB, og⟩ := Apart.of_match hm so (fun v => by have := sG v; omega) (fun v hv => by
      have := fr v hv; simp only [occs_append, occs] at this; omega)
    generalize C.ren ρ = C at *
    have inj' : ∀ p ∈ m.goal.close m.head, p ∈ σm ++ m.goal.close m.head := fun p hp => by
      simp [hp]
    have rw₁ : ∀ p ∈ m.goal, Rw (σm ++ m.goal.close m.head) (p.2.bind m.head.onR)
        (p.2.binds (Asg.full (m.goal ++ m.head)) k) := fun p hp =>
      (Rw.of_binds ap k (og p hp) (dg p hp)).mono inj'
    have r2 := Rws.settle cl (Rws.map (g := fun B => B.binds (Asg.full (m.goal ++ m.head)) k)
      fun B hB => (Rw.of_binds ap k (oB B hB) (dB B hB)).mono inj') G₁ G₂ r1
    refine ⟨_, r2, ?_, ?_⟩
    · have a := Unf.append (U.mono (σ' := σm ++ m.goal.close m.head) fun p hp => by simp [hp])
        (Unf.map (s := m.goal) (f := fun p => p.2.bind m.head.onR) rw₁)
      cases comp with
      | false => exact a
      | true =>
        refine Unf.append (Unf.map_right (f := Term.bind _) (fun t => Rw.bind ?_ t)
          (U.mono fun p hp => by simp [hp])) (Unf.map (s := m.goal) rw₁)
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact .var (inj' _ (List.mem_map.2 ⟨q, hq, rfl⟩)) (rw₁ q hq)
    · intro θ hθ
      have hτ : Solves θ (m.goal.map fun p => (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k)) :=
        fun p hp => hθ p (List.mem_append_right _ hp)
      have hσ : Solves θ σ := by
        intro p hp
        cases comp with
        | false => exact hθ p (List.mem_append_left _ hp)
        | true =>
          have := hθ _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
          simp only at this
          rwa [inst_bind hτ] at this
      have hm' := S.back θ hσ
      have hg : Solves θ (m.goal.close m.head) := by
        refine Solves.back ac.close fun p hp => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact ⟨_, Rw.of_binds ap k (og q hq) (dg q hq), hτ _ (List.mem_map.2 ⟨q, hq, rfl⟩)⟩
      intro p hp
      rcases List.mem_append.1 hp with h | h
      · exact hm' p h
      · exact hg p h

/-! ### The propositions, of the paper's rule -/

/-- Proposition (SO Preservation), of the rule of the paper: "If the initial goal `G₀` satisfies
SO, then every goal in a proper cGLP run satisfies SO."
Difference: widening.  Decision 133. -/
theorem original_so_preservation {comp : Bool} {P : List Clause} (hP : ∀ C ∈ P, C.SO)
    {F G₀ : List Term} (h₀ : GoalSO G₀) {c : Config} (r : OReach comp P F G₀ c) :
    GoalSO c.goals := by
  obtain ⟨_, r, _⟩ := r.marked hP h₀
  have := so_preservation hP h₀ r.reach
  exact this

/-- Proposition (cGLP Computation is Deduction), of the rule of the paper: "Let `(G₀ :- Gₙ)σₙ⋆` be
the outcome of a proper cGLP run `ρ`. Then `(G₀ :- Gₙ)σₙ⋆/?` is a logical consequence of `P/?`."
Difference: widening.  Decisions 128 and 133. -/
theorem original_computation_is_deduction {comp : Bool} {P : List Clause} (hP : ∀ C ∈ P, C.SO)
    {F G₀ : List Term} (h₀ : GoalSO G₀) {c : Config} (r : OReach comp P F G₀ c) {θ : Nat → Term}
    (hθ : Solves θ c.sub) :
    ∀ t ∈ G₀, Proves P (c.goals.map (Term.inst θ)) (t.inst θ) := by
  obtain ⟨_, r, S⟩ := r.marked hP h₀
  exact computation_is_deduction hP r.reach (S.back θ hθ)

/-- The assignments of a run are acyclic, so they have a solution, "a fixed point".
Difference: none.  Decision 133. -/
theorem original_solution {comp : Bool} {P : List Clause} (hP : ∀ C ∈ P, C.SO)
    {F G₀ : List Term} (h₀ : GoalSO G₀) {c : Config} (r : OReach comp P F G₀ c) :
    ∃ θ, Solves θ c.sub ∧ ∀ n, look c.sub n = none → θ n = .var (.w n) := by
  have a : AcyclicV c.sub := by
    clear h₀
    induction r with
    | init => exact ⟨fun _ => 0, by simp⟩
    | reduce _ s _ => cases s; assumption
    | communicate _ s ih => cases s; exact ih
  obtain ⟨_, r, S⟩ := r.marked hP h₀
  exact solution_of_acyclic a fun n => by
    rw [S.unf.doms]; exact (sub_functional hP h₀ r.reach).1 n

variable {S : Type} {D : TypeSys S}

theorem Lo.rw {procs : String → Option S} {G₀ : List Term} {c : Config} {live : Asg}
    {Δ : Var → S} (i : InvL c live) (s : St D procs G₀ c live Δ) {t u : Term} (a : Rw c.sub t u)
    {d : S} (h : Lo D (Out D c.sub live Δ) d t) : Lo D (Out D c.sub live Δ) d u := by
  induction a generalizing d with
  | refl => exact h
  | @var n T _ hm _ ih =>
    have e : look c.sub (Var.r n).name = some T := look_of_mem hm (i.once _)
    rcases h with h | h
    · exact ih (s.value_out i e h)
    · exact ih (s.value_out i e h).of_dual
  | fn f _ ih => obtain ⟨e, he, ha⟩ := h; exact ⟨e, he, ih ha⟩
  | pair _ _ i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

/-- Corollary (Extension to Subtyping) of Theorem (Soundness of Well-Typing), of the rule of the
paper, with the conditions of `soundness_subtyping`.
Difference: narrowing, by the condition on mode inversions.  Decisions 132 and 133. -/
theorem original_soundness_subtyping {comp : Bool} {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D True procs C) (hS : ∀ C ∈ P, C.SO) {G₀ : List Term}
    (so : GoalSO G₀) {Γ₀ : Nat → S} (h₀ : ∀ t ∈ G₀, GoalT D True procs Γ₀ t) {c : Config}
    (r : OReach comp P G₀ G₀ c) (n : Nat) :
    ∀ t ∈ G₀, ∃ p a d, t.binds (Asg.full c.sub) n = .fn p a ∧ procs p = some d ∧ Conf D d a := by
  obtain ⟨σ, r, B⟩ := r.marked hS so
  obtain ⟨live, Δ, i, s⟩ := r.proper.states hP hS so h₀
  have one : ∀ (t : Term) (d : S), Lo D (Out D σ live Δ) d t →
      Lo D (Out D σ live Δ) d (t.bind c.sub.full) := by
    intro t
    induction t with
    | var v =>
      intro d h
      simp only [Term.bind, Asg.full]
      rcases B.unf.look v.name with ⟨_, e⟩ | ⟨T, U, e₁, e₂, a⟩
      · rw [e]; exact h
      · rw [e₂]
        refine Lo.rw i s a ?_
        rcases h with h | h
        · exact s.value_out i e₁ h
        · exact (s.value_out i e₁ h).of_dual
    | nil => intro d h; exact h
    | fn f a ih => rintro d ⟨e, he, ha⟩; exact ⟨e, he, ih _ ha⟩
    | pair t u i₁ i₂ => rintro d ⟨e₁, e₂, he, h₁, h₂⟩; exact ⟨e₁, e₂, he, i₁ _ h₁, i₂ _ h₂⟩
  intro t ht
  obtain ⟨p, a, d, rfl, hp, h⟩ := s.start t ht
  suffices ∀ n, ∃ a', (Term.fn p a).binds (Asg.full c.sub) n = .fn p a' ∧
      Lo D (Out D σ live Δ) d a' by
    obtain ⟨a', h₁, h₂⟩ := this n; exact ⟨p, a', d, h₁, hp, h₂.conf⟩
  intro n
  induction n with
  | zero => exact ⟨a, rfl, h.lo fun _ _ _ q => .inr (.inl q)⟩
  | succ n ih =>
    obtain ⟨a', h₁, h₂⟩ := ih
    exact ⟨a'.bind (Asg.full c.sub), by simp only [Term.binds, h₁, Term.bind], one _ _ h₂⟩

/-! ### Monotonicity -/

/-- The configurations that a computation reaches from `c`. -/
inductive OLater (comp : Bool) (P : List Clause) (F : List Term) (c : Config) : Config → Prop where
  | init : OLater comp P F c c
  | reduce {c₁ c₂} : OLater comp P F c c₁ → OReduce comp P F c₁ c₂ → OLater comp P F c c₂
  | communicate {c₁ c₂} : OLater comp P F c c₁ → Communicate c₁ c₂ → OLater comp P F c c₂

/-- "An instance of `A`" of the assignments `σ`, that Communicate makes, one assignment at a time. -/
inductive InstOf (σ : Asg) (A : Term) : Term → Prop where
  | refl : InstOf σ A A
  | step {A'} (p : Nat × Term) : InstOf σ A A' → p ∈ σ → InstOf σ A (A'.bind (Asg.onR [p]))

theorem InstOf.mono {σ σ' : Asg} (h : ∀ p ∈ σ, p ∈ σ') {A A' : Term} (i : InstOf σ A A') :
    InstOf σ' A A' := by
  induction i with
  | refl => exact .refl
  | step p _ hp ih => exact .step p ih (h p hp)

theorem NotWriter.binds {s : Asg} (hs : ∀ p ∈ s, p.2.NotWriter) {t : Term} (ht : t.NotWriter)
    (k : Nat) : (t.binds s.full k).NotWriter := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    show ((t.binds s.full k).bind s.full).NotWriter
    generalize t.binds s.full k = u at ih
    cases u with
    | var v => cases v with
      | w _ => exact ih.elim
      | r n =>
        simp only [Term.bind, Asg.full]
        cases e : look s (Var.r n).name with
        | none => trivial
        | some T => exact hs _ (look_mem e)
    | _ => trivial

/-- No assignment of a run is of a writer. -/
theorem OReduce.notWriter {comp : Bool} {P : List Clause} {F : List Term} {c c' : Config}
    (s : OReduce comp P F c c') (h : ∀ p ∈ c.sub, p.2.NotWriter) : ∀ p ∈ c'.sub, p.2.NotWriter := by
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, k, _, _, _, _, _, hm, _, _, _, _⟩ := s
  have M := (Match.of_tmatch hm).notWriter
  have all : ∀ p ∈ m.goal ++ m.head, p.2.NotWriter := fun p hp =>
    (List.mem_append.1 hp).elim (M.1 p) (M.2 p)
  have new : ∀ p ∈ m.goal.map (fun p => (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k)),
      p.2.NotWriter := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact NotWriter.binds all (M.1 q hq) k
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · cases comp with
    | false => exact h p hp
    | true =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact NotWriter.bind new (h q hq)
  · exact new p hp

theorem OReach.notWriter {comp : Bool} {P : List Clause} {F G₀ : List Term} {c : Config}
    (r : OReach comp P F G₀ c) : ∀ p ∈ c.sub, p.2.NotWriter := by
  induction r with
  | init => simp
  | reduce _ s ih => exact s.notWriter ih
  | communicate _ s ih => obtain ⟨⟩ := s; exact ih

/-- Proposition (Monotonicity), of the rule of the paper: "In any proper cGLP run, if the GLP reduction
of unit goal `A` with clause `C` succeeds at step `i`, then either an instance of `A` has been reduced
by step `j > i`, or the GLP reduction of an instance of `A` with `C` succeeds at step `j`."  `c` is the
configuration of step `i`, and `c'` that of step `j`.  The reduction succeeds if the term matching of
the unit goal and the head does, for each renaming of the clause.
Difference: none.  Decision 143. -/
theorem original_monotonicity {P : List Clause} {F G₀ : List Term} {c c' : Config}
    (r : OReach false P F G₀ c) (l : OLater false P F c c') {A : Term} (hA : A ∈ c.goals)
    {C : Clause} {ρ : Nat → Nat} (hC : tmatch A (C.ren ρ).head ≠ none) :
    (∃ A' G₁ G₂ B σ₁ σ₂, OLater false P F c ⟨G₁ ++ A' :: G₂, σ₁⟩ ∧ InstOf σ₁ A A' ∧
      OReduce false P F ⟨G₁ ++ A' :: G₂, σ₁⟩ ⟨G₁ ++ (B ++ G₂), σ₂⟩ ∧
      OLater false P F ⟨G₁ ++ (B ++ G₂), σ₂⟩ c') ∨
    ∃ A' ∈ c'.goals, InstOf c'.sub A A' ∧ ∀ ρ', tmatch A' (C.ren ρ').head ≠ none := by
  have ren : ∀ {B : Term} {ρ₁ : Nat → Nat}, tmatch B (C.ren ρ₁).head ≠ none →
      ∀ ρ₂, tmatch B (C.ren ρ₂).head ≠ none := fun h ρ₂ e =>
    h ((tmatch_ren _ _ C.head).2 ((tmatch_ren ρ₂ _ C.head).1 e))
  have reach : ∀ {d}, OLater false P F c d → ∀ p ∈ d.sub, p.2.NotWriter := by
    intro d l
    induction l with
    | init => exact r.notWriter
    | reduce _ s ih => exact s.notWriter ih
    | communicate _ s ih => obtain ⟨⟩ := s; exact ih
  induction l with
  | init => exact .inr ⟨A, hA, .refl, ren hC⟩
  | @reduce c₁ c₂ l s ih =>
    rcases ih with ⟨A', G₁, G₂, B, σ₁, σ₂, a, b, d, e⟩ | ⟨A', hA', i, hm⟩
    · exact .inl ⟨A', G₁, G₂, B, σ₁, σ₂, a, b, d, .reduce e s⟩
    · have s' := s
      obtain ⟨G₁, G₂, D, σ, P₁, P₂, C', ρ', m, k, _, _, _, _, _, _, _, _, _, _⟩ := s
      rcases List.mem_append.1 hA' with h | h
      · exact .inr ⟨A', by simp [h], i.mono fun p hp => List.mem_append_left _ hp, hm⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl ⟨A', G₁, G₂, _, σ, _, l, i, s', .init⟩
        · exact .inr ⟨A', by simp [h], i.mono fun p hp => List.mem_append_left _ hp, hm⟩
  | @communicate c₁ c₂ l s ih =>
    rcases ih with ⟨A', G₁, G₂, B, σ₁, σ₂, a, b, d, e⟩ | ⟨A', hA', i, hm⟩
    · exact .inl ⟨A', G₁, G₂, B, σ₁, σ₂, a, b, d, .communicate e s⟩
    · have hw := reach l
      obtain ⟨G, σ, n, T, hT, _⟩ := s
      refine .inr ⟨_, List.mem_map.2 ⟨A', hA', rfl⟩, .step _ i hT, fun ρ' => ?_⟩
      cases e : tmatch A' (C.ren ρ').head with
      | none => exact absurd e (hm ρ')
      | some m' =>
        obtain ⟨_, _, M⟩ := (Match.of_tmatch e).instantiate (s := [(n, T)])
          (by simpa using hw _ hT)
        simp [M.to_tmatch]

end Grassroots.GLP
