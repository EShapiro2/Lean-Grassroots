/-
GLP, Section 2.4, and TGLP, Theorem (Soundness of Well-Typing): clauses with guards, in which the
reader of a ground-guarded writer may occur more than once.  Each run is a run with ground
instantiations of the clauses, and each instantiation is well-typed by the type of the unit goal
that it reduces.  So SO Preservation, Computation is Deduction and Soundness hold with guards.
Source: EShapiro2/GLP-ICLP-2026, branch revision, commit 9b2cef0, sections/glp.tex;
EShapiro2/Moded-Types, branch revision, commit d2d1eba, sections/glp-semantics.tex.
-/
import Grassroots.GLP.Original

namespace Grassroots.GLP

/-! ### Guarded clauses -/

/-- Definition (Guarded Clause), `H :- G | B`: the clause `H :- B`, its ground-guarded writers, and
the success of `G` as a condition on the values of their readers.
Difference: narrowing, no defined guard.  Decision 140. -/
structure GClause where
  cl : Clause
  gr : List Nat
  ok : (Nat → Term) → Prop
  mem : ∀ n ∈ gr, cl.head.occ (.w n) ≠ 0

/-- The term has no variable. -/
def Ground (t : Term) : Prop := ∀ v, t.occ v = 0

/-- The ground term `V n` in the place of the reader `n?`, for each ground-guarded writer `n`. -/
def GClause.sub (C : GClause) (V : Nat → Term) : Var → Term
  | .w n => .var (.w n)
  | .r n => if n ∈ C.gr then V n else .var (.r n)

/-- The instantiation of the readers of the ground-guarded writers, without the guard. -/
def GClause.inst (C : GClause) (V : Nat → Term) : Clause :=
  ⟨C.cl.head.bind (C.sub V), C.cl.body.map (Term.bind (C.sub V)), true⟩

/-- Definition (SRSW of a Guarded Clause), its part SO: "every variable except the readers of
ground-guarded writers occurs at most once in `H :- B`", the text that GLP #24 proposed on
2026-12-30, 13:55 UTC.
Difference: none but that of `GClause`.  Decision 140. -/
def GClause.SO (C : GClause) : Prop := ∀ v, (∀ n ∈ C.gr, v ≠ .r n) → C.cl.occ v ≤ 1

/-- Reduce with a guarded clause: `OReduce`, and the guard succeeds with the values `(σ̂?)⋆`.
Difference: none but those of `GClause` and `OReduce`.  Decision 140. -/
inductive GReduce (comp : Bool) (P : List GClause) (F : List Term) : Config → Config → Prop where
  | mk (G₁ G₂ : List Term) (A : Term) (σ : Asg) (P₁ P₂ : List GClause) (C : GClause)
      (ρ : Nat → Nat) (m : MGU) (k : Nat) :
      P = P₁ ++ C :: P₂ →
      (∀ C' ∈ P₁, C'.cl.guarded = false → ∀ ρ', tmatch A (C'.cl.ren ρ').head = none) →
      (∀ i j, ρ i = ρ j → i = j) →
      Fresh (C.cl.ren ρ) ⟨G₁ ++ A :: G₂, σ⟩ →
      Fresh (C.cl.ren ρ) ⟨F, []⟩ →
      tmatch A (C.cl.ren ρ).head = some m →
      AcyclicV (m.goal ++ m.head) →
      (∀ B ∈ (C.cl.ren ρ).body, Done (m.goal ++ m.head) (B.binds (Asg.full (m.goal ++ m.head)) k)) →
      (∀ p ∈ m.goal, Done (m.goal ++ m.head) (p.2.binds (Asg.full (m.goal ++ m.head)) k)) →
      (∀ n ∈ C.gr, Ground ((Term.var (.r (ρ n))).binds (Asg.full (m.goal ++ m.head)) k)) →
      C.ok (fun n => (Term.var (.r (ρ n))).binds (Asg.full (m.goal ++ m.head)) k) →
      AcyclicV (σ.join comp
        (m.goal.map fun p => (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k))) →
      GReduce comp P F ⟨G₁ ++ A :: G₂, σ⟩
        ⟨G₁ ++ ((C.cl.ren ρ).body.map (fun B => B.binds (Asg.full (m.goal ++ m.head)) k) ++ G₂),
          σ.join comp (m.goal.map fun p => (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k))⟩

/-- The configurations of the runs from `(G₀, ∅)`. -/
inductive GReach (comp : Bool) (P : List GClause) (F G₀ : List Term) : Config → Prop where
  | init : GReach comp P F G₀ ⟨G₀, []⟩
  | reduce {c c'} : GReach comp P F G₀ c → GReduce comp P F c c' → GReach comp P F G₀ c'
  | communicate {c c'} : GReach comp P F G₀ c → Communicate c c' → GReach comp P F G₀ c'

/-! ### Terms -/

theorem Ground.bind {t : Term} (h : Ground t) (s : Var → Term) : t.bind s = t :=
  bind_var fun v hv => absurd (h v) hv

theorem Ground.binds {t : Term} (h : Ground t) (s : Var → Term) (k : Nat) : t.binds s k = t := by
  induction k with
  | zero => rfl
  | succ k ih => show (t.binds s k).bind s = t; rw [ih, h.bind]

theorem Ground.notWriter {t : Term} (h : Ground t) : t.NotWriter := by
  cases t with
  | var v => have := h v; simp [Term.occ] at this
  | _ => trivial

theorem Ground.done {t : Term} (h : Ground t) (s : Asg) : Done s t := fun v hv => absurd (h v) hv

theorem Done.bind {s : Asg} {t : Term} (h : Done s t) : t.bind s.full = t :=
  bind_var fun v hv => by simp [Asg.full, h v hv]

theorem Done.binds {s : Asg} {t : Term} (h : Done s t) (k : Nat) : t.binds s.full k = t := by
  induction k with
  | zero => rfl
  | succ k ih => show (t.binds s.full k).bind s.full = t; rw [ih, h.bind]

theorem Term.binds_add (s : Var → Term) (j k : Nat) (t : Term) :
    t.binds s (j + k) = (t.binds s j).binds s k := by
  induction k with
  | zero => rfl
  | succ k ih => show (t.binds s (j + k)).bind s = _; rw [ih]; rfl

/-- The fixed point does not depend on the number of applications. -/
theorem Done.unique {s : Asg} {t : Term} {j k : Nat} (h : Done s (t.binds s.full j))
    (h' : Done s (t.binds s.full k)) : t.binds s.full j = t.binds s.full k := by
  rcases Nat.le_total j k with l | l
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Term.binds_add, h.binds]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Term.binds_add, h'.binds]

theorem Term.binds_nil (s : Var → Term) (k : Nat) : Term.nil.binds s k = .nil := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Term.binds, ih, Term.bind]

theorem Term.binds_fn (s : Var → Term) (k : Nat) (f : String) (a : Term) :
    (Term.fn f a).binds s k = .fn f (a.binds s k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Term.binds, ih, Term.bind]

theorem Term.binds_pair (s : Var → Term) (k : Nat) (t u : Term) :
    (Term.pair t u).binds s k = .pair (t.binds s k) (u.binds s k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Term.binds, ih, Term.bind]

/-! ### Ground terms in the place of readers -/

/-- A substitution of ground terms for some readers. -/
def Inst (τ : Var → Term) : Prop := ∀ v, τ v = .var v ∨ Ground (τ v) ∧ ∃ n, v = .r n

theorem Inst.occ {τ : Var → Term} (h : Inst τ) (t : Term) (v : Var) :
    (t.bind τ).occ v ≤ t.occ v := by
  induction t with
  | var u =>
    rcases h u with e | ⟨e, _⟩
    · simp [Term.bind, e]
    · simp [Term.bind, e v]
  | nil => simp [Term.bind]
  | fn f a ih => exact ih
  | pair t u i₁ i₂ => simp only [Term.bind, Term.occ]; omega

theorem Inst.occ_w {τ : Var → Term} (h : Inst τ) (t : Term) (n : Nat) :
    (t.bind τ).occ (.w n) = t.occ (.w n) := by
  induction t with
  | var u =>
    rcases h u with e | ⟨e, m, rfl⟩
    · simp [Term.bind, e]
    · simp [Term.bind, e (.w n), Term.occ]
  | nil => rfl
  | fn f a ih => exact ih
  | pair t u i₁ i₂ => simp only [Term.bind, Term.occ]; omega

/-- The assigned terms with the ground terms in the place of the readers. -/
def Asg.inst (s : Asg) (τ : Var → Term) : Asg := s.map fun p => (p.1, p.2.bind τ)

theorem look_inst (s : Asg) (τ : Var → Term) (n : Nat) :
    look (s.inst τ) n = (look s n).map (Term.bind τ) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [Asg.inst, List.map, look] at ih ⊢
    split
    · rfl
    · exact ih

theorem Match.inst {τ : Var → Term} (h : Inst τ) {A H : Term} {g k : Asg} (M : Match A H g k) :
    Match A (H.bind τ) (g.inst τ) k := by
  induction M with
  | gw x t ht =>
    refine .gw x _ ?_
    cases t with
    | var v =>
      rcases h v with e | ⟨e, _⟩
      · simp only [Term.bind, e]; exact ht
      · exact e.notWriter
    | _ => trivial
  | hw y t ht =>
    have : τ (.w y) = .var (.w y) := by
      rcases h (.w y) with e | ⟨_, _, e⟩
      · exact e
      · cases e
    simp only [Term.bind, this]; exact .hw y t ht
  | nil => exact .nil
  | fn f _ ih => exact .fn f ih
  | pair _ _ i₁ i₂ =>
    simp only [Asg.inst, List.map_append] at i₁ i₂ ⊢
    exact .pair i₁ i₂

/-- The fixed point of the assignments is the same when the ground terms are the values of their
readers. -/
theorem binds_inst {s : Asg} {τ : Var → Term} (h : Inst τ)
    (hv : ∀ v, τ v = .var v ∨ ∃ k, τ v = (Term.var v).binds s.full k) :
    ∀ (j : Nat) (t : Term), Done s (t.binds s.full j) →
      (t.bind τ).binds (s.inst τ).full j = t.binds s.full j := by
  intro j
  induction j with
  | zero =>
    intro t d
    refine bind_var fun v hv' => ?_
    have := d v hv'
    rcases hv v with e | ⟨k, e⟩
    · exact e
    · rw [e]; exact Done.binds (fun u hu => by
        simp only [Term.occ] at hu
        split at hu
        · rename_i q; subst q; exact this
        · exact absurd rfl hu) k
  | succ j ih =>
    intro t
    induction t with
    | var v =>
      intro d
      rcases h v with e | ⟨g, _⟩
      · rw [Term.binds_succ] at d ⊢
        rw [show (Term.var v).bind τ = .var v from e, Term.binds_succ]
        simp only [Term.bind, Asg.full, look_inst] at d ⊢
        cases q : look s v.name with
        | none =>
          simp only [q, Option.map, Option.getD] at d ⊢
          have := ih (.var v) d
          rwa [show (Term.var v).bind τ = .var v from e] at this
        | some w =>
          simp only [q, Option.map, Option.getD] at d ⊢
          exact ih w d
      · show (τ v).binds _ _ = _
        rw [g.binds]
        rcases hv v with e | ⟨k, e⟩
        · rw [e] at g; have := g v; simp [Term.occ] at this
        · rw [e] at g ⊢; exact (g.done s).unique d
    | nil => intro _; simp only [Term.bind, Term.binds_nil]
    | fn f a i =>
      intro d
      rw [Term.binds_fn] at d
      simp only [Term.bind, Term.binds_fn]
      rw [i d]
    | pair t u i₁ i₂ =>
      intro d
      rw [Term.binds_pair] at d
      simp only [Term.bind, Term.binds_pair]
      rw [i₁ fun v hv => d v (by simp only [Term.occ]; omega),
        i₂ fun v hv => d v (by simp only [Term.occ]; omega)]

theorem AcyclicV.inst {s : Asg} (a : AcyclicV s) {τ : Var → Term} (h : Inst τ) :
    AcyclicV (s.inst τ) := by
  obtain ⟨rank, hr⟩ := a
  refine ⟨rank, fun p hp v hv => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact hr q hq v (by have := h.occ q.2 v; simp only at hv; omega)

theorem Done.inst {s : Asg} {τ : Var → Term} {t : Term} (d : Done s t) : Done (s.inst τ) t :=
  fun v hv => by rw [look_inst, d v hv]; rfl

/-! ### A Reduce with a guarded clause is a Reduce with an instantiation of it -/

/-- The value that a match gives to the reader `n?`. -/
def val (s : Asg) (k : Nat) (n : Nat) : Term := (Term.var (.r n)).binds s.full k

open Classical in
/-- The values in the place of the readers of the ground-guarded writers, after the renaming. -/
noncomputable def GClause.at (C : GClause) (ρ : Nat → Nat) (s : Asg) (k : Nat) : Var → Term
  | .w n => .var (.w n)
  | .r n => if ∃ x ∈ C.gr, ρ x = n then val s k n else .var (.r n)

section
variable {C : GClause} {ρ : Nat → Nat} {s : Asg} {k : Nat}

theorem GClause.at_inst (hg : ∀ n ∈ C.gr, Ground (val s k (ρ n))) : Inst (C.at ρ s k) := by
  intro v
  cases v with
  | w n => exact .inl rfl
  | r n =>
    by_cases h : ∃ x ∈ C.gr, ρ x = n
    · right
      refine ⟨?_, n, rfl⟩
      simp only [GClause.at, h, ite_true]
      obtain ⟨x, hx, rfl⟩ := h; exact hg x hx
    · left; simp only [GClause.at, h, ite_false]

theorem GClause.at_val (v : Var) :
    C.at ρ s k v = .var v ∨ ∃ j, C.at ρ s k v = (Term.var v).binds s.full j := by
  cases v with
  | w n => exact .inl rfl
  | r n =>
    by_cases h : ∃ x ∈ C.gr, ρ x = n
    · exact .inr ⟨k, by simp only [GClause.at, h, ite_true, val]⟩
    · exact .inl (by simp only [GClause.at, h, ite_false])

/-- The renaming of the instantiation is the instantiation of the renaming. -/
theorem GClause.ren_inst (inj : ∀ i j, ρ i = ρ j → i = j)
    (hg : ∀ n ∈ C.gr, Ground (val s k (ρ n))) (t : Term) :
    (t.bind (C.sub fun n => val s k (ρ n))).bind (renV ρ) = (t.bind (renV ρ)).bind (C.at ρ s k) := by
  induction t with
  | var v =>
    cases v with
    | w n => rfl
    | r n =>
      by_cases h : n ∈ C.gr
      · have : ∃ x ∈ C.gr, ρ x = ρ n := ⟨n, h, rfl⟩
        simp only [Term.bind, GClause.sub, h, ite_true, renV, GClause.at, this]
        exact (hg n h).bind _
      · have : ¬ ∃ x ∈ C.gr, ρ x = ρ n := by
          rintro ⟨x, hx, e⟩; exact h (inj _ _ e ▸ hx)
        simp only [Term.bind, GClause.sub, h, ite_false, renV, GClause.at, this]
  | nil => rfl
  | fn f a ih => simp only [Term.bind, ih]
  | pair t u i₁ i₂ => simp only [Term.bind, i₁, i₂]
end

theorem occs_map_le {f : Term → Term} {v : Var} (h : ∀ t : Term, (f t).occ v ≤ t.occ v) :
    ∀ B : List Term, occs v (B.map f) ≤ occs v B
  | [] => Nat.le_refl _
  | t :: B => by have := h t; have := occs_map_le h B; simp only [List.map, occs]; omega

/-- A Reduce with a guarded clause has the result of the Reduce with the clause in which each
reader of a ground-guarded writer has its value in its place.
Difference: none, a step of the proof.  Decision 140. -/
theorem GReduce.reduce {comp : Bool} {P : List GClause} {F : List Term} {c c' : Config}
    (r : GReduce comp P F c c') :
    ∃ G₁ G₂ A σ, c = ⟨G₁ ++ A :: G₂, σ⟩ ∧ ∃ C ∈ P, ∃ ρ m k,
      (∀ i j, ρ i = ρ j → i = j) ∧ Fresh (C.cl.ren ρ) c ∧ tmatch A (C.cl.ren ρ).head = some m ∧
      (∀ n ∈ C.gr, Ground (val (m.goal ++ m.head) k (ρ n))) ∧
      C.ok (fun n => val (m.goal ++ m.head) k (ρ n)) ∧
      OReduce comp [C.inst fun n => val (m.goal ++ m.head) k (ρ n)] F c c' := by
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, k, eP, _, inj, fr, fr', hm, ac, dB, dg, hg, ok, ac'⟩ := r
  refine ⟨G₁, G₂, A, σ, rfl, C, by simp [eP], ρ, m, k, inj, fr, hm, hg, ok, ?_⟩
  have hi := GClause.at_inst hg
  have rh := fun t => (GClause.ren_inst (C := C) inj hg t)
  have eh : ((C.inst fun n => val (m.goal ++ m.head) k (ρ n)).ren ρ).head =
      (C.cl.ren ρ).head.bind (C.at ρ (m.goal ++ m.head) k) := rh _
  have eb : ((C.inst fun n => val (m.goal ++ m.head) k (ρ n)).ren ρ).body =
      (C.cl.ren ρ).body.map (Term.bind (C.at ρ (m.goal ++ m.head) k)) := by
    simp only [Clause.ren, GClause.inst, List.map_map]
    exact List.map_congr_left fun t _ => rh t
  have hc : ∀ v, ((C.inst fun n => val (m.goal ++ m.head) k (ρ n)).ren ρ).occ v ≤
      (C.cl.ren ρ).occ v := by
    intro v
    have := hi.occ (C.cl.ren ρ).head v
    have := occs_map_le (fun t => hi.occ t v) (C.cl.ren ρ).body
    simp only [Clause.occ, eh, eb]; omega
  have M := Match.of_tmatch hm
  have hw : ∀ x ∈ C.gr, (C.cl.ren ρ).occ (.w (ρ x)) ≠ 0 := by
    intro x hx
    have a := C.mem x hx
    have := (occ_ren inj C.cl.head).1 x
    simp only [Clause.occ, Clause.ren]; omega
  -- the values of the writers of the head have none of these readers
  have eq : m.head.inst (C.at ρ (m.goal ++ m.head) k) = m.head := by
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
    have : p.2.bind (C.at ρ (m.goal ++ m.head) k) = p.2 := by
      refine bind_var fun v hv => ?_
      cases v with
      | w n => rfl
      | r n =>
        have : ¬ ∃ x ∈ C.gr, ρ x = n := by
          rintro ⟨x, hx, rfl⟩
          have a := (M.occ_le (.r (ρ x))).1
          have b := occA_pos hp hv
          have := (fr (.w (ρ x)) (hw x hx)).2.2.1
          simp only [Var.name, occs_append, occs] at this; omega
        simp only [GClause.at, this, ite_false]
    simp only [this, id]
  have es : (m.goal ++ m.head).inst (C.at ρ (m.goal ++ m.head) k) =
      m.goal.inst (C.at ρ (m.goal ++ m.head) k) ++ m.head := by
    refine (List.map_append).trans ?_
    exact congrArg (m.goal.inst (C.at ρ (m.goal ++ m.head) k) ++ ·) eq
  have M' := (M.inst hi).to_tmatch
  have fix := binds_inst hi (GClause.at_val (C := C) (ρ := ρ) (s := m.goal ++ m.head) (k := k)) k
  rw [es] at fix
  have ea : (m.goal.inst (C.at ρ (m.goal ++ m.head) k)).map (fun p => (p.1, p.2.binds
      (Asg.full (m.goal.inst (C.at ρ (m.goal ++ m.head) k) ++ m.head)) k)) =
      m.goal.map fun p => (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k) := by
    simp only [Asg.inst, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    exact congrArg (Prod.mk p.1) (fix p.2 (dg p hp))
  have ec : ((C.inst fun n => val (m.goal ++ m.head) k (ρ n)).ren ρ).body.map (fun B => B.binds
      (Asg.full (m.goal.inst (C.at ρ (m.goal ++ m.head) k) ++ m.head)) k) =
      (C.cl.ren ρ).body.map fun B => B.binds (Asg.full (m.goal ++ m.head)) k := by
    rw [eb, List.map_map]
    exact List.map_congr_left fun B hB => fix B (dB B hB)
  have fz : ∀ {c : Config}, Fresh (C.cl.ren ρ) c →
      Fresh ((C.inst fun n => val (m.goal ++ m.head) k (ρ n)).ren ρ) c := fun h v hv =>
    h v fun e => hv (Nat.eq_zero_of_le_zero (e ▸ hc v))
  have R := OReduce.mk (comp := comp) (F := F) G₁ G₂ A σ [] []
    (C.inst fun n => val (m.goal ++ m.head) k (ρ n)) ρ
    ⟨m.goal.inst (C.at ρ (m.goal ++ m.head) k), m.head⟩ k rfl (by simp) inj (fz fr) (fz fr')
    (by rw [eh]; exact M') (by rw [← es]; exact ac.inst hi)
    (by
      intro B hB
      rw [eb] at hB; obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hB
      rw [← es] at fix ⊢; rw [fix B (dB B hB')]; exact (dB B hB').inst)
    (by
      intro p hp
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
      rw [← es] at fix ⊢; simp only; rw [fix p.2 (dg p hp')]; exact (dg p hp').inst)
    (by simp only; rw [ea]; exact ac')
  simp only [ec, ea] at R
  exact R

/-- "Its terms are ground, so `(H :- B)θ` satisfies SO." -/
theorem GClause.SO.inst {C : GClause} (h : C.SO) {V : Nat → Term} (hV : ∀ n ∈ C.gr, Ground (V n)) :
    (C.inst V).SO := by
  have hi : Inst (C.sub V) := by
    intro v
    cases v with
    | w n => exact .inl rfl
    | r n =>
      by_cases e : n ∈ C.gr
      · exact .inr ⟨by simp only [GClause.sub, e, ite_true]; exact hV n e, n, rfl⟩
      · exact .inl (by simp only [GClause.sub, e, ite_false])
  intro v
  by_cases e : ∃ n ∈ C.gr, v = .r n
  · obtain ⟨n, hn, rfl⟩ := e
    have z : ∀ t : Term, (t.bind (C.sub V)).occ (.r n) = 0 := by
      intro t
      induction t with
      | var u =>
        cases u with
        | w m => simp [Term.bind, GClause.sub, Term.occ]
        | r m =>
          by_cases e : m ∈ C.gr
          · simp only [Term.bind, GClause.sub, e, ite_true]; exact hV m e _
          · have : m ≠ n := fun q => e (q ▸ hn)
            simp [Term.bind, GClause.sub, e, Term.occ, this]
      | nil => rfl
      | fn f a ih => exact ih
      | pair t u i₁ i₂ => simp only [Term.bind, Term.occ, i₁, i₂]
    have zs : ∀ B : List Term, occs (.r n) (B.map (Term.bind (C.sub V))) = 0 := by
      intro B
      induction B with
      | nil => rfl
      | cons t B ih => simp only [List.map, occs, z, ih]
    simp only [Clause.occ, GClause.inst, z, zs]; omega
  · have a := h v fun n hn q => e ⟨n, hn, q⟩
    have b := hi.occ C.cl.head v
    have c := occs_map_le (fun t => hi.occ t v) C.cl.body
    simp only [Clause.occ, GClause.inst] at a ⊢; omega

/-! ### The instantiation is well-typed -/

variable {S : Type} {D : TypeSys S}

/-- A ground term fits the state: "every functor and constant of `T` is at a consumed position". -/
def Fits (D : TypeSys S) (d : S) (t : Term) : Prop := Tm D (fun _ _ => False) true d t

/-- The states that the types give: `Γ` of the writers, and `Γ'` of the readers. -/
def stOf₂ (D : TypeSys S) (Γ Γ' : Nat → S) : Var → S
  | .w n => Γ n
  | .r n => D.dual (Γ' n)

/-- Definition (Well-Typed Clause with Subtyping), of a guarded clause.  A guard may narrow the type
of a writer: `Γ` has the type of the place of the writer, `Γ'` the narrower one, and a ground value
that fits the first and with which the guard succeeds fits the second.
Difference: reading.  Decision 140. -/
def GClauseT (D : TypeSys S) (procs : String → Option S) (C : GClause) : Prop :=
  ∃ Γ Γ' : Nat → S,
    (∃ p a d, C.cl.head = .fn p a ∧ procs p = some d ∧
      Tm D (Le D (stOf₂ D Γ Γ')) false (D.dual d) a) ∧
    (∀ B ∈ C.cl.body, GoalQ D procs (Le D (stOf₂ D Γ Γ')) B) ∧
    (∀ n, n ∉ C.gr → Γ' n = Γ n) ∧
    ∀ V, C.ok V → ∀ n ∈ C.gr, Ground (V n) → Fits D (D.dual (Γ n)) (V n) →
      Fits D (D.dual (Γ' n)) (V n)

theorem Tm.hasT {Γ : Nat → S} {t : Term} {b : Bool} {d : S} (h : Tm D (Le D (stOf D Γ)) b d t) :
    HasT D True Γ b d t := by
  induction t generalizing b d with
  | var v =>
    cases v with
    | w x => exact h
    | r x =>
      refine ⟨h.1, h.2.1, ?_⟩
      have := D.sub_dual (show D.Sub d (D.dual (Γ x)) from h.2.2)
      rwa [D.dual_dual] at this
  | nil => exact h
  | fn f a ih => obtain ⟨v, c, e, he, ha⟩ := h; exact ⟨v, fun _ => c, e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem Tm.ren {Θ Θ' : Var → S} {ρ : Nat → Nat} (ew : ∀ n, Θ' (.w (ρ n)) = Θ (.w n))
    (er : ∀ n, Θ' (.r (ρ n)) = Θ (.r n)) {t : Term} {b : Bool} {d : S} (h : Tm D (Le D Θ) b d t) :
    Tm D (Le D Θ') b d (t.bind (renV ρ)) := by
  induction t generalizing b d with
  | var v =>
    cases v with
    | w n => exact ⟨h.1, h.2.1, by unfold Le; rw [ew]; exact h.2.2⟩
    | r n => exact ⟨h.1, h.2.1, by unfold Le; rw [er]; exact h.2.2⟩
  | nil => exact h
  | fn f a ih => obtain ⟨v, c, e, he, ha⟩ := h; exact ⟨v, c, e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem Fits.down {d e : S} {t : Term} (s : D.Sub e d) (h : Fits D d t) : Fits D e t :=
  Tm.down s h fun _ _ _ _ _ q => q

/-- The ground value of a term has the type of the term: by induction on the number of
applications.  `link` is the step from the place of a writer to the state of its reader. -/
theorem Fits.binds {s : Asg} {Θ : Var → S} (hs : AsgL D Θ s)
    (op : ∀ p ∈ s, ∀ n, p.2.occ (.w n) ≠ 0 → look s n = none)
    (link : ∀ n j, Ground ((Term.var (.r n)).binds s.full j) →
      Fits D (D.dual (Θ (.w n))) ((Term.var (.r n)).binds s.full j) →
      Fits D (Θ (.r n)) ((Term.var (.r n)).binds s.full j)) :
    ∀ (k : Nat) (t : Term) (b : Bool) (d : S), Tm D (Le D Θ) b d t →
      (∀ n, t.occ (.w n) ≠ 0 → look s n = none) → Ground (t.binds s.full k) →
      Tm D (fun _ _ => False) b d (t.binds s.full k) := by
  intro k
  induction k with
  | zero => intro t b d h _ g; exact h.mono fun v _ hv _ => hv (g v)
  | succ k ih =>
    intro t
    induction t with
    | var v =>
      intro b d h o g
      cases e : look s v.name with
      | none =>
        have : Done s (.var v) := by
          intro u hu; simp only [Term.occ] at hu
          split at hu
          · rename_i q; subst q; exact e
          · exact absurd rfl hu
        rw [this.binds] at g; have := g v; simp [Term.occ] at this
      | some u =>
        cases v with
        | w n => have := o n (by simp [Term.occ]); simp only [Var.name] at e; rw [this] at e; cases e
        | r n =>
          have q : (Term.var (.r n)).binds s.full (k + 1) = u.binds s.full k := by
            rw [Term.binds_succ]; simp only [Term.bind, Asg.full, e, Option.getD]
          have m := look_mem e
          have f : Fits D (D.dual (Θ (.w n))) (u.binds s.full k) :=
            ih u true _ (hs _ m) (op _ m) (q ▸ g)
          have f' := link n (k + 1) g (q ▸ f)
          exact (f'.down h.2.2).weaken
    | nil => intro b d h _ _; rw [Term.binds_nil]; exact h
    | fn f a i =>
      intro b d h o g
      rw [Term.binds_fn] at g ⊢
      obtain ⟨v, c, e, he, ha⟩ := h
      exact ⟨v, c, e, he, i _ _ ha o g⟩
    | pair t u i₁ i₂ =>
      intro b d h o g
      rw [Term.binds_pair] at g ⊢
      obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h
      exact ⟨e₁, e₂, he,
        i₁ _ _ h₁ (fun n hn => o n (by simp only [Term.occ]; omega))
          (fun v => by have := g v; simp only [Term.occ] at this; omega),
        i₂ _ _ h₂ (fun n hn => o n (by simp only [Term.occ]; omega))
          (fun v => by have := g v; simp only [Term.occ] at this; omega)⟩

/-- Theorem (Soundness of Well-Typing), its paragraph *Guards*: "`T` fits the type of each `X?`",
and "`C′` is well-typed with subtyping".  `A` is typed, and `C` with it is matched.
Difference: none but those of `GClause`.  Decision 140. -/
theorem GClauseT.inst {procs : String → Option S} {C : GClause} (hC : GClauseT D procs C)
    {Δ : Var → S} (c : Coupled D Δ) {A : Term} (hA : GoalQ D procs (Ex Δ) A) {ρ : Nat → Nat}
    (inj : ∀ i j, ρ i = ρ j → i = j)
    (fr : ∀ v, (C.cl.ren ρ).occ v ≠ 0 → A.occ (.w v.name) = 0 ∧ A.occ (.r v.name) = 0) {m : MGU}
    (hm : tmatch A (C.cl.ren ρ).head = some m) {k : Nat}
    (op : ∀ p ∈ m.goal ++ m.head, ∀ n, p.2.occ (.w n) ≠ 0 → look (m.goal ++ m.head) n = none)
    (hg : ∀ n ∈ C.gr, Ground (val (m.goal ++ m.head) k (ρ n)))
    (ok : C.ok fun n => val (m.goal ++ m.head) k (ρ n)) :
    ClauseT D True procs (C.inst fun n => val (m.goal ++ m.head) k (ρ n)) := by
  classical
  obtain ⟨Γ, Γ', ⟨p, a, d, eH, hp, hH⟩, hB, hn, hok⟩ := hC
  generalize es : m.goal ++ m.head = s at *
  -- the states of the variables of the goal and of the clause
  let R : (Nat → S) → Nat → S := fun Γ j => if h : ∃ n, ρ n = j then Γ h.choose else Δ (.w j)
  have er : ∀ Γ n, R Γ (ρ n) = Γ n := by
    intro Γ n
    have h : ∃ n', ρ n' = ρ n := ⟨n, rfl⟩
    simp only [R, dite_eq_left h, inj _ _ h.choose_spec]
  let I : Nat → Prop := fun n => (C.cl.ren ρ).occ (.w n) + (C.cl.ren ρ).occ (.r n) ≠ 0
  let Θ : Var → S := fun v => if I v.name then stOf₂ D (R Γ) (R Γ') v else Δ v
  have new : ∀ v, (C.cl.ren ρ).occ v ≠ 0 → I v.name := by
    intro v hv; cases v <;> simp only [I, Var.name] <;> omega
  have old : ∀ v, A.occ v ≠ 0 → ¬ I v.name := by
    intro v hv hi
    have : ∃ u : Var, u.name = v.name ∧ (C.cl.ren ρ).occ u ≠ 0 := by
      by_cases e : (C.cl.ren ρ).occ (.w v.name) = 0
      · exact ⟨.r v.name, rfl, by simp only [I] at hi; omega⟩
      · exact ⟨.w v.name, rfl, e⟩
    obtain ⟨u, e, hu⟩ := this
    have := fr u hu; rw [e] at this
    cases v <;> simp only [Var.name] at this <;> omega
  have img : ∀ n, I n → ∃ x, ρ x = n := by
    intro n hi
    apply Classical.byContradiction; intro h
    have h' : ∀ x, ρ x ≠ n := fun x e => h ⟨x, e⟩
    have z : ∀ v : Var, v.name = n → (C.cl.ren ρ).occ v = 0 := by
      intro v e
      have a := occ_ren_out (ρ := ρ) v (by rw [e]; exact h') C.cl.head
      have b : occs v (C.cl.body.map (Term.bind (renV ρ))) = 0 := by
        generalize C.cl.body = B
        induction B with
        | nil => rfl
        | cons t B ih =>
          have := occ_ren_out (ρ := ρ) v (by rw [e]; exact h') t
          simp only [List.map, occs]; omega
      simp only [Clause.occ, Clause.ren]; omega
    have a := z (.w n) rfl; have b := z (.r n) rfl
    simp only [I] at hi; omega
  have guard_in : ∀ x ∈ C.gr, I (ρ x) := by
    intro x hx
    have a := C.mem x hx
    have := (occ_ren inj C.cl.head).1 x
    simp only [I, Clause.occ, Clause.ren]; omega
  -- the match is typed
  obtain ⟨p', a', d', eA, hp', hA⟩ := hA
  have M := Match.of_tmatch hm
  have eH' : (C.cl.ren ρ).head = .fn p (a.bind (renV ρ)) := by simp [Clause.ren, eH, Term.bind]
  have hA' : Tm D (Ex Θ) false d' a' := hA.mono fun v e hv q => by
    have : ¬ I v.name := old v (by rw [eA]; exact hv)
    unfold Ex at q ⊢; simp only [Θ, this, ite_false]; exact q
  have hH' : Tm D (Le D Θ) false (D.dual d) (a.bind (renV ρ)) :=
    (hH.ren (Θ := stOf₂ D Γ Γ') (Θ' := stOf₂ D (R Γ) (R Γ')) (ρ := ρ) (fun n => er Γ n)
      (fun n => congrArg D.dual (er Γ' n))).mono fun v e hv q => by
        have : I v.name := new v (by simp only [Clause.occ, eH', Term.occ]; omega)
        unfold Le at q ⊢; simp only [Θ, this, ite_true]; exact q
  have hs : AsgL D Θ s := by
    rw [eA, eH'] at M
    have T : AsgL D Θ m.goal ∧ AsgL D Θ m.head := by
      generalize m.goal = g at M ⊢
      generalize m.head = h at M ⊢
      cases M with
      | fn _ M =>
        rw [hp] at hp'; simp at hp'; subst hp'
        exact M.typedL hA' hH'
    rw [← es]; intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact T.1 q hq
    · exact T.2 q hq
  have link : ∀ n j, Ground ((Term.var (.r n)).binds s.full j) →
      Fits D (D.dual (Θ (.w n))) ((Term.var (.r n)).binds s.full j) →
      Fits D (Θ (.r n)) ((Term.var (.r n)).binds s.full j) := by
    intro n j g f
    by_cases hi : I n
    · obtain ⟨x, rfl⟩ := img n hi
      simp only [Θ, Var.name, hi, ite_true, stOf₂, er] at f ⊢
      by_cases hx : x ∈ C.gr
      · have q : (Term.var (.r (ρ x))).binds s.full j = val s k (ρ x) :=
          (g.done s).unique ((hg x hx).done s)
        rw [q] at f ⊢
        exact hok _ ok x hx (hg x hx) f
      · rw [hn x hx]; exact f
    · simp only [Θ, Var.name, hi, ite_false] at f ⊢
      exact f.down (c (.r n))
  -- each reader of a ground-guarded writer has its value in its place
  have key : ∀ (t : Term) (b : Bool) (e : S), Tm D (Le D (stOf₂ D Γ Γ')) b e t →
      Tm D (Le D (stOf D Γ)) b e (t.bind (C.sub fun n => val s k (ρ n))) := by
    intro t
    induction t with
    | var v =>
      intro b e h
      cases v with
      | w n => exact h
      | r n =>
        by_cases hx : n ∈ C.gr
        · simp only [Term.bind, GClause.sub, hx, ite_true]
          have h' : Tm D (Le D Θ) b e (.var (.r (ρ n))) := by
            refine ⟨h.1, h.2.1, ?_⟩
            have := h.2.2
            unfold Le at this ⊢
            simp only [Θ, Var.name, guard_in n hx, ite_true, stOf₂, er]; exact this
          exact (Fits.binds hs op link k _ b e h' (by intro n hn; simp [Term.occ] at hn)
            (hg n hx)).mono fun _ _ _ q => q.elim
        · simp only [Term.bind, GClause.sub, hx, ite_false]
          refine ⟨h.1, h.2.1, ?_⟩
          have := h.2.2
          unfold Le at this ⊢; simp only [stOf₂, hn n hx] at this; exact this
    | nil => intro b e h; exact h
    | fn f a i => intro b e h; obtain ⟨v, c, e, he, ha⟩ := h; exact ⟨v, c, e, he, i _ _ ha⟩
    | pair t u i₁ i₂ =>
      intro b e h; obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ _ _ h₁, i₂ _ _ h₂⟩
  refine ⟨Γ, ⟨p, _, d, by simp only [GClause.inst, eH, Term.bind], hp, (key _ _ _ hH).hasT⟩, ?_⟩
  intro B hB'
  obtain ⟨B, hb, rfl⟩ := List.mem_map.1 hB'
  obtain ⟨q, a₁, d₁, rfl, hq, h⟩ := hB B hb
  exact ⟨q, _, d₁, rfl, hq, (key _ _ _ h).hasT⟩

/-! ### Runs -/

theorem OReduce.mono {comp : Bool} {P P' : List Clause} {F : List Term} {c c' : Config}
    (h : ∀ C ∈ P, C ∈ P') (hg : ∀ C ∈ P', C.guarded = true) (r : OReduce comp P F c c') :
    OReduce comp P' F c c' := by
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, k, eP, _, a, b, c, d, e, f, g, i⟩ := r
  obtain ⟨Q₁, Q₂, eQ⟩ := List.append_of_mem (h C (by simp [eP]))
  exact .mk G₁ G₂ A σ Q₁ Q₂ C ρ m k eQ (fun C' hC' q => by
    rw [hg C' (by simp [eQ, hC'])] at q; cases q) a b c d e f g i

theorem OReach.mono {comp : Bool} {P P' : List Clause} {F G₀ : List Term} {c : Config}
    (h : ∀ C ∈ P, C ∈ P') (hg : ∀ C ∈ P', C.guarded = true) (r : OReach comp P F G₀ c) :
    OReach comp P' F G₀ c := by
  induction r with
  | init => exact .init
  | reduce _ s ih => exact .reduce ih (s.mono h hg)
  | communicate _ s ih => exact .communicate ih s

/-- The instantiations of the clauses of `P`. -/
def Insts (P : List GClause) (Q : List Clause) : Prop :=
  ∀ C' ∈ Q, ∃ C ∈ P, ∃ V, (∀ n ∈ C.gr, Ground (V n)) ∧ C' = C.inst V

theorem Insts.so {P : List GClause} (hS : ∀ C ∈ P, C.SO) {Q : List Clause} (h : Insts P Q) :
    ∀ C ∈ Q, C.SO := by
  intro C' hC'; obtain ⟨C, hC, V, hV, rfl⟩ := h C' hC'; exact (hS C hC).inst hV

/-- Each run with guarded clauses is a run with instantiations of them.
Difference: none.  Decision 140. -/
theorem GReach.insts {comp : Bool} {P : List GClause} {F G₀ : List Term} {c : Config}
    (r : GReach comp P F G₀ c) : ∃ Q, Insts P Q ∧ OReach comp Q F G₀ c := by
  induction r with
  | init => exact ⟨[], by simp [Insts], .init⟩
  | communicate _ s ih => obtain ⟨Q, h, r⟩ := ih; exact ⟨Q, h, .communicate r s⟩
  | reduce _ s ih =>
    obtain ⟨Q, h, r⟩ := ih
    obtain ⟨_, _, _, _, _, C, hC, ρ, m, k, _, _, _, hg, _, s⟩ := s.reduce
    have h' : Insts P (C.inst (fun n => val (m.goal ++ m.head) k (ρ n)) :: Q) := by
      intro C' hC'
      rcases List.mem_cons.1 hC' with rfl | hC'
      · exact ⟨C, hC, _, hg, rfl⟩
      · exact h C' hC'
    have g : ∀ C' ∈ C.inst (fun n => val (m.goal ++ m.head) k (ρ n)) :: Q, C'.guarded = true := by
      intro C' hC'; obtain ⟨_, _, _, _, rfl⟩ := h' C' hC'; rfl
    exact ⟨_, h', .reduce (r.mono (by simp +contextual) g) (s.mono (by simp) g)⟩

/-- Corollary (SO Preservation with Guards): "Proposition (SO Preservation) holds for programs of
guarded clauses satisfying SRSW."
Difference: those of `GClause`.  Decision 140. -/
theorem guarded_so_preservation {comp : Bool} {P : List GClause} (hS : ∀ C ∈ P, C.SO)
    {F G₀ : List Term} (h₀ : GoalSO G₀) {c : Config} (r : GReach comp P F G₀ c) :
    GoalSO c.goals := by
  obtain ⟨Q, h, r⟩ := r.insts
  exact original_so_preservation (h.so hS) h₀ r

/-- Each goal of a run is typed. -/
theorem OReach.typed {comp : Bool} {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D True procs C) (hS : ∀ C ∈ P, C.SO) {G₀ : List Term}
    (so : GoalSO G₀) {Γ₀ : Nat → S} (h₀ : ∀ t ∈ G₀, GoalT D True procs Γ₀ t) {c : Config}
    (r : OReach comp P G₀ G₀ c) :
    ∃ Δ, Coupled D Δ ∧ ∀ t ∈ c.goals, GoalQ D procs (Ex Δ) t := by
  obtain ⟨σ, r, _⟩ := r.marked hS so
  obtain ⟨_, Δ, _, s⟩ := r.proper.states hP hS so h₀
  exact ⟨Δ, s.coupled, s.goals⟩

/-- No writer in a value of a match has a value of the match. -/
theorem open_values {A : Term} {C : GClause} {ρ : Nat → Nat} {m : MGU} {k : Nat}
    (hS : (C.inst fun n => val (m.goal ++ m.head) k (ρ n)).SO)
    (sA : ∀ v, A.occ v ≤ 1) (inj : ∀ i j, ρ i = ρ j → i = j)
    (fr : ∀ v, (C.cl.ren ρ).occ v ≠ 0 → A.occ (.w v.name) = 0 ∧ A.occ (.r v.name) = 0)
    (hm : tmatch A (C.cl.ren ρ).head = some m)
    (hg : ∀ n ∈ C.gr, Ground (val (m.goal ++ m.head) k (ρ n))) :
    ∀ p ∈ m.goal ++ m.head, ∀ n, p.2.occ (.w n) ≠ 0 → look (m.goal ++ m.head) n = none := by
  have hi := GClause.at_inst hg
  have eh : ((C.inst fun n => val (m.goal ++ m.head) k (ρ n)).ren ρ).head =
      (C.cl.ren ρ).head.bind (C.at ρ (m.goal ++ m.head) k) := GClause.ren_inst inj hg _
  have eb : ((C.inst fun n => val (m.goal ++ m.head) k (ρ n)).ren ρ).body =
      (C.cl.ren ρ).body.map (Term.bind (C.at ρ (m.goal ++ m.head) k)) := by
    simp only [Clause.ren, GClause.inst, List.map_map]
    exact List.map_congr_left fun t _ => GClause.ren_inst inj hg t
  have hc : ∀ v, ((C.inst fun n => val (m.goal ++ m.head) k (ρ n)).ren ρ).occ v ≤
      (C.cl.ren ρ).occ v := by
    intro v
    have := hi.occ (C.cl.ren ρ).head v
    have := occs_map_le (fun t => hi.occ t v) (C.cl.ren ρ).body
    simp only [Clause.occ, eh, eb]; omega
  have M' := ((Match.of_tmatch hm).inst hi).to_tmatch
  rw [← eh] at M'
  obtain ⟨ap, _, og⟩ := Apart.of_match M' (hS.ren inj) sA fun v hv => fr v fun e =>
    hv (Nat.eq_zero_of_le_zero (e ▸ hc v))
  have lk : ∀ n, look (m.goal.inst (C.at ρ (m.goal ++ m.head) k)) n = none →
      look m.goal n = none := by
    intro n h; rw [look_inst] at h
    cases e : look m.goal n with
    | none => rfl
    | some _ => rw [e] at h; cases h
  intro p hp n hn
  rw [look_append]
  rcases List.mem_append.1 hp with hp | hp
  · have := og (p.1, p.2.bind (C.at ρ (m.goal ++ m.head) k)) (List.mem_map.2 ⟨p, hp, rfl⟩) n
      (by rw [hi.occ_w]; exact hn)
    simp only at this
    rw [lk n this.1, this.2]; rfl
  · have := ap.head p hp _ hn
    simp only at this
    rw [lk n (this.2 n rfl), show look m.head n = none from this.1]; rfl

/-- Each run with well-typed guarded clauses is a run with instantiations that are well-typed.
Difference: none.  Decision 140. -/
theorem GReach.typed_insts {comp : Bool} {procs : String → Option S} {P : List GClause}
    (hP : ∀ C ∈ P, GClauseT D procs C) (hS : ∀ C ∈ P, C.SO) {G₀ : List Term} (so : GoalSO G₀)
    {Γ₀ : Nat → S} (h₀ : ∀ t ∈ G₀, GoalT D True procs Γ₀ t) {c : Config}
    (r : GReach comp P G₀ G₀ c) :
    ∃ Q, Insts P Q ∧ (∀ C ∈ Q, ClauseT D True procs C) ∧ OReach comp Q G₀ G₀ c := by
  induction r with
  | init => exact ⟨[], by simp [Insts], by simp, .init⟩
  | communicate _ s ih => obtain ⟨Q, h, t, r⟩ := ih; exact ⟨Q, h, t, .communicate r s⟩
  | reduce _ s ih =>
    obtain ⟨Q, h, t, r⟩ := ih
    obtain ⟨G₁, G₂, A, σ, rfl, C, hC, ρ, m, k, inj, fr, hm, hg, ok, s⟩ := s.reduce
    obtain ⟨Δ, cΔ, ty⟩ := r.typed t (h.so hS) so h₀
    have sG := original_so_preservation (h.so hS) so r
    have fr' : ∀ v, (C.cl.ren ρ).occ v ≠ 0 → A.occ (.w v.name) = 0 ∧ A.occ (.r v.name) = 0 := by
      intro v hv
      have := fr v hv; simp only [occs_append, occs] at this; omega
    have op := open_values ((hS C hC).inst hg)
      (fun v => by have := sG v; simp only [occs_append, occs] at this; omega) inj fr' hm hg
    have ct := (hP C hC).inst cΔ (ty A (by simp)) inj fr' hm op hg ok
    have h' : Insts P (C.inst (fun n => val (m.goal ++ m.head) k (ρ n)) :: Q) := by
      intro C' hC'
      rcases List.mem_cons.1 hC' with rfl | hC'
      · exact ⟨C, hC, _, hg, rfl⟩
      · exact h C' hC'
    have g : ∀ C' ∈ C.inst (fun n => val (m.goal ++ m.head) k (ρ n)) :: Q, C'.guarded = true := by
      intro C' hC'; obtain ⟨_, _, _, _, rfl⟩ := h' C' hC'; rfl
    refine ⟨_, h', fun C' hC' => ?_, .reduce (r.mono (by simp +contextual) g) (s.mono (by simp) g)⟩
    rcases List.mem_cons.1 hC' with rfl | hC'
    · exact ct
    · exact t C' hC'

/-- Theorem (Soundness of Well-Typing): "If a typed GLP program `P = (Cs, D)` is well-typed with
subtyping, then every output path in its well-typed moded-atom semantics conforms to `D`", with
guards.
Difference: those of `GClause` and of `original_soundness_subtyping`.  Decision 140. -/
theorem guarded_soundness {comp : Bool} {procs : String → Option S} {P : List GClause}
    (hP : ∀ C ∈ P, GClauseT D procs C) (hS : ∀ C ∈ P, C.SO) {G₀ : List Term} (so : GoalSO G₀)
    {Γ₀ : Nat → S} (h₀ : ∀ t ∈ G₀, GoalT D True procs Γ₀ t) {c : Config}
    (r : GReach comp P G₀ G₀ c) (n : Nat) :
    ∀ t ∈ G₀, ∃ p a d, t.binds (Asg.full c.sub) n = .fn p a ∧ procs p = some d ∧ Conf D d a := by
  obtain ⟨Q, h, t, r⟩ := r.typed_insts hP hS so h₀
  exact original_soundness_subtyping t (h.so hS) so h₀ r n

/-! ### Deduction -/

/-- The ground terms under `θ`, with the values of the match in the place of the variables. -/
theorem inst_binds {s : Asg} {θ : Nat → Term} {K : Nat}
    (dK : ∀ t : Term, Done s (t.binds s.full K)) (t : Term) :
    t.inst (fun n => ((Term.var (.w n)).binds s.full K).inst θ) = (t.binds s.full K).inst θ := by
  induction t with
  | var v =>
    have e : ∀ n, ((Term.var (.w n)).binds s.full K).inst θ =
        ((Term.var (.r n)).binds s.full K).inst θ := by
      intro n
      cases e : look s n with
      | some u =>
        cases K with
        | zero => rfl
        | succ K => rw [Term.binds_succ, Term.binds_succ]; simp only [Term.bind, Asg.full, Var.name, e, Option.getD]
      | none =>
        have d : ∀ u : Var, u.name = n → Done s (.var u) := by
          intro u q w hw; simp only [Term.occ] at hw
          split at hw
          · rename_i q'; subst q'; rw [q]; exact e
          · exact absurd rfl hw
        rw [(d (.w n) rfl).binds, (d (.r n) rfl).binds]; rfl
    cases v with
    | w n => rfl
    | r n => exact e n
  | nil => rw [Term.binds_nil]; rfl
  | fn f a ih => rw [Term.binds_fn]; simp only [Term.inst, Term.bind] at ih ⊢; rw [ih]
  | pair t u i₁ i₂ =>
    rw [Term.binds_pair]; simp only [Term.inst, Term.bind] at i₁ i₂ ⊢; rw [i₁, i₂]

theorem GReduce.proves {comp : Bool} {P : List GClause} (hS : ∀ C ∈ P, C.SO) {F : List Term}
    {c c' : Config} (sG : GoalSO c.goals) (r : GReduce comp P F c c') {θ : Nat → Term}
    (hθ : Solves θ c'.sub) :
    Solves θ c.sub ∧
    ∀ t ∈ c.goals, Proves (P.map GClause.cl) (c'.goals.map (Term.inst θ)) (t.inst θ) := by
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, k, eP, _, inj, fr, _, hm, ac, dB, dg, _, _, _⟩ := r
  have hτ : Solves θ (m.goal.map fun p => (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k)) :=
    fun p hp => hθ p (List.mem_append_right _ hp)
  refine ⟨?_, ?_⟩
  · intro p hp
    cases comp with
    | false => exact hθ p (List.mem_append_left _ hp)
    | true =>
      have := hθ _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
      simp only at this
      rwa [inst_bind hτ] at this
  have M := Match.of_tmatch hm
  obtain ⟨K, dK⟩ := fixed_point_of_acyclic ac
  have sA : ∀ v, A.occ v ≤ 1 := fun v => by
    have := sG v; simp only [occs_append, occs] at this; omega
  have hC : C ∈ P := by simp [eP]
  have hd : ∀ n, doms n m.head ≠ 0 → ∃ x, ρ x = n ∧ C.cl.head.occ (.w x) ≠ 0 := by
    intro n h
    have a := (M.dom_le n).2
    apply Classical.byContradiction; intro e
    by_cases i : ∃ x, ρ x = n
    · obtain ⟨x, rfl⟩ := i
      have := (occ_ren inj C.cl.head).1 x
      exact e ⟨x, rfl, by simp only [Clause.ren] at a; omega⟩
    · have := occ_ren_out (ρ := ρ) (.w n) (fun x q => i ⟨x, q⟩) C.cl.head
      simp only [Clause.ren] at a; omega
  have hA : ∀ n, doms n m.head ≠ 0 → A.occ (.w n) = 0 ∧ A.occ (.r n) = 0 := by
    intro n h
    obtain ⟨x, rfl, hx⟩ := hd n h
    have a := (occ_ren inj C.cl.head).1 x
    have := fr (.w (ρ x)) (by simp only [Clause.occ, Clause.ren]; omega)
    simp only [Var.name, occs_append, occs] at this; omega
  have once : ∀ n, doms n (m.goal ++ m.head) ≤ 1 := by
    intro n
    rw [doms_append]
    have a := M.dom_le n; have b := sA (.w n)
    by_cases h : doms n m.head = 0
    · omega
    · have := hA n h
      obtain ⟨x, rfl, hx⟩ := hd n h
      have e := (occ_ren inj C.cl.head).1 x
      have f := hS C hC (.w x) (by intro _ _ q; cases q)
      simp only [Clause.occ, Clause.ren] at a f; omega
  generalize es : m.goal ++ m.head = s at *
  let θ' : Nat → Term := fun n => ((Term.var (.w n)).binds s.full K).inst θ
  have step : ∀ p ∈ s, θ' p.1 = (p.2.binds s.full K).inst θ := by
    intro p hp
    have e : look s p.1 = some p.2 := look_of_mem hp (once _)
    have : (Term.var (.w p.1)).binds s.full (K + 1) = p.2.binds s.full K := by
      rw [Term.binds_succ]; simp only [Term.bind, Asg.full, Var.name, e, Option.getD]
    have q : (Term.var (.w p.1)).binds s.full K = p.2.binds s.full K := by
      rw [← this]
      exact (dK _).unique (this ▸ dK p.2)
    show Term.inst θ _ = _; rw [q]
  have sol : Solves θ' s := fun p hp => (step p hp).trans (inst_binds dK p.2).symm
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
      rw [step _ hp]
      have hp' : (v.name, u) ∈ m.goal := by
        rw [← es] at hp
        rcases List.mem_append.1 hp with h | h
        · exact h
        · have a := doms_pos h
          have := hA v.name (by omega)
          cases v with
          | w n => exact absurd this.1 hv
          | r n => exact absurd this.2 hv
      have := hτ _ (List.mem_map.2 ⟨_, hp', rfl⟩)
      rw [show θ v.name = _ from this, (dg _ hp').unique (dK u)]
  have eq := M.inst_eq (θ := θ') (fun p hp => sol p (es ▸ List.mem_append_left _ hp))
    (fun p hp => sol p (es ▸ List.mem_append_right _ hp))
  have out : ∀ t, t ∈ G₁ ∨ t ∈ G₂ → Proves (P.map GClause.cl) ((G₁ ++ ((C.cl.ren ρ).body.map
      (fun B => B.binds s.full k) ++ G₂)).map (Term.inst θ)) (t.inst θ) := fun t h =>
    .hyp (List.mem_map.2 ⟨t, by rcases h with h | h <;> simp [h], rfl⟩)
  intro t ht
  simp only [List.mem_append, List.mem_cons] at ht
  rcases ht with ht | rfl | ht
  · exact out t (.inl ht)
  rotate_left
  · exact out t (.inr ht)
  rw [← eA, eq, show (C.cl.ren ρ).head.inst θ' = C.cl.head.inst fun n => θ' (ρ n) from inst_ren _]
  refine .clause C.cl _ (List.mem_map.2 ⟨C, hC, rfl⟩) fun B hB => ?_
  have hB' : B.bind (renV ρ) ∈ (C.cl.ren ρ).body := List.mem_map.2 ⟨B, hB, rfl⟩
  rw [← inst_ren (θ := θ'), show (B.bind (renV ρ)).inst θ' = _ from inst_binds dK _,
    (dK _).unique (dB _ hB')]
  refine .hyp (List.mem_map.2 ⟨_, ?_, rfl⟩)
  simp only [List.mem_append]
  exact .inr (.inl (List.mem_map.2 ⟨_, hB', rfl⟩))

/-- Proposition (cGLP Computation is Deduction), with guards: a logical consequence of `P/?`, the
clauses of `P` without their guards.
Difference: widening.  Decisions 128 and 140. -/
theorem guarded_deduction {comp : Bool} {P : List GClause} (hS : ∀ C ∈ P, C.SO)
    {F G₀ : List Term} (h₀ : GoalSO G₀) {c : Config} (r : GReach comp P F G₀ c) {θ : Nat → Term}
    (hθ : Solves θ c.sub) :
    ∀ t ∈ G₀, Proves (P.map GClause.cl) (c.goals.map (Term.inst θ)) (t.inst θ) := by
  induction r with
  | init => intro t ht; exact .hyp (List.mem_map.2 ⟨t, ht, rfl⟩)
  | reduce r s ih =>
    intro t ht
    obtain ⟨a, b⟩ := s.proves hS (guarded_so_preservation hS h₀ r) hθ
    refine (ih a t ht).trans fun u hu => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    exact b w hw
  | communicate _ s ih =>
    obtain ⟨G, σ, n, T, hT, hn⟩ := s
    intro t ht
    have e : (G.map (Term.bind (Asg.onR [(n, T)]))).map (Term.inst θ) = G.map (Term.inst θ) := by
      rw [List.map_map]
      refine List.map_congr_left fun u _ => ?_
      exact inst_bind (s := [(n, T)]) (by intro p hp; simp at hp; subst hp; exact hθ _ hT) u
    simp only at hθ ⊢
    rw [e]; exact ih hθ t ht

end Grassroots.GLP
