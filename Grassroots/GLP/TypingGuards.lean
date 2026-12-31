/-
TGLP, Theorem (Soundness of Well-Typing), of clauses with guards that are not defined.  Each
instantiation of a clause in a run is well-typed by the type of the unit goal that it reduces.
Source: EShapiro2/Moded-Types, branch revision, commit 10f9cf6, sections/glp-semantics.tex.
-/
import Grassroots.GLP.Guards
import Grassroots.GLP.TypingOriginal

namespace Grassroots.GLP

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

/-- Each goal of a run is typed. -/
theorem OReach.typed {comp : Bool} {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D True procs C) (hS : ∀ C ∈ P, C.SO) {G₀ : List Term}
    (so : GoalSO G₀) {Γ₀ : Nat → S} (h₀ : ∀ t ∈ G₀, GoalT D True procs Γ₀ t) {c : Config}
    (r : OReach comp P G₀ G₀ c) :
    ∃ Δ, Coupled D Δ ∧ ∀ t ∈ c.goals, GoalQ D procs (Ex Δ) t := by
  obtain ⟨σ, r, _⟩ := r.marked hS so
  obtain ⟨_, Δ, _, s⟩ := r.proper.states hP hS so h₀
  exact ⟨Δ, s.coupled, s.goals⟩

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

end Grassroots.GLP
