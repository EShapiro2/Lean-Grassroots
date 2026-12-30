/-
IGLP, Section dGLP, Lemma (τ is Correct): the image of an acyclic run of dGLP is a run of cGLP with
the Reduce that the paper of GLP has.
Source: EShapiro2/CGLP, branch revision, commit d6345ba, sections/dglp.tex.
-/
import Grassroots.GLP.Original

namespace Grassroots.GLP

/-! ### Ranks -/

/-- The variables of a term, and of its assignments, have ranks below `N`. -/
theorem Rw.rank {σ : Asg} {rank : Nat → Nat}
    (hr : ∀ p ∈ σ, ∀ v, p.2.occ v ≠ 0 → rank v.name < rank p.1) {t u : Term} (a : Rw σ t u)
    {N : Nat} (h : ∀ v, t.occ v ≠ 0 → rank v.name < N) : ∀ v, u.occ v ≠ 0 → rank v.name < N := by
  induction a with
  | refl => exact h
  | @var n T _ hm _ ih =>
    refine ih fun v hv => ?_
    have a := hr _ hm v hv; have b := h (.r n) (by simp [Term.occ])
    simp only [Var.name] at b; simp only at a; omega
  | fn f _ ih => exact ih h
  | @pair t u t' u' _ _ i₁ i₂ =>
    intro v hv
    simp only [Term.occ] at hv
    by_cases e : t'.occ v = 0
    · exact i₂ (fun v h' => h v (by simp only [Term.occ]; omega)) v (by omega)
    · exact i₁ (fun v h' => h v (by simp only [Term.occ]; omega)) v e

theorem Unf.acyclic {σ s : Asg} (a : Unf σ σ s) (h : AcyclicV σ) : AcyclicV s := by
  obtain ⟨rank, hr⟩ := h
  refine ⟨rank, fun p hp => ?_⟩
  obtain ⟨T, hT, b⟩ := a.mem (n := p.1) (U := p.2) hp
  exact b.rank hr (hr _ hT)

theorem Rw.occ_back {σ : Asg} {t u : Term} (a : Rw σ t u) (v : Var) (h : u.occ v ≠ 0) :
    t.occ v ≠ 0 ∨ occA v σ ≠ 0 := by
  induction a with
  | refl => exact .inl h
  | var hm _ ih =>
    rcases ih h with q | q
    · exact .inr (occA_pos hm q)
    · exact .inr q
  | fn f _ ih => exact ih h
  | @pair t u t' u' _ _ i₁ i₂ =>
    simp only [Term.occ] at h ⊢
    by_cases e : t'.occ v = 0
    · rcases i₂ (by omega) with q | q
      · left; omega
      · exact .inr q
    · rcases i₁ e with q | q
      · left; omega
      · exact .inr q

theorem Unf.occ_back {σ s s' : Asg} (a : Unf σ s s') (v : Var) (h : occA v s' ≠ 0) :
    occA v s ≠ 0 ∨ occA v σ ≠ 0 := by
  induction a with
  | nil => exact absurd rfl h
  | @cons n T U _ _ b _ ih =>
    simp only [occA] at h ⊢
    by_cases e : U.occ v = 0
    · rcases ih (by omega) with q | q
      · left; omega
      · exact .inr q
    · rcases b.occ_back v e with q | q
      · left; omega
      · exact .inr q

/-- Readers of which the values are applied `k` times: no reader with a value is left. -/
theorem readers_done {s : Asg} (a : AcyclicV s) :
    ∃ k, ∀ (t : Term) (n : Nat), doms n s ≠ 0 → (t.binds s.onR k).occ (.r n) = 0 := by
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
  have key : ∀ N, ∀ t : Term, (∀ n, t.occ (.r n) ≠ 0 → doms n s ≠ 0 → rank n < N) →
      ∀ n, doms n s ≠ 0 → (t.binds s.onR N).occ (.r n) = 0 := by
    intro N
    induction N with
    | zero =>
      intro t h n hn
      exact Classical.byContradiction fun e => absurd (h n e hn) (Nat.not_lt_zero _)
    | succ N ih =>
      intro t h
      rw [Term.binds_succ]
      refine ih _ ?_
      induction t with
      | var u =>
        intro n hv hn
        cases u with
        | w m => simp [Term.bind, Asg.onR, Term.occ] at hv
        | r m =>
          simp only [Term.bind, Asg.onR] at hv
          cases e : look s m with
          | none =>
            simp only [e, Option.getD, Term.occ] at hv
            split at hv
            · rename_i q; cases q; exact absurd (look_none.1 e) hn
            · exact absurd rfl hv
          | some T =>
            simp only [e, Option.getD] at hv
            have a := hr _ (look_mem e) _ hv
            have b := h m (by simp [Term.occ]) (by have := doms_pos (look_mem e); omega)
            simp only [Var.name] at a; omega
      | nil => intro n hv; exact absurd rfl hv
      | fn f _ i => exact i h
      | pair t u i₁ i₂ =>
        intro n hv hn
        simp only [Term.bind, Term.occ] at hv
        by_cases e : (t.bind s.onR).occ (.r n) = 0
        · exact i₂ (fun v h' => h v (by simp only [Term.occ]; omega)) n (by omega) hn
        · exact i₁ (fun v h' => h v (by simp only [Term.occ]; omega)) n e hn
  refine ⟨N, fun t => key N t fun n _ hn => ?_⟩
  cases e : look s n with
  | none => exact absurd (look_none.1 e) hn
  | some T => exact hN _ (look_mem e)

theorem occ_bind_of {s : Var → Term} {t : Term} {u v : Var} (h : t.occ v ≠ 0)
    (h' : (s v).occ u ≠ 0) : (t.bind s).occ u ≠ 0 := by
  induction t with
  | var w =>
    simp only [Term.occ] at h; split at h
    · rename_i e; subst e; exact h'
    · exact absurd rfl h
  | nil => exact absurd rfl h
  | fn f _ ih => exact ih h
  | pair t w i₁ i₂ =>
    simp only [Term.occ, Term.bind] at h ⊢
    by_cases e : t.occ v = 0
    · have := i₂ (by omega); omega
    · have := i₁ e; omega

/-- The writer mgu is acyclic if the assignments that the marked rule adds are. -/
theorem AcyclicV.mgu {A : Term} {C : Clause} {m : MGU} (hm : tmatch A C.head = some m)
    (so : C.SO) (ap : Apart m.goal m.head) (h : AcyclicV (m.goal.close m.head)) :
    AcyclicV (m.goal ++ m.head) := by
  have M := Match.of_tmatch hm
  generalize m.goal = g at *
  generalize m.head = h' at *
  obtain ⟨rank, hr⟩ := h
  -- a bound of the ranks of the variables of a term
  have bd : ∀ t : Term, ∃ N, (∀ v, t.occ v ≠ 0 → rank v.name < N) ∧
      ∀ K, (∀ v, t.occ v ≠ 0 → rank v.name < K) → N ≤ K := by
    intro t
    induction t with
    | var v =>
      refine ⟨rank v.name + 1, fun u hu => ?_, fun K h => h v (by simp [Term.occ])⟩
      simp only [Term.occ] at hu; split at hu
      · rename_i e; subst e; omega
      · exact absurd rfl hu
    | nil => exact ⟨0, fun v h => absurd rfl h, fun _ _ => Nat.zero_le _⟩
    | fn f _ ih => exact ih
    | pair t u i₁ i₂ =>
      obtain ⟨a, a₁, a₂⟩ := i₁; obtain ⟨b, b₁, b₂⟩ := i₂
      refine ⟨max a b, fun v hv => ?_, fun K h => ?_⟩
      · simp only [Term.occ] at hv
        by_cases e : t.occ v = 0
        · have := b₁ v (by omega); omega
        · have := a₁ v e; omega
      · have := a₂ K fun v h' => h v (by simp only [Term.occ]; omega)
        have := b₂ K fun v h' => h v (by simp only [Term.occ]; omega)
        omega
  let rank' : Nat → Nat := fun n => match look h' n with
    | some T => 2 * (bd T).choose + 1
    | none => 2 * rank n + 2
  have rn : ∀ n, look h' n = none → rank' n = 2 * rank n + 2 := fun n e => by simp only [rank', e]
  refine ⟨rank', fun p hp v hv => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · have hx : look h' p.1 = none := by
      apply Classical.byContradiction; intro e
      have := look_none.1 (ap.names _ e); have := doms_pos (n := p.1) (t := p.2) hp; omega
    rw [rn _ hx]
    have gc := hr _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    simp only at gc
    cases e : look h' v.name with
    | none =>
      rw [rn _ e]
      have := gc v (occ_bind_of (u := v) hv (by cases v <;> simp_all [Asg.onR, Var.name, Term.occ]))
      omega
    | some T =>
      cases v with
      | w n => have := (ap.goal p hp _ hv).2 n rfl; simp only [Var.name] at e; rw [this] at e; cases e
      | r n =>
        simp only [Var.name] at e ⊢
        simp only [rank', e]
        have := (bd T).choose_spec.2 (rank p.1) fun u hu =>
          gc u (occ_bind_of (u := u) hv (by simpa [Asg.onR, e] using hu))
        omega
  · have e : look h' p.1 = some p.2 := look_of_mem hp (by
      have := M.dom_le p.1; have := so (.w p.1); simp only [Clause.occ] at this; omega)
    rw [rn _ (ap.head p hp v hv).1]
    simp only [rank', e]
    have := (bd p.2).choose_spec.1 v hv
    omega

/-! ### One Reduce of dGLP -/

/-- A Reduce of the marked rule, with acyclic assignments after it, and a configuration of the
paper's rule with the same goals in some order: the paper's rule has the Reduce of the same goal
with the same clause. -/
theorem Reduce.original {comp : Bool} {P : List Clause} (hP : ∀ C ∈ P, C.SO) {c d o : Config}
    (s : Reduce P c d) (ac : AcyclicV d.sub) (so : GoalSO c.goals) (hp : o.goals.Perm c.goals)
    (U : Unf c.sub c.sub o.sub) :
    ∃ o' K, OReduce comp P [] o o' ∧ o'.goals.Perm K ∧ Rws d.sub d.goals K ∧
      Unf d.sub d.sub o'.sub := by
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, eP, hf, inj, fr, hm⟩ := s
  obtain ⟨G, σo⟩ := o
  simp only at hp U ac so
  obtain ⟨H₁, H₂, rfl⟩ := List.append_of_mem (hp.mem_iff.2 (by simp : A ∈ G₁ ++ A :: G₂))
  have q : (H₁ ++ H₂).Perm (G₁ ++ G₂) :=
    (List.perm_cons A).1 ((List.perm_middle.symm.trans hp).trans List.perm_middle)
  have sC : (C.ren ρ).SO := (hP C (by simp [eP])).ren inj
  have fro : Fresh (C.ren ρ) ⟨H₁ ++ A :: H₂, σo⟩ := by
    intro v hv
    obtain ⟨a, b, c, d, e⟩ := fr v hv
    simp only at a b c d e ⊢
    refine ⟨by rw [U.doms]; exact a, by rw [occs_perm hp]; exact b, by rw [occs_perm hp]; exact c,
      ?_, ?_⟩ <;> apply Classical.byContradiction <;> intro h <;>
      rcases U.occ_back _ h with q | q <;> omega
  simp only [GoalSO, occs_append, occs] at so
  obtain ⟨ap, oB, og⟩ := Apart.of_match hm sC (fun v => by have := so v; omega) (fun v hv => by
    have := fr v hv; simp only [occs_append, occs] at this; omega)
  have fr0 : Fresh (C.ren ρ) ⟨[], []⟩ := fun v _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have acg : AcyclicV (m.goal.close m.head) := by
    obtain ⟨rank, hr⟩ := ac; exact ⟨rank, fun p hp => hr p (by simp [hp])⟩
  have acm := AcyclicV.mgu hm sC ap acg
  obtain ⟨k, hk⟩ := fixed_point_of_acyclic acm
  have inj' : ∀ p ∈ m.goal.close m.head, p ∈ σ ++ m.goal.close m.head := fun p hp => by simp [hp]
  have rw₁ : ∀ p ∈ m.goal, Rw (σ ++ m.goal.close m.head) (p.2.bind m.head.onR)
      (p.2.binds (Asg.full (m.goal ++ m.head)) k) := fun p hp =>
    (Rw.of_binds ap k (og p hp) (hk _)).mono inj'
  have U' : Unf (σ ++ m.goal.close m.head) (σ ++ m.goal.close m.head) (σo.join comp
      (m.goal.map fun p => (p.1, p.2.binds (Asg.full (m.goal ++ m.head)) k))) := by
    cases comp with
    | false => exact Unf.append (U.mono fun p hp => by simp [hp]) (Unf.map (s := m.goal) rw₁)
    | true =>
      refine Unf.append (Unf.map_right (f := Term.bind _) (fun t => Rw.bind ?_ t)
        (U.mono fun p hp => by simp [hp])) (Unf.map (s := m.goal) rw₁)
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact .var (inj' _ (List.mem_map.2 ⟨q, hq, rfl⟩)) (rw₁ q hq)
  refine ⟨_, G₁ ++ ((C.ren ρ).body.map (fun B => B.binds (Asg.full (m.goal ++ m.head)) k) ++ G₂),
    .mk H₁ H₂ A σo P₁ P₂ C ρ m k eP hf inj fro fr0 hm acm (fun B _ => hk B) (fun p _ => hk p.2)
      (U'.acyclic ac), ?_, ?_, U'⟩
  · simp only
    generalize (C.ren ρ).body.map (fun B => B.binds (Asg.full (m.goal ++ m.head)) k) = B
    have a : ∀ X Y : List Term, (X ++ (B ++ Y)).Perm (B ++ (X ++ Y)) := by
      intro X Y
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.perm_append_comm).append_right Y
    exact (a _ _).trans ((q.append_left B).trans (a _ _).symm)
  · have r : ∀ G : List Term, Rws (σ ++ m.goal.close m.head) G G := by
      intro G; induction G with
      | nil => exact .nil
      | cons t G ih => exact .cons (.refl t) ih
    have ap2 : ∀ {X X' Y Y' : List Term}, Rws (σ ++ m.goal.close m.head) X X' →
        Rws (σ ++ m.goal.close m.head) Y Y' → Rws (σ ++ m.goal.close m.head) (X ++ Y) (X' ++ Y') := by
      intro X X' Y Y' h h'
      induction h with
      | nil => exact h'
      | cons a _ ih => exact .cons a ih
    exact ap2 (r _) (ap2 (Rws.map fun B hB => (Rw.of_binds ap k (oB B hB) (hk B)).mono inj') (r _))

/-! ### Runs of dGLP -/

theorem OReach.closed {comp : Bool} {P : List Clause} (hP : ∀ C ∈ P, C.SO) {F G₀ : List Term}
    (h₀ : GoalSO G₀) : Closed (OReach comp P F G₀) :=
  ⟨fun _ r => original_so_preservation hP h₀ r, fun _ _ r s => .communicate r s⟩

theorem rounds_map (σ : Asg) (n : Nat) : ∀ G : List Term,
    rounds σ n G = G.map fun t => t.binds σ.onR n := by
  induction n with
  | zero => intro G; simp [rounds, Term.binds]
  | succ n ih =>
    intro G
    simp only [rounds, ih, List.map_map]
    exact List.map_congr_left fun t _ => (Term.binds_succ _ n t).symm

theorem Rw.readers (σ : Asg) (n : Nat) (t : Term) : Rw σ t (t.binds σ.onR n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact ih.trans (Rw.bind (fun p hp => .var hp (.refl _)) _)

/-- Values that are themselves reached by values. -/
theorem Rw.of_unf {σ s : Asg} (U : Unf σ σ s) {t u : Term} (a : Rw s t u) : Rw σ t u := by
  induction a with
  | refl => exact .refl _
  | var hm _ ih => obtain ⟨T, hT, b⟩ := U.mem hm; exact .var hT (b.trans ih)
  | fn f _ ih => exact .fn f ih
  | pair _ _ i₁ i₂ => exact .pair i₁ i₂

theorem Rws.unique {σ : Asg} (once : ∀ n, doms n σ ≤ 1) {G H K : List Term} (a : Rws σ G H)
    (b : Rws σ G K) (nH : ∀ n, doms n σ ≠ 0 → occs (.r n) H = 0)
    (nK : ∀ n, doms n σ ≠ 0 → occs (.r n) K = 0) : H = K := by
  induction a generalizing K with
  | nil => cases b; rfl
  | cons h _ ih =>
    cases b with
    | cons h' b =>
      simp only [occs] at nH nK
      rw [h.unique once h' (fun n hn => by have := nH n hn; omega)
        (fun n hn => by have := nK n hn; omega),
        ih b (fun n hn => by have := nH n hn; omega) (fun n hn => by have := nK n hn; omega)]

theorem Rws.then_map {σ : Asg} {f : Term → Term} (hf : ∀ t, Rw σ t (f t)) {G H : List Term}
    (a : Rws σ G H) : Rws σ G (H.map f) := by
  induction a with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.trans (hf _)) ih

/-- Lemma (`τ` is Correct), "Image", of the rule of the paper: each dGLP run whose assignments are
acyclic has a run of cGLP to the same goals, in some order.  The assignments of the two are of the
same readers, and those of cGLP have some values in the place of their readers.
Difference: narrowing, to the image; `dglp_progress` and `dglp_waiting` are of the liveness.
Decision 134. -/
theorem original_dglp_image {comp : Bool} {P : List Clause} (hP : ∀ C ∈ P, C.SO) {G₀ : List Term}
    (h₀ : GoalSO G₀) {d : DConf} (r : DReach P G₀ d) (ac : AcyclicV d.sub) :
    ∃ c, OReach comp P [] G₀ c ∧ c.goals.Perm d.toC.goals ∧ Unf d.sub d.sub c.sub := by
  induction r with
  | init => exact ⟨_, .init, by simp [DConf.toC], .nil⟩
  | step r' s ih =>
    have r := DReach.step r' s
    cases s with
    | suspend A Q S F σ _ _ =>
      obtain ⟨c, r, hp, U⟩ := ih ac
      refine ⟨c, r, hp.trans ?_, U⟩
      simp only [DConf.toC, List.cons_append]; exact List.perm_middle.symm
    | fail A Q S F σ _ _ =>
      obtain ⟨c, r, hp, U⟩ := ih ac
      refine ⟨c, r, hp.trans ?_, U⟩
      simp only [DConf.toC, List.cons_append]
      rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_middle.symm
    | reduce A Q R S S' F B σ σ' n s hS _ hN =>
      simp only at ac
      have ac₀ : AcyclicV σ := by
        obtain ⟨rank, hr⟩ := ac
        exact ⟨rank, fun p hp => hr p (Reach.sub_mono s p hp)⟩
      obtain ⟨c, rc, hp, U⟩ := ih ac₀
      have so : GoalSO (A :: (Q ++ (S ++ F))) := fun v => by
        have := original_so_preservation hP h₀ rc v
        rw [occs_perm hp] at this; exact this
      obtain ⟨o, K, so', pK, rw, U'⟩ := s.original (comp := comp) hP ac so hp U
      simp only [List.nil_append] at rw U'
      have once : ∀ n, doms n σ' ≤ 1 := by
        obtain ⟨c, rc, _, he⟩ := dglp_image hP h₀ r
        have := (sub_functional hP h₀ rc).1
        rw [he] at this; exact this
      -- the readers take their values in the run of the paper's rule
      obtain ⟨k, hk⟩ := readers_done (U'.acyclic ac)
      obtain ⟨G, σo⟩ := o
      simp only at pK U' hk
      have r1 : OReach comp P [] G₀ ⟨G.map fun t => t.binds σo.onR k, σo⟩ := by
        have a : Rws σo (G.map id) (G.map fun t => t.binds σo.onR k) :=
          Rws.map fun t _ => Rw.readers σo k t
        have := a.settle (OReach.closed hP h₀) [] [] (by simpa using rc.reduce so')
        simpa using this
      have p : (B ++ (Q ++ (S ++ F))).Perm (Q ++ B ++ R ++ (S' ++ F)) := by
        have a : (S ++ F).Perm (R ++ (S' ++ F)) := by
          rw [← List.append_assoc]; exact hS.append_right F
        have b : (B ++ (Q ++ (S ++ F))).Perm (Q ++ B ++ (S ++ F)) := by
          rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
        have := b.trans (a.append_left (Q ++ B))
        simpa only [List.append_assoc] using this
      have zero : ∀ (n : Nat) (H : List Term), doms n σ' ≠ 0 →
          occs (.r n) (H.map fun t => t.binds σo.onR k) = 0 := by
        intro n H hn
        induction H with
        | nil => rfl
        | cons t H ih =>
          simp only [List.map, occs, ih, hk t n (by rw [U'.doms]; exact hn)]
      have e : (K.map fun t => t.binds σo.onR k) = rounds σ' n (B ++ (Q ++ (S ++ F))) := by
        refine Rws.unique once
          (rw.then_map (f := fun t => t.binds σo.onR k) fun t => (Rw.readers σo k t).of_unf U') ?_
          (fun n hn => zero n K hn) (fun m hm => ?_)
        · rw [rounds_map]
          have := Rws.map (σ := σ') (f := id) (g := fun t => t.binds σ'.onR n)
            (B := B ++ (Q ++ (S ++ F))) fun t _ => Rw.readers σ' n t
          rwa [List.map_id] at this
        · rw [occs_perm (rounds_perm σ' n p)]; exact hN m hm
      refine ⟨_, r1, ?_, U'⟩
      have := (pK.map fun t => t.binds σo.onR k).trans
        ((List.Perm.of_eq e).trans (rounds_perm σ' n p))
      simpa only [DConf.toC, rounds_append, List.append_assoc] using this

end Grassroots.GLP
