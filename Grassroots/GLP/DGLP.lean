/-
IGLP, Section dGLP: Definition (dGLP Transition System), with Reduce repaired, and the image of
Lemma (τ is Correct).
Source: EShapiro2/CGLP, commit d04bfa4, sections/dglp.tex and concurrent-glp.tex.
-/
import Grassroots.GLP.Deduction

namespace Grassroots.GLP

/-! ### All values at once, however many times, are Communicate transitions -/

/-- `n` rounds: each reader that has a value takes it. -/
def rounds (σ : Asg) : Nat → List Term → List Term
  | 0, G => G
  | n + 1, G => rounds σ n (G.map (Term.bind σ.onR))

theorem bind_bind (s : Var → Term) (u : Var → Term) (t : Term) :
    (t.bind s).bind u = t.bind fun v => (s v).bind u := by
  induction t with
  | var v => rfl
  | nil => rfl
  | fn f a ih => simp only [Term.bind, ih]
  | pair t u i₁ i₂ => simp only [Term.bind, i₁, i₂]

theorem bind_congr {s u : Var → Term} {t : Term} (h : ∀ v, t.occ v ≠ 0 → s v = u v) :
    t.bind s = t.bind u := by
  induction t with
  | var v => exact h v (by simp [Term.occ])
  | nil => rfl
  | fn f a ih => simp only [Term.bind]; rw [ih h]
  | pair t u i₁ i₂ =>
    simp only [Term.bind]
    rw [i₁ fun v hv => h v (by simp only [Term.occ]; omega),
      i₂ fun v hv => h v (by simp only [Term.occ]; omega)]

theorem bind_var {s : Var → Term} {t : Term} (h : ∀ v, t.occ v ≠ 0 → s v = .var v) :
    t.bind s = t := by
  rw [bind_congr h]
  clear h
  induction t with
  | var v => rfl
  | nil => rfl
  | fn f a ih => simp only [Term.bind]; rw [ih]
  | pair t u i₁ i₂ => simp only [Term.bind]; rw [i₁, i₂]

theorem Comms.trans {n m : Nat} {a b c : Config} (r : Comms n a b) (s : Comms m b c) :
    Comms (n + m) a c := by
  induction r with
  | nil => simpa using s
  | @cons n _ _ _ x _ ih =>
    have := Comms.cons x (ih s)
    rwa [show n + m + 1 = n + 1 + m by omega] at this

theorem doms_filter (f : Nat × Term → Bool) (n : Nat) : ∀ σ : Asg,
    doms n (σ.filter f) ≤ doms n σ
  | [] => by simp
  | (m, t) :: σ => by
    have := doms_filter f n σ
    rw [List.filter_cons]
    split <;> simp only [doms] <;> omega

/-- One round is as many Communicate transitions as there are readers with a value in the goal. -/
theorem round_comms {c : Config} {live : Asg} (i : InvL c live) :
    ∃ n, Comms n c ⟨c.goals.map (Term.bind c.sub.onR), c.sub⟩ ∧ (¬ c.Normal → n ≠ 0) := by
  obtain ⟨G, σ⟩ := c
  obtain ⟨⟨dead, hp, _, h1, h2, _⟩, ho, _⟩ := i
  simp only at *
  -- the assignments `s` whose readers are in the goal
  have key : ∀ s : Asg, (∀ p ∈ s, p ∈ σ ∧ occs (.r p.1) G ≠ 0) → (∀ n, doms n s ≤ 1) →
      ∃ n, Comms n ⟨G, σ⟩ ⟨G.map (Term.bind (Asg.onR s)), σ⟩ ∧ n = s.length := by
    intro s
    induction s with
    | nil =>
      intro _ _
      refine ⟨0, ?_, rfl⟩
      have : G.map (Term.bind (Asg.onR [])) = G := by
        conv => rhs; rw [← List.map_id G]
        refine List.map_congr_left fun t _ => bind_var fun v _ => ?_
        cases v <;> rfl
      rw [this]; exact .nil _
    | cons p s ih =>
      intro hs hd
      obtain ⟨x, T⟩ := p
      obtain ⟨n, r, hn⟩ := ih (fun p hp => hs p (by simp [hp]))
        (fun n => by have := hd n; simp only [doms] at this; omega)
      obtain ⟨hx, hxG⟩ := hs (x, T) (by simp)
      have ln : look s x = none := by
        cases e : look s x with
        | none => rfl
        | some U =>
          have := doms_pos (look_mem e); have := hd x
          simp only [doms, ite_true] at this; omega
      -- the values in `s` do not have the reader `x`
      have noT : ∀ q ∈ s, q.2.occ (.r x) = 0 := by
        intro q hq
        obtain ⟨a, b⟩ := hs q (by simp [hq])
        have ql : q ∈ live := by
          rcases (hp q).1 a with h | h
          · exact h
          · have := h2 q h; omega
        exact occA_mem ql (by have := h1 (.r x); simp only at hxG; omega)
      have comp : ∀ t : Term, (t.bind (Asg.onR s)).bind (Asg.onR [(x, T)]) =
          t.bind (Asg.onR ((x, T) :: s)) := by
        intro t
        rw [bind_bind]
        refine bind_congr fun v _ => ?_
        cases v with
        | w n => rfl
        | r n =>
          simp only [Asg.onR]
          cases e : look s n with
          | none => simp only [Option.getD, Term.bind, Asg.onR, look, e]
          | some U =>
            have hne : x ≠ n := by intro h; subst h; rw [ln] at e; cases e
            simp only [Option.getD, look, hne, ite_false, e]
            refine bind_var fun v hv => ?_
            cases v with
            | w _ => rfl
            | r m =>
              have : x ≠ m := by
                intro h; subst h; exact hv (noT _ (look_mem e))
              simp [Asg.onR, look, this]
      have occ' : occs (.r x) (G.map (Term.bind (Asg.onR s))) ≠ 0 := by
        have : ∀ B : List Term, occs (.r x) B ≤ occs (.r x) (B.map (Term.bind (Asg.onR s))) := by
          have t1 : ∀ t : Term, t.occ (.r x) ≤ (t.bind (Asg.onR s)).occ (.r x) := by
            intro t
            induction t with
            | var v =>
              cases v with
              | w _ => simp [Term.occ]
              | r m =>
                by_cases h : m = x
                · subst h; simp [Term.bind, Asg.onR, ln]
                · simp [Term.occ, h]
            | nil => simp [Term.occ]
            | fn f a ih => exact ih
            | pair t u i₁ i₂ => simp only [Term.bind, Term.occ]; omega
          intro B
          induction B with
          | nil => simp [occs]
          | cons t B ih => have := t1 t; simp only [List.map, occs]; omega
        have := this G; simp only at hxG; omega
      have st := Communicate.mk (G.map (Term.bind (Asg.onR s))) σ x T hx occ'
      rw [List.map_map] at st
      have e : G.map (Term.bind (Asg.onR [(x, T)]) ∘ Term.bind (Asg.onR s)) =
          G.map (Term.bind (Asg.onR ((x, T) :: s))) := List.map_congr_left fun t _ => comp t
      rw [e] at st
      exact ⟨n + 1, r.trans (.cons st (.nil _)), by simp [hn]⟩
  let s : Asg := σ.filter fun p => occs (.r p.1) G ≠ 0
  have hs : ∀ p ∈ s, p ∈ σ ∧ occs (.r p.1) G ≠ 0 := by
    intro p h; simpa [s, List.mem_filter] using h
  have hdom : ∀ n, doms n s ≤ doms n σ := by
    intro n
    exact doms_filter _ n σ
  obtain ⟨n, r, hn⟩ := key s hs fun n => Nat.le_trans (hdom n) (ho n)
  have e : G.map (Term.bind s.onR) = G.map (Term.bind σ.onR) := by
    refine List.map_congr_left fun t ht => bind_congr fun v hv => ?_
    cases v with
    | w _ => rfl
    | r m =>
      have hm := occs_pos' ht hv
      simp only [Asg.onR]
      have : look s m = look σ m := by
        cases e : look σ m with
        | none =>
          cases e' : look s m with
          | none => rfl
          | some T =>
            have := look_of_mem (hs _ (look_mem e')).1 (ho m); rw [e] at this; cases this
        | some T =>
          have : (m, T) ∈ s := by
            simp only [s, List.mem_filter]; exact ⟨look_mem e, by simpa using hm⟩
          exact look_of_mem this (Nat.le_trans (hdom m) (ho m))
      rw [this]
  rw [e] at r
  refine ⟨n, r, fun nn h0 => nn fun m hm => ?_⟩
  have s0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  apply Classical.byContradiction; intro hc
  cases l : look σ m with
  | none => exact hm (look_none.1 l)
  | some T =>
    have : (m, T) ∈ s := by
      simp only [s, List.mem_filter]; exact ⟨look_mem l, by simpa using hc⟩
    rw [s0] at this; cases this
where
  occs_pos' {v : Var} {t : Term} : ∀ {B : List Term}, t ∈ B → t.occ v ≠ 0 → occs v B ≠ 0
  | t' :: B, h, h' => by
    simp only [occs]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := occs_pos' h h'; omega

/-- "`(σ̂?)⋆`": in finitely many rounds no reader with a value is left, and the rounds are
Communicate transitions.  The reductions may be cyclic.
Difference: none.  Decision 129. -/
theorem rounds_comms {c : Config} (i : Inv c) :
    ∃ n m, Comms m c ⟨rounds c.sub n c.goals, c.sub⟩ ∧
      Config.Normal ⟨rounds c.sub n c.goals, c.sub⟩ := by
  obtain ⟨live, i⟩ := i
  generalize hk : live.length = k
  induction k using Nat.strongRecOn generalizing c live with
  | _ k ih =>
    by_cases hn : c.Normal
    · exact ⟨0, 0, .nil c, hn⟩
    · obtain ⟨n, r, h⟩ := round_comms i
      obtain ⟨l, i', e⟩ := i.comms r
      obtain ⟨n', m, r', hN⟩ := ih l.length (by have := h hn; omega) l i' rfl
      exact ⟨n' + 1, n + m, r.trans r', hN⟩

/-! ### The suspension set -/

/-- "`W` is the set of readers of `A` matched against a non-variable subterm of `H`."
Difference: none.  Decision 130. -/
def blocking : Term → Term → List Nat
  | .var (.r x), .nil => [x]
  | .var (.r x), .fn _ _ => [x]
  | .var (.r x), .pair _ _ => [x]
  | .fn _ a, .fn _ b => blocking a b
  | .pair t u, .pair t' u' => blocking t t' ++ blocking u u'
  | _, _ => []

/-- The match fails: at some position the goal and the head have different functors, or two writers,
or two readers. -/
def clash : Term → Term → Bool
  | .var (.w _), .var (.w _) => true
  | .var (.r _), .var (.r _) => true
  | .nil, .nil => false
  | .fn f a, .fn g b => if f = g then clash a b else true
  | .pair t u, .pair t' u' => clash t t' || clash u u'
  | .var _, _ => false
  | _, .var (.w _) => false
  | _, _ => true

/-- "`W_C` is the suspension set for clause `C`": empty if the match fails. -/
def suspension (A H : Term) : List Nat := if clash A H then [] else blocking A H

theorem Match.clean {A H : Term} {g h : Asg} (M : Match A H g h) :
    blocking A H = [] ∧ clash A H = false := by
  induction M with
  | gw x t ht =>
    cases t with
    | var v => cases v with
      | w _ => exact ht.elim
      | r _ => exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | hw y t ht =>
    cases t with
    | var v => cases v with
      | w _ => exact ht.elim
      | r _ => exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | nil => exact ⟨rfl, rfl⟩
  | fn f _ ih => simpa [blocking, clash] using ih
  | pair _ _ i₁ i₂ => simp [blocking, clash, i₁, i₂]

/-- "The reduction succeeds", "suspends" or "fails": it succeeds if and only if there is no clash
and no reader blocks. -/
theorem match_iff {A H : Term} : tmatch A H ≠ none ↔ clash A H = false ∧ blocking A H = [] := by
  constructor
  · intro h
    cases e : tmatch A H with
    | none => exact absurd e h
    | some m => have := (Match.of_tmatch e).clean; exact ⟨this.2, this.1⟩
  · induction A generalizing H with
    | var v => cases v <;> cases H <;> (try rename_i u; cases u) <;> simp [tmatch, clash, blocking]
    | nil => cases H <;> (try rename_i u; cases u) <;> simp [tmatch, clash]
    | fn f a ih =>
      cases H with
      | fn g b =>
        simp only [tmatch, clash, blocking]
        split
        · exact ih
        · simp
      | var u => cases u <;> simp [tmatch, clash]
      | _ => simp [clash]
    | pair t u i₁ i₂ =>
      cases H with
      | pair t' u' =>
        simp only [tmatch, clash, blocking, Bool.or_eq_false_iff, List.append_eq_nil_iff]
        rintro ⟨⟨a, b⟩, c, d⟩
        have h₁ := i₁ ⟨a, c⟩; have h₂ := i₂ ⟨b, d⟩
        cases e₁ : tmatch t t' <;> cases e₂ : tmatch u u' <;> simp_all
      | var u => cases u <;> simp [tmatch, clash]
      | _ => simp [clash]

/-- A match that fails now fails after each value: Fail is right to set the goal aside. -/
theorem clash_stays {s : Asg} (hs : ∀ p ∈ s, p.2.NotWriter) : ∀ {A H : Term},
    clash A H = true → clash (A.bind s.onR) H = true := by
  intro A
  induction A with
  | var v =>
    intro H h
    cases v with
    | w _ => exact h
    | r x =>
      cases H with
      | var u =>
        cases u with
        | w _ => simp [clash] at h
        | r _ =>
          simp only [Term.bind, Asg.onR]
          cases e : look s x with
          | none => rfl
          | some T =>
            have := hs _ (look_mem e)
            cases T with
            | var z => cases z with
              | w _ => exact this.elim
              | r _ => rfl
            | _ => rfl
      | _ => simp [clash] at h
  | nil => intro H h; exact h
  | fn f a ih =>
    intro H h
    cases H with
    | fn g b =>
      simp only [Term.bind, clash] at h ⊢
      split
      · rename_i e; rw [ite_eq_left e] at h; exact ih h
      · rfl
    | var u => cases u with
      | w _ => simp [clash] at h
      | r _ => rfl
    | _ => rfl
  | pair t u i₁ i₂ =>
    intro H h
    cases H with
    | pair t' u' =>
      simp only [Term.bind, clash, Bool.or_eq_true] at h ⊢
      exact h.imp i₁ i₂
    | var u => cases u with
      | w _ => simp [clash] at h
      | r _ => rfl
    | _ => rfl

/-- While no blocking reader has a value, the readers that block and the clashes stay. -/
theorem blocking_stays {s : Asg} (hs : ∀ p ∈ s, p.2.NotWriter) : ∀ {A H : Term},
    (∀ x ∈ blocking A H, look s x = none) →
    blocking (A.bind s.onR) H = blocking A H ∧ clash (A.bind s.onR) H = clash A H := by
  intro A
  induction A with
  | var v =>
    intro H hb
    cases v with
    | w _ => exact ⟨rfl, rfl⟩
    | r x =>
      cases H with
      | var u =>
        simp only [Term.bind, Asg.onR]
        cases e : look s x with
        | none => exact ⟨rfl, rfl⟩
        | some T =>
          have := hs _ (look_mem e)
          cases T with
          | var z => cases z with
            | w _ => exact this.elim
            | r _ => cases u <;> exact ⟨rfl, rfl⟩
          | _ => cases u <;> exact ⟨rfl, rfl⟩
      | _ => have := hb x (by simp [blocking]); simp only [Term.bind, Asg.onR, this]; exact ⟨rfl, rfl⟩
  | nil => intro H _; exact ⟨rfl, rfl⟩
  | fn f a ih =>
    intro H hb
    cases H with
    | fn g b =>
      have := ih (H := b) hb
      simp only [Term.bind, blocking, clash, this, and_self]
    | var u => cases u <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | pair t u i₁ i₂ =>
    intro H hb
    cases H with
    | pair t' u' =>
      simp only [blocking, List.mem_append] at hb
      have a := i₁ (H := t') fun x hx => hb x (.inl hx)
      have b := i₂ (H := u') fun x hx => hb x (.inr hx)
      simp only [Term.bind, blocking, clash, a, b, and_self]
    | var u => cases u <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩

/-- While no reader of the suspension set has a value, the goal does not match the head, and the
suspension set stays.  So a suspended goal has to be tried again only when a reader of its
suspension set takes a value.
Difference: none.  Decision 130. -/
theorem suspended_stays {s : Asg} (hs : ∀ p ∈ s, p.2.NotWriter) {A H : Term}
    (h : tmatch A H = none) (hb : ∀ x ∈ suspension A H, look s x = none) :
    tmatch (A.bind s.onR) H = none ∧ suspension (A.bind s.onR) H = suspension A H := by
  have no : ∀ {B : Term}, ¬ (clash B H = false ∧ blocking B H = []) → tmatch B H = none :=
    fun hn => Classical.byContradiction fun e => hn (match_iff.1 e)
  simp only [suspension] at hb ⊢
  cases c : clash A H with
  | true =>
    have := clash_stays hs c
    simp only [this, ite_true, and_true]; exact no (by simp [this])
  | false =>
    simp only [c, Bool.false_eq_true, ite_false] at hb ⊢
    have := blocking_stays hs hb
    rw [c] at this
    simp only [this.2, Bool.false_eq_true, ite_false, this.1, and_true]
    refine no ?_
    rw [this.1, this.2]
    intro e; exact match_iff.2 ⟨c, e.2⟩ h

/-! ### dGLP -/

/-- "A dGLP configuration … is a triple `(Q, S, F)`", with a fourth part, `σ`, that no transition
reads; so `τ` is a function of the configuration.
Difference: reading.  Decision 130. -/
structure DConf where
  active : List Term
  suspended : List Term
  failed : List Term
  sub : Asg

/-- The implementation mapping `τ`. -/
def DConf.toC (d : DConf) : Config := ⟨d.active ++ (d.suspended ++ d.failed), d.sub⟩

/-- A reader in the suspension set of the goal has a value: the goal is reactivated.  The
suspension set is the union over the clauses. -/
def Awake (P : List Clause) (σ : Asg) (A : Term) : Prop :=
  ∃ C ∈ P, ∃ x ∈ suspension A C.head, look σ x ≠ none

/-- The transitions of dGLP.  In Reduce, `R` is the reactivation set, and the values are applied in
rounds until no reader with a value is left, "`(σ̂?)⋆`".
Difference: reading.  Decision 130. -/
inductive DStep (P : List Clause) : DConf → DConf → Prop where
  | reduce (A : Term) (Q R S S' F B : List Term) (σ σ' : Asg) (n : Nat) :
      Reduce P ⟨[] ++ A :: (Q ++ (S ++ F)), σ⟩ ⟨[] ++ (B ++ (Q ++ (S ++ F))), σ'⟩ →
      S.Perm (R ++ S') → (∀ t ∈ S', ¬ Awake P σ' t) →
      Config.Normal ⟨rounds σ' n (Q ++ B ++ R ++ (S' ++ F)), σ'⟩ →
      DStep P ⟨A :: Q, S, F, σ⟩ ⟨rounds σ' n (Q ++ B ++ R), rounds σ' n S', rounds σ' n F, σ'⟩
  | suspend (A : Term) (Q S F : List Term) (σ : Asg) : ¬ Matches P A →
      (∃ C ∈ P, suspension A C.head ≠ []) →
      DStep P ⟨A :: Q, S, F, σ⟩ ⟨Q, A :: S, F, σ⟩
  | fail (A : Term) (Q S F : List Term) (σ : Asg) : ¬ Matches P A →
      (∀ C ∈ P, suspension A C.head = []) → DStep P ⟨A :: Q, S, F, σ⟩ ⟨Q, S, A :: F, σ⟩

/-- The configurations of the dGLP runs from `G₀`. -/
inductive DReach (P : List Clause) (G₀ : List Term) : DConf → Prop where
  | init : DReach P G₀ ⟨G₀, [], [], []⟩
  | step {d d'} : DReach P G₀ d → DStep P d d' → DReach P G₀ d'

theorem rounds_append (σ : Asg) (n : Nat) : ∀ G H : List Term,
    rounds σ n (G ++ H) = rounds σ n G ++ rounds σ n H := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro G H; simp only [rounds, List.map_append, ih]

theorem rounds_perm (σ : Asg) (n : Nat) : ∀ {G H : List Term}, G.Perm H →
    (rounds σ n G).Perm (rounds σ n H) := by
  induction n with
  | zero => intro _ _ h; exact h
  | succ n ih => intro _ _ h; exact ih (h.map _)

theorem occs_perm {G H : List Term} (h : G.Perm H) (v : Var) : occs v G = occs v H := by
  induction h with
  | nil => rfl
  | cons t _ ih => simp only [occs, ih]
  | swap t u l => simp only [occs]; omega
  | trans _ _ i₁ i₂ => omega

/-- A configuration of a run of cGLP, with the goals in some order. -/
def PReachable (P : List Clause) (G₀ : List Term) (c : Config) : Prop :=
  ∃ c', Reach P ⟨G₀, []⟩ c' ∧ c'.goals.Perm c.goals ∧ c'.sub = c.sub

theorem PReachable.comms {P : List Clause} {G₀ : List Term} {n : Nat} {c d : Config}
    (r : Comms n c d) : PReachable P G₀ c → PReachable P G₀ d := by
  induction r with
  | nil => exact id
  | cons s _ ih =>
    intro h
    refine ih ?_
    obtain ⟨⟨G', σ'⟩, r', hp, he⟩ := h
    obtain ⟨G, σ, n, T, hT, hn⟩ := s
    simp only at hp he; subst he
    exact ⟨_, .communicate r' (.mk G' σ' n T hT (by rw [occs_perm hp]; exact hn)), hp.map _, rfl⟩

theorem PReachable.reduce {P : List Clause} {G₀ : List Term} {c d : Config} (s : Reduce P c d) :
    PReachable P G₀ c → PReachable P G₀ d := by
  rintro ⟨⟨G', σ'⟩, r', hp, he⟩
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, eP, hf, inj, fr, hm⟩ := s
  simp only at hp he; subst he
  obtain ⟨H₁, H₂, rfl⟩ := List.append_of_mem (hp.mem_iff.2 (by simp : A ∈ G₁ ++ A :: G₂))
  have q : (H₁ ++ H₂).Perm (G₁ ++ G₂) :=
    (List.perm_cons A).1 ((List.perm_middle.symm.trans hp).trans List.perm_middle)
  refine ⟨_, .reduce r' (.mk H₁ H₂ A σ' P₁ P₂ C ρ m eP hf inj ?_ hm), ?_, rfl⟩
  · intro v hv
    have := fr v hv
    simp only at this ⊢
    rw [occs_perm hp, occs_perm hp]; exact this
  · simp only
    generalize (C.ren ρ).body.map (Term.bind m.head.onR) = B
    have a : ∀ X Y : List Term, (X ++ (B ++ Y)).Perm (B ++ (X ++ Y)) := by
      intro X Y
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.perm_append_comm).append_right Y
    exact (a _ _).trans ((q.append_left B).trans (a _ _).symm)

/-- Lemma (`τ` is Correct), "Image": each dGLP run has a run of cGLP to the image of its last
configuration: a Reduce of dGLP is a Reduce of cGLP and then Communicate transitions, and Suspend
and Fail are stutters.  It holds of each run, acyclic or not.
Difference: widening.  Decision 130. -/
theorem dglp_image {P : List Clause} (hP : ∀ C ∈ P, C.SO) {G₀ : List Term} (h₀ : GoalSO G₀)
    {d : DConf} (r : DReach P G₀ d) : PReachable P G₀ d.toC := by
  induction r with
  | init => exact ⟨_, .init, by simp [DConf.toC], rfl⟩
  | step _ s ih =>
    cases s with
    | suspend A Q S F σ _ _ =>
      obtain ⟨c, r, hp, he⟩ := ih
      refine ⟨c, r, hp.trans ?_, he⟩
      simp only [DConf.toC, List.cons_append]; exact List.perm_middle.symm
    | fail A Q S F σ _ _ =>
      obtain ⟨c, r, hp, he⟩ := ih
      refine ⟨c, r, hp.trans ?_, he⟩
      simp only [DConf.toC, List.cons_append]
      rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_middle.symm
    | reduce A Q R S S' F B σ σ' n s hS _ _ =>
      have h1 := ih.reduce (d := ⟨[] ++ (B ++ (Q ++ (S ++ F))), σ'⟩) s
      have p : ([] ++ (B ++ (Q ++ (S ++ F)))).Perm (Q ++ B ++ R ++ (S' ++ F)) := by
        have a : (S ++ F).Perm (R ++ (S' ++ F)) := by
          rw [← List.append_assoc]; exact hS.append_right F
        have b : (B ++ (Q ++ (S ++ F))).Perm (Q ++ B ++ (S ++ F)) := by
          rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
        simp only [List.nil_append, List.append_assoc]
        have := b.trans (a.append_left (Q ++ B))
        simpa only [List.append_assoc] using this
      have h2 : PReachable P G₀ ⟨Q ++ B ++ R ++ (S' ++ F), σ'⟩ := by
        obtain ⟨c, r, hp, he⟩ := h1; exact ⟨c, r, hp.trans p, he⟩
      have h3 : ∀ n G, PReachable P G₀ ⟨G, σ'⟩ → PReachable P G₀ ⟨rounds σ' n G, σ'⟩ := by
        intro n
        induction n with
        | zero => intro G h; exact h
        | succ n ih =>
          intro G h
          refine ih _ ?_
          obtain ⟨⟨G', σ₁⟩, r, hp, he⟩ := h
          simp only at he; subst he
          obtain ⟨live, i⟩ := Inv.reach hP h₀ r
          obtain ⟨m, cs, _⟩ := round_comms i
          obtain ⟨c'', r'', hp'', he''⟩ := PReachable.comms cs ⟨_, r, .refl _, rfl⟩
          exact ⟨c'', r'', hp''.trans (hp.map _), he''⟩
      have := h3 n _ h2
      simpa only [DConf.toC, rounds_append] using this

theorem InvL.perm {c d : Config} {live : Asg} (i : InvL c live) (h : c.goals.Perm d.goals)
    (e : c.sub = d.sub) : InvL d live := by
  obtain ⟨⟨dead, a, b, f, g, k⟩, o, w⟩ := i
  refine ⟨⟨dead, e ▸ a, e ▸ b, fun v => ?_, fun p hp => ?_, fun n hn => ?_⟩, e ▸ o, e ▸ w⟩
  · rw [← occs_perm h]; exact f v
  · rw [← occs_perm h]; exact g p hp
  · rw [← occs_perm h]; exact k n (by rw [e]; exact hn)

/-- In each configuration of a dGLP run with a goal in the queue a transition is enabled.
Difference: none.  Decision 130. -/
theorem dglp_progress {P : List Clause} (hP : ∀ C ∈ P, C.SO) {G₀ : List Term} (h₀ : GoalSO G₀)
    {A : Term} {Q S F : List Term} {σ : Asg} (r : DReach P G₀ ⟨A :: Q, S, F, σ⟩) :
    ∃ d, DStep P ⟨A :: Q, S, F, σ⟩ d := by
  classical
  by_cases hm : Matches P A
  · obtain ⟨B, σ', s⟩ := reduce_enabled [] (Q ++ (S ++ F)) σ hm
    let R := S.filter fun t => decide (Awake P σ' t)
    let S' := S.filter fun t => !decide (Awake P σ' t)
    have hS : S.Perm (R ++ S') := (List.filter_append_perm _ _).symm
    obtain ⟨⟨G, _⟩, r', hp, he⟩ := (dglp_image hP h₀ r).reduce s
    simp only at he hp; subst he
    obtain ⟨live, i⟩ := Inv.reach hP h₀ r'
    have p : G.Perm (Q ++ B ++ R ++ (S' ++ F)) := by
      refine hp.trans ?_
      have a : (S ++ F).Perm (R ++ (S' ++ F)) := by
        rw [← List.append_assoc]; exact hS.append_right F
      have b : (B ++ (Q ++ (S ++ F))).Perm (Q ++ B ++ (S ++ F)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
      have := b.trans (a.append_left (Q ++ B))
      simpa only [List.nil_append, List.append_assoc] using this
    obtain ⟨n, _, _, hn⟩ := rounds_comms (c := ⟨Q ++ B ++ R ++ (S' ++ F), _⟩)
      ⟨live, i.perm (d := ⟨_, _⟩) p rfl⟩
    exact ⟨_, .reduce A Q R S S' F B σ _ n s hS (by
      intro t ht; simpa [S'] using (List.mem_filter.1 ht).2) hn⟩
  · by_cases hs : ∃ C ∈ P, suspension A C.head ≠ []
    · exact ⟨_, .suspend A Q S F σ hm hs⟩
    · refine ⟨_, .fail A Q S F σ hm fun C hC => ?_⟩
      exact Classical.byContradiction fun e => hs ⟨C, hC, e⟩

/-- Lemma (`τ` is Correct), "Liveness, Reduce", for the suspended and the failed goals: in each
configuration of a dGLP run no suspended goal and no failed goal can be reduced in cGLP.  So a
reduction that is enabled is of a goal in the queue.
Difference: narrowing.  Decision 130. -/
theorem dglp_waiting {P : List Clause} (hP : ∀ C ∈ P, C.SO) {G₀ : List Term} (h₀ : GoalSO G₀)
    {d : DConf} (r : DReach P G₀ d) :
    (∀ t ∈ d.suspended, ¬ Matches P t) ∧
    (∀ t ∈ d.failed, ¬ Matches P t ∧ ∀ C ∈ P, suspension t C.head = []) := by
  -- a goal that is not awake does not match after the values are applied
  have keep : ∀ {σ : Asg} (_ : ∀ p ∈ σ, p.2.NotWriter) (n : Nat) {G : List Term},
      (∀ t ∈ G, ¬ Matches P t ∧ ¬ Awake P σ t) →
      ∀ u ∈ rounds σ n G, ¬ Matches P u ∧ ¬ Awake P σ u ∧
        ∃ t ∈ G, ∀ C ∈ P, suspension u C.head = suspension t C.head := by
    intro σ hσ n
    induction n with
    | zero => intro G h u hu; exact ⟨(h u hu).1, (h u hu).2, u, hu, fun _ _ => rfl⟩
    | succ n ih =>
      intro G h u hu
      have one : ∀ t ∈ G, ∀ C ∈ P, tmatch (t.bind σ.onR) C.head = none ∧
          suspension (t.bind σ.onR) C.head = suspension t C.head := by
        intro t ht C hC
        obtain ⟨a, b⟩ := h t ht
        refine suspended_stays hσ (Classical.byContradiction fun e => a ⟨C, hC, e⟩) fun x hx => ?_
        exact Classical.byContradiction fun e => b ⟨C, hC, x, hx, e⟩
      obtain ⟨a, b, t', ht', e⟩ := ih (G := G.map (Term.bind σ.onR)) (by
        intro t' ht'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
        refine ⟨fun ⟨C, hC, e⟩ => e (one t ht C hC).1, fun ⟨C, hC, x, hx, e⟩ => ?_⟩
        rw [(one t ht C hC).2] at hx
        exact (h t ht).2 ⟨C, hC, x, hx, e⟩) u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      exact ⟨a, b, t, ht, fun C hC => (e C hC).trans (one t ht C hC).2⟩
  induction r with
  | init => simp
  | step r' s ih =>
    have r := DReach.step r' s
    cases s with
    | suspend A Q S F σ hm _ =>
      refine ⟨fun t ht => ?_, ih.2⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hm
      · exact ih.1 t ht
    | fail A Q S F σ hm hb =>
      refine ⟨ih.1, fun t ht => ?_⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨hm, hb⟩
      · exact ih.2 t ht
    | reduce A Q R S S' F B σ σ' n s hS hA _ =>
      have hw : ∀ p ∈ σ', p.2.NotWriter := by
        obtain ⟨c, rc, _, he⟩ := dglp_image hP h₀ r
        have := (sub_functional hP h₀ rc).2
        rw [he] at this; exact this
      constructor
      · intro t ht
        exact (keep hw n (fun t ht => ⟨ih.1 t (hS.mem_iff.2 (by simp [ht])), hA t ht⟩) t ht).1
      · intro t ht
        obtain ⟨a, _, u, hu, e⟩ := keep hw n (G := F) (fun t ht => ⟨(ih.2 t ht).1, by
          rintro ⟨C, hC, x, hx, _⟩
          rw [(ih.2 t ht).2 C hC] at hx; cases hx⟩) t ht
        exact ⟨a, fun C hC => (e C hC).trans ((ih.2 u hu).2 C hC)⟩

end Grassroots.GLP
