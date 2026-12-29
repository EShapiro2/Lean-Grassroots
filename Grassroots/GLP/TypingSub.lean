/-
TGLP: Corollary (Extension to Subtyping) of Theorem (Soundness of Well-Typing), of the values of the
writers and of the readers, for programs in which mode inversions occur at most once per path.
Source: EShapiro2/Moded-Types, commit 95fb7ab, sections/well-typing.tex and glp-semantics.tex, with
condition 4 of item 97 of the marked items, GLP-ICLP-2026, commit 4b7b069.
-/
import Grassroots.GLP.Typing

namespace Grassroots.GLP

variable {S : Type} {D : TypeSys S}

/-- The paired variable. -/
def Var.pair : Var → Var
  | .w n => .r n
  | .r n => .w n

def Var.isW : Var → Bool
  | .w _ => true
  | .r _ => false

@[simp] theorem Var.pair_pair (v : Var) : v.pair.pair = v := by cases v <;> rfl

/-- A term below a state, with a condition `Q` on each variable and its state.  Below a consumed
position a functor or a constant is at a consumed position. -/
def Tm (D : TypeSys S) (Q : Var → S → Prop) : Bool → S → Term → Prop
  | _, d, .var v => D.Val d ∧ D.out d = v.isW ∧ Q v d
  | _, d, .nil => D.isNil d
  | b, d, .fn f a => D.Val d ∧ (b = true → D.out d = false) ∧
      ∃ e, D.fn d f = some e ∧ Tm D Q (b || !D.out d) e a
  | b, d, .pair t u => ∃ e₁ e₂, D.pair d = some (e₁, e₂) ∧ Tm D Q b e₁ t ∧ Tm D Q b e₂ u

/-- `Δ` gives each occurrence of a variable, writer or reader, its state: at most, exactly, and in
the outcome, between the state of the variable and the dual of the state of its pair. -/
def Le (D : TypeSys S) (Δ : Var → S) (v : Var) (d : S) : Prop := D.Sub d (Δ v)
def Ex (Δ : Var → S) (v : Var) (d : S) : Prop := d = Δ v
def Bt (D : TypeSys S) (Δ : Var → S) (v : Var) (d : S) : Prop :=
  D.Sub (Δ v) d ∧ D.Sub d (D.dual (Δ v.pair))

/-- What a writer gives its reader takes. -/
def Coupled (D : TypeSys S) (Δ : Var → S) : Prop := ∀ v, D.Sub (Δ v) (D.dual (Δ v.pair))

theorem Tm.mono {Q R : Var → S → Prop} {t : Term} {b : Bool} {d : S}
    (h : Tm D Q b d t) (i : ∀ v d, t.occ v ≠ 0 → Q v d → R v d) : Tm D R b d t := by
  induction t generalizing b d with
  | var v => exact ⟨h.1, h.2.1, i v d (by simp [Term.occ]) h.2.2⟩
  | nil => exact h
  | fn f a ih => obtain ⟨v, c, e, he, ha⟩ := h; exact ⟨v, c, e, he, ih ha i⟩
  | pair t u i₁ i₂ =>
    obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h
    exact ⟨e₁, e₂, he, i₁ h₁ fun v d hv => i v d (by simp only [Term.occ]; omega),
      i₂ h₂ fun v d hv => i v d (by simp only [Term.occ]; omega)⟩

theorem Tm.weaken {Q : Var → S → Prop} {t : Term} {b : Bool} {d : S} (h : Tm D Q true d t) :
    Tm D Q b d t := by
  induction t generalizing b d with
  | var v => exact h
  | nil => exact h
  | fn f a ih =>
    obtain ⟨v, c, e, he, ha⟩ := h
    exact ⟨v, fun _ => c rfl, e, he, ih (by simpa using ha)⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem Tm.enter {Q : Var → S → Prop} {t : Term} {b : Bool} {d : S} (v : D.Val d)
    (o : D.out d = false) (h : Tm D Q b d t) : Tm D Q true d t := by
  cases t with
  | var v => exact h
  | nil => exact h
  | fn f a =>
    obtain ⟨v, _, e, he, ha⟩ := h
    exact ⟨v, fun _ => o, e, he, by simpa [o] using ha⟩
  | pair t u => obtain ⟨e₁, e₂, he, _⟩ := h; rw [v.1] at he; cases he

/-- Below a consumed position a term has each smaller state. -/
theorem Tm.down {Q R : Var → S → Prop} {t : Term} {d e : S} (s : D.Sub e d)
    (h : Tm D Q true d t) (i : ∀ v d e, t.occ v ≠ 0 → D.Sub e d → Q v d → R v e) :
    Tm D R true e t := by
  induction t generalizing d e with
  | var v => exact ⟨h.1.sub s, by rw [D.sub_out s]; exact h.2.1, i v _ _ (by simp [Term.occ]) s h.2.2⟩
  | nil => exact D.sub_nil' s h
  | fn f a ih =>
    obtain ⟨v, c, x, hx, ha⟩ := h
    have o := c rfl
    obtain ⟨y, hy, s'⟩ := D.sub_fn' s o hx
    exact ⟨v.sub s, fun _ => by rw [D.sub_out s]; exact o, y, hy, by
      simp only [Bool.true_or] at ha ⊢; exact ih s' ha i⟩
  | pair t u i₁ i₂ =>
    obtain ⟨x₁, x₂, hx, h₁, h₂⟩ := h
    obtain ⟨y₁, y₂, hy, s₁, s₂⟩ := D.sub_pair' s hx
    exact ⟨y₁, y₂, hy, i₁ s₁ h₁ fun v d e hv => i v d e (by simp only [Term.occ]; omega),
      i₂ s₂ h₂ fun v d e hv => i v d e (by simp only [Term.occ]; omega)⟩

theorem Le.down {Δ : Var → S} {d e : S} {t : Term} (s : D.Sub e d) (h : Tm D (Le D Δ) true d t) :
    Tm D (Le D Δ) true e t := Tm.down s h fun _ _ _ _ s q => D.trans s q

/-- A term with its variables in the outcome at a state and at a greater one has them so at each
state between the two. -/
theorem Tm.between {Δ : Var → S} {t : Term} {a d c : S} (s₁ : D.Sub a d) (s₂ : D.Sub d c)
    (ha : Tm D (Bt D Δ) true a t) (hc : Tm D (Bt D Δ) true c t) : Tm D (Bt D Δ) true d t := by
  induction t generalizing a d c with
  | var v => exact ⟨hc.1.sub s₂, by rw [D.sub_out s₂]; exact hc.2.1,
      D.trans ha.2.2.1 s₁, D.trans s₂ hc.2.2.2⟩
  | nil => exact D.sub_nil s₁ ha
  | fn f u ih =>
    obtain ⟨_, _, x, hx, hx'⟩ := ha
    obtain ⟨v, o, z, hz, hz'⟩ := hc
    have o := o rfl
    have o' : D.out d = false := by rw [D.sub_out s₂]; exact o
    obtain ⟨y, hy, t₂⟩ := D.sub_fn' s₂ o hz
    obtain ⟨x', hx₂, t₁⟩ := D.sub_fn' s₁ o' hy
    rw [hx] at hx₂; cases hx₂
    exact ⟨v.sub s₂, fun _ => o', y, hy, by
      simp only [Bool.true_or] at hx' hz' ⊢; exact ih t₁ t₂ hx' hz'⟩
  | pair t u i₁ i₂ =>
    obtain ⟨x₁, x₂, hx, p₁, p₂⟩ := ha
    obtain ⟨z₁, z₂, hz, q₁, q₂⟩ := hc
    obtain ⟨y₁, y₂, hy, t₁, t₂⟩ := D.sub_pair' s₂ hz
    obtain ⟨w₁, w₂, hw, r₁, r₂⟩ := D.sub_pair' s₁ hy
    rw [hx] at hw; cases hw
    exact ⟨y₁, y₂, hy, i₁ r₁ t₁ p₁ q₁, i₂ r₂ t₂ p₂ q₂⟩

/-! ### The states are made exact -/

/-- `Δ'` is smaller than `Δ`, and the same where `o` is zero. -/
def Low (D : TypeSys S) (o : Var → Nat) (Δ Δ' : Var → S) : Prop :=
  (∀ v, D.Sub (Δ' v) (Δ v)) ∧ ∀ v, o v = 0 → Δ' v = Δ v

theorem Ex.congr {Δ Δ' : Var → S} {t : Term} {b : Bool} {d : S} (h : Tm D (Ex Δ) b d t)
    (e : ∀ v, t.occ v ≠ 0 → Δ' v = Δ v) : Tm D (Ex Δ') b d t :=
  h.mono fun v d hv q => by unfold Ex at q ⊢; rw [q, e v hv]

/-- Two parts with no common variable. -/
theorem Low.join {o₁ o₂ : Var → Nat} {Δ Δ₁ Δ₂ : Var → S} (so : ∀ v, o₁ v + o₂ v ≤ 1)
    (h₁ : Low D o₁ Δ Δ₁) (h₂ : Low D o₂ Δ Δ₂) : ∃ Δ', Low D (fun v => o₁ v + o₂ v) Δ Δ' ∧
      (∀ v, o₁ v ≠ 0 → Δ' v = Δ₁ v) ∧ (∀ v, o₂ v ≠ 0 → Δ' v = Δ₂ v) := by
  refine ⟨fun v => if o₁ v = 0 then Δ₂ v else Δ₁ v, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v; by_cases h : o₁ v = 0
    · simpa [h] using h₂.1 v
    · simpa [h] using h₁.1 v
  · intro v h
    simp only at h
    have a : o₁ v = 0 := by omega
    simpa [a] using h₂.2 v (by omega)
  · intro v h; simp [h]
  · intro v h
    have := so v
    have a : o₁ v = 0 := by omega
    simp [a]

theorem Tm.exact {Δ : Var → S} {t : Term} (so : ∀ v, t.occ v ≤ 1) {b : Bool} {d : S}
    (h : Tm D (Le D Δ) b d t) :
    ∃ Δ', Low D (fun v => t.occ v) Δ Δ' ∧ Tm D (Ex Δ') b d t := by
  classical
  induction t generalizing b d with
  | var v =>
    refine ⟨fun u => if u = v then d else Δ u, ⟨?_, ?_⟩, h.1, h.2.1, by simp [Ex]⟩
    · intro u; by_cases e : u = v
      · subst e; have := h.2.2; unfold Le at this; simpa using this
      · simpa [e] using D.refl _
    · intro u hu
      have : u ≠ v := by rintro rfl; simp [Term.occ] at hu
      simp [this]
  | nil => exact ⟨Δ, ⟨fun _ => D.refl _, fun _ _ => rfl⟩, h⟩
  | fn f a ih =>
    obtain ⟨v, c, e, he, ha⟩ := h
    obtain ⟨Δ', l, h'⟩ := ih so ha
    exact ⟨Δ', l, v, c, e, he, h'⟩
  | pair t u i₁ i₂ =>
    obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h
    obtain ⟨Δ₁, l₁, k₁⟩ := i₁ (fun v => by have := so v; simp only [Term.occ] at this; omega) h₁
    obtain ⟨Δ₂, l₂, k₂⟩ := i₂ (fun v => by have := so v; simp only [Term.occ] at this; omega) h₂
    obtain ⟨Δ', l, a, b⟩ := l₁.join (fun v => by simpa only [Term.occ] using so v) l₂
    exact ⟨Δ', l, e₁, e₂, he, Ex.congr k₁ a, Ex.congr k₂ b⟩

/-- A unit goal with a condition on its variables. -/
def GoalQ (D : TypeSys S) (procs : String → Option S) (Q : Var → S → Prop) (t : Term) : Prop :=
  ∃ p a d, t = .fn p a ∧ procs p = some d ∧ Tm D Q false d a

theorem GoalQ.mono {procs : String → Option S} {Q R : Var → S → Prop} {t : Term}
    (h : GoalQ D procs Q t) (i : ∀ v d, t.occ v ≠ 0 → Q v d → R v d) : GoalQ D procs R t := by
  obtain ⟨p, a, d, rfl, hp, h⟩ := h
  exact ⟨p, a, d, rfl, hp, h.mono i⟩

theorem goals_exact {procs : String → Option S} {Δ : Var → S} : ∀ {G : List Term},
    (∀ v, occs v G ≤ 1) → (∀ t ∈ G, GoalQ D procs (Le D Δ) t) →
    ∃ Δ', Low D (fun v => occs v G) Δ Δ' ∧ ∀ t ∈ G, GoalQ D procs (Ex Δ') t
  | [], _, _ => ⟨Δ, ⟨fun _ => D.refl _, fun _ _ => rfl⟩, by simp⟩
  | t :: G, so, h => by
    obtain ⟨p, a, d, rfl, hp, ha⟩ := h t (by simp)
    obtain ⟨Δ₁, l₁, k₁⟩ := ha.exact fun v => by
      have := so v; simp only [occs, Term.occ] at this; omega
    obtain ⟨Δ₂, l₂, k₂⟩ := goals_exact (G := G) (fun v => by
      have := so v; simp only [occs] at this; omega) fun t ht => h t (by simp [ht])
    obtain ⟨Δ', l, e₁, e₂⟩ := l₁.join (fun v => by simpa only [occs, Term.occ] using so v) l₂
    refine ⟨Δ', l, ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨p, a, d, rfl, hp, Ex.congr k₁ e₁⟩
    · refine (k₂ u hu).mono fun v d hv q => ?_
      unfold Ex at q ⊢; rw [q, e₂ v (occs_pos hu hv)]

theorem asg_exact {Δ : Var → S} (st : Nat → S) : ∀ {s : Asg},
    (∀ v, occA v s ≤ 1) → (∀ p ∈ s, Tm D (Le D Δ) true (st p.1) p.2) →
    ∃ Δ', Low D (fun v => occA v s) Δ Δ' ∧ ∀ p ∈ s, Tm D (Ex Δ') true (st p.1) p.2
  | [], _, _ => ⟨Δ, ⟨fun _ => D.refl _, fun _ _ => rfl⟩, by simp⟩
  | (n, t) :: s, so, h => by
    obtain ⟨Δ₁, l₁, k₁⟩ := (h (n, t) (by simp)).exact fun v => by
      have := so v; simp only [occA] at this ⊢; omega
    obtain ⟨Δ₂, l₂, k₂⟩ := asg_exact st (s := s) (fun v => by
      have := so v; simp only [occA] at this; omega) fun t ht => h t (by simp [ht])
    obtain ⟨Δ', l, e₁, e₂⟩ := l₁.join (fun v => by simpa only [occA] using so v) l₂
    refine ⟨Δ', l, ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact Ex.congr k₁ e₁
    · exact Ex.congr (k₂ u hu) fun v hv => e₂ v (occA_pos hu hv)

theorem Coupled.low {o : Var → Nat} {Δ Δ' : Var → S} (c : Coupled D Δ) (l : Low D o Δ Δ') :
    Coupled D Δ' :=
  fun v => D.trans (l.1 v) (D.trans (c v) (D.sub_dual (l.1 v.pair)))

theorem Bt.low {o : Var → Nat} {Δ Δ' : Var → S} (l : Low D o Δ Δ') {v : Var} {d : S}
    (h : Bt D Δ v d) : Bt D Δ' v d :=
  ⟨D.trans (l.1 v) h.1, D.trans h.2 (D.sub_dual (l.1 v.pair))⟩

theorem Ex.bt {Δ : Var → S} (c : Coupled D Δ) {v : Var} {d : S} (h : Ex Δ v d) : Bt D Δ v d := by
  unfold Ex at h; subst h; exact ⟨D.refl _, c v⟩

theorem Ex.le {Δ : Var → S} {v : Var} {d : S} (h : Ex Δ v d) : Le D Δ v d := by
  unfold Ex at h; subst h; exact D.refl _

/-! ### Matching and Communicate -/

/-- The assignments are typed: the term assigned to `X?` has the dual of the state of `X`. -/
def AsgL (D : TypeSys S) (Δ : Var → S) (s : Asg) : Prop :=
  ∀ p ∈ s, Tm D (Le D Δ) true (D.dual (Δ (.w p.1))) p.2

theorem Match.typedL {Δ : Var → S} {A H : Term} {g h : Asg} (M : Match A H g h) :
    ∀ {b b' : Bool} {d : S}, Tm D (Ex Δ) b d A → Tm D (Le D Δ) b' (D.dual d) H →
      AsgL D Δ g ∧ AsgL D Δ h := by
  induction M with
  | gw x t _ =>
    intro b b' d hA hH
    refine ⟨?_, by simp [AsgL]⟩
    intro p hp; simp at hp; subst hp
    have e : d = Δ (.w x) := hA.2.2
    subst e
    exact hH.enter hA.1.dual (by rw [D.out_dual, hA.2.1]; rfl)
  | hw y t _ =>
    intro b b' d hA hH
    refine ⟨by simp [AsgL], ?_⟩
    intro p hp; simp at hp; subst hp
    have v := hH.1.dual; have o := hH.2.1; have s := D.sub_dual hH.2.2
    rw [D.dual_dual] at v s
    rw [D.out_dual] at o
    exact ((hA.enter v (by simpa [Var.isW] using o)).mono fun _ _ _ q => Ex.le q).down s
      fun _ _ _ _ s q => D.trans s q
  | nil => intros; exact ⟨by simp [AsgL], by simp [AsgL]⟩
  | fn f _ ih =>
    intro b b' d hA hH
    obtain ⟨_, _, e, he, ha⟩ := hA
    obtain ⟨_, _, e', he', ha'⟩ := hH
    rw [D.fn_dual, he] at he'; simp at he'; subst he'
    exact ih ha ha'
  | pair _ _ i₁ i₂ =>
    intro b b' d hA hH
    obtain ⟨e₁, e₂, he, h₁, h₂⟩ := hA
    obtain ⟨x₁, x₂, hx, h₁', h₂'⟩ := hH
    rw [D.pair_dual, he] at hx; simp at hx; obtain ⟨rfl, rfl⟩ := hx
    have a := i₁ h₁ h₁'; have b := i₂ h₂ h₂'
    constructor <;> intro p hp <;> rcases List.mem_append.1 hp with hp | hp
    · exact a.1 p hp
    · exact b.1 p hp
    · exact a.2 p hp
    · exact b.2 p hp

theorem Tm.bindL {Δ : Var → S} (c : Coupled D Δ) {s : Asg} (hs : AsgL D Δ s) {t : Term} {b : Bool}
    {d : S} (h : Tm D (Le D Δ) b d t) : Tm D (Le D Δ) b d (t.bind s.onR) := by
  induction t generalizing b d with
  | var v =>
    cases v with
    | w x => exact h
    | r x =>
      simp only [Term.bind, Asg.onR]
      cases e : look s x with
      | none => exact h
      | some T => exact (Le.down (D.trans h.2.2 (c (.r x))) (hs _ (look_mem e))).weaken
  | nil => exact h
  | fn f a ih => obtain ⟨v, c, e, he, ha⟩ := h; exact ⟨v, c, e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem GoalQ.bindL {procs : String → Option S} {Δ : Var → S} (c : Coupled D Δ) {s : Asg}
    (hs : AsgL D Δ s) {t : Term} (h : GoalQ D procs (Le D Δ) t) :
    GoalQ D procs (Le D Δ) (t.bind s.onR) := by
  obtain ⟨p, a, d, rfl, hp, ha⟩ := h
  exact ⟨p, a.bind s.onR, d, rfl, hp, ha.bindL c hs⟩

/-- The term that takes the place of a reader is below the state of the reader. -/
theorem Tm.inside {Δ : Var → S} {Q : Var → S → Prop} {n : Nat} {T : Term} {t : Term} {b : Bool}
    {d : S} (h : Tm D (Ex Δ) b d t) (hn : t.occ (.r n) ≠ 0)
    (h' : Tm D Q b d (t.bind (Asg.onR [(n, T)]))) : Tm D Q true (Δ (.r n)) T := by
  induction t generalizing b d with
  | var v =>
    have e : v = .r n := by
      apply Classical.byContradiction; intro e; simp [Term.occ, e] at hn
    subst e
    have ed : d = Δ (.r n) := h.2.2
    simp only [Term.bind, Asg.onR, look] at h'
    rw [← ed]
    exact Tm.enter h.1 h.2.1 (by simpa using h')
  | nil => simp [Term.occ] at hn
  | fn f a ih =>
    obtain ⟨_, _, e, he, ha⟩ := h
    obtain ⟨_, _, e', he', ha'⟩ := h'
    rw [he] at he'; cases he'
    exact ih ha hn ha'
  | pair t u i₁ i₂ =>
    obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h
    obtain ⟨x₁, x₂, hx, y₁, y₂⟩ := h'
    rw [he] at hx; cases hx
    simp only [Term.occ] at hn
    by_cases z : t.occ (.r n) = 0
    · exact i₂ h₂ (by omega) y₂
    · exact i₁ h₁ z y₁

/-! ### The typing of a clause gives states -/

/-- The states that types of writers give. -/
def stOf (D : TypeSys S) (Γ : Nat → S) : Var → S
  | .w n => Γ n
  | .r n => D.dual (Γ n)

theorem stOf_coupled (Γ : Nat → S) : Coupled D (stOf D Γ) := by
  intro v; cases v <;> simp only [stOf, Var.pair, D.dual_dual] <;> exact D.refl _

theorem HasT.tm {Γ : Nat → S} {t : Term} {b : Bool} {d : S} (h : HasT D True Γ b d t) :
    Tm D (Le D (stOf D Γ)) b d t := by
  induction t generalizing b d with
  | var v =>
    cases v with
    | w x => exact h
    | r x =>
      refine ⟨h.1, h.2.1, ?_⟩
      have := D.sub_dual h.2.2
      rwa [D.dual_dual] at this
  | nil => exact h
  | fn f a ih => obtain ⟨v, c, e, he, ha⟩ := h; exact ⟨v, c trivial, e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem GoalT.goalQ {procs : String → Option S} {Γ : Nat → S} {t : Term}
    (h : GoalT D True procs Γ t) : GoalQ D procs (Le D (stOf D Γ)) t := by
  obtain ⟨p, a, d, e, hp, h⟩ := h; exact ⟨p, a, d, e, hp, h.tm⟩

/-! ### The invariant -/

/-- The states of a configuration: exact in the goals and in the terms yet to be communicated, and
of each other occurrence, in the initial goal and in the assigned terms, between the two. -/
structure St (D : TypeSys S) (procs : String → Option S) (G₀ : List Term) (c : Config) (live : Asg)
    (Δ : Var → S) : Prop where
  coupled : Coupled D Δ
  goals : ∀ t ∈ c.goals, GoalQ D procs (Ex Δ) t
  pending : ∀ p ∈ live, Tm D (Ex Δ) true (D.dual (Δ (.w p.1))) p.2
  start : ∀ t ∈ G₀, GoalQ D procs (Bt D Δ) t
  value : ∀ p ∈ c.sub, Tm D (Bt D Δ) true (D.dual (Δ (.w p.1))) p.2
  given : ∀ p ∈ c.sub, p ∈ live ∨ Tm D (Bt D Δ) true (Δ (.r p.1)) p.2

/-- From states that are bounds to exact ones. -/
theorem St.exact {procs : String → Option S} {c : Config} {live : Asg} {Δ : Var → S}
    (i : InvL c live) (hg : ∀ t ∈ c.goals, GoalQ D procs (Le D Δ) t) (hl : AsgL D Δ live) :
    ∃ Δ', Low D (fun v => occs v c.goals + occA v live) Δ Δ' ∧
      (∀ t ∈ c.goals, GoalQ D procs (Ex Δ') t) ∧
      (∀ p ∈ live, Tm D (Ex Δ') true (D.dual (Δ' (.w p.1))) p.2) ∧
      ∀ p ∈ c.sub, Δ' (.w p.1) = Δ (.w p.1) := by
  obtain ⟨⟨dead, hp, _, h1, _, h3⟩, _, _⟩ := i
  obtain ⟨Δ₁, l₁, k₁⟩ := goals_exact (fun v => by have := h1 v; omega) hg
  obtain ⟨Δ₂, l₂, k₂⟩ := asg_exact (fun n => D.dual (Δ (.w n)))
    (fun v => by have := h1 v; omega) hl
  obtain ⟨Δ', l, e₁, e₂⟩ := l₁.join h1 l₂
  have w : ∀ p ∈ c.sub, Δ' (.w p.1) = Δ (.w p.1) := fun p hp =>
    l.2 _ (h3 p.1 (by have := doms_pos (n := p.1) (t := p.2) hp; omega))
  refine ⟨Δ', l, ?_, ?_, w⟩
  · intro t ht
    refine (k₁ t ht).mono fun v d hv q => ?_
    unfold Ex at q ⊢; rw [q, e₁ v (occs_pos ht hv)]
  · intro p hp'
    rw [w p ((hp p).2 (.inl hp'))]
    exact Ex.congr (k₂ p hp') fun v hv => e₂ v (occA_pos hp' hv)

theorem St.init {procs : String → Option S} {G₀ : List Term} (so : GoalSO G₀) {Γ₀ : Nat → S}
    (h₀ : ∀ t ∈ G₀, GoalT D True procs Γ₀ t) : ∃ Δ, St D procs G₀ ⟨G₀, []⟩ [] Δ := by
  obtain ⟨Δ, l, k⟩ := goals_exact so fun t ht => (h₀ t ht).goalQ
  have c := (stOf_coupled Γ₀).low l
  exact ⟨Δ, c, k, by simp, fun t ht => (k t ht).mono fun _ _ _ => Ex.bt c, by simp, by simp⟩

theorem St.communicate {procs : String → Option S} {G₀ G : List Term} {σ l₁ l₂ : Asg} {n : Nat}
    {T : Term} {Δ : Var → S} (hn : occs (.r n) G ≠ 0)
    (i : InvL ⟨G, σ⟩ (l₁ ++ (n, T) :: l₂))
    (s : St D procs G₀ ⟨G, σ⟩ (l₁ ++ (n, T) :: l₂) Δ) :
    ∃ Δ', St D procs G₀ ⟨G.map (Term.bind (Asg.onR [(n, T)])), σ⟩ (l₁ ++ l₂) Δ' := by
  have i' := i.communicate_at hn
  have hl : AsgL D Δ [(n, T)] := by
    intro p hp; simp at hp; subst hp
    exact (s.pending (n, T) (by simp)).mono fun _ _ _ => Ex.le
  obtain ⟨Δ', l, kg, kl, w⟩ := St.exact (procs := procs) i' (by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact ((s.goals u hu).mono fun _ _ _ => Ex.le).bindL s.coupled hl)
    (fun p hp => (s.pending p (by
      rcases List.mem_append.1 hp with h | h <;> simp [h])).mono fun _ _ _ => Ex.le)
  have c := s.coupled.low l
  have dead : ∀ p ∈ σ, p ∈ l₁ ++ l₂ ∨ Δ' (.r p.1) = Δ (.r p.1) := by
    intro p hp
    obtain ⟨⟨dead, hd, _, _, h2, _⟩, _, _⟩ := i'
    rcases (hd p).1 hp with h | h
    · exact .inl h
    · exact .inr (l.2 _ (h2 p h))
  refine ⟨Δ', c, kg, kl, fun t ht => (s.start t ht).mono fun _ _ _ => Bt.low l, ?_, ?_⟩
  · intro p hp
    rw [w p hp]
    exact (s.value p hp).mono fun _ _ _ => Bt.low l
  · intro p hp
    rcases dead p hp with h | h
    · exact .inl h
    · rw [h]
      rcases s.given p hp with h' | h'
      · by_cases e : p = (n, T)
        · subst e
          right
          -- the goal that has the reader
          have : ∃ u ∈ G, u.occ (.r n) ≠ 0 := by
            apply Classical.byContradiction; intro hc
            apply hn
            have : ∀ B : List Term, (∀ u ∈ B, u.occ (.r n) = 0) → occs (.r n) B = 0 := by
              intro B; induction B with
              | nil => intro _; rfl
              | cons t B ih =>
                intro h; simp only [occs]
                have := h t (by simp); have := ih fun u hu => h u (by simp [hu]); omega
            exact this G fun u hu => Classical.byContradiction fun h => hc ⟨u, hu, h⟩
          obtain ⟨u, hu, ho⟩ := this
          obtain ⟨p, a, d, rfl, hp, ha⟩ := s.goals u hu
          obtain ⟨p', a', d', e, hp', ha'⟩ := kg _ (List.mem_map.2 ⟨_, hu, rfl⟩)
          simp only [Term.bind] at e; cases e
          rw [hp] at hp'; cases hp'
          exact (ha.inside ho ha').mono fun _ _ _ => Ex.bt c
        · left
          rcases List.mem_append.1 h' with h' | h'
          · simp [h']
          · rcases List.mem_cons.1 h' with h' | h'
            · exact absurd h' e
            · simp [h']
      · exact .inr (h'.mono fun _ _ _ => Bt.low l)

theorem St.reduce {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D True procs C) (hS : ∀ C ∈ P, C.SO) {G₀ : List Term} {c c' : Config}
    {live : Asg} {Δ : Var → S} (r : PReduce P G₀ c c') (i : InvL c live)
    (s : St D procs G₀ c live Δ) :
    ∃ live' Δ', InvL c' live' ∧ St D procs G₀ c' live' Δ' := by
  classical
  obtain ⟨new, en, i'⟩ := i.reduce hS r.reduce
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, eP, _, inj, fr, fr₀, hm⟩ := r
  simp only at en
  have en := (List.append_cancel_left en).symm
  subst en
  obtain ⟨Γc, hH, hB⟩ := hP C (by simp [eP])
  let Γr : Nat → S := fun j => if h : ∃ n, ρ n = j then Γc h.choose else Δ (.w j)
  have er : ∀ n, Γr (ρ n) = Γc n := by
    intro n
    have h : ∃ n', ρ n' = ρ n := ⟨n, rfl⟩
    simp only [Γr, dite_eq_left h, inj _ _ h.choose_spec]
  let Θ : Var → S := fun v => if (C.ren ρ).occ v + (C.ren ρ).occ v.pair = 0 then Δ v
    else stOf D Γr v
  have cΘ : Coupled D Θ := by
    intro v
    by_cases h : (C.ren ρ).occ v + (C.ren ρ).occ v.pair = 0
    · have h' : (C.ren ρ).occ v.pair + (C.ren ρ).occ v = 0 := by omega
      simp only [Θ, h, h', Var.pair_pair, ite_true]; exact s.coupled v
    · have h' : ¬ (C.ren ρ).occ v.pair + (C.ren ρ).occ v = 0 := by omega
      simp only [Θ, h, h', Var.pair_pair, ite_false]; exact stOf_coupled Γr v
  have new : ∀ v : Var, (C.ren ρ).occ v ≠ 0 → Θ v = stOf D Γr v := by
    intro v h
    have : ¬ (C.ren ρ).occ v + (C.ren ρ).occ v.pair = 0 := by omega
    simp only [Θ, this, ite_false]
  have old : ∀ v : Var, (∀ u : Var, u.name = v.name → (C.ren ρ).occ u = 0) →
      Θ v = Δ v ∧ Θ v.pair = Δ v.pair := by
    intro v h
    have a := h v rfl
    have b := h v.pair (by cases v <;> rfl)
    constructor
    · have : (C.ren ρ).occ v + (C.ren ρ).occ v.pair = 0 := by omega
      simp only [Θ, this, ite_true]
    · have : (C.ren ρ).occ v.pair + (C.ren ρ).occ v = 0 := by omega
      simp only [Θ, Var.pair_pair, this, ite_true]
  have oG : ∀ t ∈ G₁ ++ A :: G₂, ∀ v, t.occ v ≠ 0 → Θ v = Δ v ∧ Θ v.pair = Δ v.pair := by
    intro t ht v hv
    refine old v fun u hu => ?_
    apply Classical.byContradiction; intro hc
    have f := fr u hc
    have q := occs_pos (v := v) ht hv
    rw [hu] at f; simp only at f
    cases v <;> simp only [Var.name] at f <;> omega
  have o₀ : ∀ t ∈ G₀, ∀ v, t.occ v ≠ 0 → Θ v = Δ v ∧ Θ v.pair = Δ v.pair := by
    intro t ht v hv
    refine old v fun u hu => ?_
    apply Classical.byContradiction; intro hc
    have f := fr₀ u hc
    have q := occs_pos (v := v) ht hv
    rw [hu] at f; simp only at f
    cases v <;> simp only [Var.name] at f <;> omega
  have oS : ∀ p ∈ σ, ∀ v, p.2.occ v ≠ 0 → Θ v = Δ v ∧ Θ v.pair = Δ v.pair := by
    intro p hp v hv
    refine old v fun u hu => ?_
    apply Classical.byContradiction; intro hc
    have f := fr u hc
    have q := occA_pos (v := v) hp hv
    rw [hu] at f; simp only at f
    cases v <;> simp only [Var.name] at f <;> omega
  have oD : ∀ p ∈ σ, Θ (.w p.1) = Δ (.w p.1) ∧ Θ (.r p.1) = Δ (.r p.1) := by
    intro p hp
    refine old (.w p.1) fun u hu => ?_
    apply Classical.byContradiction; intro hc
    have f := (fr u hc).1; rw [hu] at f
    simp only [Var.name] at f
    have := doms_pos (n := p.1) (t := p.2) hp; omega
  have exΘ : ∀ {t : Term}, (∀ v, t.occ v ≠ 0 → Θ v = Δ v ∧ Θ v.pair = Δ v.pair) →
      ∀ v d, t.occ v ≠ 0 → Ex Δ v d → Ex Θ v d := by
    intro t h v d hv q; unfold Ex at q ⊢; rw [q, (h v hv).1]
  have btΘ : ∀ {t : Term}, (∀ v, t.occ v ≠ 0 → Θ v = Δ v ∧ Θ v.pair = Δ v.pair) →
      ∀ v d, t.occ v ≠ 0 → Bt D Δ v d → Bt D Θ v d := by
    intro t h v d hv q; unfold Bt at q ⊢; rw [(h v hv).1, (h v hv).2]; exact q
  have leΘ : ∀ v d, (C.ren ρ).occ v ≠ 0 → Le D (stOf D Γr) v d → Le D Θ v d := by
    intro v d hv q; unfold Le at q ⊢; rw [new v hv]; exact q
  have newB : ∀ t ∈ (C.ren ρ).body, GoalQ D procs (Le D Θ) t := by
    intro t ht
    have ht' := ht
    simp only [Clause.ren, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    obtain ⟨p, a, d, rfl, hp, h⟩ := hB u hu
    refine ⟨p, a.bind (renV ρ), d, rfl, hp, (h.ren er).tm.mono fun v d hv => leΘ v d ?_⟩
    have := occs_pos (v := v) ht' hv
    simp only [Clause.occ]; omega
  obtain ⟨p, a, d, eA, hp, hA⟩ := s.goals A (by simp)
  have hA : Tm D (Ex Θ) false d a := hA.mono (exΘ fun v hv => oG A (by simp) v (by rw [eA]; exact hv))
  obtain ⟨p', a', d', eH, hp', hH⟩ := hH
  have M := Match.of_tmatch hm
  have eH' : (C.ren ρ).head = .fn p' (a'.bind (renV ρ)) := by simp [Clause.ren, eH, Term.bind]
  have hH' : Tm D (Le D Θ) false (D.dual d') (a'.bind (renV ρ)) :=
    (hH.ren er).tm.mono fun v d hv => leΘ v d (by
      have : (C.ren ρ).head.occ v = (a'.bind (renV ρ)).occ v := by rw [eH']; rfl
      simp only [Clause.occ]; omega)
  rw [eA, eH'] at M
  have T : AsgL D Θ m.goal ∧ AsgL D Θ m.head := by
    generalize m.goal = g at M ⊢
    generalize m.head = h at M ⊢
    cases M with
    | fn _ M =>
      rw [hp] at hp'; simp at hp'; subst hp'
      exact M.typedL hA hH'
  have Tn : AsgL D Θ (m.goal.close m.head) := by
    intro q hq
    simp only [Asg.close, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact (T.1 x hx).bindL cΘ T.2
  have live_sub : ∀ p ∈ live, p ∈ σ := by
    obtain ⟨⟨dead, hd, _⟩, _, _⟩ := i
    exact fun p hp => (hd p).2 (.inl hp)
  obtain ⟨Δ', l, kg, kl, w⟩ := St.exact (procs := procs) i' (by
      intro t ht
      simp only [List.mem_append, List.mem_map] at ht
      have og : ∀ t ∈ G₁ ++ A :: G₂, GoalQ D procs (Le D Θ) t := fun t ht =>
        (s.goals t ht).mono fun v d hv q => Ex.le (exΘ (oG t ht) v d hv q)
      rcases ht with ht | ⟨u, hu, rfl⟩ | ht
      · exact og t (by simp [ht])
      · exact (newB u hu).bindL cΘ T.2
      · exact og t (by simp [ht])) (by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · rw [(oD q (live_sub q hq)).1]
        exact (s.pending q hq).mono fun v d hv h => Ex.le (exΘ (oS q (live_sub q hq)) v d hv h)
      · exact Tn q hq)
  have c := cΘ.low l
  refine ⟨_, Δ', i', c, kg, kl, ?_, ?_, ?_⟩
  · exact fun t ht => (s.start t ht).mono fun v d hv h => Bt.low l (btΘ (o₀ t ht) v d hv h)
  · intro q hq
    rcases List.mem_append.1 hq with hq' | hq'
    · rw [w q hq, (oD q hq').1]
      exact (s.value q hq').mono fun v d hv h => Bt.low l (btΘ (oS q hq') v d hv h)
    · exact (kl q (by simp [hq'])).mono fun _ _ _ => Ex.bt c
  · intro q hq
    have : q ∈ live ++ m.goal.close m.head ∨ Δ' (.r q.1) = Θ (.r q.1) := by
      obtain ⟨⟨dead, hd, _, _, h2, _⟩, _, _⟩ := i'
      rcases (hd q).1 hq with h | h
      · exact .inl h
      · exact .inr (l.2 _ (h2 q h))
    rcases this with h | h
    · exact .inl h
    · rcases List.mem_append.1 hq with hq' | hq'
      · rcases s.given q hq' with h' | h'
        · exact .inl (by simp [h'])
        · right
          rw [h, (oD q hq').2]
          exact h'.mono fun v d hv h => Bt.low l (btΘ (oS q hq') v d hv h)
      · exact .inl (by simp [hq'])

theorem PReach.states {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D True procs C) (hS : ∀ C ∈ P, C.SO) {G₀ : List Term}
    (so : GoalSO G₀) {Γ₀ : Nat → S} (h₀ : ∀ t ∈ G₀, GoalT D True procs Γ₀ t) {c : Config}
    (r : PReach P G₀ c) : ∃ live Δ, InvL c live ∧ St D procs G₀ c live Δ := by
  induction r with
  | init =>
    obtain ⟨Δ, s⟩ := St.init so h₀
    exact ⟨[], Δ, ⟨⟨[], by simp, by simp, fun v => by simpa [occA] using so v, by simp,
      by simp [doms]⟩, by simp [doms], by simp⟩, s⟩
  | reduce _ s ih => obtain ⟨live, Δ, i, h⟩ := ih; exact h.reduce hP hS s i
  | communicate _ s ih =>
    obtain ⟨live, Δ, i, h⟩ := ih
    obtain ⟨G, σ, n, T, hT, hn⟩ := s
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (i.mem_live hT hn)
    obtain ⟨Δ', h'⟩ := h.communicate hn i
    exact ⟨_, Δ', i.communicate_at hn, h'⟩

/-! ### The outcome -/

/-- A variable of the outcome: it has no value, or its state is between the two, or it is a reader
whose value is yet to be communicated. -/
def Out (D : TypeSys S) (σ live : Asg) (Δ : Var → S) (v : Var) (d : S) : Prop :=
  look σ v.name = none ∨ Bt D Δ v d ∨
    ∃ T, v = .r v.name ∧ (v.name, T) ∈ live ∧ D.Sub d (D.dual (Δ (.w v.name)))

/-- The functors and constants are of the type, and each variable is at its state or, in the value
of a writer, at the dual. -/
def Lo (D : TypeSys S) (Q : Var → S → Prop) : S → Term → Prop
  | d, .var v => Q v d ∨ Q v (D.dual d)
  | d, .nil => D.isNil d
  | d, .fn f a => ∃ e, D.fn d f = some e ∧ Lo D Q e a
  | d, .pair t u => ∃ e₁ e₂, D.pair d = some (e₁, e₂) ∧ Lo D Q e₁ t ∧ Lo D Q e₂ u

theorem Lo.of_dual {Q : Var → S → Prop} {t : Term} {d : S} (h : Lo D Q (D.dual d) t) :
    Lo D Q d t := by
  induction t generalizing d with
  | var v => rcases h with h | h; exact .inr h; exact .inl (by rwa [D.dual_dual] at h)
  | nil => exact (D.nil_dual d).1 h
  | fn f a ih =>
    obtain ⟨e, he, ha⟩ := h
    have := D.fn_dual (D.dual d) f; rw [D.dual_dual, he] at this
    exact ⟨D.dual e, this, ih (by rwa [D.dual_dual])⟩
  | pair t u i₁ i₂ =>
    obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h
    have := D.pair_dual (D.dual d); rw [D.dual_dual, he] at this
    exact ⟨D.dual e₁, D.dual e₂, this, i₁ (by rwa [D.dual_dual]), i₂ (by rwa [D.dual_dual])⟩

theorem Lo.conf {Q : Var → S → Prop} {t : Term} {d : S} (h : Lo D Q d t) : Conf D d t := by
  induction t generalizing d with
  | var v => trivial
  | nil => exact h
  | fn f a ih => obtain ⟨e, he, ha⟩ := h; exact ⟨e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem Tm.lo {Q R : Var → S → Prop} {t : Term} {b : Bool} {d : S} (h : Tm D Q b d t)
    (i : ∀ v d, t.occ v ≠ 0 → Q v d → R v d) : Lo D R d t := by
  induction t generalizing b d with
  | var v => exact .inl (i v d (by simp [Term.occ]) h.2.2)
  | nil => exact h
  | fn f a ih => obtain ⟨_, _, e, he, ha⟩ := h; exact ⟨e, he, ih ha i⟩
  | pair t u i₁ i₂ =>
    obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h
    exact ⟨e₁, e₂, he, i₁ h₁ fun v d hv => i v d (by simp only [Term.occ]; omega),
      i₂ h₂ fun v d hv => i v d (by simp only [Term.occ]; omega)⟩

/-- The value of a variable, in the place of the variable. -/
theorem St.value_out {procs : String → Option S} {G₀ : List Term} {c : Config} {live : Asg}
    {Δ : Var → S} (i : InvL c live) (s : St D procs G₀ c live Δ) {v : Var} {d : S} {T : Term}
    (e : look c.sub v.name = some T) (h : Out D c.sub live Δ v d) :
    Lo D (Out D c.sub live Δ) d T := by
  have hT := look_mem e
  have pend : (v.name, T) ∈ live → ∀ {d}, D.Sub d (D.dual (Δ (.w v.name))) →
      Lo D (Out D c.sub live Δ) d T := by
    intro hl d sd
    refine (Tm.down (R := fun u d => D.Sub d (Δ u)) sd (s.pending _ hl)
      fun u d e _ s' q => by unfold Ex at q; rwa [← q]).lo fun u d hu q => ?_
    obtain ⟨⟨dead, hd, _, _, h2, h3⟩, _, _⟩ := i
    have ho := occA_pos (v := u) hl hu
    cases eu : look c.sub u.name with
    | none => exact .inl eu
    | some T' =>
      have hm := look_mem eu
      cases u with
      | w n =>
        have := h3 n (by have := doms_pos hm; simp only [Var.name] at this; omega); omega
      | r n =>
        rcases (hd _).1 hm with h | h
        · exact .inr (.inr ⟨T', rfl, h, D.trans q (s.coupled (.r n))⟩)
        · have := h2 _ h; simp only [Var.name] at this; omega
  have mid : ∀ {d}, D.Sub (Δ (.r v.name)) d → D.Sub d (D.dual (Δ (.w v.name))) →
      Lo D (Out D c.sub live Δ) d T := by
    intro d s₁ s₂
    rcases s.given _ hT with hl | hg
    · exact pend hl s₂
    · exact (Tm.between s₁ s₂ hg (s.value _ hT)).lo fun _ _ _ q => .inr (.inl q)
  rcases h with h | h | ⟨T', _, hl, sd⟩
  · rw [e] at h; cases h
  · cases v with
    | r n => exact mid h.1 h.2
    | w n =>
      refine Lo.of_dual (mid ?_ (D.sub_dual h.1))
      have := D.sub_dual h.2; rwa [D.dual_dual] at this
  · have : T' = T := by
      obtain ⟨⟨dead, hd, _⟩, ho, _⟩ := i
      have := look_of_mem ((hd _).2 (.inl hl)) (ho _)
      rw [e] at this; exact (Option.some.inj this).symm
    subst this
    exact pend hl sd

theorem Lo.bind {procs : String → Option S} {G₀ : List Term} {c : Config} {live : Asg}
    {Δ : Var → S} (i : InvL c live) (s : St D procs G₀ c live Δ) {t : Term} {d : S}
    (h : Lo D (Out D c.sub live Δ) d t) : Lo D (Out D c.sub live Δ) d (t.bind c.sub.full) := by
  induction t generalizing d with
  | var v =>
    simp only [Term.bind, Asg.full]
    cases e : look c.sub v.name with
    | none => exact h
    | some T =>
      rcases h with h | h
      · exact s.value_out i e h
      · exact (s.value_out i e h).of_dual
  | nil => exact h
  | fn f a ih => obtain ⟨e, he, ha⟩ := h; exact ⟨e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

/-- Corollary (Extension to Subtyping) of Theorem (Soundness of Well-Typing), "every output path in
its well-typed moded-atom semantics conforms to `D`", for a program that is well-typed with
subtyping and in which mode inversions occur at most once on each path that ends at a functor or a
constant, of the heads, of the unit goals of the bodies and of the initial goal.  The assignments
are applied to the initial goal however many times, for the writers and for the readers.
Difference: narrowing, by the condition on mode inversions.  Decision 132. -/
theorem soundness_subtyping {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D True procs C) (hS : ∀ C ∈ P, C.SO) {G₀ : List Term}
    (so : GoalSO G₀) {Γ₀ : Nat → S} (h₀ : ∀ t ∈ G₀, GoalT D True procs Γ₀ t) {c : Config}
    (r : PReach P G₀ c) (n : Nat) :
    ∀ t ∈ G₀, ∃ p a d, t.binds (Asg.full c.sub) n = .fn p a ∧ procs p = some d ∧ Conf D d a := by
  obtain ⟨live, Δ, i, s⟩ := r.states hP hS so h₀
  intro t ht
  obtain ⟨p, a, d, rfl, hp, h⟩ := s.start t ht
  suffices ∀ n, ∃ a', (Term.fn p a).binds (Asg.full c.sub) n = .fn p a' ∧
      Lo D (Out D c.sub live Δ) d a' by
    obtain ⟨a', h₁, h₂⟩ := this n; exact ⟨p, a', d, h₁, hp, h₂.conf⟩
  intro n
  induction n with
  | zero => exact ⟨a, rfl, h.lo fun _ _ _ q => .inr (.inl q)⟩
  | succ n ih =>
    obtain ⟨a', h₁, h₂⟩ := ih
    exact ⟨a'.bind (Asg.full c.sub), by simp only [Term.binds, h₁, Term.bind], h₂.bind i s⟩

end Grassroots.GLP
