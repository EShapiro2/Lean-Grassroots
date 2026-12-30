/-
TGLP: the type automaton, Definition (Well-Typed Clause) as one judgement, Lemma (Well-Typing
Preservation), Theorem (Soundness of Well-Typing), and Corollary (Extension to Subtyping), which
needs one more condition.
Source: EShapiro2/Moded-Types, commit 95fb7ab, sections/well-typing.tex and glp-semantics.tex.
-/
import Grassroots.GLP.Semantics

namespace Grassroots.GLP

/-- The type automaton.  A state is a type or its dual, or the list of the types of the arguments
of a functor.  `out d` is the mode `↑` of the position; `fn d f` is the state of the arguments of
the functor `f` below the state `d`; `isNil` and `pair` read the list of the arguments.  `Sub` is a
relation with the conditions of Definition (Subtyping).
Difference: representation.  Decision 123. -/
structure TypeSys (S : Type) where
  dual : S → S
  out : S → Bool
  isNil : S → Prop
  fn : S → String → Option S
  pair : S → Option (S × S)
  dual_dual : ∀ d, dual (dual d) = d
  out_dual : ∀ d, out (dual d) = !out d
  nil_dual : ∀ d, isNil (dual d) ↔ isNil d
  fn_dual : ∀ d f, fn (dual d) f = (fn d f).map dual
  pair_dual : ∀ d, pair (dual d) = (pair d).map fun p => (dual p.1, dual p.2)
  Sub : S → S → Prop
  refl : ∀ d, Sub d d
  trans : ∀ {d e f}, Sub d e → Sub e f → Sub d f
  sub_dual : ∀ {d e}, Sub d e → Sub (dual e) (dual d)
  sub_out : ∀ {d e}, Sub d e → out d = out e
  sub_nil : ∀ {d e}, Sub d e → isNil d → isNil e
  sub_fn : ∀ {d e f d'}, Sub d e → out d = true → fn d f = some d' →
    ∃ e', fn e f = some e' ∧ Sub d' e'
  sub_pair : ∀ {d e d₁ d₂}, Sub d e → pair d = some (d₁, d₂) →
    ∃ e₁ e₂, pair e = some (e₁, e₂) ∧ Sub d₁ e₁ ∧ Sub d₂ e₂

variable {S : Type} (D : TypeSys S)

/-- The state is of a type, and not of a list of arguments. -/
def TypeSys.Val (d : S) : Prop := D.pair d = none ∧ ¬ D.isNil d

/-- The one judgement.  `Γ X` is the type of the writer `X`; the type of `X?` is its dual.  A writer
is at a produced position, a reader at a consumed one; the writer's type is that of its position
or a supertype, and the reader's position accepts the writer's type.  With `k`, "mode inversions
occur at most once per path": `b` holds below a consumed position, and there a term that is not a
variable is at a consumed position.
Difference: reading.  Decision 124. -/
def HasT (k : Prop) (Γ : Nat → S) : Bool → S → Term → Prop
  | _, d, .var (.w x) => D.Val d ∧ D.out d = true ∧ D.Sub d (Γ x)
  | _, d, .var (.r x) => D.Val d ∧ D.out d = false ∧ D.Sub (Γ x) (D.dual d)
  | _, d, .nil => D.isNil d
  | b, d, .fn f a => D.Val d ∧ (k → b = true → D.out d = false) ∧
      ∃ e, D.fn d f = some e ∧ HasT k Γ (b || !D.out d) e a
  | b, d, .pair t u => ∃ e₁ e₂, D.pair d = some (e₁, e₂) ∧ HasT k Γ b e₁ t ∧ HasT k Γ b e₂ u

/-- Definition (Conformance) of the paths of a term: its functors and constants are those of the
type, and a variable may be at each position.
Difference: representation.  Decision 125. -/
def Conf : S → Term → Prop
  | _, .var _ => True
  | d, .nil => D.isNil d
  | d, .fn f a => ∃ e, D.fn d f = some e ∧ Conf e a
  | d, .pair t u => ∃ e₁ e₂, D.pair d = some (e₁, e₂) ∧ Conf e₁ t ∧ Conf e₂ u

/-- A unit goal typed by the declarations: `procs p` is the list of the types of the arguments of
the procedure `p`. -/
def GoalT (k : Prop) (procs : String → Option S) (Γ : Nat → S) (t : Term) : Prop :=
  ∃ p a d, t = .fn p a ∧ procs p = some d ∧ HasT D k Γ false d a

/-- A head is typed as a unit goal is, by the dual of the declaration. -/
def HeadT (k : Prop) (procs : String → Option S) (Γ : Nat → S) (t : Term) : Prop :=
  ∃ p a d, t = .fn p a ∧ procs p = some d ∧ HasT D k Γ false (D.dual d) a

/-- Definition (Well-Typed Clause), and with `Sub` Definition (Well-Typed Clause with Subtyping).
Difference: reading.  Decision 124. -/
def ClauseT (k : Prop) (procs : String → Option S) (C : Clause) : Prop :=
  ∃ Γ, HeadT D k procs Γ C.head ∧ ∀ B ∈ C.body, GoalT D k procs Γ B

variable {D} {k : Prop} {Γ : Nat → S}

namespace TypeSys

theorem sub_nil' {d e : S} (s : D.Sub d e) (h : D.isNil e) : D.isNil d := by
  have := D.sub_nil (D.sub_dual s) ((D.nil_dual e).2 h)
  exact (D.nil_dual d).1 this

theorem sub_pair' {d e e₁ e₂ : S} (s : D.Sub d e) (h : D.pair e = some (e₁, e₂)) :
    ∃ d₁ d₂, D.pair d = some (d₁, d₂) ∧ D.Sub d₁ e₁ ∧ D.Sub d₂ e₂ := by
  obtain ⟨x, y, hx, s₁, s₂⟩ := D.sub_pair (d₁ := D.dual e₁) (d₂ := D.dual e₂) (D.sub_dual s)
    (by rw [D.pair_dual, h]; rfl)
  refine ⟨D.dual x, D.dual y, ?_, ?_, ?_⟩
  · have := D.pair_dual (D.dual d); rw [D.dual_dual, hx] at this; simpa using this
  · have := D.sub_dual s₁; rwa [D.dual_dual] at this
  · have := D.sub_dual s₂; rwa [D.dual_dual] at this

theorem sub_fn' {d e e' : S} {f : String} (s : D.Sub d e) (o : D.out e = false)
    (h : D.fn e f = some e') : ∃ d', D.fn d f = some d' ∧ D.Sub d' e' := by
  obtain ⟨x, hx, s₁⟩ := D.sub_fn (d' := D.dual e') (D.sub_dual s) (by rw [D.out_dual, o]; rfl)
    (by rw [D.fn_dual, h]; rfl)
  refine ⟨D.dual x, ?_, ?_⟩
  · have := D.fn_dual (D.dual d) f; rw [D.dual_dual, hx] at this; simpa using this
  · have := D.sub_dual s₁; rwa [D.dual_dual] at this

theorem Val.dual {d : S} (h : D.Val d) : D.Val (D.dual d) :=
  ⟨by rw [D.pair_dual, h.1]; rfl, fun n => h.2 ((D.nil_dual d).1 n)⟩

theorem Val.sub {d e : S} (s : D.Sub d e) (h : D.Val e) : D.Val d := by
  refine ⟨?_, fun n => h.2 (D.sub_nil s n)⟩
  cases e' : D.pair d with
  | none => rfl
  | some p =>
    obtain ⟨_, _, h', _⟩ := D.sub_pair (d₁ := p.1) (d₂ := p.2) s e'
    rw [h.1] at h'; cases h'

end TypeSys

/-- The condition of the theorems: mode inversions occur at most once per path, or a type is a
subtype of itself alone. -/
def Cond (D : TypeSys S) (k : Prop) : Prop := k ∨ ∀ d e, D.Sub d e → d = e

theorem HasT.weaken {t : Term} {b : Bool} {d : S} (h : HasT D k Γ true d t) :
    HasT D k Γ b d t := by
  induction t generalizing b d with
  | var v => cases v <;> exact h
  | nil => exact h
  | fn f a ih =>
    obtain ⟨v, c, e, he, ha⟩ := h
    exact ⟨v, fun hk _ => c hk rfl, e, he, ih (by simpa using ha)⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

/-- A term at a consumed position is a term below a consumed position. -/
theorem HasT.enter {t : Term} {b : Bool} {d : S} (v : D.Val d) (o : D.out d = false)
    (h : HasT D k Γ b d t) : HasT D k Γ true d t := by
  cases t with
  | var v => cases v <;> exact h
  | nil => exact h
  | fn f a =>
    obtain ⟨v, _, e, he, ha⟩ := h
    exact ⟨v, fun _ _ => o, e, he, by simpa [o] using ha⟩
  | pair t u => obtain ⟨e₁, e₂, he, _⟩ := h; rw [v.1] at he; cases he

/-- Below a consumed position a term has each smaller type. -/
theorem HasT.down (hk : Cond D k) {t : Term} {d e : S} (s : D.Sub e d)
    (h : HasT D k Γ true d t) : HasT D k Γ true e t := by
  rcases hk with hk | hk
  · induction t generalizing d e with
    | var v =>
      cases v with
      | w x => exact ⟨h.1.sub s, by rw [D.sub_out s]; exact h.2.1, D.trans s h.2.2⟩
      | r x =>
        exact ⟨h.1.sub s, by rw [D.sub_out s]; exact h.2.1, D.trans h.2.2 (D.sub_dual s)⟩
    | nil => exact D.sub_nil' s h
    | fn f a ih =>
      obtain ⟨v, c, x, hx, ha⟩ := h
      have o := c hk rfl
      obtain ⟨y, hy, s'⟩ := D.sub_fn' s o hx
      exact ⟨v.sub s, fun _ _ => by rw [D.sub_out s]; exact o, y, hy, by
        simp only [Bool.true_or] at ha ⊢; exact ih s' ha⟩
    | pair t u i₁ i₂ =>
      obtain ⟨x₁, x₂, hx, h₁, h₂⟩ := h
      obtain ⟨y₁, y₂, hy, s₁, s₂⟩ := D.sub_pair' s hx
      exact ⟨y₁, y₂, hy, i₁ s₁ h₁, i₂ s₂ h₂⟩
  · exact hk _ _ s ▸ h

/-- The assignments are typed: the term assigned to `X?` has the type of `X?`. -/
def AsgT (D : TypeSys S) (k : Prop) (Γ : Nat → S) (s : Asg) : Prop :=
  ∀ p ∈ s, HasT D k Γ true (D.dual (Γ p.1)) p.2

/-- Term matching of a unit goal and a head gives typed assignments. -/
theorem Match.typed (hk : Cond D k) {A H : Term} {g h : Asg} (M : Match A H g h) :
    ∀ {b b' : Bool} {d : S}, HasT D k Γ b d A → HasT D k Γ b' (D.dual d) H →
      AsgT D k Γ g ∧ AsgT D k Γ h := by
  induction M with
  | gw x t _ =>
    intro b b' d hA hH
    refine ⟨?_, by simp [AsgT]⟩
    intro p hp; simp at hp; subst hp
    exact (hH.enter hA.1.dual (by rw [D.out_dual, hA.2.1]; rfl)).down hk (D.sub_dual hA.2.2)
  | hw y t _ =>
    intro b b' d hA hH
    refine ⟨by simp [AsgT], ?_⟩
    intro p hp; simp at hp; subst hp
    have v := hH.1.dual; have o := hH.2.1; have s := D.sub_dual hH.2.2
    rw [D.dual_dual] at v s
    rw [D.out_dual] at o
    exact (hA.enter v (by simpa using o)).down hk s
  | nil => intros; exact ⟨by simp [AsgT], by simp [AsgT]⟩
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

/-- A reader replaced by the term assigned to it: the term keeps its type. -/
theorem HasT.bind (hk : Cond D k) {s : Asg} (hs : AsgT D k Γ s) {t : Term} {b : Bool} {d : S}
    (h : HasT D k Γ b d t) : HasT D k Γ b d (t.bind s.onR) := by
  induction t generalizing b d with
  | var v =>
    cases v with
    | w x => exact h
    | r x =>
      simp only [Term.bind, Asg.onR]
      cases e : look s x with
      | none => exact h
      | some T =>
        have q := D.sub_dual h.2.2
        rw [D.dual_dual] at q
        exact ((hs _ (look_mem e)).down hk q).weaken
  | nil => exact h
  | fn f a ih => obtain ⟨v, c, e, he, ha⟩ := h; exact ⟨v, c, e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem GoalT.bind (hk : Cond D k) {procs : String → Option S} {s : Asg} (hs : AsgT D k Γ s)
    {t : Term} (h : GoalT D k procs Γ t) : GoalT D k procs Γ (t.bind s.onR) := by
  obtain ⟨p, a, d, rfl, hp, ha⟩ := h
  exact ⟨p, a.bind s.onR, d, rfl, hp, ha.bind hk hs⟩

/-! ### The types of the variables of a renamed clause -/

/-- The typing of a term depends on the types of its variables. -/
theorem HasT.congr {Γ' : Nat → S} {t : Term} {b : Bool} {d : S}
    (e : ∀ v, t.occ v ≠ 0 → Γ v.name = Γ' v.name) (h : HasT D k Γ b d t) : HasT D k Γ' b d t := by
  induction t generalizing b d with
  | var v =>
    have := e v (by simp [Term.occ])
    cases v <;> simp only [Var.name] at this <;> simpa only [HasT, this] using h
  | nil => exact h
  | fn f a ih => obtain ⟨v, c, x, hx, ha⟩ := h; exact ⟨v, c, x, hx, ih e ha⟩
  | pair t u i₁ i₂ =>
    obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h
    exact ⟨e₁, e₂, he, i₁ (fun v hv => e v (by simp only [Term.occ]; omega)) h₁,
      i₂ (fun v hv => e v (by simp only [Term.occ]; omega)) h₂⟩

theorem HasT.ren {Γ' : Nat → S} {ρ : Nat → Nat} {t : Term} {b : Bool} {d : S}
    (e : ∀ n, Γ' (ρ n) = Γ n) (h : HasT D k Γ b d t) :
    HasT D k Γ' b d (t.bind (renV ρ)) := by
  induction t generalizing b d with
  | var v => cases v <;> simpa only [Term.bind, renV, HasT, e] using h
  | nil => exact h
  | fn f a ih => obtain ⟨v, c, x, hx, ha⟩ := h; exact ⟨v, c, x, hx, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem occs_pos {v : Var} {t : Term} : ∀ {B : List Term}, t ∈ B → t.occ v ≠ 0 → occs v B ≠ 0
  | t' :: B, h, h' => by
    simp only [occs]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := occs_pos h h'; omega

theorem occA_pos {v : Var} {p : Nat × Term} : ∀ {s : Asg}, p ∈ s → p.2.occ v ≠ 0 → occA v s ≠ 0
  | (n, t) :: s, h, h' => by
    simp only [occA]
    rcases List.mem_cons.1 h with rfl | h
    · simp only at h'; omega
    · have := occA_pos h h'; omega

/-! ### Runs -/

/-- Reduce in a proper run: the clause is renamed apart also from the initial goal.
Difference: reading.  Decision 126. -/
inductive PReduce (P : List Clause) (G₀ : List Term) : Config → Config → Prop where
  | mk (G₁ G₂ : List Term) (A : Term) (σ : Asg) (P₁ P₂ : List Clause) (C : Clause)
      (ρ : Nat → Nat) (m : MGU) :
      P = P₁ ++ C :: P₂ →
      (∀ C' ∈ P₁, C'.guarded = false → ∀ ρ', tmatch A (C'.ren ρ').head = none) →
      (∀ i j, ρ i = ρ j → i = j) →
      Fresh (C.ren ρ) ⟨G₁ ++ A :: G₂, σ⟩ →
      Fresh (C.ren ρ) ⟨G₀, []⟩ →
      tmatch A (C.ren ρ).head = some m →
      PReduce P G₀ ⟨G₁ ++ A :: G₂, σ⟩
        ⟨G₁ ++ ((C.ren ρ).body.map (Term.bind m.head.onR) ++ G₂), σ ++ m.goal.close m.head⟩

theorem PReduce.reduce {P : List Clause} {G₀ : List Term} {c c' : Config}
    (s : PReduce P G₀ c c') : Reduce P c c' := by
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, a, b, c, d, _, e⟩ := s
  exact .mk G₁ G₂ A σ P₁ P₂ C ρ m a b c d e

/-- The configurations of the proper runs from `(G₀, ∅)`. -/
inductive PReach (P : List Clause) (G₀ : List Term) : Config → Prop where
  | init : PReach P G₀ ⟨G₀, []⟩
  | reduce {c c'} : PReach P G₀ c → PReduce P G₀ c c' → PReach P G₀ c'
  | communicate {c c'} : PReach P G₀ c → Communicate c c' → PReach P G₀ c'

theorem PReach.reach {P : List Clause} {G₀ : List Term} {c : Config} (r : PReach P G₀ c) :
    Reach P ⟨G₀, []⟩ c := by
  induction r with
  | init => exact .init
  | reduce _ s ih => exact .reduce ih s.reduce
  | communicate _ s ih => exact .communicate ih s

/-- Lemma (Well-Typing Preservation), items 2 and 3: in a proper run from a well-typed initial goal
each goal is well-typed, and the term assigned to a reader has the type of the reader.  It holds
with exact types, and with subtyping if mode inversions occur at most once per path of a term.
`Γ` extends the types of the variables of the initial goal.
Difference: reading.  Decision 124. -/
theorem typing_preservation (hk : Cond D k) {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D k procs C) {G₀ : List Term} {Γ₀ : Nat → S}
    (h₀ : ∀ t ∈ G₀, GoalT D k procs Γ₀ t) {c : Config} (r : PReach P G₀ c) :
    ∃ Γ, (∀ v, occs v G₀ ≠ 0 → Γ v.name = Γ₀ v.name) ∧
      (∀ t ∈ c.goals, GoalT D k procs Γ t) ∧ AsgT D k Γ c.sub := by
  classical
  induction r with
  | init => exact ⟨Γ₀, fun _ _ => rfl, h₀, by simp [AsgT]⟩
  | communicate _ s ih =>
    obtain ⟨Γ, e, hg, ha⟩ := ih
    obtain ⟨G, σ, n, T, hT, hn⟩ := s
    refine ⟨Γ, e, ?_, ha⟩
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact (hg u hu).bind hk (by intro p hp; simp at hp; subst hp; exact ha _ hT)
  | reduce _ s ih =>
    obtain ⟨Γ, e, hg, ha⟩ := ih
    obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, eP, _, inj, fr, fr₀, hm⟩ := s
    obtain ⟨Γc, hH, hB⟩ := hP C (by simp [eP])
    simp only at hg ha
    -- the types of the variables of the clause and of the configuration, together
    let Γr : Nat → S := fun j => if h : ∃ n, ρ n = j then Γc h.choose else Γ j
    have er : ∀ n, Γr (ρ n) = Γc n := by
      intro n
      have h : ∃ n', ρ n' = ρ n := ⟨n, rfl⟩
      simp only [Γr, dite_eq_left h, inj _ _ h.choose_spec]
    let Γ' : Nat → S := fun j => if (C.ren ρ).occ (.w j) + (C.ren ρ).occ (.r j) = 0 then Γ j
      else Γr j
    have old : ∀ v : Var, (∀ u : Var, u.name = v.name → (C.ren ρ).occ u = 0) →
        Γ v.name = Γ' v.name := by
      intro v h
      simp only [Γ', h (.w v.name) rfl, h (.r v.name) rfl, Nat.add_zero, ite_true]
    have new : ∀ v : Var, (C.ren ρ).occ v ≠ 0 → Γr v.name = Γ' v.name := by
      intro v h
      have : (C.ren ρ).occ (.w v.name) + (C.ren ρ).occ (.r v.name) ≠ 0 := by
        cases v <;> simp only [Var.name] <;> omega
      simp only [Γ', ite_eq_right this]
    have oldG : ∀ t ∈ G₁ ++ A :: G₂, GoalT D k procs Γ' t := by
      intro t ht
      obtain ⟨p, a, d, rfl, hp, h⟩ := hg t ht
      refine ⟨p, a, d, rfl, hp, h.congr fun v hv => old v fun u hu => ?_⟩
      apply Classical.byContradiction; intro hc
      have f := fr u hc
      have q := occs_pos (v := v) ht hv
      rw [hu] at f; simp only at f
      cases v <;> simp only [Var.name] at f <;> omega
    have oldS : AsgT D k Γ' σ := by
      intro p hp
      have q := ha p hp
      have e₁ : Γ p.1 = Γ' p.1 := old (.w p.1) fun u hu => by
        apply Classical.byContradiction; intro hc
        have f := (fr u hc).1; rw [hu] at f
        simp only [Var.name] at f
        have := doms_pos hp; omega
      rw [← e₁]
      refine q.congr fun v hv => old v fun u hu => ?_
      apply Classical.byContradiction; intro hc
      have f := fr u hc
      have q := occA_pos (v := v) hp hv
      rw [hu] at f; simp only at f
      cases v <;> simp only [Var.name] at f <;> omega
    have newB : ∀ t ∈ (C.ren ρ).body, GoalT D k procs Γ' t := by
      intro t ht
      have ht' := ht
      simp only [Clause.ren, List.mem_map] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      obtain ⟨p, a, d, rfl, hp, h⟩ := hB u hu
      refine ⟨p, a.bind (renV ρ), d, rfl, hp, (h.ren er).congr fun v hv => new v ?_⟩
      have := occs_pos (v := v) ht' hv
      simp only [Clause.occ]; omega
    obtain ⟨p, a, d, eA, hp, hA⟩ := oldG A (by simp)
    obtain ⟨p', a', d', eH, hp', hH⟩ := hH
    have M := Match.of_tmatch hm
    have eH' : (C.ren ρ).head = .fn p' (a'.bind (renV ρ)) := by simp [Clause.ren, eH, Term.bind]
    have hH' : HasT D k Γ' false (D.dual d') (a'.bind (renV ρ)) :=
      (hH.ren er).congr fun v hv => new v (by
        have : (C.ren ρ).head.occ v = (a'.bind (renV ρ)).occ v := by rw [eH']; rfl
        simp only [Clause.occ]; omega)
    rw [eA, eH'] at M
    have T : AsgT D k Γ' m.goal ∧ AsgT D k Γ' m.head := by
      generalize m.goal = g at M ⊢
      generalize m.head = h at M ⊢
      cases M with
      | fn _ M =>
        rw [hp] at hp'; simp at hp'; subst hp'
        exact M.typed hk hA hH'
    refine ⟨Γ', ?_, ?_, ?_⟩
    · intro v hv
      rw [← e v hv]
      refine (old v fun u hu => ?_).symm
      apply Classical.byContradiction; intro hc
      have f := fr₀ u hc
      rw [hu] at f; simp only at f
      cases v <;> simp only [Var.name] at f <;> omega
    · intro t ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ht | ⟨u, hu, rfl⟩ | ht
      · exact oldG t (by simp [ht])
      · exact (newB u hu).bind hk T.2
      · exact oldG t (by simp [ht])
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact oldS q hq
      · simp only [Asg.close, List.mem_map] at hq
        obtain ⟨x, hx, rfl⟩ := hq
        exact (T.1 x hx).bind hk T.2

/-! ### The outcome -/

theorem HasT.conf {t : Term} {b : Bool} {d : S} (h : HasT D k Γ b d t) : Conf D d t := by
  induction t generalizing b d with
  | var v => trivial
  | nil => exact h
  | fn f a ih => obtain ⟨_, _, e, he, ha⟩ := h; exact ⟨e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem Conf.of_dual {t : Term} {d : S} (h : Conf D (D.dual d) t) : Conf D d t := by
  induction t generalizing d with
  | var v => trivial
  | nil => exact (D.nil_dual d).1 h
  | fn f a ih =>
    obtain ⟨e, he, ha⟩ := h
    have := D.fn_dual (D.dual d) f; rw [D.dual_dual, he] at this
    exact ⟨D.dual e, this, ih (by rwa [D.dual_dual])⟩
  | pair t u i₁ i₂ =>
    obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h
    have := D.pair_dual (D.dual d); rw [D.dual_dual, he] at this
    exact ⟨D.dual e₁, D.dual e₂, this, i₁ (by rwa [D.dual_dual]), i₂ (by rwa [D.dual_dual])⟩

/-- A substitution applied `n` times. -/
def Term.binds (s : Var → Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => (t.binds s n).bind s

/-- Theorem (Soundness of Well-Typing), of the value of a writer: in a proper run from a well-typed
initial goal, the term that the run assigns to a writer of the initial goal, with the values of its
readers in it however many times, conforms to the type of the writer.  It holds with exact types,
and with subtyping if mode inversions occur at most once per path of a term.
Difference: narrowing.  Decision 125. -/
theorem value_soundness (hk : Cond D k) {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D k procs C) {G₀ : List Term} {Γ₀ : Nat → S}
    (h₀ : ∀ t ∈ G₀, GoalT D k procs Γ₀ t) {c : Config} (r : PReach P G₀ c)
    {x : Nat} (hx : occs (.w x) G₀ ≠ 0) {T : Term} (hT : (x, T) ∈ c.sub) (n : Nat) :
    Conf D (Γ₀ x) (T.binds (Asg.onR c.sub) n) := by
  obtain ⟨Γ, e, _, ha⟩ := typing_preservation hk hP h₀ r
  have : HasT D k Γ true (D.dual (Γ x)) (T.binds (Asg.onR c.sub) n) := by
    induction n with
    | zero => exact ha _ hT
    | succ n ih => exact ih.bind hk ha
  have ex : Γ x = Γ₀ x := e (.w x) hx
  rw [← ex]
  exact this.conf.of_dual

/-- `σ` as a substitution for the writers and for the readers: "`σ⋆`". -/
def Asg.full (s : Asg) (v : Var) : Term := (look s v.name).getD (.var v)

/-- Each variable of the term is at a position of its type or of the dual. -/
def Loose (D : TypeSys S) (Γ : Nat → S) : S → Term → Prop
  | d, .var v => Γ v.name = d ∨ Γ v.name = D.dual d
  | d, .nil => D.isNil d
  | d, .fn f a => ∃ e, D.fn d f = some e ∧ Loose D Γ e a
  | d, .pair t u => ∃ e₁ e₂, D.pair d = some (e₁, e₂) ∧ Loose D Γ e₁ t ∧ Loose D Γ e₂ u

theorem Loose.of_dual {t : Term} {d : S} (h : Loose D Γ (D.dual d) t) : Loose D Γ d t := by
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

theorem Loose.conf {t : Term} {d : S} (h : Loose D Γ d t) : Conf D d t := by
  induction t generalizing d with
  | var v => trivial
  | nil => exact h
  | fn f a ih => obtain ⟨e, he, ha⟩ := h; exact ⟨e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem HasT.loose (hs : ∀ d e, D.Sub d e → d = e) {t : Term} {b : Bool} {d : S}
    (h : HasT D k Γ b d t) : Loose D Γ d t := by
  induction t generalizing b d with
  | var v =>
    cases v with
    | w x => exact .inl (hs _ _ h.2.2).symm
    | r x => exact .inr (hs _ _ h.2.2)
  | nil => exact h
  | fn f a ih => obtain ⟨_, _, e, he, ha⟩ := h; exact ⟨e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

theorem Loose.bind (hs : ∀ d e, D.Sub d e → d = e) {s : Asg} (ha : AsgT D k Γ s) {t : Term}
    {d : S} (h : Loose D Γ d t) : Loose D Γ d (t.bind s.full) := by
  induction t generalizing d with
  | var v =>
    simp only [Term.bind, Asg.full]
    cases e : look s v.name with
    | none => exact h
    | some T =>
      have q := (ha _ (look_mem e)).loose hs
      simp only at q
      rcases h with h | h
      · rw [h] at q; exact q.of_dual
      · rw [h, D.dual_dual] at q; exact q
  | nil => exact h
  | fn f a ih => obtain ⟨e, he, ha⟩ := h; exact ⟨e, he, ih ha⟩
  | pair t u i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

/-- Theorem (Soundness of Well-Typing): "If a typed GLP program `P = (Cs, D)` is well-typed, then
every output path in its well-typed moded-atom semantics conforms to `D`."  The assignments are
applied to the initial goal however many times, for the writers and for the readers, so also as many
times as their fixed point needs.
Difference: representation.  Decision 125. -/
theorem soundness (hs : ∀ d e, D.Sub d e → d = e) {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D k procs C) {G₀ : List Term} {Γ₀ : Nat → S}
    (h₀ : ∀ t ∈ G₀, GoalT D k procs Γ₀ t) {c : Config} (r : PReach P G₀ c) (n : Nat) :
    ∀ t ∈ G₀, ∃ p a d, t.binds (Asg.full c.sub) n = .fn p a ∧ procs p = some d ∧ Conf D d a := by
  obtain ⟨Γ, e, _, ha⟩ := typing_preservation (.inr hs) hP h₀ r
  intro t ht
  obtain ⟨p, a, d, rfl, hp, h⟩ := h₀ t ht
  have h' : HasT D k Γ false d a := h.congr fun v hv => (e v (occs_pos (v := v) ht hv)).symm
  have l : Loose D Γ d a := h'.loose hs
  suffices ∀ n, ∃ a', (Term.fn p a).binds (Asg.full c.sub) n = .fn p a' ∧ Loose D Γ d a' by
    obtain ⟨a', h₁, h₂⟩ := this n; exact ⟨p, a', d, h₁, hp, h₂.conf⟩
  intro n
  induction n with
  | zero => exact ⟨a, rfl, l⟩
  | succ n ih =>
    obtain ⟨a', h₁, h₂⟩ := ih
    exact ⟨a'.bind (Asg.full c.sub), by simp only [Term.binds, h₁, Term.bind], h₂.bind hs ha⟩

end Grassroots.GLP
