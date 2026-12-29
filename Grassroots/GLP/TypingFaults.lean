/-
The example against Corollary (Extension to Subtyping) of TGLP: a program that is well-typed with
subtyping and has an output that does not conform to its type.
Source: EShapiro2/Moded-Types, commit 95fb7ab, sections/well-typing.tex and glp-semantics.tex.
-/
import Grassroots.GLP.Typing
import Grassroots.GLP.Faults

namespace Grassroots.GLP.Faults

/-- The types of the example, and the lists of the types of the arguments of their functors and of
the procedures: `Zero ::= zero.  Nat ::= zero ; five.  R ::= r(Nat?).  Q ::= r(Zero?).`, and
`procedure p(R).  procedure c(R?, Q).  procedure main(Q).` -/
inductive Ty where
  | zero | nat | r | q | done | argR | argQ | argP | argC | argC' | argMain
  deriving DecidableEq

/-- The functors of each type. -/
def tyFn : Ty → String → Option Ty
  | .zero, f => if f = "zero" then some .done else none
  | .nat, f => if f = "zero" then some .done else if f = "five" then some .done else none
  | .r, f => if f = "r" then some .argR else none
  | .q, f => if f = "r" then some .argQ else none
  | _, _ => none

/-- The first argument of a list, `true` if it has the mode of the list, and the others. -/
def tyPair : Ty → Option ((Ty × Bool) × Ty)
  | .argR => some ((.nat, false), .done)
  | .argQ => some ((.zero, false), .done)
  | .argP => some ((.r, true), .done)
  | .argC => some ((.r, false), .argC')
  | .argC' => some ((.q, true), .done)
  | .argMain => some ((.q, true), .done)
  | _ => none

/-- `Zero <: Nat` and `R <: Q`, the second since `Zero <: Nat` at an inverted position. -/
def tyLe (t u : Ty) : Bool :=
  t = u ∨ (t = .zero ∧ u = .nat) ∨ (t = .r ∧ u = .q) ∨ (t = .argR ∧ u = .argQ)

/-- A state is a type with its mode, `true` for produced. -/
def exSys : TypeSys (Ty × Bool) where
  dual d := (d.1, !d.2)
  out d := d.2
  isNil d := d.1 = .done
  fn d f := (tyFn d.1 f).map fun e => (e, d.2)
  pair d := (tyPair d.1).map fun e => ((e.1.1, e.1.2 == d.2), (e.2, d.2))
  Sub d e := d.2 = e.2 ∧ (if d.2 then tyLe d.1 e.1 else tyLe e.1 d.1) = true
  dual_dual := by rintro ⟨t, b⟩; simp
  out_dual := by simp
  nil_dual := by simp
  fn_dual := by rintro ⟨t, b⟩ f; cases tyFn t f <;> simp_all
  pair_dual := by rintro ⟨t, b⟩; cases t <;> cases b <;> simp [tyPair]
  refl := by rintro ⟨t, b⟩; cases b <;> simp [tyLe]
  trans := by
    rintro ⟨t, b⟩ ⟨u, b'⟩ ⟨v, b''⟩ ⟨h, h'⟩ ⟨g, g'⟩
    simp only at h g; subst h; subst g
    refine ⟨rfl, ?_⟩
    cases b <;> cases t <;> cases u <;> first | (simp [tyLe] at h'; done) | (cases v <;> simp_all [tyLe])
  sub_dual := by
    rintro ⟨t, b⟩ ⟨u, b'⟩ ⟨h, h'⟩
    simp only at h; subst h; cases b <;> simp_all
  sub_out := fun h => h.1
  sub_nil := by
    rintro ⟨t, b⟩ ⟨u, b'⟩ ⟨h, h'⟩ n
    simp only at h n; subst h; subst n; cases b <;> cases u <;> simp_all [tyLe]
  sub_fn := by
    rintro ⟨t, b⟩ ⟨u, b'⟩ f d' ⟨h, h'⟩ o e
    simp only at h o; subst h; subst o
    cases t <;> cases u <;> simp [tyLe] at h' <;> simp only [tyFn] at e ⊢ <;>
      (try split at e) <;> simp_all <;> (try split at e) <;> simp_all [tyLe] <;> subst e <;> simp
  sub_pair := by
    rintro ⟨t, b⟩ ⟨u, b'⟩ d₁ d₂ ⟨h, h'⟩ e
    simp only at h; subst h
    cases b <;> cases t <;> cases u <;> simp [tyLe] at h' <;> simp [tyPair] at e <;>
      obtain ⟨rfl, rfl⟩ := e <;> simp [tyPair, tyLe]

/-- The declarations of `p`, `c` and `main`. -/
def exProcs (p : String) : Option (Ty × Bool) :=
  if p = "p" then some (.argP, true) else if p = "c" then some (.argC, true)
  else if p = "main" then some (.argMain, true) else none

/-- `p(r(five)).  c(X, X?).  main(Y?) :- p(X), c(X?, Y).` -/
def exP : List Clause :=
  [⟨app "p" [app "r" [app "five" []]], []⟩,
   ⟨app "c" [W 0, R 0], []⟩,
   ⟨app "main" [R 1], [app "p" [W 0], app "c" [R 0, W 1]]⟩]

/-- The program is well-typed with subtyping. -/
theorem exP_typed : ∀ C ∈ exP, ClauseT exSys False exProcs C := by
  intro C hC
  simp only [exP, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact ⟨fun _ => (.r, true), ⟨"p", _, _, rfl, rfl,
      ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, False.elim, _, rfl, _, _, rfl, ⟨⟨rfl, nofun⟩, False.elim, _, rfl, rfl⟩, rfl⟩, rfl⟩⟩, by simp⟩
  · exact ⟨fun _ => (.r, true), ⟨"c", _, _, rfl, rfl,
      ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, _, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, rfl⟩⟩, by simp⟩
  · refine ⟨fun n => if n = 0 then (.r, true) else (.q, true), ⟨"main", _, _, rfl, rfl,
      ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, rfl⟩⟩, ?_⟩
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact ⟨"p", _, _, rfl, rfl, ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, rfl⟩⟩
    · exact ⟨"c", _, _, rfl, rfl, ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, _, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, rfl⟩⟩

/-- `r(five)`. -/
abbrev rFive : Term := app "r" [app "five" []]

/-- The last configuration of the run: the goal is empty. -/
def exEnd : Config := ⟨[], [(0, R 7), (6, rFive), (7, rFive)]⟩

/-- A clause of the example renamed by `n ↦ n + j` is apart from what has its variables below `j`. -/
theorem fresh_dec (C : Clause) (c : Config) (l : List Var)
    (h : ∀ v, C.occ v ≠ 0 → v ∈ l)
    (h' : ∀ v ∈ l, doms v.name c.sub = 0 ∧
      occs (.w v.name) c.goals = 0 ∧ occs (.r v.name) c.goals = 0 ∧
      occA (.w v.name) c.sub = 0 ∧ occA (.r v.name) c.sub = 0) : Fresh C c :=
  fun v hv => h' v (h v hv)

/-- The run of `main(Z)`: `main` is reduced, then `p`, then `r(five)` is communicated, then `c` is
reduced. -/
theorem ex_run : PReach exP [app "main" [W 0]] exEnd := by
  have s₁ : PReduce exP [app "main" [W 0]] ⟨[app "main" [W 0]], []⟩
      ⟨[app "p" [W 6], app "c" [R 6, W 7]], [(0, R 7)]⟩ := by
    refine PReduce.mk [] [] (app "main" [W 0]) [] [⟨app "p" [rFive], []⟩, ⟨app "c" [W 0, R 0], []⟩]
      [] _ (· + 6) ⟨[(0, R 7)], []⟩ rfl ?_ (by intro i j h; simpa using h)
      (fresh_dec _ _ [.w 6, .r 6, .w 7, .r 7] ?_ (by decide))
      (fresh_dec _ _ [.w 6, .r 6, .w 7, .r 7] ?_ (by decide)) rfl
    · intro C' h ρ'; simp at h; rcases h with rfl | rfl <;> simp [Clause.ren, app, Term.bind, tmatch]
    all_goals
      intro v hv
      cases v <;> simp [Clause.occ, Clause.ren, app, Term.bind, renV, Term.occ, occs] at hv ⊢ <;>
        omega
  have s₂ : PReduce exP [app "main" [W 0]] ⟨[app "p" [W 6], app "c" [R 6, W 7]], [(0, R 7)]⟩
      ⟨[app "c" [R 6, W 7]], [(0, R 7), (6, rFive)]⟩ :=
    PReduce.mk [] [app "c" [R 6, W 7]] (app "p" [W 6]) [(0, R 7)] []
      [⟨app "c" [W 0, R 0], []⟩, ⟨app "main" [R 1], [app "p" [W 0], app "c" [R 0, W 1]]⟩]
      ⟨app "p" [rFive], []⟩ id ⟨[(6, rFive)], []⟩ rfl (by simp) (fun _ _ h => h)
      (by intro v hv; simp [Clause.occ, Clause.ren, app, Term.bind, Term.occ, occs] at hv)
      (by intro v hv; simp [Clause.occ, Clause.ren, app, Term.bind, Term.occ, occs] at hv) rfl
  have s₃ : Communicate ⟨[app "c" [R 6, W 7]], [(0, R 7), (6, rFive)]⟩
      ⟨[app "c" [rFive, W 7]], [(0, R 7), (6, rFive)]⟩ :=
    Communicate.mk [app "c" [R 6, W 7]] _ 6 rFive (by simp) (by decide)
  have s₄ : PReduce exP [app "main" [W 0]] ⟨[app "c" [rFive, W 7]], [(0, R 7), (6, rFive)]⟩
      exEnd := by
    refine PReduce.mk [] [] (app "c" [rFive, W 7]) [(0, R 7), (6, rFive)] [⟨app "p" [rFive], []⟩]
      [⟨app "main" [R 1], [app "p" [W 0], app "c" [R 0, W 1]]⟩] ⟨app "c" [W 0, R 0], []⟩ (· + 8)
      ⟨[(7, R 8)], [(8, rFive)]⟩ rfl ?_ (by intro i j h; simpa using h)
      (fresh_dec _ _ [.w 8, .r 8] ?_ (by decide)) (fresh_dec _ _ [.w 8, .r 8] ?_ (by decide)) rfl
    · intro C' h ρ'; simp at h; subst h; simp [Clause.ren, app, Term.bind, tmatch]
    all_goals
      intro v hv
      cases v <;> simp [Clause.occ, Clause.ren, app, Term.bind, renV, Term.occ, occs] at hv ⊢ <;>
        omega
  exact .reduce (.communicate (.reduce (.reduce .init s₁) s₂) s₃) s₄

/-- Corollary (Extension to Subtyping): "Theorem (Soundness of Well-Typing) holds with 'well-typed'
replaced by 'well-typed with subtyping'."  It fails.  The program `exP` and the goal `main(Z)` are
well-typed with subtyping, the run ends with the empty goal, and the outcome is `main(r(five))`;
`r(five)` does not conform to `Q`.
Difference: none.  Decision 124. -/
theorem subtyping_unsound :
    (∀ C ∈ exP, ClauseT exSys False exProcs C) ∧
    (∃ Γ, GoalT exSys False exProcs Γ (app "main" [W 0])) ∧
    PReach exP [app "main" [W 0]] exEnd ∧ exEnd.goals = [] ∧
    (app "main" [W 0]).binds (Asg.full exEnd.sub) 2 = app "main" [rFive] ∧
    ¬ Conf exSys (.argMain, true) (.pair rFive .nil) := by
  refine ⟨exP_typed, ⟨fun _ => (.q, true), "main", _, _, rfl, rfl,
    ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, rfl⟩⟩, ex_run, rfl, by decide, ?_⟩
  simp [Conf, exSys, tyPair, tyFn, app]

/-- With the condition that mode inversions occur at most once per path of a term, the clause
`p(r(five)).` is not well-typed: the head is consumed, its argument
`r(five)` is produced and `five` is consumed, two inversions. -/
theorem exP_rejected :
    ¬ ∀ C ∈ exP, ClauseT exSys True exProcs C := by
  intro h
  obtain ⟨Γ, ⟨p, a, d, e, hp, hA⟩, _⟩ := h ⟨app "p" [app "r" [app "five" []]], []⟩ (by simp [exP])
  simp [app] at e; obtain ⟨rfl, rfl⟩ := e
  simp [exProcs] at hp; subst hp
  simp [HasT, exSys, tyPair, tyFn, TypeSys.Val] at hA

end Grassroots.GLP.Faults
