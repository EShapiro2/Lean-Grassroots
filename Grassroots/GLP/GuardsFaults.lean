/-
A program that shows why only the reader of a ground-guarded writer may be repeated: a clause that
repeats the writer is well-typed, each part of it, and has an output of the wrong type.
Source: EShapiro2/Moded-Types, branch revision, commit d2d1eba, sections/well-typing.tex, on
condition 4 of Definition (Well-Typed Clause); the program is GLP #24's, of 2026-12-30.  Since
commit 8fbcbaf the paper has that only the reader may be repeated (Udi, 2026-12-31, 07:43 UTC).
-/
import Grassroots.GLP.Guards
import Grassroots.GLP.TypingFaults

namespace Grassroots.GLP.Faults

/-- The variables of a term. -/
def vars : Term → List Var
  | .var v => [v]
  | .nil => []
  | .fn _ a => vars a
  | .pair t u => vars t ++ vars u

theorem mem_vars {t : Term} {v : Var} (h : t.occ v ≠ 0) : v ∈ vars t := by
  induction t with
  | var u =>
    simp only [Term.occ] at h; split at h
    · rename_i e; simp [vars, e]
    · exact absurd rfl h
  | nil => exact absurd rfl h
  | fn f a ih => exact ih h
  | pair t u i₁ i₂ =>
    simp only [Term.occ] at h; simp only [vars, List.mem_append]
    by_cases e : t.occ v = 0
    · exact .inr (i₂ (by omega))
    · exact .inl (i₁ e)

theorem acyclic_dec {s : Asg} (rank : Nat → Nat)
    (h : ∀ p ∈ s, ∀ v ∈ vars p.2, rank v.name < rank p.1) : AcyclicV s :=
  ⟨rank, fun p hp _ hv => h p hp _ (mem_vars hv)⟩

theorem done_dec {s : Asg} {t : Term} (h : ∀ v ∈ vars t, look s v.name = none) : Done s t :=
  fun _ hv => h _ (mem_vars hv)

/-- The declarations `procedure p(Number?, Q).` and `procedure main(R).` -/
def gProcs (p : String) : Option (Ty × Bool) :=
  if p = "p" then some (.argG, true) else if p = "main" then some (.argMain, true) else none

/-- `p(X, r(X)) :- number(X?) | true.` -/
def gClause : GClause where
  cl := ⟨app "p" [W 0, app "r" [W 0]], [], true⟩
  gr := [0]
  ok V := V 0 = app "5" [] ∨ V 0 = app "0.5" []
  mem := by decide

/-- `main(Y?) :- p(0.5, Y).` -/
def gMain : GClause where
  cl := ⟨app "main" [R 0], [app "p" [app "0.5" [], W 0]], false⟩
  gr := []
  ok _ := True
  mem := by simp

theorem gClause_typed : GClauseT exSys gProcs gClause := by
  refine ⟨fun _ => (.num, true), fun _ => (.num, true), ⟨"p", _, _, rfl, rfl, ?_⟩, by simp [gClause],
    fun _ _ => rfl, fun _ _ _ _ _ h => h⟩
  exact ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, _, _, rfl,
    ⟨⟨rfl, nofun⟩, fun _ => rfl, _, rfl, _, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, rfl⟩, rfl⟩

theorem gMain_typed : GClauseT exSys gProcs gMain := by
  refine ⟨fun _ => (.q, true), fun _ => (.q, true), ⟨"main", _, _, rfl, rfl, ?_⟩, ?_,
    fun _ _ => rfl, fun _ _ _ _ _ h => h⟩
  · exact ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, rfl⟩
  · intro B hB
    simp only [gMain, List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB
    exact ⟨"p", _, _, rfl, rfl, ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, fun _ => rfl, _, rfl, rfl⟩,
      _, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, rfl⟩⟩

/-- The last configuration of the run: the goal is empty. -/
def gEnd : Config := ⟨[], [(0, R 1), (1, rHalf)]⟩

theorem g_run : GReach false [gClause, gMain] [app "main" [W 0]] [app "main" [W 0]] gEnd := by
  have s₁ : GReduce false [gClause, gMain] [app "main" [W 0]] ⟨[app "main" [W 0]], []⟩
      ⟨[app "p" [app "0.5" [], W 1]], [(0, R 1)]⟩ := by
    refine GReduce.mk [] [] (app "main" [W 0]) [] [gClause] [] gMain (· + 1)
      ⟨[(0, R 1)], []⟩ 0 rfl ?_ (by intro i j h; simpa using h)
      (fresh_dec _ _ [.w 1, .r 1] ?_ (by decide)) (fresh_dec _ _ [.w 1, .r 1] ?_ (by decide)) rfl
      (acyclic_dec (1 - ·) (by decide)) (fun B hB => done_dec ?_) (fun p hp => done_dec ?_)
      (by simp [gMain]) trivial (acyclic_dec (1 - ·) (by decide))
    · intro C' h q; simp at h; subst h; simp [gClause] at q
    · intro v hv
      cases v <;> simp [Clause.occ, Clause.ren, gMain, app, Term.bind, renV, Term.occ, occs] at hv ⊢ <;>
        omega
    · intro v hv
      cases v <;> simp [Clause.occ, Clause.ren, gMain, app, Term.bind, renV, Term.occ, occs] at hv ⊢ <;>
        omega
    · revert B; decide
    · revert p; decide
  have s₂ : GReduce false [gClause, gMain] [app "main" [W 0]]
      ⟨[app "p" [app "0.5" [], W 1]], [(0, R 1)]⟩ gEnd := by
    refine GReduce.mk [] [] (app "p" [app "0.5" [], W 1]) [(0, R 1)] [] [gMain] gClause (· + 2)
      ⟨[(1, app "r" [W 2])], [(2, app "0.5" [])]⟩ 1 rfl (by simp) (by intro i j h; simpa using h)
      (fresh_dec _ _ [.w 2] ?_ (by decide)) (fresh_dec _ _ [.w 2] ?_ (by decide)) rfl
      (acyclic_dec (3 - ·) (by decide)) (by simp [gClause, Clause.ren])
      (fun p hp => done_dec ?_) ?_ (.inr rfl) (acyclic_dec (3 - ·) (by decide))
    · intro v hv
      cases v <;> simp [Clause.occ, Clause.ren, gClause, app, Term.bind, renV, Term.occ, occs] at hv ⊢ <;>
        omega
    · intro v hv
      cases v <;> simp [Clause.occ, Clause.ren, gClause, app, Term.bind, renV, Term.occ, occs] at hv ⊢ <;>
        omega
    · revert p; decide
    · intro n hn; simp only [gClause, List.mem_singleton] at hn; subst hn; intro v; rfl
  exact .reduce (.reduce .init s₁) s₂

/-- Theorem (Soundness of Well-Typing) does not hold of a clause that repeats the writer.  The run
of `main(Z)` ends with the empty goal, and the outcome is `main(r(0.5))`; `r(0.5)` does not conform
to `R`.  Of the conditions of `guarded_soundness` only SO fails.
Difference: none.  Decision 140. -/
theorem repeated_writer_unsound :
    (∀ C ∈ [gClause, gMain], GClauseT exSys gProcs C) ∧
    (∃ Γ, GoalT exSys True gProcs Γ (app "main" [W 0])) ∧
    GReach false [gClause, gMain] [app "main" [W 0]] [app "main" [W 0]] gEnd ∧ gEnd.goals = [] ∧
    (app "main" [W 0]).binds (Asg.full gEnd.sub) 2 = app "main" [rHalf] ∧
    ¬ Conf exSys (.argMain, true) (.pair rHalf .nil) ∧ ¬ gClause.SO := by
  refine ⟨by simp [gClause_typed, gMain_typed], ⟨fun _ => (.r, true), "main", _, _, rfl, rfl,
    ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩, rfl⟩⟩, g_run, rfl, by decide, ?_, ?_⟩
  · simp [Conf, exSys, tyPair, tyFn, app]
  · intro h; have := h (.w 0) (by intro _ _ q; cases q); revert this; decide

end Grassroots.GLP.Faults
