/-
What the examples use to show that a clause is renamed apart, that assignments are acyclic, and that
a term has all its values.
-/
import Grassroots.GLP.Original
import Grassroots.GLP.Faults

namespace Grassroots.GLP.Faults

/-- A clause of the example renamed by `n ↦ n + j` is apart from what has its variables below `j`. -/
theorem fresh_dec (C : Clause) (c : Config) (l : List Var)
    (h : ∀ v, C.occ v ≠ 0 → v ∈ l)
    (h' : ∀ v ∈ l, doms v.name c.sub = 0 ∧
      occs (.w v.name) c.goals = 0 ∧ occs (.r v.name) c.goals = 0 ∧
      occA (.w v.name) c.sub = 0 ∧ occA (.r v.name) c.sub = 0) : Fresh C c :=
  fun v hv => h' v (h v hv)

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

end Grassroots.GLP.Faults
