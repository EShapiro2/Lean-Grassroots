/-
GLP, Section 2.2: proper runs, in which the clause of each Reduce is renamed apart also from the
initial goal; and a substitution applied a number of times.
Source: EShapiro2/GLP-ICLP-2026, branch revision, commit 55d68af, sections/glp.tex.
-/
import Grassroots.GLP.Semantics

namespace Grassroots.GLP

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

/-- A substitution applied `n` times. -/
def Term.binds (s : Var → Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => (t.binds s n).bind s

/-- `σ` as a substitution for the writers and for the readers: "`σ⋆`". -/
def Asg.full (s : Asg) (v : Var) : Term := (look s v.name).getD (.var v)

end Grassroots.GLP
