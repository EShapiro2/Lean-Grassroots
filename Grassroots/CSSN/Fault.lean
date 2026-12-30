/-
Child-Safe Social Networking: the fault in Unfriend of Guardians:3 until 2026-12-30.  Its Logic pragma did not say that
Bob is a person, so a child took the act in the place of Bob, and ended the friendship with a guardian.  CSSN T25 found
it by a play.  Here is a run with it, and it is what `ends_guardian_friendship` and `guardian_is_friend` exclude.
Source: EShapiro2/Children, commit a3173f9, contracts/Children/full-schemas.txt.
-/
import Grassroots.CSSN.Family

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

/-- An implication without the condition that Bob is a person. -/
def FImp.anyBob (C : FImp) : FImp := { C with body := C.body.filter fun l => l != at_ "Bob" "person" [] }

/-- Children with Unfriend as it was. -/
def faulty : FContract := { children with acts := children.acts.map fun b =>
  if b.name = "Unfriend" then { b with imp := b.imp.anyBob, originImp := b.originImp.anyBob } else b }

theorem faulty_ok : faulty.Ok := by decide +kernel

/-- Alice enters Wendy, and Wendy, in the place of Bob, ends the friendship with Alice. -/
def faultActs : List (FImp × Vals) := [(children16, who 0 2 1 5), (children28.anyBob, who 2 1 0 5)]

/-- Wendy alone guards the second act. -/
theorem fault_guards : children28.anyBob.guards.map (Vals.at (who 2 1 0 5)) = [wendy] := by decide +kernel

/-- After it Alice is a guardian of Wendy, who is not retired, and they are not friends. -/
theorem fault : ∃ (r : Run (world faulty) faulty.set {p | p ∈ family}) (n : ℕ),
    Rel faulty (r.state n).conf "guardian" alice wendy ∧ ¬ Is faulty (r.state n).conf "retired" wendy ∧
    ¬ Rel faulty (r.state n).conf "friend" wendy alice := by
  obtain ⟨r, n, h⟩ := exists_atoms faulty_ok (l := faultActs) (by decide +kernel)
  have no : ∀ {p t} (as : List Arg), t ≠ "undertake" → (p, t, as) ∉ atoms faulty faultActs →
      ¬ Has faulty (r.state n).conf p t (as.map Arg.tm) := by
    intro p t as ht hm h3
    obtain ⟨as', h4, h5⟩ := (h _ _ _ ht).1 h3
    exact hm (List.map_injective_iff.2 Arg.tm_inj h5 ▸ h4)
  exact ⟨r, n, (h _ _ _ (by decide)).2 ⟨[.ag 1], by decide +kernel, rfl⟩, no [] (by decide) (by decide +kernel),
    no [.ag 0] (by decide) (by decide +kernel)⟩

/-- The conditions of the prohibitions do not hold of it. -/
theorem faulty_not_bound : ¬ Bound faulty := by
  intro h
  have := h.forbids children28.anyBob (by decide +kernel) (by decide +kernel)
  exact absurd this.keeps_guardian (by decide +kernel)

/-- Children with Ward add of Warded Groups:3 as an act, as it was in a print of 2026-12-30: by it a child adds a person
to their group. -/
def withWardAdd : FContract := { children with
  acts := children.acts ++ [⟨"Ward add", children58o, "Warded Groups", "Ward add", children58o⟩] }

/-- The conditions of the prohibitions do not hold of it, by Children:3, "Only a child, Will, may join the group". -/
theorem withWardAdd_not_bound : ¬ Bound withWardAdd := by
  intro h
  exact absurd (h.forbids children58o (by decide +kernel) (by decide +kernel)).child_group (by decide +kernel)

end Grassroots.CSSN
