/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 3, the assumption on the literals of the conditions:
it holds of each literal of a primitive predicate, other than an atom with an anonymous variable.
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi.tex.
-/
import Grassroots.IVMAT.Assumptions

namespace Grassroots.IVMAT
open Grassroots.Calculus
variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)}

theorem mem_newState_iff {a : Act TS Ag} {x : Ag} {s : LocalState Ag} {b : GAtom Ag} :
    b ∈ newState W 𝒢 a x s ↔ (b ∈ s ∧ b ∉ dels W 𝒢 a x s) ∨ b ∈ adds W 𝒢 a x s := by
  rw [← newState_eq a x s]; rfl

section
variable {g₁ g₂ : Act TS Ag} {x : Ag} (h₁ : x ∈ g₁.participants W) (h₂ : x ∈ g₂.participants W)
  (hn : ¬ Conflicts W 𝒢 g₂ g₁ x)
include h₁ h₂ hn

/-- After `g₁` the act `g₂` adds and removes what it does before. -/
theorem changes_after (s : LocalState Ag) : adds W 𝒢 g₂ x (newState W 𝒢 g₁ x s) = adds W 𝒢 g₂ x s ∧
    dels W 𝒢 g₂ x (newState W 𝒢 g₁ x s) = dels W 𝒢 g₂ x s := by
  refine changes_same fun b hb => not_concerns (g' := g₁) h₂ h₁ (fun h => hn h.symm) (t := s) ?_
  rw [mem_newState_iff] at hb
  by_contra h
  rw [Set.mem_union, not_or] at h
  exact hb ⟨fun h' => h'.elim And.left fun h' => absurd h' h.1, fun h' => .inl ⟨h', h.2⟩⟩

/-- "This is so of each literal of a primitive predicate": of `¬a`.
Difference: none. -/
theorem skips_neg {u : PatAtom Ag} {s : LocalState Ag} (k₁ : ¬ TrueWith W 𝒢 x s u)
    (k₃ : ¬ TrueWith W 𝒢 x (newState W 𝒢 g₂ x (newState W 𝒢 g₁ x s)) u) :
    ¬ TrueWith W 𝒢 x (newState W 𝒢 g₂ x s) u := by
  simp only [trueWith_iff_exists, not_or, not_exists, not_and] at k₁ k₃ ⊢
  refine ⟨k₁.1, fun b hb => ?_⟩
  rcases mem_newState_iff.1 hb with ⟨h, -⟩ | h
  · exact k₁.2 b h
  · exact k₃.2 b (mem_newState_iff.2 (.inr ((changes_after h₁ h₂ hn s).1 ▸ h)))

/-- "This is so of each literal of a primitive predicate, other than an atom with an anonymous variable": of an atom with
none, which is a ground atom.
Difference: none. -/
theorem skips_ground {a : GAtom Ag} {s : LocalState Ag} (k₁ : TrueWith W 𝒢 x s a.up)
    (k₃ : TrueWith W 𝒢 x (newState W 𝒢 g₂ x (newState W 𝒢 g₁ x s)) a.up) :
    TrueWith W 𝒢 x (newState W 𝒢 g₂ x s) a.up := by
  obtain ⟨e₁, e₂⟩ := changes_after h₁ h₂ hn s
  -- the atoms by which `a` is true are one atom with it
  have one : ∀ {b : GAtom Ag}, TrueBy (sig 𝒢) {b} a.up → OneAtom 𝒢 b a := by
    rintro b (⟨_, rfl, h⟩ | ⟨hc, _, rfl, hp, ts, us, n, m, k1, k2, k3, -⟩)
    · exact .inl h.eq_of_up
    · obtain ⟨l₁, l₂, k4, k5, k6⟩ := List.map_eq_append_iff.1 (k1 : a.args.map (Tm.map some) = _)
      obtain ⟨z, rfl⟩ : ∃ z, l₂ = [z] := by
        rcases l₂ with _ | ⟨z, _ | ⟨y, l⟩⟩ <;> simp at k6 ⊢
      have k7 : Atom.IsInstance (⟨a.pred, l₁⟩ : GAtom Ag).up ⟨a.pred, us⟩ := ⟨rfl, by subst k5; exact k3⟩
      have k8 : l₁ = us := congrArg (fun c : GAtom Ag => c.args) k7.eq_of_up.symm
      exact .inr ⟨hp ▸ hc, hp.symm, us, _, z, k2, k8 ▸ k4⟩
  rw [trueWith_iff_exists] at k₁ k₃ ⊢
  rcases k₁ with h | ⟨b, hb, h⟩
  · exact .inl h
  rcases k₃ with h' | ⟨d, hd, h'⟩
  · exact .inl h'
  refine .inr ?_
  by_cases hbd : b ∈ dels W 𝒢 g₂ x s
  swap
  · exact ⟨b, mem_newState_iff.2 (.inl ⟨hb, hbd⟩), h⟩
  rcases mem_newState_iff.1 hd with ⟨h3, h4⟩ | h3
  swap
  · exact ⟨d, mem_newState_iff.2 (.inr (e₁ ▸ h3)), h'⟩
  rw [e₂] at h4
  refine ⟨d, mem_newState_iff.2 (.inl ⟨?_, h4⟩), h'⟩
  rcases mem_newState_iff.1 h3 with ⟨h5, -⟩ | h5
  · exact h5
  · exfalso
    obtain ⟨c, h6, h7⟩ := changes_at (.inl h5 : d ∈ adds W 𝒢 g₁ x s ∪ dels W 𝒢 g₁ x s)
    obtain ⟨c', h8, h9⟩ := changes_at (.inr hbd : b ∈ adds W 𝒢 g₂ x s ∪ dels W 𝒢 g₂ x s)
    exact hn ⟨h₂, h₁, .inr ⟨c, .inr ⟨h7, .inl ⟨c', h6.symm.trans ((one h').trans ((one h).symm.trans h8)), .inl h9⟩⟩⟩⟩

end

end Grassroots.IVMAT
