/-
The contract Carers of EShapiro2/Children, whose clause 3 is "A guardian out of reach": the guardians in the local
state of a child, and the wards in the local states of its guardians.
Remove guardian changes the local state of the child only, and Removed guardian then changes that of the guardian who
was removed.  So Lemma (Mutuality) of Child-Safe Social Networking holds in one direction, and in the other but for one
whom the child has removed.
`Late C` is a condition on an implication, decided by computation.  It holds of each implication of Carers.
Source: EShapiro2/Children, commit a85f156, contracts/Carers.
-/
import Grassroots.CSSN.Contracts
import Grassroots.CSSN.CarersData

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {Ag : Type} {W : World TS Ag} {F : FContract} {P : Set Ag}

/-- The predicates on the guardians of a ward. -/
def trio : List String := ["guardian", "has_guardian", "removed_guardian"]

/-- The literals of the head on guardians are those of `S`. -/
def FImp.Only (C : FImp) (S : List FLit) : Prop := (∀ l ∈ C.head, l.pred ∈ trio → l ∈ S) ∧ ∀ l ∈ S, l ∈ C.head
instance (C : FImp) (S) : Decidable (C.Only S) := by unfold FImp.Only; infer_instance

/-- The implication changes nothing on guardians, or for one guardian `x` and one ward `z` it makes `x` a guardian of
`z` at both, or ends this at both, or `z` removes `x`, or `x` ends the guardianship after `z` removed `x`. -/
def FImp.LateAt (C : FImp) (x z : Var) : Prop :=
  C.AgentVar x ∧ C.AgentVar z ∧
  ((C.Only [at_ x "guardian" [.var z], at_ z "has_guardian" [.var x]] ∧
      (no x "guardian" [.var z] ∈ C.body ∨ C.Creates z)) ∨
   (C.Only [no x "guardian" [.var z], no z "has_guardian" [.var x]] ∧ at_ z "has_guardian" [.var x] ∈ C.body) ∨
   (C.Only [at_ z "removed_guardian" [.var x], no z "has_guardian" [.var x]] ∧
      at_ z "has_guardian" [.var x] ∈ C.body) ∨
   (C.Only [no x "guardian" [.var z], no z "removed_guardian" [.var x]] ∧
      at_ z "removed_guardian" [.var x] ∈ C.body))
instance (C : FImp) (x z) : Decidable (C.LateAt x z) := by unfold FImp.LateAt; infer_instance
def Late (C : FImp) : Prop := C.Only [] ∨ ∃ x ∈ C.vars, ∃ z ∈ C.vars, C.LateAt x z
instance (C) : Decidable (Late C) := by unfold Late; infer_instance

/-- `p` is a guardian of `q` in the local state of `p` if and only if `q` has `p` as a guardian or has removed `p` in
the local state of `q`, and not both. -/
def Wards (F : FContract) (c : Config Ag) : Prop := ∀ p q,
  (Rel F c "guardian" p q ↔ Rel F c "has_guardian" q p ∨ Rel F c "removed_guardian" q p) ∧
  ¬ (Rel F c "has_guardian" q p ∧ Rel F c "removed_guardian" q p)

/-- The vocabulary has the three predicates, each primitive and not reflexive. -/
def Trio (F : FContract) : Prop := ∀ s ∈ trio, FImp.FPrim F s ∧ ¬ FImp.FRefl F s
instance (F) : Decidable (Trio F) := by unfold Trio; infer_instance

theorem Late.wards (hV : Trio F) {c c' : Config Ag} {C : FImp} {val : Var → Tm Ag} {f : Var → Ag} {Q : Set Ag}
    (hC : Late C) (h : Fire W F c c' C val f Q) (hI : Wards F c) : Wards F c' := by
  have key : ∀ S, C.Only S → ∀ s ∈ trio, ∀ p q, Rel F c' s p q ↔
      (Rel F c s p q ∧ ∀ l ∈ S, l.neg = true → l.pred = s → f l.agent = p → ¬ Match val l.args [Tm.leaf q]) ∨
      ∃ l ∈ S, l.neg = false ∧ l.pred = s ∧ f l.agent = p ∧ Match val l.args [Tm.leaf q] := by
    intro S hS s hs p q
    rw [h.rel_after (by rintro rfl; revert hs; decide) (hV s hs).2]
    refine or_congr (and_congr_right fun _ => ?_) ?_
    · exact ⟨fun k l hl => k l (hS.2 l hl), fun k l hl hn e => k l (hS.1 l hl (e ▸ hs)) hn e⟩
    · exact ⟨fun ⟨l, hl, hn, e, k⟩ => ⟨l, hS.1 l hl (e ▸ hs), hn, e, k⟩,
        fun ⟨l, hl, k⟩ => ⟨l, hS.2 l hl, k⟩⟩
  rcases hC with hS | ⟨x, -, z, -, hx, hz, hC⟩
  · intro p q
    simpa [key _ hS _ (by decide : "guardian" ∈ trio), key _ hS _ (by decide : "has_guardian" ∈ trio),
      key _ hS _ (by decide : "removed_guardian" ∈ trio)] using hI p q
  have body : ∀ {s y w}, s ∈ trio → C.AgentVar w → at_ y s [.var w] ∈ C.body → Rel F c s (f y) (f w) :=
    fun hs hw hb => h.rel_body hb hw (hV _ hs).1 (hV _ hs).2 (by rintro rfl; revert hs; decide)
  intro p q
  have hpq := hI p q
  by_cases e1 : f x = p
  · by_cases e2 : f z = q
    · subst e1 e2
      rcases hC with ⟨hS, hb⟩ | ⟨hS, hb⟩ | ⟨hS, hb⟩ | ⟨hS, hb⟩ <;>
        simp only [key _ hS _ (by decide : "guardian" ∈ trio), key _ hS _ (by decide : "has_guardian" ∈ trio),
          key _ hS _ (by decide : "removed_guardian" ∈ trio)] <;>
        simp [at_, no, h.match_var hx, h.match_var hz]
      · have hn : ¬ Rel F c "guardian" (f x) (f z) := by
          rcases hb with hb | hb
          · exact h.neg _ hb rfl (hV "guardian" (by decide)).1 (by simp [no]) _ ((h.match_var hz).2 rfl)
          · intro hg
            have h0 := (h.created _ hb).2
            rcases hpq.1.1 hg with hg | hg <;> simp [Rel, Has, h0] at hg
        exact fun h1 => hn (hpq.1.2 (Or.inr h1))
      · exact fun h1 => hpq.2 ⟨body (by decide) hx hb, h1⟩
      · exact hpq.1.2 (Or.inl (body (by decide) hx hb))
      · exact fun h1 => hpq.2 ⟨h1, body (by decide) hx hb⟩
    · rcases hC with ⟨hS, -⟩ | ⟨hS, -⟩ | ⟨hS, -⟩ | ⟨hS, -⟩ <;>
        simpa [key _ hS _ (by decide : "guardian" ∈ trio), key _ hS _ (by decide : "has_guardian" ∈ trio),
          key _ hS _ (by decide : "removed_guardian" ∈ trio), at_, no, h.match_var hx, h.match_var hz, e2] using hpq
  · rcases hC with ⟨hS, -⟩ | ⟨hS, -⟩ | ⟨hS, -⟩ | ⟨hS, -⟩ <;>
      simpa [key _ hS _ (by decide : "guardian" ∈ trio), key _ hS _ (by decide : "has_guardian" ∈ trio),
        key _ hS _ (by decide : "removed_guardian" ∈ trio), at_, no, h.match_var hx, h.match_var hz, e1] using hpq

theorem carers_ok : carers.Ok := by decide +kernel
theorem carers_trio : Trio carers := by decide +kernel
theorem carers_late : ∀ C ∈ carers.imps, Late C := by decide +kernel

/-- In every run of Carers, a guardian `p` of `q` in the state of `p` is one that `q` has as a guardian or has removed,
and not both. -/
theorem carers_wards (r : Run W carers.set P) (n : ℕ) : Wards carers (r.state n).conf :=
  run_induction carers_ok r (Wards carers) (by simp [Wards, Rel, Has])
    (fun _ _ C _ _ _ hC h hI => (carers_late C hC).wards carers_trio h hI) n

/-- Whoever is a guardian of a child in the state of the child has the child as a ward. -/
theorem carers_guardian (r : Run W carers.set P) (n : ℕ) {p q : Ag}
    (h : Rel carers (r.state n).conf "has_guardian" q p) : Rel carers (r.state n).conf "guardian" p q :=
  (carers_wards r n p q).1.2 (Or.inl h)

end Grassroots.CSSN
