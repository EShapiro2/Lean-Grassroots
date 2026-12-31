/-
Child-Safe Social Networking, Sections 4.4 and 4.7, of the contracts Children and Child Browsing: Lemma (Mutuality)
and Propositions (Guardians' Capabilities), (The Child's Consent) and (Grassroots Property), and the claims on Child
Browsing.  Each condition on the implications is decided by computation.
Source: EShapiro2/SGLP, commit 95acf3d, sections/child-safe.tex, sections/browsing.tex and
sections/appendix-cascade.tex, over EShapiro2/Children, commit 86545f2.
-/
import Grassroots.CSSN.Properties
import Grassroots.CSSN.Prohibitions
import Grassroots.Calculus.Activity

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

/-- The conditions hold of Children. -/
theorem children_safe : Safe children where
  ok := by decide +kernel
  vocab := by decide +kernel
  keeps := by decide +kernel
  consents := by decide +kernel
/-- The conditions of the prohibitions hold of Children. -/
theorem children_bound : Bound children where
  words := by decide +kernel
  comp := by decide +kernel
  forbids := by
    intro C hC hn
    constructor <;> revert C <;> decide +kernel

theorem children_acts : ChildActs children where
  unfriend := by decide +kernel
  withdraw := by decide +kernel
  guardianClose := by decide +kernel
  introduceFriend := by decide +kernel
  introduceLeader := by decide +kernel
  childEnd := by decide +kernel
  childLeave := by decide +kernel
  childClose := by decide +kernel
  withdraw1 := by decide +kernel
  withdraw2 := by decide +kernel

/-- The conditions hold of Child Browsing. -/
theorem browsing_safe : Safe browsing where
  ok := by decide +kernel
  vocab := by decide +kernel
  keeps := by decide +kernel
  consents := by decide +kernel
/-- The conditions of the prohibitions hold of Child Browsing. -/
theorem browsing_bound : Bound browsing where
  words := by decide +kernel
  comp := by decide +kernel
  forbids := by
    intro C hC hn
    constructor <;> revert C <;> decide +kernel

theorem browsing_acts : ChildActs browsing where
  unfriend := by decide +kernel
  withdraw := by decide +kernel
  guardianClose := by decide +kernel
  introduceFriend := by decide +kernel
  introduceLeader := by decide +kernel
  childEnd := by decide +kernel
  childLeave := by decide +kernel
  childClose := by decide +kernel
  withdraw1 := by decide +kernel
  withdraw2 := by decide +kernel

variable {Ag : Type} {W : World TS Ag} {P : Set Ag}

/-- **Proposition (Grassroots Property)**.  "Children is a grassroots contract." -/
theorem children_grassroots : children.contract.Grassroots W children.set :=
  grassroots_contracts (hS := children_safe.ok.wellFormed) (FContract.mem_set.2 (Or.inr rfl))
    (FContract.syntacticallyGrassroots (by decide +kernel))

/-- "Child Browsing is obtained from Children by adding two implications, and an effect to Of age …, so it is
grassroots". -/
theorem browsing_grassroots : browsing.contract.Grassroots W browsing.set :=
  grassroots_contracts (hS := browsing_safe.ok.wellFormed) (FContract.mem_set.2 (Or.inr rfl))
    (FContract.syntacticallyGrassroots (by decide +kernel))

/-- The implications of Child Browsing are those of Children, with Of age, Allow and Disallow. -/
theorem browsing_of_children : (∀ a ∈ browsing.acts, a.imp ∈ children.acts.map FAct.imp ∨ a.imp = browsing17 ∨
    a.imp = browsing58 ∨ a.imp = browsing59) ∧
    (∀ a ∈ children.acts, a.imp ∈ browsing.acts.map FAct.imp ∨ a.imp = children17) ∧
    browsing17 = { children17 with head := children17.head ++ [no "Wendy" "site" [.any]] } := by decide +kernel

/-! ## The sites of a child -/

/-- The conditions on an implication, for the sites. -/
def Sites (C : FImp) : Prop :=
  Stays "retired" C ∧
  (∀ l ∈ C.head, l.pred = "site" → l.neg = false → at_ l.agent "child" [] ∈ C.body ∧
    no l.agent "retired" [] ∈ C.body ∧ l.agent ∈ C.guards ∧
    ∃ g ∈ C.guards, at_ g "guardian" [.var l.agent] ∈ C.body) ∧
  ∀ l ∈ C.head, l.pred = "retired" → no l.agent "site" [.any] ∈ C.head ∧
    ∀ m ∈ C.head, m.pred = "site" → m.neg = true
instance (C) : Decidable (Sites C) := by unfold Sites; infer_instance

theorem browsing_sites : ∀ C ∈ browsing.imps, Sites C := by decide +kernel
theorem site_prim : FImp.FPrim browsing "site" ∧ ¬ FImp.FRefl browsing "site" := by decide +kernel

/-- "Allow is the only transaction that adds a site to `σ_r`, and it is guarded by a guardian of `r`."  "So in every
run each site of a child was added with the consent of a guardian of theirs". -/
theorem site_added (r : Run W browsing.set P) {n : ℕ} {a : Act TS Ag} (ht : r.Takes n a) {p : Ag} {d : Tm Ag}
    (h0 : ¬ Has browsing (r.state n).conf p "site" [d]) (h1 : Has browsing (r.state (n + 1)).conf p "site" [d]) :
    p ∈ a.guards W ∧ ∃ g ∈ a.guards W, Rel browsing (r.state n).conf "guardian" g p := by
  obtain ⟨C, hC, h⟩ := fire_of_takes browsing_safe.ok r ht
  rcases (h.after _ _ _ (by decide)).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm, -⟩
  · exact absurd h2 h0
  obtain ⟨-, -, h3, g, hg, h4⟩ := (browsing_sites C hC).2.1 l hl hs hn
  have h5 := browsing_safe.vocab.prim "guardian" (by decide)
  exact ⟨(h.guards _).2 ⟨_, h3, rfl⟩, _, (h.guards _).2 ⟨g, hg, rfl⟩,
    h.rel_body h4 (agentVar_of_ok (browsing_safe.keeps C hC).agents (Or.inl hl)) h5.1 h5.2 (by decide)⟩

/-- An agent with a site is a child that is not retired: "A retired child has no site." -/
theorem site_not_retired (r : Run W browsing.set P) (n : ℕ) {p : Ag} {d : Tm Ag}
    (h : Has browsing (r.state n).conf p "site" [d]) :
    Is browsing (r.state n).conf "child" p ∧ ¬ Is browsing (r.state n).conf "retired" p := by
  revert p d
  refine run_induction browsing_safe.ok r (fun c => ∀ {p d}, Has browsing c p "site" [d] →
    Is browsing c "child" p ∧ ¬ Is browsing c "retired" p) (fun h => absurd h (by simp [Has])) ?_ n
  intro c c' C val f Q hC h ih p d h1
  have hSi := browsing_sites C hC
  have hK := browsing_safe.keeps C hC
  have hch := browsing_safe.vocab.prim "child" (by decide)
  have hre := browsing_safe.vocab.prim "retired" (by decide)
  have hstay : Stays "child" C := fun l hl e => (hK.child l hl e).1
  rcases (h.after _ _ _ (by decide)).1 h1 with ⟨h2, h3⟩ | ⟨l, hl, hn, hs, rfl, hm, -⟩
  · refine ⟨h.has_mono (by decide) hstay (ih h2).1, fun h4 => ?_⟩
    rcases (h.after _ _ _ (by decide)).1 h4 with ⟨h5, -⟩ | ⟨l, hl, hn, hs, rfl, -, -⟩
    · exact (ih h2).2 h5
    · exact h3 _ (hSi.2.2 l hl hs).1 rfl rfl rfl (by simp [no, MatchArg])
  · obtain ⟨h2, h3, -⟩ := hSi.2.1 l hl hs hn
    refine ⟨h.has_mono (by decide) hstay (h.is_body h2 hch.1 hch.2 (by decide)), fun h4 => ?_⟩
    rcases (h.after _ _ _ (by decide)).1 h4 with ⟨h5, -⟩ | ⟨l', hl', hn', hs', -, -, -⟩
    · exact h.not_is_body h3 hre.1 (by decide) h5
    · have := (hSi.2.2 l' hl' hs').2 l hl hs
      rw [hn] at this; cases this

/-- The name of a site is of the type of the names. -/
theorem site_typed (r : Run W browsing.set P) (n : ℕ) {p : Ag} {d : Tm Ag}
    (h : Has browsing (r.state n).conf p "site" [d]) : W.hasType d ExTy.data := by
  have key : ∀ C ∈ browsing.imps, ∀ l ∈ C.head, l.pred = "site" → l.neg = false →
      l.One fun y => C.ty y = .data := by decide +kernel
  revert p d
  refine run_induction browsing_safe.ok r (fun c => ∀ {p d}, Has browsing c p "site" [d] → W.hasType d ExTy.data)
    (fun h => absurd h (by simp [Has])) ?_ n
  intro c c' C val f Q hC h ih p d h1
  rcases (h.after _ _ _ (by decide)).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm, -⟩
  · exact ih h2
  · obtain ⟨y, h3, h4⟩ := FLit.one_iff.1 (key C hC l hl hs hn)
    rw [h3] at hm
    simp only [match_cons, match_nil, MatchArg] at hm
    obtain ⟨_, _, rfl, rfl, h5⟩ := hm
    simp only [List.cons.injEq, and_true] at h5
    subst h5
    rw [← h4]
    exact h.typed _ (mem_vars_arg (Or.inl hl) (by rw [h3]; simp))

/-- "Disallow is guarded by a guardian of `r`, and is machine-enabled whenever `r` has the site."  "… and a guardian
of the child can always remove it." -/
theorem site_removed (r : Run W browsing.set P) (n : ℕ) {x g : Ag} {d : Tm Ag}
    (hg : Rel browsing (r.state n).conf "guardian" g x) (hd : Has browsing (r.state n).conf x "site" [d]) :
    Can W browsing P (r.state n).conf {g} fun c' => ¬ Has browsing c' x "site" [d] := by
  have hI := inv browsing_safe.ok browsing_safe.vocab browsing_safe.keeps r n
  have hx := (site_not_retired r n hd).1
  have hgx : g ≠ x := by rintro rfl; exact (hI.child _ hx).1 (hI.person _ _ hg)
  have hp := fun s hs => (browsing_safe.vocab.prim s hs)
  have hm := site_typed r n hd
  have h1 := hI.guardian _ _ hg
  have hA : browsing.HasImp browsing59 := by decide +kernel
  have hty : ∀ v ∈ browsing59.vars, browsing59.ty v ≠ .agent → browsing59.ty v = .data := by decide
  have hR := can_of browsing_safe.ok hA (by decide) (by decide) (by decide) (f := three "Alice" "Wendy" g x x)
    (g := browsing59.valOf (three "Alice" "Wendy" g x x) d)
    (isAct_of browsing_safe.ok hA (by decide) (by
        have hv : ∀ v ∈ browsing59.vars, browsing59.ty v = .agent → v = "Alice" ∨ v = "Wendy" := by decide
        intro u hu v hv' tu tv huv
        rcases hv u hu tu with rfl | rfl <;> rcases hv v hv' tv with rfl | rfl <;>
          simp_all [three, Ne.symm, eq_comm])
        (fun v hv h => by rw [hty v hv h]; exact hm)) r n
    (by
      intro v hv
      have : browsing59.ty v = .agent := by revert v; decide
      simp [FImp.valOf, this])
    (by
      intro l hl
      simp only [browsing59, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;>
        simp [LTrue, at_, FArg.val, FImp.valOf, three, FImp.ty, browsing59, hp, site_prim] <;> assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" := by revert v; decide
      rcases this with rfl | rfl
      · exact ⟨"guardian", _, by decide, hg⟩
      · exact ⟨"site", _, by decide, hd⟩)
    (R := fun c' => ¬ Has browsing c' x "site" [d])
    (fun c' h => by
      have := h.removes (s := "site") (x := "Wendy") (as := [.var "Site"]) (by decide) (by decide)
        (by decide) (by decide)
      simpa [FArg.val, FImp.valOf, three, FImp.ty, browsing59] using this)
  simpa [browsing59, three, eq_comm, Set.ofPred_eq_eq_singleton] using hR

/-- Child Browsing:1, Disallow, and Children:4: a site of a child is removed only by the consent of a guardian of
theirs, by Disallow or by Of age. -/
theorem site_ended (r : Run W browsing.set P) {n : ℕ} {a : Act TS Ag} (ht : r.Takes n a) {p : Ag} {d : Tm Ag}
    (h0 : Has browsing (r.state n).conf p "site" [d]) (h1 : ¬ Has browsing (r.state (n + 1)).conf p "site" [d]) :
    ∃ g ∈ a.guards W, Rel browsing (r.state n).conf "guardian" g p := by
  have key : ∀ C ∈ browsing.imps, ∀ l ∈ C.head, l.pred = "site" → l.neg = true →
      C.ByGuardian l.agent fun _ => True := by decide +kernel
  obtain ⟨C, hC, h⟩ := fire_of_takes browsing_safe.ok r ht
  obtain ⟨l, hl, hn, hs, rfl, -⟩ := h.lose (by decide) h0 h1
  obtain ⟨g, h2, h3, -⟩ := h.by_guardian browsing_safe.vocab (key C hC l hl hs hn)
  exact ⟨_, h2, h3⟩

end Grassroots.CSSN
