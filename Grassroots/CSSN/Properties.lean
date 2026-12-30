/-
Child-Safe Social Networking, Section 4.4: Propositions (Guardians' Capabilities) (4) and (The Child's Consent) (4),
of a contract with the implications of Children.
Source: EShapiro2/SGLP, commit e3a27c3, sections/child-safe.tex and sections/appendix-cascade.tex.
-/
import Grassroots.CSSN.Always
import Grassroots.CSSN.Children

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {Ag : Type} {W : World TS Ag} {F : FContract} {P : Set Ag}

def FContract.HasImp (F : FContract) (C : FImp) : Prop := ∃ b ∈ F.acts, b.imp = C
instance (F C) : Decidable (FContract.HasImp F C) := by unfold FContract.HasImp; infer_instance

/-- The contract has the implications, of Children, that the two propositions name. -/
structure ChildActs (F : FContract) : Prop where
  unfriend : F.HasImp children29
  withdraw : F.HasImp children45
  guardianClose : F.HasImp children40
  introduceFriend : F.HasImp children52
  introduceLeader : F.HasImp children53
  childEnd : F.HasImp children51
  childLeave : F.HasImp children47
  childClose : F.HasImp children39
  withdraw1 : (children45.ren (sub "Alice" "Bob")).Ok F
  withdraw2 : (children45.ren (sub "Bob" "Alice")).Ok F

/-- The head deletes the atom. -/
theorem Fire.removes {c c' : Config Ag} {C : FImp} {val : Var → Tm Ag} {f : Var → Ag} {Q : Set Ag}
    (h : Fire W F c c' C val f Q) {s : String} (hs : s ≠ "undertake") {x : Var} {as : List FArg}
    (hl : no x s as ∈ C.head) (hp : ∀ l ∈ C.head, l.pred = s → l.neg = true) (hany : FArg.any ∉ as) :
    ¬ Has F c' (f x) s (as.map (FArg.val val)) := by
  rw [h.after _ _ _ hs]
  rintro (⟨-, h1⟩ | ⟨l, h1, h2, h3, -⟩)
  · exact h1 _ hl rfl rfl rfl ((match_val hany).2 rfl)
  · rw [hp l h1 h3] at h2; cases h2

/-- The agents `a`, `b` and `c` for the three variables. -/
def three (x y : Var) (a b c : Ag) (v : Var) : Ag := if v = x then a else if v = y then b else c

theorem three_ne {C : FImp} {x y z : Var} {a b c : Ag} (hv : ∀ v ∈ C.vars, C.ty v = .agent → v = x ∨ v = y ∨ v = z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ u ∈ C.vars, ∀ v ∈ C.vars, C.ty u = .agent → C.ty v = .agent → u ≠ v →
      three x y a b c u ≠ three x y a b c v := by
  intro u hu v hv' tu tv huv
  rcases hv u hu tu with rfl | rfl | rfl <;> rcases hv v hv' tv with rfl | rfl | rfl <;>
    simp_all [three, Ne.symm, eq_comm]

section
variable (hS : Safe F) (hA : ChildActs F) (r : Run W F.set P) (n : ℕ)
include hS hA

/-- **Proposition (Guardians' Capabilities)** (4), a friendship.
"A guardian of a child can always end, by their own act, any friendship of the child with an agent whom the
guardian knows, but one with a guardian". -/
theorem guardian_ends_friendship {x g q : Ag} (hx : Is F (r.state n).conf "child" x)
    (hg : Rel F (r.state n).conf "guardian" g x) (hq : Rel F (r.state n).conf "friend" x q)
    (hk : Knows F (r.state n).conf g q) (hnq : ¬ Rel F (r.state n).conf "guardian" q x) :
    Can W F P (r.state n).conf {g} fun c' => ¬ Rel F c' "friend" x q := by
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hgx : g ≠ x := by rintro rfl; exact (hI.child _ hx).1 (hI.person _ _ hg)
  have hgq : g ≠ q := by rintro rfl; exact hnq hg
  have hxq := (hI.irrefl _ _ hq).1
  have hp := fun s hs => (hS.vocab.prim s hs)
  have h1 := hI.guardian _ _ hg
  have h2 := hI.friend _ _ hq
  have h3 : ¬ Rel F (r.state n).conf "has_guardian" x q := fun h => hnq (hI.has _ _ h)
  have h4 : ¬ Rel F (r.state n).conf "guardian" x q := fun h => (hI.child _ hx).1 (hI.person _ _ h)
  have hk' : Rel F (r.state n).conf "knows" g q := hk.resolve_left hgq
  have hR := can_of hS.ok hA.unfriend (by decide) (by decide) (by decide) (f := three "Alice" "Wendy" g x q)
    (g := children29.valOf (three "Alice" "Wendy" g x q) (Tm.leaf g))
    (isAct_of hS.ok hA.unfriend (by decide)
      (three_ne (z := "Bob") (by decide) (by decide) (by decide) (by decide) hgx hgq hxq)
      (fun v hv h => absurd (by revert v; decide) h)) r n
    (by
      intro v hv
      have : children29.ty v = .agent := by revert v; decide
      simp [FImp.valOf, this])
    (by
      intro l hl
      simp only [children29, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, three, FImp.ty, children29, hp, hS.vocab.knows.1] <;>
        first | exact Or.inl hk' | assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" ∨ v = "Bob" := by revert v; decide
      rcases this with rfl | rfl | rfl
      · exact ⟨"guardian", _, by decide, hg⟩
      · exact ⟨"friend", _, by decide, hq⟩
      · exact ⟨"friend", _, by decide, h2⟩)
    (R := fun c' => ¬ Rel F c' "friend" x q)
    (fun c' h => by
      have := h.removes (s := "friend") (x := "Wendy") (as := [.var "Bob"]) (by decide) (by decide) (by decide)
        (by decide)
      simpa [Rel, FArg.val, FImp.valOf, three, FImp.ty, children29] using this)
  simpa [children29, three, eq_comm, Set.ofPred_eq_eq_singleton] using hR

omit hA in
/-- The name of a group is of the type of the names. -/
theorem member_typed {x q : Ag} {m : Tm Ag} (h : Has F (r.state n).conf x "member" [m, Tm.leaf q]) :
    W.hasType m ExTy.data := by
  obtain ⟨g, q', h1, h2⟩ := (inv hS.ok hS.vocab hS.keeps r n).typed _ _ h
  simp only [List.cons.injEq, and_true] at h1
  exact h1.1 ▸ h2

/-- **Proposition (Guardians' Capabilities)** (4), a membership, in a group that the child does not lead.
"… and any membership of the child in a group whose leader the guardian knows."  The leader `q` may be the
guardian. -/
theorem guardian_withdraws {x g q : Ag} {m : Tm Ag} (hx : Is F (r.state n).conf "child" x)
    (hg : Rel F (r.state n).conf "guardian" g x) (hq : Has F (r.state n).conf x "member" [m, Tm.leaf q])
    (hk : Knows F (r.state n).conf g q) (hxq : x ≠ q) :
    Can W F P (r.state n).conf {g} fun c' => ¬ Has F c' x "member" [m, Tm.leaf q] := by
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hgx : g ≠ x := by rintro rfl; exact (hI.child _ hx).1 (hI.person _ _ hg)
  have hp := fun s hs => (hS.vocab.prim s hs)
  have hm := member_typed hS r n hq
  have h1 := hI.guardian _ _ hg
  have h2 := (hI.member _ _ _).1 hq
  have hty : ∀ v ∈ children45.vars, children45.ty v ≠ .agent → children45.ty v = .data := by decide
  have hact : (F.act children45 (children45.valOf (three "Alice" "Wendy" g x q) m)).IsAct W F.set := by
    by_cases hgq : g = q
    · refine isAct_one hS.ok hA.withdraw (by decide) (fun l hl => ?_) (a := "Alice") (b := "Bob") (by decide)
        (by decide) (by decide) (by simp [three, hgq]) ?_ ⟨hA.withdraw1, by decide⟩ ⟨hA.withdraw2, by decide⟩
        (fun v hv h => by rw [hty v hv h]; exact hm)
      · have : l.pred = "member" ∨ l.pred = "listed" := by revert l; decide
        rcases this with h | h <;> rw [h] <;> exact (hp _ (by decide)).2
      · have hv : ∀ v ∈ children45.vars, children45.ty v = .agent → v = "Alice" ∨ v = "Wendy" ∨ v = "Bob" := by
          decide
        intro u hu v hv' tu tv huv e
        rcases hv u hu tu with rfl | rfl | rfl <;> rcases hv v hv' tv with rfl | rfl | rfl <;>
          simp_all [three, eq_comm]
    · exact isAct_of hS.ok hA.withdraw (by decide)
        (three_ne (z := "Bob") (by decide) (by decide) (by decide) (by decide) hgx hgq hxq)
        (fun v hv h => by rw [hty v hv h]; exact hm)
  have hR := can_of hS.ok hA.withdraw (by decide) (by decide) (by decide) (f := three "Alice" "Wendy" g x q)
    (g := children45.valOf (three "Alice" "Wendy" g x q) m) hact r n
    (by
      intro v hv
      have : children45.ty v = .agent := by revert v; decide
      simp [FImp.valOf, this])
    (by
      intro l hl
      simp only [children45, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, FArg.val, FImp.valOf, three, FImp.ty, children45, hp, hS.vocab.knows.1,
          hS.vocab.knows.2] <;>
        first | exact hk.symm.imp id Eq.symm | assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" ∨ v = "Bob" := by revert v; decide
      rcases this with rfl | rfl | rfl
      · exact ⟨"guardian", _, by decide, hg⟩
      · exact ⟨"member", _, by decide, hq⟩
      · exact ⟨"listed", _, by decide, h2⟩)
    (R := fun c' => ¬ Has F c' x "member" [m, Tm.leaf q])
    (fun c' h => by
      have := h.removes (s := "member") (x := "Wendy") (as := [.var "Grupo", .var "Bob"]) (by decide) (by decide)
        (by decide) (by decide)
      simpa [FArg.val, FImp.valOf, three, FImp.ty, children45] using this)
  simpa [children45, three, eq_comm, Set.ofPred_eq_eq_singleton] using hR

/-- **Proposition (Guardians' Capabilities)** (4), a membership, in a group that the child leads. -/
theorem guardian_closes {x g : Ag} {m : Tm Ag} (hx : Is F (r.state n).conf "child" x)
    (hg : Rel F (r.state n).conf "guardian" g x) (hq : Has F (r.state n).conf x "member" [m, Tm.leaf x]) :
    Can W F P (r.state n).conf {g} fun c' => ¬ Has F c' x "member" [m, Tm.leaf x] := by
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hgx : g ≠ x := by rintro rfl; exact (hI.child _ hx).1 (hI.person _ _ hg)
  have hp := fun s hs => (hS.vocab.prim s hs)
  have hm := member_typed hS r n hq
  have h2 := (hI.member _ _ _).1 hq
  have h3 := hI.leads _ _ hq
  have hty : ∀ v ∈ children40.vars, children40.ty v ≠ .agent → children40.ty v = .data := by decide
  have hR := can_of hS.ok hA.guardianClose (by decide) (by decide) (by decide) (f := three "Alice" "Wendy" g x x)
    (g := children40.valOf (three "Alice" "Wendy" g x x) m)
    (isAct_of hS.ok hA.guardianClose (by decide) (by
        have hv : ∀ v ∈ children40.vars, children40.ty v = .agent → v = "Alice" ∨ v = "Wendy" := by decide
        intro u hu v hv' tu tv huv
        rcases hv u hu tu with rfl | rfl <;> rcases hv v hv' tv with rfl | rfl <;>
          simp_all [three, Ne.symm, eq_comm])
        (fun v hv h => by rw [hty v hv h]; exact hm)) r n
    (by
      intro v hv
      have : children40.ty v = .agent := by revert v; decide
      simp [FImp.valOf, this])
    (by
      intro l hl
      simp only [children40, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, FArg.val, FImp.valOf, three, FImp.ty, children40, hp] <;> assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" := by revert v; decide
      rcases this with rfl | rfl
      · exact ⟨"guardian", _, by decide, hg⟩
      · exact ⟨"member", _, by decide, hq⟩)
    (R := fun c' => ¬ Has F c' x "member" [m, Tm.leaf x])
    (fun c' h => by
      have := h.removes (s := "member") (x := "Wendy") (as := [.var "Grupo", .var "Wendy"]) (by decide) (by decide)
        (by decide) (by decide)
      simpa [FArg.val, FImp.valOf, three, FImp.ty, children40] using this)
  simpa [children40, three, eq_comm, Set.ofPred_eq_eq_singleton] using hR

/-- **Proposition (Guardians' Capabilities)** (4), a friend.
"The child can always introduce a friend of theirs, or the leader of a group of theirs, to a guardian who does
not know them, with the consent of no one."  The act has no guard. -/
theorem introduces_friend {x g q : Ag} (hx : Is F (r.state n).conf "child" x)
    (hg : Rel F (r.state n).conf "guardian" g x) (hq : Rel F (r.state n).conf "friend" x q)
    (hk : ¬ Knows F (r.state n).conf g q) :
    Can W F P (r.state n).conf ∅ fun c' => Knows F c' g q := by
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hgx : g ≠ x := by rintro rfl; exact (hI.child _ hx).1 (hI.person _ _ hg)
  have hgq : g ≠ q := fun h => hk (Or.inl h)
  have hxq := (hI.irrefl _ _ hq).1
  have hp := fun s hs => (hS.vocab.prim s hs)
  have h1 := hI.guardian _ _ hg
  have h3 : ¬ Has F (r.state n).conf x "made_known" [Tm.leaf q, Tm.leaf g] := fun h => hk (hI.made _ _ _ h)
  have hR := can_of hS.ok hA.introduceFriend (by decide) (by decide) (by decide)
    (f := three "Alice" "Wendy" g x q) (g := children52.valOf (three "Alice" "Wendy" g x q) (Tm.leaf g))
    (isAct_of hS.ok hA.introduceFriend (by decide)
      (three_ne (z := "Dave") (by decide) (by decide) (by decide) (by decide) hgx hgq hxq)
      (fun v hv h => absurd (by revert v; decide) h)) r n
    (by
      intro v hv
      have : children52.ty v = .agent := by revert v; decide
      simp [FImp.valOf, this])
    (by
      intro l hl
      simp only [children52, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, three, FImp.ty, children52, hp] <;> assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" := by revert v; decide
      rcases this with rfl | rfl
      · exact ⟨"guardian", _, by decide, hg⟩
      · exact ⟨"friend", _, by decide, hq⟩)
    (R := fun c' => Knows F c' g q)
    (fun c' h => by
      have := h.knows_head (x := "Alice") (y := "Dave") (by decide) (by decide)
      simpa [FImp.valOf, three, FImp.ty, children52] using this)
  simpa [children52] using hR

/-- **Proposition (Guardians' Capabilities)** (4), the leader of a group. -/
theorem introduces_leader {x g q : Ag} {m : Tm Ag} (hx : Is F (r.state n).conf "child" x)
    (hg : Rel F (r.state n).conf "guardian" g x) (hq : Has F (r.state n).conf x "member" [m, Tm.leaf q])
    (hk : ¬ Knows F (r.state n).conf g q) :
    Can W F P (r.state n).conf ∅ fun c' => Knows F c' g q := by
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hgx : g ≠ x := by rintro rfl; exact (hI.child _ hx).1 (hI.person _ _ hg)
  have hgq : g ≠ q := fun h => hk (Or.inl h)
  have hxq : x ≠ q := by rintro rfl; exact hk (hI.gknows _ _ hg)
  have hp := fun s hs => (hS.vocab.prim s hs)
  have hm := member_typed hS r n hq
  have h1 := hI.guardian _ _ hg
  have h3 : ¬ Has F (r.state n).conf x "made_known" [Tm.leaf q, Tm.leaf g] := fun h => hk (hI.made _ _ _ h)
  have hty : ∀ v ∈ children53.vars, children53.ty v ≠ .agent → children53.ty v = .data := by decide
  have hR := can_of hS.ok hA.introduceLeader (by decide) (by decide) (by decide)
    (f := three "Alice" "Wendy" g x q) (g := children53.valOf (three "Alice" "Wendy" g x q) m)
    (isAct_of hS.ok hA.introduceLeader (by decide)
      (three_ne (z := "Dave") (by decide) (by decide) (by decide) (by decide) hgx hgq hxq)
      (fun v hv h => by rw [hty v hv h]; exact hm)) r n
    (by
      intro v hv
      have : children53.ty v = .agent := by revert v; decide
      simp [FImp.valOf, this])
    (by
      intro l hl
      simp only [children53, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, three, FImp.ty, children53, hp] <;> assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" := by revert v; decide
      rcases this with rfl | rfl
      · exact ⟨"guardian", _, by decide, hg⟩
      · exact ⟨"member", _, by decide, hq⟩)
    (R := fun c' => Knows F c' g q)
    (fun c' h => by
      have := h.knows_head (x := "Alice") (y := "Dave") (by decide) (by decide)
      simpa [FImp.valOf, three, FImp.ty, children53] using this)
  simpa [children53] using hR

/-- **Proposition (The Child's Consent)** (4), a friendship.
"A child who is not retired can always end, by their own act, any friendship but one with a guardian, and any
membership in a group." -/
theorem child_ends_friendship {x q : Ag} (hx : Is F (r.state n).conf "child" x)
    (hr : ¬ Is F (r.state n).conf "retired" x) (hq : Rel F (r.state n).conf "friend" x q)
    (hnq : ¬ Rel F (r.state n).conf "guardian" q x) :
    Can W F P (r.state n).conf {x} fun c' => ¬ Rel F c' "friend" x q := by
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hxq := (hI.irrefl _ _ hq).1
  have hp := fun s hs => (hS.vocab.prim s hs)
  have h2 := hI.friend _ _ hq
  have h3 : ¬ Rel F (r.state n).conf "has_guardian" x q := fun h => hnq (hI.has _ _ h)
  have hR := can_of hS.ok hA.childEnd (by decide) (by decide) (by decide) (f := three "Wendy" "Dave" x q q)
    (g := children51.valOf (three "Wendy" "Dave" x q q) (Tm.leaf x))
    (isAct_of hS.ok hA.childEnd (by decide) (by
        have hv : ∀ v ∈ children51.vars, children51.ty v = .agent → v = "Wendy" ∨ v = "Dave" := by decide
        intro u hu v hv' tu tv huv
        rcases hv u hu tu with rfl | rfl <;> rcases hv v hv' tv with rfl | rfl <;>
          simp_all [three, Ne.symm, eq_comm])
      (fun v hv h => absurd (by revert v; decide) h)) r n
    (by
      intro v hv
      have : children51.ty v = .agent := by revert v; decide
      simp [FImp.valOf, this])
    (by
      intro l hl
      simp only [children51, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, three, FImp.ty, children51, hp] <;> assumption)
    (by
      intro v hv
      have : v = "Wendy" ∨ v = "Dave" := by revert v; decide
      rcases this with rfl | rfl
      · exact ⟨"friend", _, by decide, hq⟩
      · exact ⟨"friend", _, by decide, h2⟩)
    (R := fun c' => ¬ Rel F c' "friend" x q)
    (fun c' h => by
      have := h.removes (s := "friend") (x := "Wendy") (as := [.var "Dave"]) (by decide) (by decide) (by decide)
        (by decide)
      simpa [Rel, FArg.val, FImp.valOf, three, FImp.ty, children51] using this)
  simpa [children51, three, eq_comm, Set.ofPred_eq_eq_singleton] using hR

/-- **Proposition (The Child's Consent)** (4), a membership in a group that the child does not lead. -/
theorem child_leaves {x q : Ag} {m : Tm Ag} (hx : Is F (r.state n).conf "child" x)
    (hr : ¬ Is F (r.state n).conf "retired" x) (hq : Has F (r.state n).conf x "member" [m, Tm.leaf q])
    (hxq : x ≠ q) :
    Can W F P (r.state n).conf {x} fun c' => ¬ Has F c' x "member" [m, Tm.leaf q] := by
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hp := fun s hs => (hS.vocab.prim s hs)
  have hm := member_typed hS r n hq
  have h1 := (hI.child _ hx).2
  have h2 := (hI.member _ _ _).1 hq
  have hty : ∀ v ∈ children47.vars, children47.ty v ≠ .agent → children47.ty v = .data := by decide
  have hR := can_of hS.ok hA.childLeave (by decide) (by decide) (by decide) (f := three "Wendy" "Alice" x q q)
    (g := children47.valOf (three "Wendy" "Alice" x q q) m)
    (isAct_of hS.ok hA.childLeave (by decide) (by
        have hv : ∀ v ∈ children47.vars, children47.ty v = .agent → v = "Wendy" ∨ v = "Alice" := by decide
        intro u hu v hv' tu tv huv
        rcases hv u hu tu with rfl | rfl <;> rcases hv v hv' tv with rfl | rfl <;>
          simp_all [three, Ne.symm, eq_comm])
        (fun v hv h => by rw [hty v hv h]; exact hm)) r n
    (by
      intro v hv
      have : children47.ty v = .agent := by revert v; decide
      simp [FImp.valOf, this])
    (by
      intro l hl
      simp only [children47, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, three, FImp.ty, children47, hp] <;> assumption)
    (by
      intro v hv
      have : v = "Wendy" ∨ v = "Alice" := by revert v; decide
      rcases this with rfl | rfl
      · exact ⟨"member", _, by decide, hq⟩
      · exact ⟨"listed", _, by decide, h2⟩)
    (R := fun c' => ¬ Has F c' x "member" [m, Tm.leaf q])
    (fun c' h => by
      have := h.removes (s := "member") (x := "Wendy") (as := [.var "Grupo", .var "Alice"]) (by decide) (by decide)
        (by decide) (by decide)
      simpa [FArg.val, FImp.valOf, three, FImp.ty, children47] using this)
  simpa [children47, three, eq_comm, Set.ofPred_eq_eq_singleton] using hR

/-- **Proposition (The Child's Consent)** (4), a membership in a group that the child leads. -/
theorem child_closes {x : Ag} {m : Tm Ag} (hx : Is F (r.state n).conf "child" x)
    (hr : ¬ Is F (r.state n).conf "retired" x) (hq : Has F (r.state n).conf x "member" [m, Tm.leaf x]) :
    Can W F P (r.state n).conf {x} fun c' => ¬ Has F c' x "member" [m, Tm.leaf x] := by
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hp := fun s hs => (hS.vocab.prim s hs)
  have hm := member_typed hS r n hq
  have h1 := (hI.child _ hx).2
  have h2 := (hI.member _ _ _).1 hq
  have h3 := hI.leads _ _ hq
  have hty : ∀ v ∈ children39.vars, children39.ty v ≠ .agent → children39.ty v = .data := by decide
  have hR := can_of hS.ok hA.childClose (by decide) (by decide) (by decide) (f := fun _ => x)
    (g := children39.valOf (fun _ => x) m)
    (isAct_of hS.ok hA.childClose (by decide) (by
        have hv : ∀ v ∈ children39.vars, children39.ty v = .agent → v = "Wendy" := by decide
        intro u hu v hv' tu tv huv
        exact absurd ((hv u hu tu).trans (hv v hv' tv).symm) huv)
        (fun v hv h => by rw [hty v hv h]; exact hm)) r n
    (by
      intro v hv
      have : children39.ty v = .agent := by revert v; decide
      simp [FImp.valOf, this])
    (by
      intro l hl
      simp only [children39, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, FImp.ty, children39, hp] <;> assumption)
    (fun v _ => ⟨"member", _, by decide, hq⟩)
    (R := fun c' => ¬ Has F c' x "member" [m, Tm.leaf x])
    (fun c' h => by
      have := h.removes (s := "member") (x := "Wendy") (as := [.var "Grupo", .var "Wendy"]) (by decide) (by decide)
        (by decide) (by decide)
      simpa [FArg.val, FImp.valOf, FImp.ty, children39] using this)
  simpa [children39, eq_comm, Set.ofPred_eq_eq_singleton] using hR

end

end Grassroots.CSSN
