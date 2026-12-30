/-
Child-Safe Social Networking: what the clauses of Guardians, Warded Groups, Groups and Children permit only so, or
forbid, as statements on the acts of a run.  Each has the words of its clause.
`Forbids C` is the condition on an implication, decided by computation, from which they follow.
Source: EShapiro2/Children, commit 538334b, contracts/Children/full-contract.txt.
-/
import Grassroots.CSSN.Consent

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {Ag : Type} {W : World TS Ag} {F : FContract} {P : Set Ag}

/-! ## The conditions -/

/-- The argument `i` of the literal is a variable `y` with `Q y`. -/
def FLit.Nth (l : FLit) (i : ℕ) (Q : Var → Prop) : Prop :=
  match l.args[i]? with
  | some (.var y) => Q y
  | _ => False
instance (l : FLit) (i) (Q : Var → Prop) [DecidablePred Q] : Decidable (l.Nth i Q) := by
  unfold FLit.Nth; split <;> infer_instance

theorem FLit.nth_iff {l : FLit} {i : ℕ} {Q : Var → Prop} : l.Nth i Q ↔ ∃ y, l.args[i]? = some (.var y) ∧ Q y := by
  unfold FLit.Nth
  split
  · rename_i y h; simp [h]
  · rename_i h; exact ⟨False.elim, fun ⟨y, h1, _⟩ => h y h1⟩

namespace FImp
variable (C : FImp)

/-- By the body, `x:s(y)` for some `y`. -/
def Some (s : String) (x : Var) : Prop := ∃ l ∈ C.body, l = at_ x s l.args ∧ l.One C.AgentVar
instance (s x) : Decidable (C.Some s x) := by unfold Some; infer_instance

/-- By the body, `x` is a person. -/
def Grown (x : Var) : Prop := C.Adult x ∨ C.Some "guardian" x
instance (x) : Decidable (C.Grown x) := by unfold Grown; infer_instance
/-- By the body, `x` is a child. -/
def Minor (x : Var) : Prop := at_ x "child" [] ∈ C.body ∨ C.Some "has_guardian" x
instance (x) : Decidable (C.Minor x) := by unfold Minor; infer_instance

/-- By the body, `x` has a guardian that guards the act, with `R g`. -/
def ByGuardian (x : Var) (R : Var → Prop) : Prop := ∃ g ∈ C.guards, at_ g "guardian" [.var x] ∈ C.body ∧ C.AgentVar x ∧ R g
instance (x) (R : Var → Prop) [DecidablePred R] : Decidable (C.ByGuardian x R) := by unfold ByGuardian; infer_instance

/-- By the body, `y` is not a guardian of `x`. -/
def NotGuardian (y x : Var) : Prop :=
  (no y "guardian" [.var x] ∈ C.body ∧ C.AgentVar x) ∨ C.Grown x ∨ C.Minor y
instance (y x) : Decidable (C.NotGuardian y x) := by unfold NotGuardian; infer_instance

/-- The body has `x:retired`. -/
def Gone (x : Var) : Prop := at_ x "retired" [] ∈ C.body
instance (x) : Decidable (C.Gone x) := by unfold Gone; infer_instance

/-- Who may end what `x` and `y` have together: one of them, a guardian of one of them, or the judgement of one of
them, if a guardian allowed it; and it ends when one of them is retired. -/
def MayEnd (x y : Var) : Prop :=
  (x ∈ C.guards ∨ y ∈ C.guards) ∨ (C.ByGuardian x (fun _ => True) ∨ C.ByGuardian y fun _ => True) ∨
  (at_ x "allowed" [.str "WardEnd"] ∈ C.body ∨ at_ y "allowed" [.str "WardEnd"] ∈ C.body) ∨ C.Gone x ∨ C.Gone y
instance (x y) : Decidable (C.MayEnd x y) := by unfold MayEnd; infer_instance

/-- The body needs a person that is a child, so there is no act of the implication: Make child guardian. -/
def Never : Prop := ∃ x ∈ C.agents, person x ∈ C.body ∧ at_ x "child" [] ∈ C.body
instance : Decidable C.Never := by unfold Never; infer_instance

end FImp

/-- The other predicates of the contract, which are primitive and not reflexive. -/
def Words (F : FContract) : Prop := ∀ s ∈ ["allowed", "agreed_guardian", "agreed_end", "message", "posted",
  "group_message"], FImp.FPrim F s ∧ ¬ FImp.FRefl F s
instance (F) : Decidable (Words F) := by unfold Words; infer_instance

/-- The conditions on the implication `C`, each for the statement below with its name. -/
structure Forbids (C : FImp) : Prop where
  ward : ∀ l ∈ C.head, l.pred = "has_guardian" → l.neg = false →
    at_ l.agent "child" [] ∈ C.head ∨ at_ l.agent "child" [] ∈ C.body
  keeps_guardian : ∀ l ∈ C.head, l.pred = "friend" → l.neg = true → l.One fun y => C.AgentVar y ∧
    (C.NotGuardian y l.agent ∨ C.Gone l.agent ∨ C.Gone y ∨ (y ∈ C.guards ∧ no y "guardian" [.var l.agent] ∈ C.head ∧
      (∀ m ∈ C.head, m.pred = "guardian" → m.neg = true) ∧ C.ByGuardian l.agent fun g => C.Apart g y))
  new_guardian : ∀ l ∈ C.head, l.pred = "has_guardian" → l.neg = false → l.One fun y => C.AgentVar y ∧
    y ∈ C.guards ∧ FImp.person y ∈ C.body ∧ C.After "friend" l.agent y ∧ (C.Creates l.agent ∨
      (no l.agent "retired" [] ∈ C.body ∧
        C.ByGuardian l.agent fun g => at_ g "friend" [.var y] ∈ C.body ∧
          at_ l.agent "all_agreed_guardian" [.var g, .var y] ∈ C.body ∧ C.AgentVar g))
  end_guardian : ∀ l ∈ C.head, l.pred = "has_guardian" → l.neg = true → l.One fun y => C.AgentVar y ∧
    (C.Gone l.agent ∨ (at_ l.agent "retired" [] ∈ C.head ∧ y ∈ C.guards) ∨
      C.ByGuardian l.agent fun g => C.Apart g y ∧ (y ∈ C.guards ∨
        (at_ l.agent "all_agreed_end" [.var g, .var y] ∈ C.body ∧ C.AgentVar g)))
  allow : ∀ l ∈ C.head, l.pred = "allowed" → C.ByGuardian l.agent fun _ => True
  agree : ∀ l ∈ C.head, l.pred = "agreed_guardian" ∨ l.pred = "agreed_end" → l.neg = false →
    l.Two fun g y => C.AgentVar g ∧ C.AgentVar y ∧ g ∈ C.guards ∧ at_ g "guardian" [.var l.agent] ∈ C.body ∧
      C.AgentVar l.agent ∧ Stays "has_guardian" C ∧ (if l.pred = "agreed_guardian" then
        no l.agent "has_guardian" [.var y] ∈ C.body ∧ ∀ m ∈ C.head, m.pred ≠ "has_guardian" else
        at_ l.agent "has_guardian" [.var y] ∈ C.body)
  stale : ∀ l ∈ C.head, l.pred = "has_guardian" → l.One fun y => C.AgentVar y ∧ if l.neg then
      C.Gone l.agent ∨ at_ l.agent "retired" [] ∈ C.head ∨ (no l.agent "agreed_guardian" [.var y, .any] ∈ C.head ∧
        no l.agent "agreed_end" [.var y, .any] ∈ C.head ∧ no l.agent "agreed_end" [.any, .var y] ∈ C.head)
    else C.Creates l.agent ∨ no l.agent "agreed_guardian" [.any, .var y] ∈ C.head
  end_friend : ∀ l ∈ C.head, l.pred = "friend" → l.neg = true → l.One fun y => C.AgentVar y ∧ C.MayEnd l.agent y
  new_friend : ∀ l ∈ C.head, l.pred = "friend" → l.neg = false → l.agent ∈ C.guards ∨ C.Creates l.agent
  child_group : ∀ l ∈ C.head, l.pred = "member" → l.neg = false → l.Nth 1 fun y => C.AgentVar y ∧
    (C.Grown y ∨ y = l.agent ∨ C.Minor l.agent)
  end_member : ∀ l ∈ C.head, l.pred = "member" → l.neg = true → l.Nth 1 fun y => C.AgentVar y ∧
    (C.MayEnd l.agent y ∨ l.Nth 0 fun g => no y "leader" [.var g] ∈ C.body)
  end_leader : ∀ l ∈ C.head, l.pred = "leader" → l.neg = true →
    l.agent ∈ C.guards ∨ C.ByGuardian l.agent (fun _ => True) ∨ C.Gone l.agent
  new_leader : ∀ l ∈ C.head, l.pred = "leader" → l.neg = false →
    l.agent ∈ C.guards ∧ (C.Grown l.agent ∨ C.ByGuardian l.agent fun _ => True)
  message : ∀ l ∈ C.head, l.pred = "message" → l.neg = false → l.Nth 0 fun y => C.AgentVar y ∧ y ∈ C.guards ∧
    at_ y "friend" [.var l.agent] ∈ C.body ∧ C.AgentVar l.agent
  posted : ∀ l ∈ C.head, l.pred = "posted" → l.neg = false → l.args.length = 3 ∧ l.Nth 1 fun y => l.Nth 2 fun g =>
    C.AgentVar y ∧ y ∈ C.guards ∧ at_ y "member" [.var g, .var l.agent] ∈ C.body
  deliver : ∀ l ∈ C.head, l.pred = "group_message" → l.neg = false → l.args.length = 4 ∧ l.Nth 0 fun y =>
    l.Nth 1 fun t => l.Nth 2 fun g => l.Nth 3 fun x => C.AgentVar y ∧ C.AgentVar x ∧
      at_ x "posted" [.var t, .var y, .var g] ∈ C.body ∧ at_ x "leader" [.var g] ∈ C.body ∧
      (x = l.agent ∨ at_ x "listed" [.var l.agent, .var g] ∈ C.body)
  retired : ∀ l ∈ C.head, l.neg = false → l.pred = "made_known" ∨ l.pred = "undertake" ∨ C.Grown l.agent ∨
    C.Creates l.agent ∨ no l.agent "retired" [] ∈ C.body
  retiring : ∀ l ∈ C.head, l.pred = "retired" → C.Minor l.agent
  enter : ∀ l ∈ C.head, l.pred = "child" → ∃ g ∈ C.guards, FImp.person g ∈ C.body ∧
    at_ g "creator" [.var l.agent] ∈ C.head ∧ at_ g "guardian" [.var l.agent] ∈ C.head ∧ C.AgentVar l.agent
  learn : ∀ l ∈ C.head, l.pred = "knows" → l.One fun y => C.AgentVar y ∧ (l.agent ∈ C.guards ∨ C.Creates l.agent ∨
    ∃ m ∈ C.body, m = at_ m.agent "has_guardian" [.var l.agent] ∧ (at_ m.agent "friend" [.var y] ∈ C.body ∨
      ∃ g ∈ C.vars, at_ m.agent "member" [.var g, .var y] ∈ C.body))
  join : ∀ l ∈ C.head, l.pred = "member" → l.neg = false → l.Two fun g y => C.AgentVar y ∧ l.agent ∈ C.guards ∧
    y ∈ C.guards ∧ (y = l.agent ∨ (at_ y "friend" [.var l.agent] ∈ C.body ∧ C.AgentVar l.agent ∧
      at_ y "leader" [.var g] ∈ C.body)) ∧ (C.Grown l.agent ∨ C.ByGuardian l.agent fun _ => True)
  undertake : ∀ l ∈ C.head, l.pred = "undertake" → C.ByGuardian l.agent fun _ => True

/-- The conditions on a contract. -/
structure Bound (F : FContract) : Prop where
  words : Words F
  comp : FImp.FComp F "all_agreed_guardian" ∧ FImp.FComp F "all_agreed_end"
  forbids : ∀ C ∈ F.imps, ¬ C.Never → Forbids C

/-! ## What an act requires and changes -/

section
variable {c c' : Config Ag} {C : FImp} {val : Var → Tm Ag} {f : Var → Ag} {Q : Set Ag}

theorem Match.nth {as : List FArg} {ts : List (Tm Ag)} (h : Match val as ts) {i : ℕ} {y : Var}
    (h1 : as[i]? = some (.var y)) : ts[i]? = some (val y) := by
  induction h generalizing i with
  | nil => simp at h1
  | cons h2 _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 ⊢
      subst h1; exact h2
    | succ i => simpa using ih (by simpa using h1)

theorem match_vars {as : List Var} {ts : List (Tm Ag)} : Match val (as.map FArg.var) ts ↔ ts = as.map val := by
  induction as generalizing ts with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, match_cons, MatchArg, ih]
    exact ⟨by rintro ⟨_, _, rfl, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨_, _, rfl, rfl, rfl⟩⟩

namespace Fire
variable (h : Fire W F c c' C val f Q)
include h

theorem leaf_eq {y : Var} (hy : C.AgentVar y) {q : Ag} (h1 : val y = Tm.leaf q) : f y = q := by
  rw [h.val_eq y hy.1 hy.2] at h1; simpa using h1

theorem gain {s : String} (hs : s ≠ "undertake") {p : Ag} {ts : List (Tm Ag)} (h0 : ¬ Has F c p s ts)
    (h1 : Has F c' p s ts) : ∃ l ∈ C.head, l.neg = false ∧ l.pred = s ∧ f l.agent = p ∧ Match val l.args ts := by
  rcases (h.after _ _ _ hs).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hp, ha, hm, -⟩
  · exact absurd h2 h0
  · exact ⟨l, hl, hn, hp, ha, hm⟩

theorem lose {s : String} (hs : s ≠ "undertake") {p : Ag} {ts : List (Tm Ag)} (h0 : Has F c p s ts)
    (h1 : ¬ Has F c' p s ts) : ∃ l ∈ C.head, l.neg = true ∧ l.pred = s ∧ f l.agent = p ∧ Match val l.args ts := by
  by_contra h2
  push Not at h2
  exact h1 ((h.after _ _ _ hs).2 (Or.inl ⟨h0, h2⟩))

theorem one {l : FLit} {R : Var → Prop} (h1 : l.One fun y => C.AgentVar y ∧ R y) {q : Ag}
    (hm : Match val l.args [Tm.leaf q]) : ∃ y, C.AgentVar y ∧ f y = q ∧ l.args = [.var y] ∧ R y := by
  obtain ⟨y, h2, h3, h4⟩ := FLit.one_iff.1 h1
  rw [h2, h.match_var h3] at hm
  exact ⟨y, h3, hm, h2, h4⟩

theorem nth {l : FLit} {i : ℕ} {R : Var → Prop} (h1 : l.Nth i fun y => C.AgentVar y ∧ R y) {q : Ag}
    {ts : List (Tm Ag)} (hm : Match val l.args ts) (ht : ts[i]? = some (Tm.leaf q)) :
    ∃ y, C.AgentVar y ∧ f y = q ∧ R y := by
  obtain ⟨y, h2, h3, h4⟩ := FLit.nth_iff.1 h1
  have := hm.nth h2
  rw [ht] at this
  exact ⟨y, h3, h.leaf_eq h3 (Option.some.inj this).symm, h4⟩

theorem two {l : FLit} {R : Var → Var → Prop} (h1 : l.Two R) {ts : List (Tm Ag)} (hm : Match val l.args ts) :
    ∃ y z, l.args = [.var y, .var z] ∧ ts = [val y, val z] ∧ R y z := by
  obtain ⟨y, z, h2, h3⟩ := FLit.two_iff.1 h1
  rw [h2] at hm
  exact ⟨y, z, h2, (match_vars (as := [y, z])).1 hm, h3⟩

theorem has_body {s : String} {x : Var} (as : List Var) (hb : at_ x s (as.map .var) ∈ C.body)
    (hp : FImp.FPrim F s) (hr : ¬ FImp.FRefl F s) (hs : s ≠ "person") : Has F c (f x) s (as.map val) := by
  obtain ⟨ts, h1, h2 | ⟨h2, -⟩⟩ := h.pos _ hb rfl hp hs
  · rw [← match_vars.1 h1]; exact h2
  · exact absurd h2 hr

theorem not_rel_body {s : String} {x y : Var} (hb : no x s [.var y] ∈ C.body) (hy : C.AgentVar y)
    (hp : FImp.FPrim F s) (hs : s ≠ "person") : ¬ Rel F c s (f x) (f y) :=
  h.neg _ hb rfl hp hs _ ((h.match_var hy).2 rfl)

theorem comp_body {s : String} {x : Var} (as : List Var) (hb : at_ x s (as.map .var) ∈ C.body)
    (hp : FImp.FComp F s) : W.compTrue (f x) (c (f x)) ⟨toPred F.text s, as.map val⟩ := by
  obtain ⟨ts, h1, h2⟩ := h.comp _ hb rfl hp
  rw [← match_vars.1 h1]; exact h2

theorem mem_guards {x : Var} (hx : x ∈ C.guards) : f x ∈ Q := (h.guards _).2 ⟨x, hx, rfl⟩

end Fire

/-- Further facts of the local states: a ward is a child, a guardian of a child that is not retired is a friend, and
an agreement on a guardian is of a present guardian, and of one who is not a guardian, or is one. -/
structure Inv2 (F : FContract) (c : Config Ag) : Prop where
  ward : ∀ p q, Rel F c "has_guardian" p q → Is F c "child" p
  retired : ∀ p, Is F c "retired" p → Is F c "child" p
  friend : ∀ g p, Rel F c "guardian" g p → ¬ Is F c "retired" p → Rel F c "friend" p g
  agreed : ∀ p g q, ¬ Is F c "retired" p → Has F c p "agreed_guardian" [Tm.leaf g, Tm.leaf q] →
    Rel F c "has_guardian" p g ∧ ¬ Rel F c "has_guardian" p q
  agreed_end : ∀ p g q, ¬ Is F c "retired" p → Has F c p "agreed_end" [Tm.leaf g, Tm.leaf q] →
    Rel F c "has_guardian" p g ∧ Rel F c "has_guardian" p q

theorem Inv2.empty : Inv2 F (fun _ => ∅ : Config Ag) := by constructor <;> simp [Is, Rel, Has]

namespace Fire
variable (hV : Vocab F) (h : Fire W F c c' C val f Q) (hI : Inv W F c) (hJ : Inv2 F c) (hK : Keeps C)
include hV h

theorem some_rel {s : String} (hs : s ∈ ["guardian", "has_guardian"]) {x : Var} (h1 : C.Some s x) :
    ∃ q, Rel F c s (f x) q := by
  have h2 := hV.prim s (by simp at hs ⊢; tauto)
  have h3 : s ≠ "person" := by simp at hs; rcases hs with rfl | rfl <;> decide
  obtain ⟨l, hl, e, h4⟩ := h1
  obtain ⟨y, h5, h6⟩ := FLit.one_iff.1 h4
  rw [e, h5] at hl
  exact ⟨_, h.rel_body hl h6 h2.1 h2.2 h3⟩

theorem by_guardian {x : Var} {R : Var → Prop} (h1 : C.ByGuardian x R) :
    ∃ g, f g ∈ Q ∧ Rel F c "guardian" (f g) (f x) ∧ R g := by
  obtain ⟨g, hg, h2, h3, h4⟩ := h1
  have h5 := hV.prim "guardian" (by decide)
  exact ⟨g, h.mem_guards hg, h.rel_body h2 h3 h5.1 h5.2 (by decide), h4⟩

theorem gone {x : Var} (h1 : C.Gone x) : Is F c "retired" (f x) := by
  have h2 := hV.prim "retired" (by decide)
  exact h.is_body h1 h2.1 h2.2 (by decide)

include hI hJ
theorem minor {x : Var} (h1 : C.Minor x) : Is F c "child" (f x) := by
  rcases h1 with h1 | h1
  · have h2 := hV.prim "child" (by decide)
    exact h.is_body h1 h2.1 h2.2 (by decide)
  · obtain ⟨q, hq⟩ := h.some_rel hV (by decide) h1
    exact hJ.ward _ _ hq

include hK
theorem grown {x : Var} (hx : C.AgentVar x) (h1 : C.Grown x) : W.person (f x) := by
  rcases h1 with h1 | h1
  · exact h.adult hV hI hK hx h1
  · obtain ⟨q, hq⟩ := h.some_rel hV (by decide) h1
    exact hI.person _ _ hq

theorem not_guardian {x y : Var} (hx : C.AgentVar x) (h1 : C.NotGuardian y x) : ¬ Rel F c "guardian" (f y) (f x) := by
  intro h2
  rcases h1 with ⟨h1, -⟩ | h1 | h1
  · exact h.not_rel_body h1 hx (hV.prim _ (by decide)).1 (by decide) h2
  · exact (hI.child _ (hJ.ward _ _ (hI.guardian _ _ h2))).1 (h.grown hV hI hJ hK hx h1)
  · exact (hI.child _ (h.minor hV hI hJ h1)).1 (hI.person _ _ h2)

omit hJ in
theorem not_never : ¬ C.Never := by
  rintro ⟨x, hx, h1, h2⟩
  have h3 := hV.prim "child" (by decide)
  exact (hI.child _ (h.is_body h2 h3.1 h3.2 (by decide))).1 (h.person _ h1)

end Fire

theorem Inv2.step (hV : Vocab F) (hB : Words F) (h : Fire W F c c' C val f Q) (hI : Inv W F c) (hJ : Inv2 F c)
    (hK : Keeps C) (hC : Forbids C) : Inv2 F c' := by
  have hv : ∀ l ∈ C.head, C.AgentVar l.agent := fun l hl => agentVar_of_ok hK.agents (Or.inl hl)
  have hchild : ∀ {p}, Is F c "child" p → Is F c' "child" p := fun h1 =>
    h.has_mono (by decide) (fun l hl e => (hK.child l hl e).1) h1
  have hret : ∀ {p}, ¬ Is F c' "retired" p → ¬ Is F c "retired" p := fun h1 h2 =>
    h1 (h.has_mono (by decide) hK.retired h2)
  have hr := hV.prim "retired" (by decide)
  -- the end of a guardianship of a child that is not retired ends the agreements of and on the guardian
  have hend : ∀ {p g}, ¬ Is F c' "retired" p → Rel F c "has_guardian" p g → ¬ Rel F c' "has_guardian" p g →
      ∃ l ∈ C.head, ∃ y, C.AgentVar y ∧ f l.agent = p ∧ f y = g ∧ no l.agent "agreed_guardian" [.var y, .any] ∈ C.head ∧
        no l.agent "agreed_end" [.var y, .any] ∈ C.head ∧ no l.agent "agreed_end" [.any, .var y] ∈ C.head := by
    intro p g h1 h2 h3
    obtain ⟨l, hl, hn, hp, rfl, hm⟩ := h.lose (by decide) h2 h3
    obtain ⟨y, hy, rfl, -, h4⟩ := h.one (hC.stale l hl hp) hm
    rw [if_pos hn] at h4
    rcases h4 with h4 | h4 | h4
    · exact absurd (h.gone hV h4) (hret h1)
    · exact absurd (h.is_head h4 hr.2 (by decide)) h1
    · exact ⟨l, hl, y, hy, rfl, rfl, h4⟩
  constructor
  · intro p q h1
    by_cases h0 : Rel F c "has_guardian" p q
    · exact hchild (hJ.ward _ _ h0)
    · obtain ⟨l, hl, hn, hp, rfl, -⟩ := h.gain (by decide) h0 h1
      have h2 := hV.prim "child" (by decide)
      rcases hC.ward l hl hp hn with h3 | h3
      · exact h.is_head h3 h2.2 (by decide)
      · exact hchild (h.is_body h3 h2.1 h2.2 (by decide))
  · intro p h1
    by_cases h0 : Is F c "retired" p
    · exact hchild (hJ.retired _ h0)
    · obtain ⟨l, hl, hn, hp, rfl, -⟩ := h.gain (by decide) h0 h1
      exact hchild (h.minor hV hI hJ (hC.retiring l hl hp))
  · intro g p h1 h2
    have h1' := (hK.inv hV h hI).guardian _ _ h1
    by_cases h0 : Rel F c "guardian" g p
    · by_contra h3
      obtain ⟨l, hl, hn, hp, rfl, hm⟩ := h.lose (by decide) (hJ.friend _ _ h0 (hret h2)) h3
      obtain ⟨y, hy, rfl, -, h4⟩ := h.one (hC.keeps_guardian l hl hp hn) hm
      rcases h4 with h4 | h4 | h4 | ⟨-, h4, h5, -⟩
      · exact h.not_guardian hV hI hJ hK (hv l hl) h4 h0
      · exact hret h2 (h.gone hV h4)
      · exact (hI.child _ (hJ.retired _ (h.gone hV h4))).1 (hI.person _ _ h0)
      · rcases (h.rel_after (by decide) (hV.prim _ (by decide)).2).1 h1 with ⟨-, h6⟩ | ⟨m, hm, hn', hp', -⟩
        · exact h6 _ h4 rfl rfl rfl ((h.match_var (hv l hl)).2 rfl)
        · rw [h5 m hm hp'] at hn'; cases hn'
    · obtain ⟨l, hl, hn, hp, rfl, hm⟩ := h.gain (by decide) (fun h3 => h0 (hI.has _ _ h3)) h1'
      obtain ⟨y, hy, rfl, -, -, -, h4, -⟩ := h.one (hC.new_guardian l hl hp hn) hm
      exact h.after_rel hV (by decide) h4
  · intro p g q h1 h2
    by_cases h0 : Has F c p "agreed_guardian" [Tm.leaf g, Tm.leaf q]
    · obtain ⟨h3, h4⟩ := hJ.agreed _ _ _ (hret h1) h0
      constructor
      · by_contra h5
        obtain ⟨l, hl, y, hy, rfl, rfl, h6, -⟩ := hend h1 h3 h5
        rcases (h.has_after (by decide) (hB _ (by decide)).2).1 h2 with ⟨-, h7⟩ | ⟨m, hm, hn, hp, ha, hm'⟩
        · refine h7 _ h6 rfl rfl rfl ?_
          simp [no, MatchArg, h.val_eq y hy.1 hy.2]
        · obtain ⟨a, b, -, h8, h9, -, -, -, -, h10, -⟩ := h.two (hC.agree m hm (Or.inl hp) hn) hm'
          exact h5 (h.has_mono (by decide) h10 h3)
      · intro h5
        obtain ⟨l, hl, hn, hp, rfl, hm⟩ := h.gain (by decide) h4 h5
        obtain ⟨y, hy, rfl, -, h6⟩ := h.one (hC.stale l hl hp) hm
        rw [if_neg (by simp [hn])] at h6
        rcases h6 with h6 | h6
        · have := (h.created _ h6).2
          simp only [Has, this] at h0
          exact h0
        · rcases (h.has_after (by decide) (hB _ (by decide)).2).1 h2 with ⟨-, h7⟩ | ⟨m, hm, hn', hp', ha, hm'⟩
          · refine h7 _ h6 rfl rfl rfl ?_
            simp [no, MatchArg, h.val_eq y hy.1 hy.2]
          · obtain ⟨a, b, -, -, -, -, -, -, -, -, h10⟩ := h.two (hC.agree m hm (Or.inl hp') hn') hm'
            rw [if_pos hp'] at h10
            exact h10.2 l hl hp
    · obtain ⟨m, hm, hn, hp, rfl, hm'⟩ := h.gain (by decide) h0 h2
      obtain ⟨a, b, -, h8, ha, hb, -, h9, h10, h11, h12⟩ := h.two (hC.agree m hm (Or.inl hp) hn) hm'
      rw [if_pos hp] at h12
      simp only [List.cons.injEq, and_true] at h8
      obtain rfl := h.leaf_eq ha h8.1.symm
      obtain rfl := h.leaf_eq hb h8.2.symm
      have hg := hV.prim "guardian" (by decide)
      have hh := hV.prim "has_guardian" (by decide)
      refine ⟨h.has_mono (by decide) h11 (hI.guardian _ _ (h.rel_body h9 h10 hg.1 hg.2 (by decide))), fun h5 => ?_⟩
      obtain ⟨l, hl, -, hp', -⟩ := h.gain (by decide) (h.not_rel_body h12.1 hb hh.1 (by decide)) h5
      exact h12.2 l hl hp'
  · intro p g q h1 h2
    by_cases h0 : Has F c p "agreed_end" [Tm.leaf g, Tm.leaf q]
    · obtain ⟨h3, h4⟩ := hJ.agreed_end _ _ _ (hret h1) h0
      constructor
      · by_contra h5
        obtain ⟨l, hl, y, hy, rfl, rfl, -, h6, -⟩ := hend h1 h3 h5
        rcases (h.has_after (by decide) (hB _ (by decide)).2).1 h2 with ⟨-, h7⟩ | ⟨m, hm, hn, hp, ha, hm'⟩
        · refine h7 _ h6 rfl rfl rfl ?_
          simp [no, MatchArg, h.val_eq y hy.1 hy.2]
        · obtain ⟨a, b, -, h8, h9, -, -, -, -, h10, -⟩ := h.two (hC.agree m hm (Or.inr hp) hn) hm'
          exact h5 (h.has_mono (by decide) h10 h3)
      · by_contra h5
        obtain ⟨l, hl, y, hy, rfl, rfl, -, -, h6⟩ := hend h1 h4 h5
        rcases (h.has_after (by decide) (hB _ (by decide)).2).1 h2 with ⟨-, h7⟩ | ⟨m, hm, hn, hp, ha, hm'⟩
        · refine h7 _ h6 rfl rfl rfl ?_
          simp [no, MatchArg, h.val_eq y hy.1 hy.2]
        · obtain ⟨a, b, -, h8, h9, -, -, -, -, h10, -⟩ := h.two (hC.agree m hm (Or.inr hp) hn) hm'
          exact h5 (h.has_mono (by decide) h10 h4)
    · obtain ⟨m, hm, hn, hp, rfl, hm'⟩ := h.gain (by decide) h0 h2
      obtain ⟨a, b, -, h8, ha, hb, -, h9, h10, h11, h12⟩ := h.two (hC.agree m hm (Or.inr hp) hn) hm'
      rw [if_neg (by rw [hp]; decide)] at h12
      simp only [List.cons.injEq, and_true] at h8
      obtain rfl := h.leaf_eq ha h8.1.symm
      obtain rfl := h.leaf_eq hb h8.2.symm
      have hg := hV.prim "guardian" (by decide)
      have hh := hV.prim "has_guardian" (by decide)
      exact ⟨h.has_mono (by decide) h11 (hI.guardian _ _ (h.rel_body h9 h10 hg.1 hg.2 (by decide))),
        h.has_mono (by decide) h11 (h.rel_body h12 hb hh.1 hh.2 (by decide))⟩

end

/-! ## The statements -/

/-- The meaning of the two computable predicates, by the words of Children that declare them: "z sees that every
guardian of z other than x agreed that y becomes a guardian of z; z sees that every guardian of z other than x and y
agreed that y's guardianship of z ends." -/
structure Counts (W : World TS Ag) (F : FContract) : Prop where
  made : ∀ z (c : Config Ag) x y, W.compTrue z (c z) ⟨toPred F.text "all_agreed_guardian", [Tm.leaf x, Tm.leaf y]⟩ →
    ∀ g, Rel F c "has_guardian" z g → g ≠ x → Has F c z "agreed_guardian" [Tm.leaf g, Tm.leaf y]
  ended : ∀ z (c : Config Ag) x y, W.compTrue z (c z) ⟨toPred F.text "all_agreed_end", [Tm.leaf x, Tm.leaf y]⟩ →
    ∀ g, Rel F c "has_guardian" z g → g ≠ x → g ≠ y → Has F c z "agreed_end" [Tm.leaf g, Tm.leaf y]

/-- Who may end what `p` and `q` have together, in the configuration `c`, the guards of the act being `Q`: one of them,
a guardian of one of them, or the judgement of one of them that a guardian allowed; and it ends when one is retired. -/
def Enders (F : FContract) (c : Config Ag) (Q : Set Ag) (p q : Ag) : Prop :=
  (p ∈ Q ∨ q ∈ Q) ∨ (∃ g ∈ Q, Rel F c "guardian" g p ∨ Rel F c "guardian" g q) ∨
  (Has F c p "allowed" [Tm.const (.str "WardEnd")] ∨ Has F c q "allowed" [Tm.const (.str "WardEnd")]) ∨
  Is F c "retired" p ∨ Is F c "retired" q

theorem Fire.may_end {c c' : Config Ag} {C : FImp} {val : Var → Tm Ag} {f : Var → Ag} {Q : Set Ag}
    (hV : Vocab F) (hB : Words F) (h : Fire W F c c' C val f Q) {x y : Var} (h1 : C.MayEnd x y) :
    Enders F c Q (f x) (f y) := by
  have ha : ∀ {z}, at_ z "allowed" [.str "WardEnd"] ∈ C.body → Has F c (f z) "allowed" [Tm.const (.str "WardEnd")] := by
    intro z hz
    obtain ⟨ts, h2, h3 | ⟨h3, -⟩⟩ := h.pos _ hz rfl (hB _ (by simp [at_])).1 (by simp [at_])
    · simp only [at_, match_cons, match_nil, MatchArg] at h2
      obtain ⟨_, _, rfl, rfl, rfl⟩ := h2
      exact h3
    · exact absurd h3 (hB _ (by simp [at_])).2
  rcases h1 with (h1 | h1) | (h1 | h1) | (h1 | h1) | h1 | h1
  · exact Or.inl (Or.inl (h.mem_guards h1))
  · exact Or.inl (Or.inr (h.mem_guards h1))
  · obtain ⟨g, h2, h3, -⟩ := h.by_guardian hV h1
    exact Or.inr (Or.inl ⟨_, h2, Or.inl h3⟩)
  · obtain ⟨g, h2, h3, -⟩ := h.by_guardian hV h1
    exact Or.inr (Or.inl ⟨_, h2, Or.inr h3⟩)
  · exact Or.inr (Or.inr (Or.inl (Or.inl (ha h1))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (ha h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.gone hV h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.gone hV h1))))

section
variable (hS : Safe F) (hB : Bound F) (r : Run W F.set P) {n : ℕ} {a : Act TS Ag} (ht : r.Takes n a)
include hS hB

theorem inv2 (n : ℕ) : Inv2 F (r.state n).conf := by
  refine (run_induction hS.ok r (fun c => Inv W F c ∧ Inv2 F c) ⟨Inv.empty, Inv2.empty⟩ ?_ n).2
  intro c c' C _ _ _ hC h hI
  have hK := hS.keeps C hC
  exact ⟨hK.inv hS.vocab h hI.1, Inv2.step hS.vocab hB.words h hI.1 hI.2 hK
    (hB.forbids C hC (h.not_never hS.vocab hI.1 hK))⟩

/-- Children:6: "Only a person may be a guardian of a child."  And only a child has a guardian. -/
theorem guardian_person (n : ℕ) {g p : Ag} (h : Rel F (r.state n).conf "guardian" g p) :
    W.person g ∧ Is F (r.state n).conf "child" p :=
  have hI := inv hS.ok hS.vocab hS.keeps r n
  ⟨hI.person _ _ h, (inv2 hS hB r n).ward _ _ (hI.guardian _ _ h)⟩

/-- The proof of Proposition 4.3 (4): "Only a person may be a guardian of a child, so `κ_r` is empty", for a child `r`. -/
theorem child_guards_no_one (n : ℕ) {p : Ag} (h : Is F (r.state n).conf "child" p) (q : Ag) :
    ¬ Rel F (r.state n).conf "guardian" p q := fun h1 =>
  ((inv hS.ok hS.vocab hS.keeps r n).child _ h).1 (guardian_person hS hB r n h1).1

/-- Guardians, the definitions: "A ward is not a guardian of itself, directly or through other wards." -/
theorem ward_not_guardian (n : ℕ) {g p q : Ag} (h : Rel F (r.state n).conf "guardian" g p) :
    ¬ Rel F (r.state n).conf "guardian" p q := 
  child_guards_no_one hS hB r n (guardian_person hS hB r n h).2 q

/-- Guardians:2: "Wendy may not end a friendship with her guardian."  In each state of a run, a child that is not
retired and each guardian of the child are friends. -/
theorem guardian_is_friend (n : ℕ) {g p : Ag} (h : Rel F (r.state n).conf "guardian" g p)
    (h1 : ¬ Is F (r.state n).conf "retired" p) : Rel F (r.state n).conf "friend" p g :=
  (inv2 hS hB r n).friend _ _ h h1

/-- Children:6: the agreements that count are of present guardians, on one who is not a guardian, or whose guardianship
has not ended.  So an agreement of a guardian who resigned, or on one who was appointed or ended, is not counted
again. -/
theorem agreements_current (n : ℕ) {g p q : Ag} (h1 : ¬ Is F (r.state n).conf "retired" p) :
    (Has F (r.state n).conf p "agreed_guardian" [Tm.leaf g, Tm.leaf q] →
      Rel F (r.state n).conf "has_guardian" p g ∧ ¬ Rel F (r.state n).conf "has_guardian" p q) ∧
    (Has F (r.state n).conf p "agreed_end" [Tm.leaf g, Tm.leaf q] →
      Rel F (r.state n).conf "has_guardian" p g ∧ Rel F (r.state n).conf "has_guardian" p q) :=
  ⟨(inv2 hS hB r n).agreed _ _ _ h1, (inv2 hS hB r n).agreed_end _ _ _ h1⟩

include ht

/-- The act, by what it requires and changes, with the conditions on its implication. -/
theorem fire_forbids : ∃ C, Fire W F (r.state n).conf (r.state (n + 1)).conf C a.val (fun x => W.agentOf (a.val x))
    (a.guards W) ∧ Keeps C ∧ Forbids C := by
  obtain ⟨C, hC, h⟩ := fire_of_takes hS.ok r ht
  exact ⟨C, h, hS.keeps C hC, hB.forbids C hC (h.not_never hS.vocab (inv hS.ok hS.vocab hS.keeps r n) (hS.keeps C hC))⟩

/-- Guardians:2 and Children:6, Guardian unfriend: "Bob may end his friendship with Wendy, which ends his guardianship,
only with the consent of another guardian of Wendy.  Wendy may not end a friendship with her guardian." -/
theorem ends_guardian_friendship {g p : Ag} (hp : ¬ Is F (r.state n).conf "retired" p)
    (hg : Rel F (r.state n).conf "guardian" g p) (h1 : ¬ Rel F (r.state (n + 1)).conf "friend" p g) :
    g ∈ a.guards W ∧ ¬ Rel F (r.state (n + 1)).conf "guardian" g p ∧
      ∃ g' ∈ a.guards W, g' ≠ g ∧ Rel F (r.state n).conf "guardian" g' p := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hJ := inv2 hS hB r n
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.lose (by decide) (hJ.friend _ _ hg hp) h1
  obtain ⟨y, hy, rfl, -, h4⟩ := h.one (hC.keeps_guardian l hl hs hn) hm
  have hv := agentVar_of_ok hK.agents (Or.inl hl)
  rcases h4 with h4 | h4 | h4 | ⟨h3, h4, h5, h6⟩
  · exact absurd hg (h.not_guardian hS.vocab hI hJ hK hv h4)
  · exact absurd (h.gone hS.vocab h4) hp
  · exact absurd (hI.person _ _ hg) (hI.child _ (hJ.retired _ (h.gone hS.vocab h4))).1
  · refine ⟨h.mem_guards h3, fun h7 => ?_, ?_⟩
    · rcases (h.rel_after (by decide) (hS.vocab.prim _ (by decide)).2).1 h7 with ⟨-, h8⟩ | ⟨m, hm, hn', hp', -⟩
      · exact h8 _ h4 rfl rfl rfl ((h.match_var hv).2 rfl)
      · rw [h5 m hm hp'] at hn'; cases hn'
    · obtain ⟨g', h7, h8, h9⟩ := h.by_guardian hS.vocab h6
      exact ⟨_, h7, h.apart h9, h8⟩

/-- Guardians:2 and Children:6, Make guardian: "A guardian of Wendy may make Bob, a friend of a guardian of Wendy and
of Wendy, a guardian of Wendy, with the consent of Bob, only with the consent of every guardian of Wendy."  Each
guardian but the one that takes the act agreed before it.  The other case is Enter, of a new child. -/
theorem makes_guardian (hW : Counts W F) {g p : Ag} (h0 : ¬ Rel F (r.state n).conf "guardian" g p)
    (h1 : Rel F (r.state (n + 1)).conf "guardian" g p) :
    g ∈ a.guards W ∧ W.person g ∧ Rel F (r.state (n + 1)).conf "friend" p g ∧ ((r.state n).conf p = ∅ ∨
      (¬ Is F (r.state n).conf "retired" p ∧ ∃ x ∈ a.guards W, Rel F (r.state n).conf "guardian" x p ∧
        Rel F (r.state n).conf "friend" x g ∧ ∀ g', Rel F (r.state n).conf "guardian" g' p → g' ≠ x →
          Has F (r.state n).conf p "agreed_guardian" [Tm.leaf g', Tm.leaf g])) := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hI' := inv hS.ok hS.vocab hS.keeps r (n + 1)
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.gain (by decide) (fun h3 => h0 (hI.has _ _ h3)) (hI'.guardian _ _ h1)
  obtain ⟨y, hy, rfl, -, h3, h4, h5, h6⟩ := h.one (hC.new_guardian l hl hs hn) hm
  refine ⟨h.mem_guards h3, h.person _ h4, h.after_rel hS.vocab (by decide) h5, ?_⟩
  rcases h6 with h6 | ⟨h6, h7⟩
  · exact Or.inl (h.created _ h6).2
  · obtain ⟨x, h8, h9, h10, h11, h12⟩ := h.by_guardian hS.vocab h7
    have hf := hS.vocab.prim "friend" (by decide)
    refine Or.inr ⟨h.not_is_body h6 (hS.vocab.prim _ (by decide)).1 (by decide), _, h8, h9,
      h.rel_body h10 hy hf.1 hf.2 (by decide), fun g' hg' hne => ?_⟩
    have := h.comp_body [x, y] h11 hB.comp.1
    simp only [List.map_cons, List.map_nil] at this
    rw [h.val_eq x h12.1 h12.2, h.val_eq y hy.1 hy.2] at this
    exact hW.made _ _ _ _ this _ (hI.guardian _ _ hg') hne

/-- Guardians:2 and Children:6, Resign, End guardian and Guardian unfriend: "Bob may end his guardianship of Wendy, only
with the consent of another guardian of Wendy.  … A guardian of Wendy other than Bob may end Bob's guardianship, only
with the consent of every guardian of Wendy other than Bob".  A guardianship ends also when a guardian retires the
child. -/
theorem ends_guardianship (hW : Counts W F) {g p : Ag} (h0 : Rel F (r.state n).conf "guardian" g p)
    (h1 : ¬ Rel F (r.state (n + 1)).conf "guardian" g p) :
    Is F (r.state n).conf "retired" p ∨ (Is F (r.state (n + 1)).conf "retired" p ∧ g ∈ a.guards W) ∨
      ∃ x ∈ a.guards W, x ≠ g ∧ Rel F (r.state n).conf "guardian" x p ∧ (g ∈ a.guards W ∨
        ∀ g', Rel F (r.state n).conf "guardian" g' p → g' ≠ x → g' ≠ g →
          Has F (r.state n).conf p "agreed_end" [Tm.leaf g', Tm.leaf g]) := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hI' := inv hS.ok hS.vocab hS.keeps r (n + 1)
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.lose (by decide) (hI.guardian _ _ h0) (fun h3 => h1 (hI'.has _ _ h3))
  obtain ⟨y, hy, rfl, -, h3⟩ := h.one (hC.end_guardian l hl hs hn) hm
  rcases h3 with h3 | ⟨h3, h4⟩ | h3
  · exact Or.inl (h.gone hS.vocab h3)
  · exact Or.inr (Or.inl ⟨h.is_head h3 (hS.vocab.prim _ (by decide)).2 (by decide), h.mem_guards h4⟩)
  · obtain ⟨x, h4, h5, h6, h7⟩ := h.by_guardian hS.vocab h3
    refine Or.inr (Or.inr ⟨_, h4, h.apart h6, h5, h7.imp (fun h7 => h.mem_guards h7) fun h7 g' hg' hne hne' => ?_⟩)
    have := h.comp_body [x, y] h7.1 hB.comp.2
    simp only [List.map_cons, List.map_nil] at this
    rw [h.val_eq x h7.2.1 h7.2.2, h.val_eq y hy.1 hy.2] at this
    exact hW.ended _ _ _ _ this _ (hI.guardian _ _ hg') hne hne'

/-- Children:6: an agreement is recorded only by the consent of the guardian who agrees. -/
theorem agrees {s : String} (hs : s = "agreed_guardian" ∨ s = "agreed_end") {p g q : Ag}
    (h0 : ¬ Has F (r.state n).conf p s [Tm.leaf g, Tm.leaf q])
    (h1 : Has F (r.state (n + 1)).conf p s [Tm.leaf g, Tm.leaf q]) :
    g ∈ a.guards W ∧ Rel F (r.state n).conf "guardian" g p := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  obtain ⟨l, hl, hn, hp, rfl, hm⟩ := h.gain (by rcases hs with rfl | rfl <;> decide) h0 h1
  obtain ⟨x, y, -, h2, hx, hy, h3, h4, h5, -⟩ := h.two (hC.agree l hl (hp ▸ hs) hn) hm
  simp only [List.cons.injEq, and_true] at h2
  obtain rfl := h.leaf_eq hx h2.1.symm
  have hg := hS.vocab.prim "guardian" (by decide)
  exact ⟨h.mem_guards h3, h.rel_body h4 h5 hg.1 hg.2 (by decide)⟩

/-- Guardians:2, Allow and Disallow: "A guardian of Wendy may let Wendy take a named act by her judgement, and may end
this." -/
theorem allows {p : Ag} {ts : List (Tm Ag)}
    (h1 : ¬ (Has F (r.state n).conf p "allowed" ts ↔ Has F (r.state (n + 1)).conf p "allowed" ts)) :
    ∃ g ∈ a.guards W, Rel F (r.state n).conf "guardian" g p := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  have h2 : ∃ l ∈ C.head, l.pred = "allowed" ∧ W.agentOf (a.val l.agent) = p := by
    by_cases h0 : Has F (r.state n).conf p "allowed" ts
    · obtain ⟨l, hl, -, hs, ha, -⟩ := h.lose (by decide) h0 (fun h3 => h1 ⟨fun _ => h3, fun _ => h0⟩)
      exact ⟨l, hl, hs, ha⟩
    · obtain ⟨l, hl, -, hs, ha, -⟩ := h.gain (by decide) h0 (by tauto)
      exact ⟨l, hl, hs, ha⟩
  obtain ⟨l, hl, hs, rfl⟩ := h2
  obtain ⟨g, h3, h4, -⟩ := h.by_guardian hS.vocab (hC.allow l hl hs)
  exact ⟨_, h3, h4⟩

/-- Friendship:1 and 2, Guardians:3 and Children:2, the end of a friendship: "Wendy, Bob or Alice may end the friendship
of Bob and Wendy". -/
theorem ends_friendship {p q : Ag} (h0 : Rel F (r.state n).conf "friend" p q)
    (h1 : ¬ Rel F (r.state (n + 1)).conf "friend" p q) : Enders F (r.state n).conf (a.guards W) p q := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.lose (by decide) h0 h1
  obtain ⟨y, hy, rfl, -, h3⟩ := h.one (hC.end_friend l hl hs hn) hm
  exact h.may_end hS.vocab hB.words h3

/-- Friendship:1: "Alice and Bob … may jointly become friends."  Each of two new friends consents, but a child that the
act makes. -/
theorem new_friends {p q : Ag} (h0 : ¬ Rel F (r.state n).conf "friend" p q)
    (h1 : Rel F (r.state (n + 1)).conf "friend" p q) : p ∈ a.guards W ∨ (r.state n).conf p = ∅ := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  obtain ⟨l, hl, hn, hs, rfl, -⟩ := h.gain (by decide) h0 h1
  exact (hC.new_friend l hl hs hn).imp (fun h2 => h.mem_guards h2) fun h2 => (h.created _ h2).2

/-- Acquaintance:1 and 2: a person comes to know an agent only with their consent, but a guardian, to whom a child of
theirs introduces a friend of the child, or the leader of a group of the child. -/
theorem learns {p q : Ag} (h0 : ¬ Rel F (r.state n).conf "knows" p q)
    (h1 : Rel F (r.state (n + 1)).conf "knows" p q) :
    p ∈ a.guards W ∨ (r.state n).conf p = ∅ ∨ ∃ x, Rel F (r.state n).conf "guardian" p x ∧
      (Rel F (r.state n).conf "friend" x q ∨ ∃ m, Has F (r.state n).conf x "member" [m, Tm.leaf q]) := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.gain (by decide) h0 h1
  obtain ⟨y, hy, rfl, -, h2⟩ := h.one (hC.learn l hl hs) hm
  rcases h2 with h2 | h2 | ⟨m, h2, e, h3⟩
  · exact Or.inl (h.mem_guards h2)
  · exact Or.inr (Or.inl (h.created _ h2).2)
  · rw [e] at h2
    have hg := hS.vocab.prim "has_guardian" (by decide)
    have hf := hS.vocab.prim "friend" (by decide)
    have hb := hS.vocab.prim "member" (by decide)
    refine Or.inr (Or.inr ⟨_, hI.has _ _ (h.rel_body h2 (agentVar_of_ok hK.agents (Or.inl hl)) hg.1 hg.2 (by decide)),
      h3.imp (fun h3 => h.rel_body h3 hy hf.1 hf.2 (by decide)) fun ⟨g, _, h3⟩ => ⟨a.val g, ?_⟩⟩)
    have := h.has_body [g, y] h3 hb.1 hb.2 (by decide)
    simp only [List.map_cons, List.map_nil] at this
    rwa [h.val_eq y hy.1 hy.2] at this

/-- Groups:3 and Warded Groups:3, Join: "Alice, the leader of a group, may add her friend Bob to it, with the consent of
Bob"; "Wendy may join a group only with the consent of Alice, a guardian of Wendy."  With `p = q` it is Create. -/
theorem joins_group {p q : Ag} {m : Tm Ag} (h0 : ¬ Has F (r.state n).conf p "member" [m, Tm.leaf q])
    (h1 : Has F (r.state (n + 1)).conf p "member" [m, Tm.leaf q]) : p ∈ a.guards W ∧ q ∈ a.guards W ∧
      (q = p ∨ (Rel F (r.state n).conf "friend" q p ∧ Has F (r.state n).conf q "leader" [m])) ∧
      (W.person p ∨ ∃ g ∈ a.guards W, Rel F (r.state n).conf "guardian" g p) := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.gain (by decide) h0 h1
  obtain ⟨g, y, -, h2, hy, h3, h4, h5, h8⟩ := h.two (hC.join l hl hs hn) hm
  simp only [List.cons.injEq, and_true] at h2
  obtain rfl := h.leaf_eq hy h2.2.symm
  have hf := hS.vocab.prim "friend" (by decide)
  have hd := hS.vocab.prim "leader" (by decide)
  refine ⟨h.mem_guards h3, h.mem_guards h4, ?_, ?_⟩
  · refine h5.imp (fun e => by rw [e]) fun ⟨h5, h6, h7⟩ => ⟨h.rel_body h5 h6 hf.1 hf.2 (by decide), ?_⟩
    have := h.has_body [g] h7 hd.1 hd.2 (by decide)
    simpa only [List.map_cons, List.map_nil, ← h2.1] using this
  · refine h8.imp (h.grown hS.vocab (inv hS.ok hS.vocab hS.keeps r n) (inv2 hS hB r n) hK
      (agentVar_of_ok hK.agents (Or.inl hl))) fun h8 => ?_
    obtain ⟨g', h9, h10, -⟩ := h.by_guardian hS.vocab h8
    exact ⟨_, h9, h10⟩

/-- Children:3: "Only a child, Will, may join the group" of a child. -/
theorem joins_child {p q : Ag} {m : Tm Ag} (hq : Is F (r.state n).conf "child" q)
    (h0 : ¬ Has F (r.state n).conf p "member" [m, Tm.leaf q])
    (h1 : Has F (r.state (n + 1)).conf p "member" [m, Tm.leaf q]) : Is F (r.state n).conf "child" p := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hJ := inv2 hS hB r n
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.gain (by decide) h0 h1
  obtain ⟨y, hy, rfl, h3 | rfl | h3⟩ := h.nth (hC.child_group l hl hs hn) hm rfl
  · exact absurd (h.grown hS.vocab hI hJ hK hy h3) (hI.child _ hq).1
  · exact hq
  · exact h.minor hS.vocab hI hJ h3

/-- Groups:3 and Warded Groups:3, the end of a membership: "Either Alice or Bob may then end Bob's membership in the
group, which also ends when Alice and Bob cease to be friends"; "Alice may end Wendy's membership in a group."  It
ends also when the leader closed the group. -/
theorem ends_membership {p q : Ag} {m : Tm Ag} (h0 : Has F (r.state n).conf p "member" [m, Tm.leaf q])
    (h1 : ¬ Has F (r.state (n + 1)).conf p "member" [m, Tm.leaf q]) :
    Enders F (r.state n).conf (a.guards W) p q ∨ ¬ Has F (r.state n).conf q "leader" [m] := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.lose (by decide) h0 h1
  obtain ⟨y, hy, rfl, h3 | h3⟩ := h.nth (hC.end_member l hl hs hn) hm rfl
  · exact Or.inl (h.may_end hS.vocab hB.words h3)
  · obtain ⟨g, h4, h5⟩ := FLit.nth_iff.1 h3
    have h6 := hm.nth h4
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h6
    exact Or.inr (h.neg _ h5 rfl (hS.vocab.prim "leader" (by decide)).1 (by simp [no]) _
      ((match_vars (as := [g])).2 (by simp [h6])))

/-- Groups:2 and Warded Groups:2: a group is created only by its leader, with the consent of a guardian if the leader
is a child, and "Wendy may close it", "Alice, a guardian of Wendy, may close it", and it is closed when the leader is
retired. -/
theorem leads {p : Ag} {ts : List (Tm Ag)} :
    (¬ Has F (r.state n).conf p "leader" ts → Has F (r.state (n + 1)).conf p "leader" ts → p ∈ a.guards W ∧
      (W.person p ∨ ∃ g ∈ a.guards W, Rel F (r.state n).conf "guardian" g p)) ∧
    (Has F (r.state n).conf p "leader" ts → ¬ Has F (r.state (n + 1)).conf p "leader" ts → p ∈ a.guards W ∨
      (∃ g ∈ a.guards W, Rel F (r.state n).conf "guardian" g p) ∨ Is F (r.state n).conf "retired" p) := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hJ := inv2 hS hB r n
  constructor <;> intro h0 h1
  · obtain ⟨l, hl, hn, hs, rfl, -⟩ := h.gain (by decide) h0 h1
    obtain ⟨h2, h3⟩ := hC.new_leader l hl hs hn
    refine ⟨h.mem_guards h2, h3.imp (h.grown hS.vocab hI hJ hK (agentVar_of_ok hK.agents (Or.inl hl))) fun h3 => ?_⟩
    obtain ⟨g, h4, h5, -⟩ := h.by_guardian hS.vocab h3
    exact ⟨_, h4, h5⟩
  · obtain ⟨l, hl, hn, hs, rfl, -⟩ := h.lose (by decide) h0 h1
    rcases hC.end_leader l hl hs hn with h2 | h2 | h2
    · exact Or.inl (h.mem_guards h2)
    · obtain ⟨g, h4, h5, -⟩ := h.by_guardian hS.vocab h2
      exact Or.inr (Or.inl ⟨_, h4, h5⟩)
    · exact Or.inr (Or.inr (h.gone hS.vocab h2))

/-- Groups:1 and Warded Groups:1: "Alice may send a message to her friend Bob."  An agent gets a message only of a
friend, by the will of the friend. -/
theorem gets_message {p q : Ag} {t : Tm Ag} (h0 : ¬ Has F (r.state n).conf p "message" [Tm.leaf q, t])
    (h1 : Has F (r.state (n + 1)).conf p "message" [Tm.leaf q, t]) :
    q ∈ a.guards W ∧ Rel F (r.state n).conf "friend" q p := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.gain (by decide) h0 h1
  obtain ⟨y, hy, rfl, h2, h3, h4⟩ := h.nth (hC.message l hl hs hn) hm rfl
  have hf := hS.vocab.prim "friend" (by decide)
  exact ⟨h.mem_guards h2, h.rel_body h3 h4 hf.1 hf.2 (by decide)⟩

/-- Groups:4 and Warded Groups:1, Post: "A member of a group may send a message to the group." -/
theorem posts {p q : Ag} {t m : Tm Ag} (h0 : ¬ Has F (r.state n).conf p "posted" [t, Tm.leaf q, m])
    (h1 : Has F (r.state (n + 1)).conf p "posted" [t, Tm.leaf q, m]) :
    q ∈ a.guards W ∧ Has F (r.state n).conf q "member" [m, Tm.leaf p] := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.gain (by decide) h0 h1
  obtain ⟨y, h2, h3⟩ := FLit.nth_iff.1 (hC.posted l hl hs hn).2
  obtain ⟨g, h4, h5, h6, h7⟩ := FLit.nth_iff.1 h3
  have h8 := hm.nth h2
  have h9 := hm.nth h4
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h8 h9
  obtain rfl := h.leaf_eq h5 h8.symm
  have hv := agentVar_of_ok hK.agents (Or.inl hl)
  have hf := hS.vocab.prim "member" (by decide)
  have := h.has_body [g, l.agent] h7 hf.1 hf.2 (by decide)
  simp only [List.map_cons, List.map_nil, ← h9] at this
  rw [h.val_eq _ hv.1 hv.2] at this
  exact ⟨h.mem_guards h6, this⟩

/-- Groups:4, Deliver: "Its leader delivers it to every current member."  An agent gets a message of a group only of the
leader, if it was sent to the group and the agent is then a member. -/
theorem gets_group_message {p q x : Ag} {t m : Tm Ag}
    (h0 : ¬ Has F (r.state n).conf p "group_message" [Tm.leaf q, t, m, Tm.leaf x])
    (h1 : Has F (r.state (n + 1)).conf p "group_message" [Tm.leaf q, t, m, Tm.leaf x]) :
    Has F (r.state n).conf x "posted" [t, Tm.leaf q, m] ∧ Has F (r.state n).conf x "leader" [m] ∧
      (x = p ∨ Has F (r.state n).conf p "member" [m, Tm.leaf x]) := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  obtain ⟨l, hl, hn, hs, rfl, hm⟩ := h.gain (by decide) h0 h1
  obtain ⟨y, e1, h2⟩ := FLit.nth_iff.1 (hC.deliver l hl hs hn).2
  obtain ⟨u, e2, h3⟩ := FLit.nth_iff.1 h2
  obtain ⟨g, e3, h4⟩ := FLit.nth_iff.1 h3
  obtain ⟨z, e4, hy, hz, h5, h6, h7⟩ := FLit.nth_iff.1 h4
  have k1 := hm.nth e1
  have k2 := hm.nth e2
  have k3 := hm.nth e3
  have k4 := hm.nth e4
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at k1 k2 k3 k4
  obtain rfl := h.leaf_eq hz k4.symm
  have hp := hB.words "posted" (by decide)
  have hd := hS.vocab.prim "leader" (by decide)
  have hs' := hS.vocab.prim "listed" (by decide)
  have hv := agentVar_of_ok hK.agents (Or.inl hl)
  refine ⟨?_, ?_, h7.imp (fun e => by rw [e]) fun h7 => ?_⟩
  · have := h.has_body [u, y, g] h5 hp.1 hp.2 (by decide)
    simpa only [List.map_cons, List.map_nil, ← k1, ← k2, ← k3] using this
  · have := h.has_body [g] h6 hd.1 hd.2 (by decide)
    simpa only [List.map_cons, List.map_nil, ← k3] using this
  · have := h.has_body [l.agent, g] h7 hs'.1 hs'.2 (by decide)
    simp only [List.map_cons, List.map_nil, ← k3] at this
    rw [h.val_eq _ hv.1 hv.2] at this
    exact (hI.member _ _ _).2 this

/-- Guardians:5 and Warded Groups:3, Retire: a retired child gets no new fact, as a friend, a group or a message, but
the record of an introduction. -/
theorem retired_gets_nothing {p : Ag} (hp : Is F (r.state n).conf "retired" p) {s : String} {ts : List (Tm Ag)}
    (hs : s ≠ "undertake" ∧ s ≠ "made_known") (h1 : Has F (r.state (n + 1)).conf p s ts) :
    Has F (r.state n).conf p s ts := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hJ := inv2 hS hB r n
  by_contra h0
  obtain ⟨l, hl, hn, rfl, rfl, -⟩ := h.gain hs.1 h0 h1
  rcases hC.retired l hl hn with h2 | h2 | h2 | h2 | h2
  · exact hs.2 h2
  · exact hs.1 h2
  · exact (hI.child _ (hJ.retired _ hp)).1 (h.grown hS.vocab hI hJ hK (agentVar_of_ok hK.agents (Or.inl hl)) h2)
  · have := (h.created _ h2).2
    simp [Is, Has, this] at hp
  · exact h.not_is_body h2 (hS.vocab.prim _ (by decide)).1 (by decide) hp

/-- Ward:1, Guardians:1 and Children:1, Create: "Alice may create a ward, Wendy …, and then Alice is the creator of
Wendy, and Alice and Wendy know each other and are friends …  Alice is then the guardian of Wendy." -/
theorem enters {p : Ag} (h0 : ¬ Is F (r.state n).conf "child" p) (h1 : Is F (r.state (n + 1)).conf "child" p) :
    ∃ g ∈ a.guards W, W.person g ∧ Rel F (r.state (n + 1)).conf "creator" g p ∧
      Rel F (r.state (n + 1)).conf "guardian" g p := by
  obtain ⟨C, h, hK, hC⟩ := fire_forbids hS hB r ht
  obtain ⟨l, hl, -, hs, rfl, -⟩ := h.gain (by decide) h0 h1
  obtain ⟨g, h2, h3, h4, h5, h6⟩ := hC.enter l hl hs
  exact ⟨_, h.mem_guards h2, h.person _ h3, h.rel_head h4 h6 (hS.vocab.prim _ (by decide)).2 (by decide),
    h.rel_head h5 h6 (hS.vocab.prim _ (by decide)).2 (by decide)⟩

end

end Grassroots.CSSN
