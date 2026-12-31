/-
Child-Safe Social Networking, Appendix A, Lemma (Mutuality), and the facts of the local states that the proofs of
Propositions (Guardians' Capabilities) and (The Child's Consent) use.
Each is a condition on the implications of the contract, which is decided by computation, and holds in every run by
induction on the acts.
Source: EShapiro2/SGLP, commit 36b771d, sections/appendix-cascade.tex.
-/
import Grassroots.CSSN.Acts

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {Ag : Type} {W : World TS Ag} {F : FContract} {P : Set Ag}

/-- The local state of `p` has the atom `s(q)`, `q` an agent. -/
def Rel (F : FContract) (c : Config Ag) (s : String) (p q : Ag) : Prop := Has F c p s [Tm.leaf q]
/-- The local state of `p` has the atom `s`. -/
def Is (F : FContract) (c : Config Ag) (s : String) (p : Ag) : Prop := Has F c p s []
/-- "The agent `q` knows is … `knows` being reflexive": `p` knows `q`. -/
def Knows (F : FContract) (c : Config Ag) (p q : Ag) : Prop := p = q ∨ Rel F c "knows" p q

/-! ## The literals of an implication with the values of an act -/

section
variable {c c' : Config Ag} {C : FImp} {val : Var → Tm Ag} {f : Var → Ag} {Q : Set Ag}

@[simp] theorem match_nil {ts : List (Tm Ag)} : Match val [] ts ↔ ts = [] := by
  simp [Match]

@[simp] theorem match_cons {a : FArg} {as : List FArg} {ts : List (Tm Ag)} :
    Match val (a :: as) ts ↔ ∃ t us, MatchArg val a t ∧ Match val as us ∧ ts = t :: us := by
  simp [Match, List.forall₂_cons_left_iff]

theorem mem_vars_agent {l : FLit} (h : l ∈ C.head ∨ l ∈ C.body) : l.agent ∈ C.vars := by
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨l, List.mem_append.2 h, List.mem_cons_self⟩)

theorem mem_vars_arg {l : FLit} (h : l ∈ C.head ∨ l ∈ C.body) {x : Var} (hx : FArg.var x ∈ l.args) :
    x ∈ C.vars := by
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨l, List.mem_append.2 h, List.mem_cons_of_mem _ ?_⟩)
  exact List.mem_filterMap.2 ⟨_, hx, rfl⟩

theorem mem_agents_of {l : FLit} (h : l ∈ C.head ∨ l ∈ C.body) : l.agent ∈ C.agents :=
  List.mem_map_of_mem (List.mem_append.2 h)

end

/-- Each argument that is a variable over agents. -/
def FImp.AgentVar (C : FImp) (x : Var) : Prop := x ∈ C.vars ∧ C.ty x = .agent
instance (C : FImp) (x) : Decidable (C.AgentVar x) := by unfold FImp.AgentVar; infer_instance

/-- `x` and `y` are different variables over agents that are not possibly one, so their values are different. -/
def FImp.Apart (C : FImp) (x y : Var) : Prop :=
  C.AgentVar x ∧ C.AgentVar y ∧ x ≠ y ∧ (x, y) ∉ C.one ∧ (y, x) ∉ C.one
instance (C : FImp) (x y) : Decidable (C.Apart x y) := by unfold FImp.Apart; infer_instance

namespace Fire
variable {c c' : Config Ag} {C : FImp} {val : Var → Tm Ag} {f : Var → Ag} {Q : Set Ag}
  (h : Fire W F c c' C val f Q)
include h

theorem apart {x y : Var} (hxy : C.Apart x y) : f x ≠ f y :=
  h.ne x hxy.1.1 y hxy.2.1.1 hxy.1.2 hxy.2.1.2 hxy.2.2.1 hxy.2.2.2.1 hxy.2.2.2.2

theorem match_var {x : Var} (hx : C.AgentVar x) {q : Ag} :
    Match val [.var x] [Tm.leaf q] ↔ f x = q := by
  simp only [match_cons, match_nil, MatchArg, h.val_eq x hx.1 hx.2]
  constructor
  · rintro ⟨t, us, rfl, rfl, e⟩
    simpa using e.symm
  · rintro rfl
    exact ⟨_, _, rfl, rfl, rfl⟩

/-- An atom `s(q)` after an act. -/
theorem rel_after {s : String} (hs : s ≠ "undertake") (hr : ¬ FImp.FRefl F s) {p q : Ag} :
    Rel F c' s p q ↔ (Rel F c s p q ∧ ∀ l ∈ C.head, l.neg = true → l.pred = s → f l.agent = p →
      ¬ Match val l.args [Tm.leaf q]) ∨
    ∃ l ∈ C.head, l.neg = false ∧ l.pred = s ∧ f l.agent = p ∧ Match val l.args [Tm.leaf q] := by
  rw [Rel, h.after _ _ _ hs]
  simp only [hr, false_and, not_false_eq_true, and_true]
  rfl

theorem has_after {s : String} (hs : s ≠ "undertake") (hr : ¬ FImp.FRefl F s) {p : Ag} {ts : List (Tm Ag)} :
    Has F c' p s ts ↔ (Has F c p s ts ∧ ∀ l ∈ C.head, l.neg = true → l.pred = s → f l.agent = p →
      ¬ Match val l.args ts) ∨
    ∃ l ∈ C.head, l.neg = false ∧ l.pred = s ∧ f l.agent = p ∧ Match val l.args ts := by
  rw [h.after _ _ _ hs]
  simp only [hr, false_and, not_false_eq_true, and_true]

/-- The body has `x:s(y)`. -/
theorem rel_body {s : String} {x y : Var} (hb : at_ x s [.var y] ∈ C.body) (hy : C.AgentVar y)
    (hp : FImp.FPrim F s) (hr : ¬ FImp.FRefl F s) (hs : s ≠ "person") : Rel F c s (f x) (f y) := by
  obtain ⟨ts, h1, h2 | ⟨h2, -⟩⟩ := h.pos _ hb rfl hp hs
  · simp only [at_, match_cons, match_nil, MatchArg, h.val_eq y hy.1 hy.2] at h1
    obtain ⟨t, us, rfl, rfl, rfl⟩ := h1
    exact h2
  · exact absurd h2 hr

theorem is_body {s : String} {x : Var} (hb : at_ x s [] ∈ C.body)
    (hp : FImp.FPrim F s) (hr : ¬ FImp.FRefl F s) (hs : s ≠ "person") : Is F c s (f x) := by
  obtain ⟨ts, h1, h2 | ⟨h2, -⟩⟩ := h.pos _ hb rfl hp hs
  · obtain rfl := match_nil.1 h1
    exact h2
  · exact absurd h2 hr

theorem not_is_body {s : String} {x : Var} (hb : no x s [] ∈ C.body)
    (hp : FImp.FPrim F s) (hs : s ≠ "person") : ¬ Is F c s (f x) :=
  h.neg _ hb rfl hp hs [] (match_nil.2 rfl)

theorem knows_body {x y : Var} (hb : at_ x "knows" [.var y] ∈ C.body) (hy : C.AgentVar y)
    (hp : FImp.FPrim F "knows") : Knows F c (f x) (f y) := by
  obtain ⟨ts, h1, h2 | ⟨-, h2⟩⟩ := h.pos _ hb rfl hp (by simp [at_])
  · simp only [at_, match_cons, match_nil, MatchArg, h.val_eq y hy.1 hy.2] at h1
    obtain ⟨t, us, rfl, rfl, rfl⟩ := h1
    exact Or.inr h2
  · simp only [at_, match_cons, match_nil, MatchArg, h.val_eq y hy.1 hy.2] at h1
    obtain ⟨t, us, rfl, rfl, rfl⟩ := h1
    simp only [at_, List.cons.injEq, Tm.leaf.injEq, and_true] at h2
    exact Or.inl h2.symm

/-- The head has `x:s(y)`. -/
theorem rel_head {s : String} {x y : Var} (hb : at_ x s [.var y] ∈ C.head) (hy : C.AgentVar y)
    (hr : ¬ FImp.FRefl F s) (hs : s ≠ "undertake") : Rel F c' s (f x) (f y) :=
  (h.rel_after hs hr).2 (Or.inr ⟨_, hb, rfl, rfl, rfl, (h.match_var hy).2 rfl⟩)

theorem is_head {s : String} {x : Var} (hb : at_ x s [] ∈ C.head)
    (hr : ¬ FImp.FRefl F s) (hs : s ≠ "undertake") : Is F c' s (f x) :=
  (h.has_after hs hr).2 (Or.inr ⟨_, hb, rfl, rfl, rfl, match_nil.2 rfl⟩)

theorem knows_head {x y : Var} (hb : at_ x "knows" [.var y] ∈ C.head) (hy : C.AgentVar y) :
    Knows F c' (f x) (f y) := by
  by_cases he : f x = f y
  · exact Or.inl he
  · refine Or.inr ((h.after _ _ _ (by decide)).2 (Or.inr ⟨_, hb, rfl, rfl, rfl, (h.match_var hy).2 rfl, ?_⟩))
    rintro ⟨-, h2⟩
    simp only [List.cons.injEq, Tm.leaf.injEq, and_true] at h2
    exact he h2.symm

/-- "Knowing is never undone": no implication has `¬x:knows(y)` in its head. -/
theorem knows_mono (hk : ∀ l ∈ C.head, l.pred = "knows" → l.neg = false) {p q : Ag} (hp : Knows F c p q) :
    Knows F c' p q := by
  refine hp.imp id fun h1 => (h.after _ _ _ (by decide)).2 (Or.inl ⟨h1, fun l hl hn hpr => ?_⟩)
  rw [hk l hl hpr] at hn; cases hn

/-- An atom of a predicate that the head does not delete stays. -/
theorem has_mono {s : String} (hs : s ≠ "undertake") (hk : ∀ l ∈ C.head, l.pred = s → l.neg = false) {p : Ag}
    {ts : List (Tm Ag)} (hp : Has F c p s ts) : Has F c' p s ts := by
  refine (h.after _ _ _ hs).2 (Or.inl ⟨hp, fun l hl hn hpr => ?_⟩)
  rw [hk l hl hpr] at hn; cases hn

end Fire

/-! ## Mutuality -/

/-- The literal `y:s'(x)`, for `x:s(y)`, with its sign. -/
def swap2 (s' : String) (l : FLit) : Option FLit :=
  match l.args with
  | [.var y] => some ⟨l.neg, y, s', [.var l.agent]⟩
  | _ => none

/-- "Every transaction that adds or removes `q` in `c_r` does the same to `r` in `c_q`": each head literal of `s` has
its mirror of `s'`. -/
def Mirror2 (s s' : String) (C : FImp) : Prop :=
  ∀ l ∈ C.head, l.pred = s → ∃ m ∈ C.head, swap2 s' l = some m
instance (s s' C) : Decidable (Mirror2 s s' C) := by unfold Mirror2; infer_instance

/-- The literal `y:listed(x, g)`, for `x:member(g, y)`, with its sign. -/
def swapM (l : FLit) : Option FLit :=
  match l.args with
  | [g, .var y] => some ⟨l.neg, y, "listed", [.var l.agent, g]⟩
  | _ => none
/-- The literal `x:member(g, y)`, for `y:listed(x, g)`, with its sign. -/
def swapL (l : FLit) : Option FLit :=
  match l.args with
  | [.var x, g] => some ⟨l.neg, x, "member", [g, .var l.agent]⟩
  | _ => none
/-- A creation, a join, a leaving, a removal, a withdrawal, a closing and the ending of a friendship update `μ` and
`λ` together. -/
def MirrorM (C : FImp) : Prop :=
  (∀ l ∈ C.head, l.pred = "member" → ∃ m ∈ C.head, swapM l = some m) ∧
  ∀ l ∈ C.head, l.pred = "listed" → ∃ m ∈ C.head, swapL l = some m
instance (C) : Decidable (MirrorM C) := by unfold MirrorM; infer_instance

section
variable {c c' : Config Ag} {C : FImp} {val : Var → Tm Ag} {f : Var → Ag} {Q : Set Ag}

theorem agentVar_of_ok (hok : ∀ x ∈ C.agents, C.ty x = .agent) {l : FLit} (hl : l ∈ C.head ∨ l ∈ C.body) :
    C.AgentVar l.agent := ⟨mem_vars_agent hl, hok _ (mem_agents_of hl)⟩

theorem Fire.swap2_match (h : Fire W F c c' C val f Q) (hok : ∀ x ∈ C.agents, C.ty x = .agent) {s' : String}
    {l m : FLit} (hl : l ∈ C.head) (hm : m ∈ C.head) (e : swap2 s' l = some m) {p q : Ag} :
    m.neg = l.neg ∧ m.pred = s' ∧
      ((f l.agent = p ∧ Match val l.args [Tm.leaf q]) ↔ (f m.agent = q ∧ Match val m.args [Tm.leaf p])) := by
  obtain ⟨n, x, s, as⟩ := l
  unfold swap2 at e
  split at e
  · rename_i y hy
    simp only at hy
    subst hy
    injection e with e
    subst e
    refine ⟨rfl, rfl, ?_⟩
    rw [h.match_var (agentVar_of_ok hok (Or.inl hm)), h.match_var (agentVar_of_ok hok (Or.inl hl))]
    exact and_comm
  · cases e

/-- One direction of Mutuality is kept by an act. -/
theorem Fire.mirror2 (h : Fire W F c c' C val f Q) (hok : ∀ x ∈ C.agents, C.ty x = .agent) {s s' : String}
    (hs : s ≠ "undertake") (hs' : s' ≠ "undertake") (hr : ¬ FImp.FRefl F s) (hr' : ¬ FImp.FRefl F s')
    (h1 : Mirror2 s s' C) (h2 : Mirror2 s' s C) (ih : ∀ p q, Rel F c s p q → Rel F c s' q p) (p q : Ag)
    (hpq : Rel F c' s p q) : Rel F c' s' q p := by
  rcases (h.rel_after hs hr).1 hpq with ⟨h3, h4⟩ | ⟨l, hl, hn, hp, ha, hm⟩
  · refine (h.rel_after hs' hr').2 (Or.inl ⟨ih _ _ h3, fun l hl hn hp ha hm => ?_⟩)
    obtain ⟨m, hm', e⟩ := h2 l hl hp
    obtain ⟨e1, e2, e3⟩ := h.swap2_match hok hl hm' e (p := q) (q := p)
    obtain ⟨e4, e5⟩ := e3.1 ⟨ha, hm⟩
    exact h4 m hm' (e1.trans hn) e2 e4 e5
  · obtain ⟨m, hm', e⟩ := h1 l hl hp
    obtain ⟨e1, e2, e3⟩ := h.swap2_match hok hl hm' e (p := p) (q := q)
    obtain ⟨e4, e5⟩ := e3.1 ⟨ha, hm⟩
    exact (h.rel_after hs' hr').2 (Or.inr ⟨m, hm', e1.trans hn, e2, e4, e5⟩)

theorem Fire.swapM_match (h : Fire W F c c' C val f Q) (hok : ∀ x ∈ C.agents, C.ty x = .agent)
    {l m : FLit} (hl : l ∈ C.head) (hm : m ∈ C.head) (e : swapM l = some m) {p q : Ag} {g : Tm Ag} :
    m.neg = l.neg ∧ m.pred = "listed" ∧
      ((f l.agent = p ∧ Match val l.args [g, Tm.leaf q]) ↔ (f m.agent = q ∧ Match val m.args [Tm.leaf p, g])) := by
  obtain ⟨n, x, s, as⟩ := l
  unfold swapM at e
  split at e
  · rename_i a y hy
    simp only at hy
    subst hy
    injection e with e
    subst e
    refine ⟨rfl, rfl, ?_⟩
    have hx := agentVar_of_ok hok (Or.inl hl)
    have hy := agentVar_of_ok hok (Or.inl hm)
    simp only [match_cons, match_nil, MatchArg, h.val_eq _ hx.1 hx.2, h.val_eq _ hy.1 hy.2]
    constructor
    · rintro ⟨rfl, t, us, h1, ⟨t', us', h2, rfl, rfl⟩, h3⟩
      simp only [List.cons.injEq, and_true] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨by simpa using h2.symm, _, _, rfl, ⟨_, _, h1, rfl, rfl⟩, rfl⟩
    · rintro ⟨rfl, t, us, h1, ⟨t', us', h2, rfl, rfl⟩, h3⟩
      simp only [List.cons.injEq, and_true] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨by simpa using h1.symm, _, _, h2, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩
  · cases e

theorem swapL_swapM {l m : FLit} (hp : l.pred = "listed") (e : swapL l = some m) : swapM m = some l := by
  obtain ⟨n, y, s, as⟩ := l
  unfold swapL at e
  split at e
  · rename_i x g hy
    simp only at hy hp
    subst hy hp
    injection e with e
    subst e
    rfl
  · cases e

theorem Fire.mirrorM (h : Fire W F c c' C val f Q) (hok : ∀ x ∈ C.agents, C.ty x = .agent)
    (hr : ¬ FImp.FRefl F "member") (hr' : ¬ FImp.FRefl F "listed") (h1 : MirrorM C)
    (ih : ∀ p q g, Has F c p "member" [g, Tm.leaf q] ↔ Has F c q "listed" [Tm.leaf p, g]) (p q : Ag) (g : Tm Ag) :
    Has F c' p "member" [g, Tm.leaf q] ↔ Has F c' q "listed" [Tm.leaf p, g] := by
  rw [h.has_after (by decide) hr, h.has_after (by decide) hr', ih]
  have key : ∀ b, (∃ l ∈ C.head, l.neg = b ∧ l.pred = "member" ∧ f l.agent = p ∧ Match val l.args [g, Tm.leaf q]) ↔
      ∃ l ∈ C.head, l.neg = b ∧ l.pred = "listed" ∧ f l.agent = q ∧ Match val l.args [Tm.leaf p, g] := by
    intro b
    constructor
    · rintro ⟨l, hl, hn, hp, ha⟩
      obtain ⟨m, hm, e⟩ := h1.1 l hl hp
      obtain ⟨e1, e2, e3⟩ := h.swapM_match hok hl hm e (p := p) (q := q) (g := g)
      exact ⟨m, hm, e1.trans hn, e2, e3.1 ha⟩
    · rintro ⟨l, hl, hn, hp, ha⟩
      obtain ⟨m, hm, e⟩ := h1.2 l hl hp
      have e' := swapL_swapM hp e
      obtain ⟨e1, e2, e3⟩ := h.swapM_match hok hm hl e' (p := p) (q := q) (g := g)
      refine ⟨m, hm, e1.symm.trans hn, ?_, e3.2 ha⟩
      revert e
      unfold swapL
      split
      · intro e; injection e with e; subst e; rfl
      · intro e; cases e
  refine or_congr (and_congr_right fun _ => ?_) (key false)
  have := not_congr (key true)
  push Not at this
  exact this

end

end Grassroots.CSSN
