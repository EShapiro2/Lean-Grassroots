/-
Child-Safe Social Networking, Section 4.4, Propositions (Guardians' Capabilities) (1), (2), (3) and (5), and
(The Child's Consent) (1), (2) and (3).
`Consents C` is a condition on an implication, decided by computation, from which they follow.
Source: EShapiro2/SGLP, commit 38b9b08, sections/child-safe.tex and sections/appendix-cascade.tex.
-/
import Grassroots.CSSN.Invariants

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {Ag : Type} {W : World TS Ag} {F : FContract} {P : Set Ag}

namespace FImp
variable (C : FImp)

/-- By the body, `x` is a person: a literal says so, or `x` is a guardian. -/
def Adult (x : Var) : Prop := person x ∈ C.body ∨ ∃ l ∈ C.body, l = at_ l.agent "has_guardian" [.var x]
instance (x) : Decidable (C.Adult x) := by unfold Adult; infer_instance

/-- After the act `x:s(y)`. -/
def After (s : String) (x y : Var) : Prop :=
  C.AgentVar y ∧ (at_ x s [.var y] ∈ C.head ∨ (at_ x s [.var y] ∈ C.body ∧ Stays s C))
instance (s x y) : Decidable (C.After s x y) := by unfold After; infer_instance

/-- `g` knows `y` after the act. -/
def Knw (g y : Var) : Prop := g = y ∨ (C.AgentVar y ∧ (at_ g "knows" [.var y] ∈ C.head ∨ at_ g "knows" [.var y] ∈ C.body))
instance (g y) : Decidable (C.Knw g y) := by unfold Knw; infer_instance

/-- `x` consents to the act, or `y` is the creator of `x`. -/
def Own (x y : Var) : Prop := x ∈ C.guards ∨ C.After "creator" y x
instance (x y) : Decidable (C.Own x y) := by unfold Own; infer_instance

/-- A guardian `g` of `x` that guards the act, with `R g`. -/
def Guarded (x : Var) (R : Var → Prop) : Prop :=
  ∃ g ∈ C.guards, (C.After "guardian" g x ∨ C.After "has_guardian" x g) ∧ R g
instance (x) (R : Var → Prop) [DecidablePred R] : Decidable (C.Guarded x R) := by unfold Guarded; infer_instance

end FImp

/-- The conditions on the implication `C`. -/
structure Consents (C : FImp) : Prop where
  knows : ∀ l ∈ C.head, l.pred = "knows" → l.One fun y => C.AgentVar y ∧ (C.Adult l.agent ∨
    (C.Own l.agent y ∧ C.Guarded l.agent fun g => C.Knw g y ∧
      (FImp.person y ∈ C.body ∨ C.Guarded y fun g' => C.Knw g' l.agent)))
  friend : ∀ l ∈ C.head, l.pred = "friend" → l.neg = false → l.One fun y => C.AgentVar y ∧ (C.Adult l.agent ∨
    (C.Own l.agent y ∧ C.Guarded l.agent fun g =>
      (FImp.person y ∈ C.body ∧ (g = y ∨ C.After "friend" g y)) ∨
      (at_ y "child" [] ∈ C.body ∧ C.Guarded y fun g' => g = g' ∨ C.After "friend" g g')))
  member : ∀ l ∈ C.head, l.pred = "member" → l.neg = false → l.Two fun _ y => C.AgentVar y ∧ (C.Adult l.agent ∨
    (l.agent ∈ C.guards ∧ C.Guarded l.agent fun g => l.agent = y ∨
      (FImp.person y ∈ C.body ∧ C.After "friend" l.agent y ∧ (g = y ∨ C.After "friend" g y)) ∨
      (at_ y "child" [] ∈ C.body ∧ C.Guarded y fun _ => True)))
  retired : ∀ l ∈ C.head, l.pred = "retired" → ∃ g ∈ C.guards, at_ g "guardian" [.var l.agent] ∈ C.body

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance (C) : Decidable (Consents C) := decidable_of_iff
  ((∀ l ∈ C.head, l.pred = "knows" → l.One fun y => C.AgentVar y ∧ (C.Adult l.agent ∨
    (C.Own l.agent y ∧ C.Guarded l.agent fun g => C.Knw g y ∧
      (FImp.person y ∈ C.body ∨ C.Guarded y fun g' => C.Knw g' l.agent)))) ∧
   (∀ l ∈ C.head, l.pred = "friend" → l.neg = false → l.One fun y => C.AgentVar y ∧ (C.Adult l.agent ∨
    (C.Own l.agent y ∧ C.Guarded l.agent fun g =>
      (FImp.person y ∈ C.body ∧ (g = y ∨ C.After "friend" g y)) ∨
      (at_ y "child" [] ∈ C.body ∧ C.Guarded y fun g' => g = g' ∨ C.After "friend" g g')))) ∧
   (∀ l ∈ C.head, l.pred = "member" → l.neg = false → l.Two fun _ y => C.AgentVar y ∧ (C.Adult l.agent ∨
    (l.agent ∈ C.guards ∧ C.Guarded l.agent fun g => l.agent = y ∨
      (FImp.person y ∈ C.body ∧ C.After "friend" l.agent y ∧ (g = y ∨ C.After "friend" g y)) ∨
      (at_ y "child" [] ∈ C.body ∧ C.Guarded y fun _ => True)))) ∧
   (∀ l ∈ C.head, l.pred = "retired" → ∃ g ∈ C.guards, at_ g "guardian" [.var l.agent] ∈ C.body))
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- The conditions on a contract. -/
structure Safe (F : FContract) : Prop where
  ok : F.Ok
  vocab : Vocab F
  keeps : ∀ C ∈ F.imps, Keeps C
  consents : ∀ C ∈ F.imps, Consents C

section
variable {c c' : Config Ag} {C : FImp} {val : Var → Tm Ag} {f : Var → Ag} {Q : Set Ag}
  (hV : Vocab F) (h : Fire W F c c' C val f Q) (hI : Inv W F c) (hC : Keeps C)
include hV h

theorem Fire.adult (hI : Inv W F c) (hC : Keeps C) {x : Var} (hx : C.AgentVar x) (h1 : C.Adult x) :
    W.person (f x) := by
  rcases h1 with h1 | ⟨l, hl, e⟩
  · exact h.person _ h1
  · rw [e] at hl
    have h2 := hV.prim "has_guardian" (by decide)
    exact hI.person _ _ (hI.has _ _ (h.rel_body hl hx h2.1 h2.2 (by decide)))

theorem Fire.after_rel {s : String} (hs : s ∈ ["guardian", "has_guardian", "friend", "creator"]) {x y : Var}
    (h1 : C.After s x y) : Rel F c' s (f x) (f y) := by
  have h2 := hV.prim s (by simp at hs ⊢; tauto)
  have h3 : s ≠ "undertake" ∧ s ≠ "person" := by
    simp at hs; rcases hs with rfl | rfl | rfl | rfl <;> decide
  rcases h1 with ⟨hy, h1 | ⟨h1, hst⟩⟩
  · exact h.rel_head h1 hy h2.2 h3.1
  · exact h.has_mono h3.1 hst (h.rel_body h1 hy h2.1 h2.2 h3.2)

theorem Fire.knw (hC : Keeps C) {g y : Var} (h1 : C.Knw g y) : Knows F c' (f g) (f y) := by
  rcases h1 with rfl | ⟨hy, h1 | h1⟩
  · exact Or.inl rfl
  · exact h.knows_head h1 hy
  · exact h.knows_mono hC.knows (h.knows_body h1 hy hV.knows.1)

theorem Fire.child_after (hC : Keeps C) {y : Var} (h1 : at_ y "child" [] ∈ C.body) : Is F c' "child" (f y) := by
  have h2 := hV.prim "child" (by decide)
  exact h.has_mono (by decide) (fun l hl e => (hC.child l hl e).1) (h.is_body h1 h2.1 h2.2 (by decide))

theorem Fire.guarded (hI : Inv W F c') {x : Var} {R : Var → Prop} (h1 : C.Guarded x R) :
    ∃ g, f g ∈ Q ∧ Rel F c' "guardian" (f g) (f x) ∧ R g := by
  obtain ⟨g, hg, h2, h3⟩ := h1
  exact ⟨g, (h.guards _).2 ⟨g, hg, rfl⟩, h2.elim (h.after_rel hV (by decide))
    (fun h2 => hI.has _ _ (h.after_rel hV (by decide) h2)), h3⟩

theorem Fire.own {x y : Var} (h1 : C.Own x y) : f x ∈ Q ∨ Rel F c' "creator" (f y) (f x) :=
  h1.imp (fun h2 => (h.guards _).2 ⟨x, h2, rfl⟩) (h.after_rel hV (by decide))

omit hV h in
/-- A new atom of one argument. -/
theorem Fire.new_rel (h : Fire W F c c' C val f Q) (hC : Keeps C) {s : String} (hs : s ≠ "undertake") {p q : Ag}
    (h0 : ¬ Rel F c s p q) (h1 : Rel F c' s p q) {R : FLit → Var → Prop}
    (hR : ∀ l ∈ C.head, l.pred = s → l.neg = false → l.One fun y => C.AgentVar y ∧ R l y) :
    ∃ l ∈ C.head, ∃ y, C.AgentVar l.agent ∧ C.AgentVar y ∧ f l.agent = p ∧ f y = q ∧ R l y := by
  rcases (h.after _ _ _ hs).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hp, ha, hm, -⟩
  · exact absurd h2 h0
  · obtain ⟨y, h3, h4, h5⟩ := FLit.one_iff.1 (hR l hl hp hn)
    rw [h3, h.match_var h4] at hm
    exact ⟨l, hl, y, agentVar_of_ok hC.agents (Or.inl hl), h4, ha, hm, h5⟩

omit hV h in
/-- A new atom of two arguments, the second an agent. -/
theorem Fire.new_two (h : Fire W F c c' C val f Q) (hC : Keeps C) {s : String} (hs : s ≠ "undertake") {p q : Ag}
    {m : Tm Ag} (h0 : ¬ Has F c p s [m, Tm.leaf q]) (h1 : Has F c' p s [m, Tm.leaf q]) {R : FLit → Var → Prop}
    (hR : ∀ l ∈ C.head, l.pred = s → l.neg = false → l.Two fun _ y => C.AgentVar y ∧ R l y) :
    ∃ l ∈ C.head, ∃ y, C.AgentVar l.agent ∧ C.AgentVar y ∧ f l.agent = p ∧ f y = q ∧ R l y := by
  rcases (h.after _ _ _ hs).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hp, ha, hm, -⟩
  · exact absurd h2 h0
  · obtain ⟨z, y, h3, h4, h5⟩ := FLit.two_iff.1 (hR l hl hp hn)
    rw [h3] at hm
    simp only [match_cons, match_nil, MatchArg, h.val_eq _ h4.1 h4.2] at hm
    obtain ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, h7⟩ := hm
    simp only [List.cons.injEq, Tm.leaf.injEq, and_true] at h7
    exact ⟨l, hl, y, agentVar_of_ok hC.agents (Or.inl hl), h4, ha, h7.2.symm, h5⟩

end

section
variable (hS : Safe F) (r : Run W F.set P) {n : ℕ} {a : Act TS Ag} (ht : r.Takes n a)
include hS

/-- **Lemma (Mutuality)**.
"In any run of the child-safe social network, `q ∈ c_r ⟺ r ∈ c_q` and `q ∈ γ_r ⟺ r ∈ κ_q` for all
`q, r ∈ P`, and `g ∈ μ_q ⟺ q ∈ λ_{ld(g)}^g` for all `q ∈ P` and `g ∈ 𝒢`."  The group `g` is the pair of its
leader `p` and a name `m`. -/
theorem mutuality (n : ℕ) (q s p : Ag) (m : Tm Ag) :
    (Rel F (r.state n).conf "friend" s q ↔ Rel F (r.state n).conf "friend" q s) ∧
    (Rel F (r.state n).conf "has_guardian" s q ↔ Rel F (r.state n).conf "guardian" q s) ∧
    (Has F (r.state n).conf q "member" [m, Tm.leaf p] ↔ Has F (r.state n).conf p "listed" [Tm.leaf q, m]) :=
  have hI := inv hS.ok hS.vocab hS.keeps r n
  ⟨⟨hI.friend _ _, hI.friend _ _⟩, ⟨hI.has _ _, hI.guardian _ _⟩, hI.member _ _ _⟩

/-- A child is not a person. -/
theorem child_not_person (n : ℕ) (p : Ag) (h : Is F (r.state n).conf "child" p) : ¬ W.person p :=
  ((inv hS.ok hS.vocab hS.keeps r n).child p h).1

include ht

/-- **Proposition (Guardians' Capabilities)** (1), and **Proposition (The Child's Consent)** (1).
"A child comes to know an agent only with the consent of a guardian of theirs who knows the agent and, if the
agent is a child, also of a guardian of the agent who knows the child."
"A child comes to know an agent other than their creator only with the child's consent." -/
theorem comes_to_know {p q : Ag} (hp : Is F (r.state (n + 1)).conf "child" p)
    (h0 : ¬ Knows F (r.state n).conf p q) (h1 : Knows F (r.state (n + 1)).conf p q) :
    (∃ g ∈ a.guards W, Rel F (r.state (n + 1)).conf "guardian" g p ∧ Knows F (r.state (n + 1)).conf g q ∧
      (Is F (r.state (n + 1)).conf "child" q → ∃ g' ∈ a.guards W,
        Rel F (r.state (n + 1)).conf "guardian" g' q ∧ Knows F (r.state (n + 1)).conf g' p)) ∧
    (¬ Rel F (r.state (n + 1)).conf "creator" q p → p ∈ a.guards W) := by
  obtain ⟨C, hC, h⟩ := fire_of_takes hS.ok r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hI' := inv hS.ok hS.vocab hS.keeps r (n + 1)
  have hK := hS.keeps C hC
  obtain ⟨l, hl, y, hx, hy, rfl, rfl, h2⟩ := h.new_rel hK (by decide) (fun h2 => h0 (Or.inr h2))
    (h1.resolve_left fun e => h0 (Or.inl e)) (fun l hl hp _ => (hS.consents C hC).knows l hl hp)
  rcases h2 with h2 | ⟨h2, h3⟩
  · exact absurd (h.adult hS.vocab hI hK hx h2) (child_not_person hS r _ _ hp)
  · obtain ⟨g, hg, h4, h5, h6⟩ := h.guarded hS.vocab hI' h3
    refine ⟨⟨_, hg, h4, h.knw hS.vocab hK h5, fun hq => ?_⟩, fun h7 => (h.own hS.vocab h2).resolve_right h7⟩
    rcases h6 with h6 | h6
    · exact absurd (h.person _ h6) (child_not_person hS r _ _ hq)
    · obtain ⟨g', hg', h7, h8⟩ := h.guarded hS.vocab hI' h6
      exact ⟨_, hg', h7, h.knw hS.vocab hK h8⟩

/-- **Proposition (Guardians' Capabilities)** (2), and **Proposition (The Child's Consent)** (2).
"A child befriends an agent only with the consent of a guardian of theirs and, if the agent is a child, also of
a guardian of the agent.  The guardian and an adult agent, or the two guardians, are one person or friends."
"A child befriends an agent other than their creator only with the child's consent."
By the proof the agent is a person or a child. -/
theorem befriends {p q : Ag} (hp : Is F (r.state (n + 1)).conf "child" p)
    (h0 : ¬ Rel F (r.state n).conf "friend" p q) (h1 : Rel F (r.state (n + 1)).conf "friend" p q) :
    (∃ g ∈ a.guards W, Rel F (r.state (n + 1)).conf "guardian" g p ∧
      ((W.person q ∧ (g = q ∨ Rel F (r.state (n + 1)).conf "friend" g q)) ∨
        (Is F (r.state (n + 1)).conf "child" q ∧ ∃ g' ∈ a.guards W,
          Rel F (r.state (n + 1)).conf "guardian" g' q ∧
            (g = g' ∨ Rel F (r.state (n + 1)).conf "friend" g g')))) ∧
    (¬ Rel F (r.state (n + 1)).conf "creator" q p → p ∈ a.guards W) := by
  obtain ⟨C, hC, h⟩ := fire_of_takes hS.ok r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hI' := inv hS.ok hS.vocab hS.keeps r (n + 1)
  have hK := hS.keeps C hC
  obtain ⟨l, hl, y, hx, hy, rfl, rfl, h2⟩ := h.new_rel hK (by decide) h0 h1 (hS.consents C hC).friend
  rcases h2 with h2 | ⟨h2, h3⟩
  · exact absurd (h.adult hS.vocab hI hK hx h2) (child_not_person hS r _ _ hp)
  · obtain ⟨g, hg, h4, h5⟩ := h.guarded hS.vocab hI' h3
    refine ⟨⟨_, hg, h4, ?_⟩, fun h7 => (h.own hS.vocab h2).resolve_right h7⟩
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact Or.inl ⟨h.person _ h5, h6.imp (congrArg fun v => W.agentOf (a.val v)) (h.after_rel hS.vocab (by decide))⟩
    · obtain ⟨g', hg', h7, h8⟩ := h.guarded hS.vocab hI' h6
      exact Or.inr ⟨h.child_after hS.vocab hK h5, _, hg', h7,
        h8.imp (congrArg fun v => W.agentOf (a.val v)) (h.after_rel hS.vocab (by decide))⟩

/-- **Proposition (Guardians' Capabilities)** (3), and **Proposition (The Child's Consent)** (3).
"A child joins a group only with the consent of a guardian of theirs, the leader being the child's friend, and
the guardian or a friend of the guardian; or, if the leader is a child, with the consent of a guardian of each.
A child creates a group only with the consent of a guardian of theirs."
"A child creates a group, and joins a group, only with the child's consent."
The child creates the group if `q = p`, and `m` is the name that its leader `q` gives it. -/
theorem joins {p q : Ag} {m : Tm Ag} (hp : Is F (r.state (n + 1)).conf "child" p)
    (h0 : ¬ Has F (r.state n).conf p "member" [m, Tm.leaf q])
    (h1 : Has F (r.state (n + 1)).conf p "member" [m, Tm.leaf q]) :
    p ∈ a.guards W ∧ ∃ g ∈ a.guards W, Rel F (r.state (n + 1)).conf "guardian" g p ∧
      (p = q ∨
        (W.person q ∧ Rel F (r.state (n + 1)).conf "friend" p q ∧
          (g = q ∨ Rel F (r.state (n + 1)).conf "friend" g q)) ∨
        (Is F (r.state (n + 1)).conf "child" q ∧ ∃ g' ∈ a.guards W,
          Rel F (r.state (n + 1)).conf "guardian" g' q)) := by
  obtain ⟨C, hC, h⟩ := fire_of_takes hS.ok r ht
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hI' := inv hS.ok hS.vocab hS.keeps r (n + 1)
  have hK := hS.keeps C hC
  obtain ⟨l, hl, y, hx, hy, rfl, rfl, h2⟩ := h.new_two hK (by decide) h0 h1 (hS.consents C hC).member
  rcases h2 with h2 | ⟨h2, h4⟩
  · exact absurd (h.adult hS.vocab hI hK hx h2)
      (child_not_person hS r _ _ hp)
  · obtain ⟨g, hg, h5, h6⟩ := h.guarded hS.vocab hI' h4
    refine ⟨(h.guards _).2 ⟨_, h2, rfl⟩, _, hg, h5, ?_⟩
    rcases h6 with h6 | ⟨h6, h7, h8⟩ | ⟨h6, h7⟩
    · exact Or.inl (congrArg (fun v => W.agentOf (a.val v)) h6)
    · exact Or.inr (Or.inl ⟨h.person _ h6, h.after_rel hS.vocab (by decide) h7,
        h8.imp (congrArg fun v => W.agentOf (a.val v)) (h.after_rel hS.vocab (by decide))⟩)
    · obtain ⟨g', hg', h9, -⟩ := h.guarded hS.vocab hI' h7
      exact Or.inr (Or.inr ⟨h.child_after hS.vocab hK h6, _, hg', h9⟩)

/-- **Proposition (Guardians' Capabilities)** (5), the first part.
"A child is retired only by an act of a guardian of theirs". -/
theorem retires {p : Ag} (h0 : ¬ Is F (r.state n).conf "retired" p) (h1 : Is F (r.state (n + 1)).conf "retired" p) :
    ∃ g ∈ a.guards W, Rel F (r.state n).conf "guardian" g p := by
  obtain ⟨C, hC, h⟩ := fire_of_takes hS.ok r ht
  have hK := hS.keeps C hC
  rcases (h.after _ _ _ (by decide)).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm, -⟩
  · exact absurd h2 h0
  obtain ⟨g, hg, h2⟩ := (hS.consents C hC).retired l hl hs
  have h3 := hS.vocab.prim "guardian" (by decide)
  exact ⟨_, (h.guards _).2 ⟨g, hg, rfl⟩,
    h.rel_body h2 (agentVar_of_ok hK.agents (Or.inl hl)) h3.1 h3.2 (by decide)⟩

omit ht in
/-- **Proposition (Guardians' Capabilities)** (5), the second part.
"… and has a guardian until then." -/
theorem has_guardian (n : ℕ) {p : Ag} (hp : Is F (r.state n).conf "child" p)
    (h0 : ¬ Is F (r.state n).conf "retired" p) :
    ∃ g, W.person g ∧ Rel F (r.state n).conf "guardian" g p ∧ Rel F (r.state n).conf "has_guardian" p g := by
  have hI := inv hS.ok hS.vocab hS.keeps r n
  obtain ⟨g, hg⟩ := hI.kept p hp h0
  exact ⟨g, hI.person _ _ (hI.has _ _ hg), hI.has _ _ hg, hg⟩

end

end Grassroots.CSSN
