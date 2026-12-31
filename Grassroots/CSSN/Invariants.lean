/-
Child-Safe Social Networking, Appendix A, Lemma (Mutuality), and the facts of the local states that the proofs of
Propositions (Guardians' Capabilities) and (The Child's Consent) use: a child is not a person, a guardian is one,
guardians and friends know each other, and a child has a guardian until retired.
`Keeps C` is a condition on an implication, decided by computation.  An act of an implication with it keeps `Inv`.
Source: EShapiro2/SGLP, commit 36b771d, sections/appendix-cascade.tex.
-/
import Grassroots.CSSN.Mutual

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {Ag : Type} {W : World TS Ag} {F : FContract} {P : Set Ag}

/-- The literal has one argument, a variable `y` with `Q y`. -/
def FLit.One (l : FLit) (Q : Var → Prop) : Prop :=
  match l.args with
  | [.var y] => Q y
  | _ => False
instance (l : FLit) (Q : Var → Prop) [DecidablePred Q] : Decidable (l.One Q) := by
  unfold FLit.One; split <;> infer_instance

/-- The literal has two arguments, variables `y` and `z` with `Q y z`. -/
def FLit.Two (l : FLit) (Q : Var → Var → Prop) : Prop :=
  match l.args with
  | [.var y, .var z] => Q y z
  | _ => False
instance (l : FLit) (Q : Var → Var → Prop) [∀ y z, Decidable (Q y z)] : Decidable (l.Two Q) := by
  unfold FLit.Two; split <;> infer_instance

theorem FLit.one_iff {l : FLit} {Q : Var → Prop} : l.One Q ↔ ∃ y, l.args = [.var y] ∧ Q y := by
  unfold FLit.One
  split
  · rename_i y h; simp [h]
  · rename_i h; exact ⟨False.elim, fun ⟨y, h1, _⟩ => h y h1⟩

theorem FLit.two_iff {l : FLit} {Q : Var → Var → Prop} :
    l.Two Q ↔ ∃ y z, l.args = [.var y, .var z] ∧ Q y z := by
  unfold FLit.Two
  split
  · rename_i y z h; simp [h]
  · rename_i h; exact ⟨False.elim, fun ⟨y, z, h1, _⟩ => h y z h1⟩

/-- The conditions on the vocabulary. -/
structure Vocab (F : FContract) : Prop where
  prim : ∀ s ∈ ["child", "ward", "retired", "guardian", "has_guardian", "friend", "member", "listed", "leader",
    "made_known", "creator"], FImp.FPrim F s ∧ ¬ FImp.FRefl F s
  knows : FImp.FPrim F "knows" ∧ FImp.FRefl F "knows"
instance (F) : Decidable (Vocab F) := decidable_of_iff (_ ∧ _) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- No implication deletes an atom of `s` by the literals of `C`. -/
def Stays (s : String) (C : FImp) : Prop := ∀ l ∈ C.head, l.pred = s → l.neg = false
instance (s C) : Decidable (Stays s C) := by unfold Stays; infer_instance

/-- The conditions on the implication `C`. -/
structure Keeps (C : FImp) : Prop where
  agents : ∀ x ∈ C.agents, C.ty x = .agent
  knows : Stays "knows" C
  made : Stays "made_known" C
  retired : Stays "retired" C
  ward : Stays "ward" C
  child : ∀ l ∈ C.head, l.pred = "child" → l.neg = false ∧ l.args = [] ∧ C.Creates l.agent ∧
    at_ l.agent "ward" [] ∈ C.head ∧ ∃ m ∈ C.head, m.neg = false ∧ m.agent = l.agent ∧ m.pred = "has_guardian" ∧
      m.One C.AgentVar
  person : ∀ l ∈ C.head, l.pred = "guardian" → l.neg = false → FImp.person l.agent ∈ C.body
  friend : Mirror2 "friend" "friend" C
  guardian : Mirror2 "guardian" "has_guardian" C
  has : Mirror2 "has_guardian" "guardian" C
  member : MirrorM C
  apart : ∀ l ∈ C.head, l.pred = "friend" → l.neg = false → l.One fun y => C.Apart l.agent y ∧
    (at_ l.agent "knows" [.var y] ∈ C.head ∨ at_ l.agent "knows" [.var y] ∈ C.body)
  gknows : ∀ l ∈ C.head, l.pred = "guardian" → l.neg = false → l.One fun y => C.AgentVar y ∧
    (at_ l.agent "knows" [.var y] ∈ C.head ∨ at_ l.agent "friend" [.var y] ∈ C.body)
  intro : ∀ l ∈ C.head, l.pred = "made_known" → l.Two fun y z => C.AgentVar y ∧ C.AgentVar z ∧
    at_ z "knows" [.var y] ∈ C.head
  leader : ∀ l ∈ C.head, l.pred = "leader" → l.neg = true → l.One fun g =>
    no l.agent "member" [.var g, .var l.agent] ∈ C.head
  join : ∀ l ∈ C.head, l.pred = "member" → l.neg = false → l.Two fun g y => C.ty g = .data ∧ C.AgentVar y ∧
    (C.Apart l.agent y ∨ (y = l.agent ∧ at_ l.agent "leader" [.var g] ∈ C.head))
  kept : ∀ l ∈ C.head, l.pred = "has_guardian" → l.neg = true →
    at_ l.agent "retired" [] ∈ C.head ∨ at_ l.agent "retired" [] ∈ C.body ∨
      ∃ m ∈ C.body, m.neg = false ∧ m.agent = l.agent ∧ m.pred = "has_guardian" ∧ m.One fun z =>
        C.AgentVar z ∧ ∀ l' ∈ C.head, l'.pred = "has_guardian" → l'.neg = true → l'.One fun y => C.Apart y z

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance (C) : Decidable (Keeps C) := decidable_of_iff
  (((∀ x ∈ C.agents, C.ty x = .agent) ∧ Stays "knows" C ∧ Stays "made_known" C ∧ Stays "retired" C ∧ Stays "ward" C) ∧
   (∀ l ∈ C.head, l.pred = "child" → l.neg = false ∧ l.args = [] ∧ C.Creates l.agent ∧
    at_ l.agent "ward" [] ∈ C.head ∧ ∃ m ∈ C.head, m.neg = false ∧ m.agent = l.agent ∧ m.pred = "has_guardian" ∧
      m.One C.AgentVar) ∧
   (∀ l ∈ C.head, l.pred = "guardian" → l.neg = false → FImp.person l.agent ∈ C.body) ∧
   (Mirror2 "friend" "friend" C ∧ Mirror2 "guardian" "has_guardian" C ∧ Mirror2 "has_guardian" "guardian" C ∧
    MirrorM C) ∧
   (∀ l ∈ C.head, l.pred = "friend" → l.neg = false → l.One fun y => C.Apart l.agent y ∧
    (at_ l.agent "knows" [.var y] ∈ C.head ∨ at_ l.agent "knows" [.var y] ∈ C.body)) ∧
   (∀ l ∈ C.head, l.pred = "guardian" → l.neg = false → l.One fun y => C.AgentVar y ∧
    (at_ l.agent "knows" [.var y] ∈ C.head ∨ at_ l.agent "friend" [.var y] ∈ C.body)) ∧
   (∀ l ∈ C.head, l.pred = "made_known" → l.Two fun y z => C.AgentVar y ∧ C.AgentVar z ∧
    at_ z "knows" [.var y] ∈ C.head) ∧
   (∀ l ∈ C.head, l.pred = "leader" → l.neg = true → l.One fun g =>
    no l.agent "member" [.var g, .var l.agent] ∈ C.head) ∧
   (∀ l ∈ C.head, l.pred = "member" → l.neg = false → l.Two fun g y => C.ty g = .data ∧ C.AgentVar y ∧
    (C.Apart l.agent y ∨ (y = l.agent ∧ at_ l.agent "leader" [.var g] ∈ C.head))) ∧
   (∀ l ∈ C.head, l.pred = "has_guardian" → l.neg = true →
    at_ l.agent "retired" [] ∈ C.head ∨ at_ l.agent "retired" [] ∈ C.body ∨
      ∃ m ∈ C.body, m.neg = false ∧ m.agent = l.agent ∧ m.pred = "has_guardian" ∧ m.One fun z =>
        C.AgentVar z ∧ ∀ l' ∈ C.head, l'.pred = "has_guardian" → l'.neg = true → l'.One fun y => C.Apart y z))
  ⟨fun ⟨⟨a, b, c, d, e⟩, f, g, ⟨h, i, j, k⟩, l, m, n, o, p, q⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩,
   fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩ => ⟨⟨a, b, c, d, e⟩, f, g, ⟨h, i, j, k⟩, l, m, n, o, p, q⟩⟩

/-- The facts of the local states of a configuration. -/
structure Inv (W : World TS Ag) (F : FContract) (c : Config Ag) : Prop where
  child : ∀ p, Is F c "child" p → ¬ W.person p ∧ Is F c "ward" p
  person : ∀ p q, Rel F c "guardian" p q → W.person p
  friend : ∀ p q, Rel F c "friend" p q → Rel F c "friend" q p
  guardian : ∀ p q, Rel F c "guardian" p q → Rel F c "has_guardian" q p
  has : ∀ p q, Rel F c "has_guardian" p q → Rel F c "guardian" q p
  member : ∀ p q g, Has F c p "member" [g, Tm.leaf q] ↔ Has F c q "listed" [Tm.leaf p, g]
  irrefl : ∀ p q, Rel F c "friend" p q → p ≠ q ∧ Knows F c p q
  gknows : ∀ p q, Rel F c "guardian" p q → Knows F c p q
  made : ∀ p q g, Has F c p "made_known" [Tm.leaf q, Tm.leaf g] → Knows F c g q
  leads : ∀ p g, Has F c p "member" [g, Tm.leaf p] → Has F c p "leader" [g]
  typed : ∀ p ts, Has F c p "member" ts → ∃ g q, ts = [g, Tm.leaf q] ∧ W.hasType g .data
  kept : ∀ p, Is F c "child" p → ¬ Is F c "retired" p → ∃ q, Rel F c "has_guardian" p q

theorem Inv.empty : Inv W F (fun _ => ∅) := by
  constructor <;> simp [Is, Rel, Has]

theorem Keeps.inv (hV : Vocab F) {c c' : Config Ag} {C : FImp} {val : Var → Tm Ag} {f : Var → Ag} {Q : Set Ag}
    (hC : Keeps C) (h : Fire W F c c' C val f Q) (hI : Inv W F c) : Inv W F c' := by
  have hr : ∀ s ∈ ["child", "ward", "retired", "guardian", "has_guardian", "friend", "member", "listed", "leader",
    "made_known", "creator"], ¬ FImp.FRefl F s := fun s hs => (hV.prim s hs).2
  have hp : ∀ s ∈ ["child", "ward", "retired", "guardian", "has_guardian", "friend", "member", "listed", "leader",
    "made_known", "creator"], FImp.FPrim F s := fun s hs => (hV.prim s hs).1
  have hv : ∀ l ∈ C.head, C.AgentVar l.agent := fun l hl => agentVar_of_ok hC.agents (Or.inl hl)
  have hkn : ∀ {p q}, Knows F c p q → Knows F c' p q := fun hp => h.knows_mono hC.knows hp
  have hfriend := h.mirror2 hC.agents (by decide) (by decide) (hr "friend" (by decide)) (hr "friend" (by decide))
    hC.friend hC.friend hI.friend
  have hknows : ∀ {x y}, C.AgentVar y → (at_ x "knows" [.var y] ∈ C.head ∨ at_ x "knows" [.var y] ∈ C.body) →
      Knows F c' (f x) (f y) := fun hy h1 =>
    h1.elim (fun h1 => h.knows_head h1 hy) (fun h1 => hkn (h.knows_body h1 hy hV.knows.1))
  refine {
    child := ?_
    person := ?_
    friend := hfriend
    guardian := h.mirror2 hC.agents (by decide) (by decide) (hr _ (by decide)) (hr _ (by decide))
      hC.guardian hC.has hI.guardian
    has := h.mirror2 hC.agents (by decide) (by decide) (hr _ (by decide)) (hr _ (by decide))
      hC.has hC.guardian hI.has
    member := h.mirrorM hC.agents (hr _ (by decide)) (hr _ (by decide)) hC.member hI.member
    irrefl := ?_
    gknows := ?_
    made := ?_
    leads := ?_
    typed := ?_
    kept := ?_ }
  · intro p h1
    rcases (h.has_after (by decide) (hr _ (by decide))).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm⟩
    · exact ⟨(hI.child p h2).1, h.has_mono (by decide) hC.ward (hI.child p h2).2⟩
    · obtain ⟨-, -, h3, h4, -⟩ := hC.child l hl hs
      exact ⟨(h.created _ h3).1, h.is_head h4 (hr _ (by decide)) (by decide)⟩
  · intro p q h1
    rcases (h.rel_after (by decide) (hr _ (by decide))).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm⟩
    · exact hI.person p q h2
    · exact h.person _ (hC.person l hl hs hn)
  · intro p q h1
    rcases (h.rel_after (by decide) (hr _ (by decide))).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm⟩
    · exact ⟨(hI.irrefl p q h2).1, hkn (hI.irrefl p q h2).2⟩
    · obtain ⟨y, h3, h4, h5⟩ := FLit.one_iff.1 (hC.apart l hl hs hn)
      rw [h3, h.match_var h4.2.1] at hm
      subst hm
      exact ⟨h.apart h4, hknows h4.2.1 h5⟩
  · intro p q h1
    rcases (h.rel_after (by decide) (hr _ (by decide))).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm⟩
    · exact hkn (hI.gknows p q h2)
    · obtain ⟨y, h3, h4, h5⟩ := FLit.one_iff.1 (hC.gknows l hl hs hn)
      rw [h3, h.match_var h4] at hm
      subst hm
      rcases h5 with h5 | h5
      · exact h.knows_head h5 h4
      · exact hkn (hI.irrefl _ _ (h.rel_body h5 h4 (hp _ (by decide)) (hr _ (by decide)) (by decide))).2
  · intro p q g h1
    rcases (h.has_after (by decide) (hr _ (by decide))).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm⟩
    · exact hkn (hI.made p q g h2)
    · obtain ⟨y, z, h3, h4, h5, h6⟩ := FLit.two_iff.1 (hC.intro l hl hs)
      rw [h3] at hm
      simp only [match_cons, match_nil, MatchArg, h.val_eq _ h4.1 h4.2, h.val_eq _ h5.1 h5.2] at hm
      obtain ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, h7⟩ := hm
      simp only [List.cons.injEq, Tm.leaf.injEq, and_true] at h7
      obtain ⟨rfl, rfl⟩ := h7
      exact h.knows_head h6 h4
  · intro p g h1
    rcases (h.has_after (by decide) (hr _ (by decide))).1 h1 with ⟨h2, h2'⟩ | ⟨l, hl, hn, hs, rfl, hm⟩
    · refine (h.has_after (by decide) (hr _ (by decide))).2 (Or.inl ⟨hI.leads p g h2, fun l hl hn hs ha hm => ?_⟩)
      obtain ⟨y, h3, h4⟩ := FLit.one_iff.1 (hC.leader l hl hs hn)
      refine h2' _ h4 rfl rfl ha ?_
      have hv := hv l hl
      rw [h3] at hm
      simp only [match_cons, match_nil, MatchArg] at hm
      obtain ⟨_, _, rfl, rfl, h5⟩ := hm
      simp only [List.cons.injEq, and_true] at h5
      subst h5
      simp only [no, match_cons, match_nil, MatchArg, h.val_eq _ hv.1 hv.2]
      exact ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, by rw [ha]⟩
    · obtain ⟨y, z, h3, h4, h5, h6⟩ := FLit.two_iff.1 (hC.join l hl hs hn)
      rw [h3] at hm
      simp only [match_cons, match_nil, MatchArg, h.val_eq _ h5.1 h5.2] at hm
      obtain ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, h7⟩ := hm
      simp only [List.cons.injEq, Tm.leaf.injEq, and_true] at h7
      obtain ⟨rfl, h7⟩ := h7
      rcases h6 with h6 | ⟨rfl, h6⟩
      · exact absurd h7 (h.apart h6)
      · exact (h.has_after (by decide) (hr _ (by decide))).2 (Or.inr ⟨_, h6, rfl, rfl, rfl, by
          simp [at_, MatchArg]⟩)
  · intro p ts h1
    rcases (h.has_after (by decide) (hr _ (by decide))).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm⟩
    · exact hI.typed p ts h2
    · obtain ⟨y, z, h3, h4, h5, -⟩ := FLit.two_iff.1 (hC.join l hl hs hn)
      rw [h3] at hm
      simp only [match_cons, match_nil, MatchArg, h.val_eq _ h5.1 h5.2] at hm
      obtain ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩ := hm
      refine ⟨_, _, rfl, ?_⟩
      rw [← h4]
      exact h.typed _ (mem_vars_arg (Or.inl hl) (by rw [h3]; simp))
  · intro p h1 h2
    rcases (h.has_after (by decide) (hr _ (by decide))).1 h1 with ⟨h3, -⟩ | ⟨l, hl, hn, hs, rfl, hm⟩
    · have h2' : ¬ Is F c "retired" p := fun h4 => h2 (h.has_mono (by decide) hC.retired h4)
      obtain ⟨q, hq⟩ := hI.kept p h3 h2'
      by_cases hq' : Rel F c' "has_guardian" p q
      · exact ⟨q, hq'⟩
      rw [h.rel_after (by decide) (hr _ (by decide))] at hq'
      push Not at hq'
      obtain ⟨l, hl, hn, hs, rfl, -⟩ := hq'.1 hq
      rcases hC.kept l hl hs hn with h4 | h4 | ⟨m, hm, hmn, hma, hms, hm1⟩
      · exact absurd (h.is_head h4 (hr _ (by decide)) (by decide)) h2
      · exact absurd (h.is_body h4 (hp _ (by decide)) (hr _ (by decide)) (by decide)) h2'
      · obtain ⟨z, h5, h6, h7⟩ := FLit.one_iff.1 hm1
        obtain rfl : m = at_ l.agent "has_guardian" [.var z] := by
          cases m; simp only at hmn hma hms h5; subst hmn hma hms h5; rfl
        refine ⟨f z, (h.rel_after (by decide) (hr _ (by decide))).2 (Or.inl
          ⟨h.rel_body hm h6 (hp _ (by decide)) (hr _ (by decide)) (by decide), fun l' hl' hn' hs' _ hm' => ?_⟩)⟩
        obtain ⟨y, h8, h9⟩ := FLit.one_iff.1 (h7 l' hl' hs' hn')
        rw [h8, h.match_var h9.1] at hm'
        exact h.apart h9 hm'
    · obtain ⟨-, -, -, -, m, hm, hmn, hma, hms, hm1⟩ := hC.child l hl hs
      obtain ⟨z, h5, h6⟩ := FLit.one_iff.1 hm1
      refine ⟨f z, (h.rel_after (by decide) (hr _ (by decide))).2 (Or.inr ⟨m, hm, hmn, hms, by rw [hma], ?_⟩)⟩
      rw [h5, h.match_var h6]

/-- The facts hold in every configuration of a run. -/
theorem inv (hF : F.Ok) (hV : Vocab F) (hK : ∀ C ∈ F.imps, Keeps C) (r : Run W F.set P) (n : ℕ) :
    Inv W F (r.state n).conf :=
  run_induction hF r (Inv W F) Inv.empty (fun _ _ C _ _ _ hC h hI => (hK C hC).inv hV h hI) n

end Grassroots.CSSN
