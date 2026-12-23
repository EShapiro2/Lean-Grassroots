/-
Grassroots Contracts Calculus, Section 3: facts of the definitions that the proofs use.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Semantics

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem append_singleton_inj {α : Type} {xs ys : List α} {a b : α} (h : xs ++ [a] = ys ++ [b]) :
    xs = ys ∧ a = b := by
  have := List.append_inj' h rfl
  exact ⟨this.1, by simpa using this.2⟩

/-! ## Terms of a ground instance -/

theorem bind_bodyVal_map_some (g : Var → Tm Ag) (t : Tm Var) :
    Tm.bind (bodyVal g) (Tm.map some t) = Tm.map some (Tm.bind g t) := by
  simp only [Tm.map, Tm.bind_bind, Tm.bind_leaf]
  rfl

theorem occurs_bodyVal {g : Var → Tm Ag} {t : Tm (Option Var)} {q : Ag}
    (h : (Tm.bind (bodyVal g) t).Occurs (some q)) : ∃ v, t.Occurs (some v) ∧ (g v).Occurs q := by
  obtain ⟨o, ho, hq⟩ := Tm.occurs_bind.1 h
  cases o with
  | none => simp [bodyVal] at hq
  | some v =>
    obtain ⟨q', hq', e⟩ := Tm.occurs_map.1 hq
    cases e
    exact ⟨v, ho, hq'⟩

/-! ## The implications of a contract in a set of contracts -/

namespace Contract
variable {G : Contract TS} {C : Imp TS}

theorem mem_withUndertakings_head {l : HLit} :
    l ∈ (G.withUndertakings C).head ↔
      l ∈ C.head ∨ ∃ x, C.Creates x ∧ (∃ l' ∈ C.head, l'.agent = x) ∧
        ∃ T ∈ G.text :: G.supers, l = undLit x T := by
  simp only [withUndertakings, Imp.createdList, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_map, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨x, ⟨hx, hc⟩, T, hT, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hc, hx, T, hT, rfl⟩
  · rintro (h | ⟨x, hc, hx, T, hT, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, ⟨hx, hc⟩, T, hT, rfl⟩

@[simp] theorem withUndertakings_body : (G.withUndertakings C).body = C.body := rfl
@[simp] theorem withUndertakings_guards : (G.withUndertakings C).guards = C.guards := rfl
@[simp] theorem withUndertakings_ty : (G.withUndertakings C).ty = C.ty := rfl

theorem withUndertakings_agents : (G.withUndertakings C).agents = C.agents := by
  ext x
  simp only [Imp.agents, Set.mem_ofPred_eq, withUndertakings_body]
  constructor
  · rintro (⟨l, hl, rfl⟩ | h)
    · rcases mem_withUndertakings_head.1 hl with h | ⟨x, -, ⟨l', hl', rfl⟩, T, -, rfl⟩
      · exact Or.inl ⟨l, h, rfl⟩
      · exact Or.inl ⟨l', hl', rfl⟩
    · exact Or.inr h
  · rintro (⟨l, hl, rfl⟩ | h)
    · exact Or.inl ⟨l, mem_withUndertakings_head.2 (Or.inl hl), rfl⟩
    · exact Or.inr h

theorem withUndertakings_creates {x : Var} : (G.withUndertakings C).Creates x ↔ C.Creates x := by
  simp only [Imp.Creates, withUndertakings_agents, withUndertakings_guards, Imp.bodyVars,
    withUndertakings_body]

theorem impliedUndertaking_agents {x : Var} (hx : x ∈ (G.impliedUndertaking : Imp TS).agents) :
    x = undertaker := by
  rcases hx with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · simp only [impliedUndertaking, List.mem_singleton] at hl
    subst hl
    rfl
  · simp only [impliedUndertaking, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨T, -, rfl⟩ <;> rfl

theorem impliedUndertaking_not_creates {x : Var} :
    ¬ (G.impliedUndertaking : Imp TS).Creates x := by
  rintro ⟨-, hx, hg, -⟩
  have := impliedUndertaking_agents hx
  subst this
  exact hg (by simp [impliedUndertaking])

/-- A head literal of an implication of `G` in `𝒢` is a head literal of an implication of `G`, or
an undertaking. -/
theorem ImpIn.head_cases (h : G.ImpIn C) {l : HLit} (hl : l ∈ C.head) :
    (∃ n ∈ G.imps, C = G.withUndertakings n.imp ∧ l ∈ n.imp.head) ∨ ∃ x T, l = undLit x T := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · right
    simp only [impliedUndertaking, List.mem_singleton] at hl
    exact ⟨_, _, hl⟩
  · rcases mem_withUndertakings_head.1 hl with h | ⟨x, -, -, T, -, rfl⟩
    · exact Or.inl ⟨n, hn, rfl, h⟩
    · exact Or.inr ⟨x, T, rfl⟩

end Contract

section WF
variable (hS : ContractSet.WellFormed 𝒢)
include hS

theorem sig_not_functional_undertake : ¬ (sig 𝒢).functional Pred.undertake := by
  rintro ⟨G, hG, d, hd, hp, -⟩
  rcases ((hS.wf G hG).decls.1 d hd).2 with h | ⟨n, h⟩ <;> rw [hp] at h <;> cases h

theorem sig_not_reflexive_undertake : ¬ (sig 𝒢).reflexive Pred.undertake := by
  rintro ⟨G, hG, d, hd, hp, -⟩
  rcases ((hS.wf G hG).decls.1 d hd).2 with h | ⟨n, h⟩ <;> rw [hp] at h <;> cases h

theorem sig_not_reflexive_person : ¬ (sig 𝒢).reflexive Pred.person := by
  rintro ⟨G, hG, d, hd, hp, hr⟩
  have := ((hS.wf G hG).c2.1 d hd hp).2.1
  rw [this] at hr
  cases hr

/-- The form of an implication of a contract of `𝒢` in `𝒢`. -/
theorem Contract.ImpIn.form {G : Contract TS} {C : Imp TS} (hG : G ∈ 𝒢) (h : G.ImpIn C) :
    C.Form := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · refine ⟨by simp [impliedUndertaking], ?_, fun _ _ => TS.agent_over⟩
    intro x hx
    simp only [impliedUndertaking, List.mem_singleton] at hx
    subst hx
    exact Or.inl ⟨_, List.mem_singleton_self _, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := ((hS.wf G hG).imps n hn).form
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply h1
      have : ∀ l, l ∉ (G.withUndertakings n.imp).head := by simp [h]
      exact List.eq_nil_iff_forall_not_mem.2
        (fun l hl => this l (mem_withUndertakings_head.2 (Or.inl hl)))
    · simpa [withUndertakings_agents] using h2
    · simpa [withUndertakings_agents] using h3

end WF

/-! ## Acts -/

namespace Act
variable {a : Act TS Ag}

theorem mem_head {l : GLit Ag} : l ∈ a.head W ↔ ∃ h ∈ a.imp.head, a.headLit W h = l := by
  simp [head]

theorem mem_body {l : PLit Ag} : l ∈ a.body W ↔ ∃ b ∈ a.imp.body, a.bodyLit W b = l := by
  simp [body]

theorem head_agent_mem {l : GLit Ag} (hl : l ∈ a.head W) : l.agent ∈ a.participants W := by
  obtain ⟨h, hh, rfl⟩ := mem_head.1 hl
  exact ⟨h.agent, Or.inl ⟨h, hh, rfl⟩, rfl⟩

theorem guards_subset (hf : a.imp.Form) : a.guards W ⊆ a.participants W := by
  rintro p ⟨x, hx, rfl⟩
  exact ⟨x, hf.2.1 x hx, rfl⟩

theorem created_subset : a.created W ⊆ a.participants W := by
  rintro p ⟨x, hx, rfl⟩
  exact ⟨x, hx.2.1, rfl⟩

/-- The value of an agent of the implication is an agent. -/
theorem val_agent (hf : a.imp.Form) (ht : a.WellTyped W) {x : Var} (hx : x ∈ a.imp.agents) :
    a.val x = Tm.leaf (W.agentOf (a.val x)) := by
  obtain ⟨p, hp⟩ := (W.over_iff _ (hf.2.2 x hx) _).1 (ht x)
  rw [hp, World.agentOf_leaf]

theorem agents_subset_vars : a.imp.agents ⊆ a.imp.vars := by
  rintro x (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
  · exact Or.inl (Or.inl ⟨l, hl, Or.inl rfl⟩)
  · exact Or.inl (Or.inr ⟨l, hl, Or.inl rfl⟩)

/-- Two agents of the implication with one agent in their place are the same variable. -/
theorem agent_inj (hf : a.imp.Form) (ht : a.WellTyped W) (hp : a.Proper) {x y : Var}
    (hx : x ∈ a.imp.agents) (hy : y ∈ a.imp.agents)
    (h : W.agentOf (a.val x) = W.agentOf (a.val y)) : x = y := by
  by_contra hne
  apply hp x (agents_subset_vars hx) y (agents_subset_vars hy) (hf.2.2 x hx) (hf.2.2 y hy) hne
  rw [val_agent hf ht hx, val_agent hf ht hy, h]

end Act

/-! ## Configurations -/

theorem produce_of_not_agent {c : Config Ag} {h : List (GLit Ag)} {p : Ag}
    (hp : ∀ l ∈ h, l.agent ≠ p) : produce c h p = c p := by
  ext s
  simp only [produce, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h1, -⟩ | h2)
    · exact h1
    · exact absurd rfl (hp _ h2)
  · intro h1
    exact Or.inl ⟨h1, fun h2 => hp _ h2 rfl⟩

theorem produce_of_not_participant {c : Config Ag} {a : Act TS Ag} {p : Ag}
    (hp : p ∉ a.participants W) : produce c (a.head W) p = c p :=
  produce_of_not_agent (fun _ hl e => hp (e ▸ Act.head_agent_mem hl))

end Grassroots.Calculus
