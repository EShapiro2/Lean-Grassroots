/-
The grassroots contracts calculus, Definition (Syntax), W5: what the condition gives.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 48c7f75, sections/01b-contract-object.tex.
An act with no guard that is ready changes the configuration.  The paper does not state it.
-/
import Grassroots.Calculus.Records

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)}

namespace Tm

/-- An instance of a term with the anonymous variable, with values for the variables. -/
theorem IsInstance.value (g : Var → Tm Ag) {pat : Tm (Option Var)} {t : Tm Var}
    (h : IsInstance pat t) : IsInstance (bind (bodyVal g) pat) (bind g t) := by
  obtain ⟨r, rfl, rfl⟩ := h
  refine ⟨bind (Sum.elim (fun x => Tm.map Sum.inl (g x)) (fun u => leaf (Sum.inr (bind g u)))) r,
    ?_, ?_⟩
  · simp only [Tm.map, bind_bind]
    congr 1
    funext x
    cases x <;> simp [bodyVal, Tm.map, bind_bind]
  · simp only [Tm.map, bind_bind, bind_leaf]
    congr 1
    funext x
    cases x <;> simp [bind_bind, bind_leaf_eq]

/-- A term with no anonymous variable has one instance. -/
theorem IsInstance.eq_of_some {t u : Tm Ag} (h : IsInstance (Tm.map some t) u) : u = t := by
  obtain ⟨r, h1, rfl⟩ := h
  have h2 := congrArg (bind (fun o : Option Ag => o.elim (const (.int 0)) leaf)) h1
  simp only [Tm.map, bind_bind, bind_leaf, Option.elim, bind_leaf_eq] at h2
  rw [h2]
  have h3 : ∀ r : Tm (Ag ⊕ Tm Ag), (∀ a, Occurs a r → ∃ b, a = Sum.inl b) →
      bind (Sum.elim leaf id) r =
        bind (fun x => (Sum.elim some (fun _ => none) x : Option Ag).elim (const (.int 0)) leaf) r := by
    intro r
    induction r using induct with
    | hleaf a =>
      intro h
      obtain ⟨b, rfl⟩ := h a (by simp)
      simp
    | hconst c => intro _; simp
    | happ f ts ih =>
      intro h
      simp only [bind_app, app.injEq, true_and]
      exact List.map_congr_left (fun t ht => ih t ht (fun a ha => h a (by
        simp only [occurs_app]; exact ⟨t, ht, ha⟩)))
  refine (h3 r ?_).trans rfl
  intro a ha
  cases a with
  | inl b => exact ⟨b, rfl⟩
  | inr u =>
    exfalso
    have : Occurs none (Tm.map some t) := by
      rw [h1]; exact occurs_map.2 ⟨_, ha, rfl⟩
    obtain ⟨b, -, hb⟩ := occurs_map.1 this
    exact absurd hb (by simp)

end Tm

section
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- An implication of a contract of `𝒢` in `𝒢` has No guard (W5). -/
theorem Contract.ImpIn.w5 {G : Contract TS} {C : Imp TS} (hG : G ∈ 𝒢) (h : G.ImpIn C) :
    C.W5 := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · intro hg
    simp [Contract.impliedUndertaking] at hg
  · intro hg
    obtain ⟨h1, h2⟩ := ((hS.wf G hG).imps n hn).w5 hg
    refine ⟨fun x hx => ?_, h2.imp ?_ ?_⟩
    · rw [Contract.withUndertakings_agents] at hx
      obtain ⟨l, hl, hlx⟩ := h1 x hx
      exact ⟨l, Contract.mem_withUndertakings_head.2 (Or.inl hl), hlx⟩
    · rintro ⟨l, hl, hr⟩
      exact ⟨l, Contract.mem_withUndertakings_head.2 (Or.inl hl), hr⟩
    · rintro ⟨l, hl, hn', hb, hr⟩
      refine ⟨l, Contract.mem_withUndertakings_head.2 (Or.inl hl), hn', hb, fun l' hl' => ?_⟩
      rcases Contract.mem_withUndertakings_head.1 hl' with h3 | ⟨x, hc, -⟩
      · exact hr l' h3
      · exact absurd hg hc.1

/-- By W5 a ready act with no guard changes the configuration.  The two assumptions are of the
atoms that the head removes: an atom `φ(p)` of a reflexive predicate, and `person`, may be true at
`p` and not be in its local state. -/
theorem Ready.changes_of_no_guard {c : Config Ag} {a : Act TS Ag} (ha : a.IsAct W 𝒢)
    (hr : Ready W 𝒢 c a) (hg : a.guards W = ∅)
    (hrefl : ∀ l ∈ a.head W, l.neg = true → (sig 𝒢).reflexive l.atom.pred →
      l.atom.args ≠ [Tm.leaf l.agent])
    (hper : ∀ l ∈ a.head W, l.neg = true → l.atom.pred ≠ Pred.person) :
    produce c (a.head W) ≠ c := by
  have hnil : a.imp.guards = [] := by
    by_contra hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have : W.agentOf (a.val x) ∈ a.guards W := ⟨x, hx, rfl⟩
    rw [hg] at this
    exact this
  have hform := Contract.ImpIn.form hS ha.mem ha.impIn
  intro heq
  rcases (Contract.ImpIn.w5 hS ha.mem ha.impIn hnil).2 with
    ⟨l, hl, hneg, b, hb, hbn, hba, hin⟩ | ⟨l, hl, hneg, hb, hno⟩
  · have hmem : a.headLit W l ∈ a.head W := Act.mem_head.2 ⟨l, hl, rfl⟩
    have hin' : (a.headLit W l).atom ∈ produce c (a.head W) (W.agentOf (a.val l.agent)) :=
      Or.inr (by
        have : (⟨false, W.agentOf (a.val l.agent), (a.headLit W l).atom⟩ : GLit Ag) =
            a.headLit W l := by simp [Act.headLit, hneg]
        rw [this]; exact hmem)
    rw [heq] at hin'
    refine (hr.body _ (Act.mem_body.2 ⟨b, hb, rfl⟩)).2 hbn (Or.inl ⟨?_, (a.headLit W l).atom,
      Or.inl ?_, hin.1, ?_⟩)
    · have := Act.head_primitive hS ha hmem
      show (sig 𝒢).primitive b.atom.pred
      rw [hin.1]; exact this
    · show _ ∈ c (W.agentOf (a.val b.agent))
      rw [hba]; exact hin'
    · simp only [Act.bodyLit, Act.headLit, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hin.2.imp (fun _ _ h => h.value a.val)
  · have hmem : a.headLit W l ∈ a.head W := Act.mem_head.2 ⟨l, hl, rfl⟩
    have hprim := Act.head_primitive hS ha hmem
    have hc : (a.headLit W l).atom ∈ c (W.agentOf (a.val l.agent)) := by
      rcases (hr.body _ (Act.mem_body.2 ⟨_, hb, rfl⟩)).1 rfl with ⟨-, A, hA, hpred, hargs⟩ | ⟨h1, -⟩
      · have hAeq : A = (a.headLit W l).atom := by
          suffices h : A.args = (a.headLit W l).atom.args by
            cases A; cases h; cases hpred; rfl
          simp only [Act.bodyLit, Lit.toBody, List.map_map, List.forall₂_map_left_iff] at hargs
          show A.args = l.atom.args.map (Tm.bind a.val)
          generalize l.atom.args = ts at hargs
          generalize A.args = us at hargs
          induction hargs with
          | nil => rfl
          | cons h _ ih =>
            rw [List.map_cons, ← ih]
            congr 1
            apply Tm.IsInstance.eq_of_some
            simpa [Tm.map, Tm.bind_bind, bodyVal] using h
        subst hAeq
        rcases hA with h1 | ⟨h1, h2⟩ | ⟨-, h1, -⟩
        · exact h1
        · exact absurd h2 (hrefl _ hmem hneg h1)
        · exact absurd h1 (hper _ hmem hneg)
      · exact absurd h1 (sig_primitive_not_computable hS hprim)
    rw [← heq] at hc
    rcases hc with ⟨-, h2⟩ | h2
    · apply h2
      have : (⟨true, W.agentOf (a.val l.agent), (a.headLit W l).atom⟩ : GLit Ag) =
          a.headLit W l := by simp [Act.headLit, hneg]
      rw [this]; exact hmem
    · obtain ⟨l', hl', he⟩ := Act.mem_head.1 h2
      have hn' : l'.neg = false := congrArg (fun m : GLit Ag => m.neg) he
      have hag : W.agentOf (a.val l'.agent) = W.agentOf (a.val l.agent) :=
        congrArg (fun m : GLit Ag => m.agent) he
      have hat : (a.headLit W l').atom = (a.headLit W l).atom := by
        rw [he]
      have hA : ∀ m ∈ a.imp.head, m.agent ∈ a.imp.agents := fun m hm => Or.inl ⟨m, hm, rfl⟩
      have hx : l'.agent = l.agent := by
        by_contra hne
        refine ha.proper _ (Act.agents_subset_vars (hA _ hl')) _ (Act.agents_subset_vars (hA _ hl))
          (hform.2.2 _ (hA _ hl')) (hform.2.2 _ (hA _ hl)) hne ?_
        rw [Act.val_agent hform ha.wellTyped (hA _ hl'), Act.val_agent hform ha.wellTyped (hA _ hl),
          hag]
      refine hno l' hl' hn' hx ⟨(congrArg Atom.pred hat).symm, ?_⟩
      refine ⟨fun v => Tm.map (fun _ => "x") (a.val v), fun v => Tm.map (fun _ => "x") (a.val v), ?_⟩
      have := congrArg (List.map (Tm.map (fun _ : Ag => ("x" : Var)))) (congrArg Atom.args hat)
      simp only [Act.headLit, List.map_map] at this
      simpa [Function.comp_def, Tm.map, Tm.bind_bind] using this.symm

end

end Grassroots.Calculus
