/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): a guard of an act is not an agent that an act with the same volition creates.
Source: EShapiro2/IVMAT, commit 3d5c123, sections/compilation-correct.tex, and
C4 of the Calculus, EShapiro2/GCC-Grassroots-Contracts-Calculus, commit b0fd3ecf.
-/
import Grassroots.IVMAT.Cascade

set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- The condition of C4 that keeps the agent of an undertaking apart from the guards: a head atom of
`undertake` is `x:undertake(t)` with `x` not possibly one with a guard.  Decision 167. -/
def UndertakersApart (𝒢 : Set (Contract TS)) : Prop :=
  ∀ G ∈ 𝒢, ∀ n ∈ G.imps, ∀ l ∈ n.imp.head, l.neg = false → l.atom.pred = Pred.undertake →
    ∀ y ∈ n.imp.guards, (l.agent, y) ∉ n.imp.one ∧ (y, l.agent) ∉ n.imp.one

/-- An act does not create an agent that guards it, also if two of its variables have one value. -/
theorem created_not_guard (hS : Setting W 𝒢) {a : Act TS Ag} (ha : a.IsAct W 𝒢) {x : Ag}
    (hx : x ∈ a.created W) : x ∉ a.guards W := by
  rintro ⟨w, hw, hwx⟩
  obtain ⟨u, hu, hux⟩ := hx
  have hf := ha.impIn.form hS.wf ha.mem
  have hw' := hf.2 w hw
  have hval : a.val u = a.val w := by
    rw [Act.val_agent hf ha.wellTyped hu.2.1, Act.val_agent hf ha.wellTyped hw', hux, hwx]
  obtain ⟨z, hz, hzu⟩ := (ha.creates (a.val u)).2 ⟨u, hu, rfl⟩
  obtain ⟨y, hy, rfl⟩ := Imp.merge_agents hz.2.1
  rw [Imp.val_rep (val := a.val)] at hzu
  refine hz.2.2.1 (Imp.mem_merge_guards.2 ⟨w, hw, ?_⟩)
  exact Imp.rep_eq (Imp.agents_subset_vars hw') (hf.3 w hw') (Imp.agents_subset_vars hy) (hf.3 y hy)
    (hval.symm.trans hzu.symm)

/-- With this condition of C4, a guard of an act is not an agent that an act with the same
volition creates. -/
theorem guards_apart (hS : Setting W 𝒢) (hU : UndertakersApart 𝒢) (Ch : Choice W 𝒢 P) :
    GuardsApart Ch := by
  rintro ⟨a, ha, _, _⟩ ⟨b, hb, _, _⟩ x hx hv hc
  replace hx : x.1 ∈ a.guards W := hx
  replace hv : b.volition W (sig 𝒢) = a.volition W (sig 𝒢) := hv
  replace hc : x.1 ∈ b.created W := hc
  generalize x.1 = p at hx hc
  have hparts : b.participants W = a.participants W := congrArg Volition.parts hv
  have hfb := hb.impIn.form hS.wf hb.mem
  -- the head of `b` has an undertaking of `p`
  obtain ⟨T, hT⟩ : ∃ T, (⟨false, p, undertakeAtom T⟩ : GLit Ag) ∈ b.head W (sig 𝒢) := by
    obtain ⟨u, hu, rfl⟩ := hc
    rcases hb.impIn with himp | ⟨n, hn, himp⟩
    · rw [himp] at hu; exact absurd hu Contract.impliedUndertaking_not_creates
    · have hu' : n.imp.Creates u := by rw [himp, Contract.withUndertakings_creates] at hu; exact hu
      have hl : ∃ l ∈ n.imp.head, l.agent = u := by
        rcases hu'.2.1 with h | ⟨l, h1, h2⟩
        · exact h
        · exact absurd ⟨l, h1, .inl h2⟩ hu'.2.2.2
      refine ⟨b.contract.text, Act.mem_head.2 ⟨Contract.undLit u b.contract.text, ?_, ?_, ?_⟩⟩
      · rw [himp]
        exact Contract.mem_withUndertakings_head.2 (.inr ⟨u, hu', hl, _, by simp, rfl⟩)
      · simp [Act.bodyLit, Contract.undLit, undertakeAtom, textTm]
      · rintro ⟨-, h, -⟩; exact sig_not_reflexive_undertake hS.wf h
  have hTa : (⟨false, p, undertakeAtom T⟩ : GLit Ag) ∈ a.head W (sig 𝒢) := (head_iff hv _).1 hT
  obtain ⟨l0, hl0, e, -⟩ := Act.mem_head.1 hTa
  simp only [Act.bodyLit, undertakeAtom, Lit.mk.injEq, Atom.mk.injEq] at e
  obtain ⟨hneg, hag, hpred, -⟩ := e
  have hfa := ha.impIn.form hS.wf ha.mem
  obtain ⟨w, hw, hwp⟩ := hx
  have hw' := hfa.2 w hw
  have hl0' : l0.agent ∈ a.imp.agents := .inl ⟨l0, hl0, rfl⟩
  have hval : a.val l0.agent = a.val w := by
    rw [Act.val_agent hfa ha.wellTyped hl0', Act.val_agent hfa ha.wellTyped hw', hag, hwp]
  rcases ha.impIn with himp | ⟨n, hn, himp⟩
  · -- `a` is an implied undertaking, and `p` is its one participant, and so that of `b`
    have hone : ∀ q ∈ a.participants W, q = p := by
      rintro q ⟨v, hv, rfl⟩
      rw [himp] at hv hw'
      rw [Contract.impliedUndertaking_agents hv, ← hwp, Contract.impliedUndertaking_agents hw']
    have hne : b.imp.guards ≠ [] := by obtain ⟨u, hu, -⟩ := hc; exact hu.1
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    have h1 : W.agentOf (b.val y) ∈ b.guards W := ⟨y, hy, rfl⟩
    have h2 := hone _ (hparts ▸ Act.guards_subset hfb h1)
    exact created_not_guard hS hb hc (h2 ▸ h1)
  · have hl1 : l0 ∈ (a.contract.withUndertakings n.imp).head := himp ▸ hl0
    have hw1 : w ∈ n.imp.guards := by rw [himp] at hw; exact hw
    rcases Contract.mem_withUndertakings_head.1 hl1 with hin | ⟨u, hu, -, T', -, rfl⟩
    · have hne : l0.agent ≠ w := by
        intro h
        exact (((hS.wf.wf _ ha.mem).c4 n hn l0 hin).2 hneg hpred).2.1.1 (h ▸ hw1)
      have h1 := ha.one _ (Imp.agents_subset_vars hl0') _ (Imp.agents_subset_vars hw')
        (hfa.3 _ hl0') (hfa.3 _ hw') hne hval
      have h2 := hU _ ha.mem n hn l0 hin hneg hpred w hw1
      rw [himp] at h1
      rcases h1 with h1 | h1
      · exact h2.1 h1
      · exact h2.2 h1
    · refine created_not_guard hS ha ⟨u, ?_, hag⟩ ⟨w, hw, hwp⟩
      rw [himp]; exact Contract.withUndertakings_creates.2 hu

/-- C4 has the condition. -/
theorem undertakers_apart (hS : Setting W 𝒢) : UndertakersApart 𝒢 :=
  fun G hG n hn l hl hneg hp => ((hS.wf.wf G hG).c4 n hn l hl |>.2 hneg hp).2.1.2

/-- Theorem (Compilation), of the contracts of the Calculus, with no hypothesis on the guards.
Difference: representation.  Decisions 166, 168, 219. -/
theorem compilation_of_c4 [Finite P] [LinearOrder P] (hS : Setting W 𝒢) (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P)
    {D : Dispatch (sysOf W 𝒢 P Ch.rules)} (r : CRun D) (σ : Order r) (hn : r.CreatesNew) :
    ∃ R : PRun (sysOf W 𝒢 P Ch.rules),
      (∀ k s, once (fun n => tau D (r.state n)) k = some s → R.state k = s) ∧
      ((∃ Δ : P → Set (GAtom Ag), Deliveries Ch.voters Δ) → σ.Rules → σ.Answered → r.FindsEach → R.CorrectWith ∅) :=
  compilation_contracts hS h𝒢 Ch (guards_apart hS (undertakers_apart hS) Ch) r σ hn

/-- Corollary (Cascade), of the contracts of the Calculus, with no hypothesis on the guards.
Difference: representation.  Decisions 166, 168. -/
theorem cascade_of_c4 [Finite P] [LinearOrder P] (hS : Setting W 𝒢) (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P)
    {Δ : P → Set (GAtom Ag)} (hD : Deliveries Ch.voters Δ) (hs : (sysOf W 𝒢 P Ch.rules).Suffice)
    {D : Dispatch (sysOf W 𝒢 P Ch.rules)} (r : CRun D) (σ : Order r) (hn : r.CreatesNew) :
    ∃ R : PRun (sysOf W 𝒢 P Ch.rules),
      (∀ k s, once (fun n => tau D (r.state n)) k = some s → R.state k = s) ∧
      (sysOf W 𝒢 P Ch.rules).IsRun (induced R) (inducedLab R) ∧
      (σ.Rules → σ.Answered → r.FindsEach →
        (sysOf W 𝒢 P Ch.rules).CorrectFor (induced R) (inducedLab R) Set.univ) :=
  cascade_contracts hS h𝒢 Ch (guards_apart hS (undertakers_apart hS) Ch) hD hs r σ hn

end Grassroots.IVMAT
