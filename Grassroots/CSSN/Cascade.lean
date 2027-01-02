/-
Child-Safe Social Networking, Section 3.6 (The App): Corollary (Cascade) of the protocol paper, of Children.
Source: EShapiro2/SGLP, commit 36b771d, sections/implementation.tex, over EShapiro2/Children, commit 681a923, and
EShapiro2/IVMAT, commit 32623e3, sections/compilation-correct.tex.
-/
import Grassroots.CSSN.Contracts
import Grassroots.IVMAT.Cascade
import Grassroots.IVMAT.FirstProposers

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples Grassroots.IVMAT

variable {Ag : Type} {W : World TS Ag} {P : Set Ag}

/-- Section 3.6, of Children: "By Corollary Cascade of that paper, each run of the program that it defines, in which
the agents created are new, induces a run of the contract.  A correct run induces a correct run if each approval
question is answered or decided, and the machines find each act."  The voters pass the check of that paper, `h`.  Since
IVMAT 32623e3 the corollary has no condition on the questions, and the condition on the machines is here as in
`cascade_contracts`.
Decisions 199, 238. -/
theorem children_cascade [Finite P] [LinearOrder P] (hS : Setting W children.set) (Ch : Choice W children.set P)
    {Δ : P → Set (GAtom Ag)} (h : PassCheck Ch.voters Δ) {D : Dispatch (sysOf W children.set P Ch.rules)}
    (r : CRun D) (σ : Order r) (hn : r.CreatesNew) :
    ∃ R : PRun (sysOf W children.set P Ch.rules),
      (∀ k s, once (fun n => tau D (r.state n)) k = some s → R.state k = s) ∧
      (sysOf W children.set P Ch.rules).IsRun (induced R) (inducedLab R) ∧
      (σ.Rules → r.PutsUpEach → r.FindsAttempted →
        (sysOf W children.set P Ch.rules).CorrectFor (induced R) (inducedLab R) Set.univ) := by
  obtain ⟨h1, h2⟩ := the_check hS Ch.rules h Ch.parts
  exact cascade_contracts hS ((Set.finite_singleton _).insert _) Ch h1 h2 r σ hn

/-- Each named act of a contract that is `Ok`, and of Identity, has one implication. -/
theorem one_each {F : FContract} (hF : F.Ok) : OneEach F.set := by
  intro G hG n hn m hm hs
  rcases FContract.mem_set.1 hG with rfl | rfl
  · simp [identity] at hn
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
    rw [List.inj_on_of_nodup_map hF.acts ha hb (Prod.ext hs.1 hs.2)]

/-- Children has voters that pass the check: each participant of an act is a voter of it. -/
theorem children_voters (hS : Setting W children.set) :
    ∃ (Ch : Choice W children.set P) (Δ : P → Set (GAtom Ag)), PassCheck Ch.voters Δ := by
  obtain ⟨Ch, h⟩ := exists_choice hS.wf (one_each children_safe.ok) (P := P) (fun g => {x | x.1 ∈ g.1.participants W})
    (fun g x hx => Act.guards_subset (Contract.ImpIn.form hS.wf g.2.1.mem g.2.1.impIn) hx) (fun _ _ h => h) (fun _ _ _ h => h)
    (fun g hg => by
      obtain ⟨v, hv, -⟩ := g.2.1.wf.w7
      obtain ⟨x, hx⟩ := g.2.1.w5At hg
      exact ⟨⟨⟨_, g.2.2.1.1 (initiator_part ⟨v, hv, rfl⟩)⟩, initiator_part ⟨v, hv, rfl⟩, v, hv, rfl⟩,
        ⟨x, g.2.2.1.1 hx.participant⟩, hx.participant, hx⟩)
    (fun g l hl _ x hx => (show x.1 ∈ g.1.participants W from hx ▸ Act.head_agent_mem hl))
    (fun g g' e => by
      have : g.1.participants W = g'.1.participants W := congrArg Volition.parts e
      simp only [this])
  exact ⟨Ch, _, passCheck_all fun g m hm => h ▸ hm⟩

end Grassroots.CSSN
