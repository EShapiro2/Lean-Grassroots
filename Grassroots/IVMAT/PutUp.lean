/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct), of the proof of Lemma (Own Acts): "At each step the agent goal puts up finitely many own
acts."
Source: EShapiro2/IVMAT, commit 32623e3, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.OwnActs
import Grassroots.IVMAT.Rest
import Mathlib.Data.Set.Finite.Lattice

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

theorem PLoc.app_finite {s : PLoc Ag Atom Vol A} (hs : s.Finite) : s.app.Finite :=
  hs.preimage (f := PAtom.app) fun a _ b _ h => by injection h

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {P : Dispatch S}

/-- An act of one agent adds finitely many atoms to the agent state. -/
theorem Fires.finite_st (wf : S.WF) {x : Ag} {s : PLoc Ag Atom Vol A} (hs : s.Finite)
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (h : Fires S x s l D N) :
    {b ∈ N | ¬ b.IsSend}.Finite := by
  have key : ∀ (N₁ N₂ : PLoc Ag Atom Vol A), N₁.Finite → (∀ b ∈ N₂, b.IsSend) →
      {b ∈ N₁ ∪ N₂ | ¬ b.IsSend}.Finite := fun N₁ N₂ h1 h2 =>
    h1.subset fun b hb => hb.1.elim id fun h => absurd (h2 b h) hb.2
  have ha : ∀ g, (PAtom.app '' S.add g x s.app : PLoc Ag Atom Vol A).Finite := fun g =>
    (wf.add_finite g x _ (PLoc.app_finite hs)).image _
  have hg : ∀ g μ, ∀ b ∈ toGuards S g x μ, b.IsSend := by rintro g μ b ⟨y, -, -, rfl⟩; trivial
  have hc : ∀ g k a y, ∀ b ∈ cancelHead S g x k a y, b.IsSend := by
    rintro g k a y b (h | ⟨z, -, -, -, rfl⟩)
    · exact hg _ _ b h
    · trivial
  have none : ∀ N : PLoc Ag Atom Vol A, (∀ b ∈ N, b.IsSend) → {b ∈ N | ¬ b.IsSend}.Finite := fun N h =>
    Set.finite_empty.subset fun b hb => hb.2 (h b hb.1)
  cases h
  case commit => exact key _ _ (ha _) (by rintro b ⟨y, -, -, rfl⟩; trivial)
  case ask => exact key _ _ (Set.toFinite _) (hg _ _)
  case cancel => exact none _ (hg _ _)
  case cancelWaits => exact none _ (by rintro b (h | rfl); exacts [hg _ _ b h, trivial])
  case cancelAt => exact none _ (hc _ _ _ _)
  case giveUp => exact none _ (hc _ _ _ _)
  case abort => exact key _ _ (Set.toFinite _) (by rintro b ⟨y, -, -, -, rfl⟩; trivial)
  case closeVoter => exact (ha _).subset fun b hb => hb.1
  case closeRecipient => exact (ha _).subset fun b hb => hb.1
  all_goals exact Set.Finite.subset (Set.toFinite _) fun b hb => hb.1

/-- The agent state is finite. -/
theorem CRun.st_finite [Finite Ag] (wf : S.WF) (r : CRun P) (n : ℕ) (x : Ag) :
    (r.state n x).st.Finite := by
  induction n with
  | zero => rw [r.init]; exact Set.finite_empty
  | succ n ih =>
    have hs := r.step n
    by_cases hl : ∃ l, r.label n = some (.loc x l)
    · obtain ⟨l, hl⟩ := hl
      obtain ⟨D, N, h1, h2, -⟩ := hs.at_loc hl
      rw [h2]
      exact (ih.subset Set.sdiff_subset).union (h1.finite_st wf ih)
    · generalize r.state (n + 1) = c' at *
      generalize r.state n = c at *
      generalize r.label n = o at *
      cases hs with
      | quiet => exact ih
      | readMsg => exact ih
      | @loc y a l D N h1 h2 =>
        by_cases hxy : x = y
        · subst hxy; exact (hl ⟨l, rfl⟩).elim
        · simpa [Function.update_apply, hxy] using ih
      | @own y l D N L h1 =>
        by_cases hxy : x = y
        · subst hxy; exact (hl ⟨l, rfl⟩).elim
        · simpa [Function.update_apply, hxy] using ih
      | @create y a g L =>
        simp only [Function.update_apply]; split
        · rename_i h; subst h
          refine ih.union (((Set.finite_singleton (PAtom.willing (S.vol g))).union
            ((Set.toFinite (S.created g)).image PAtom.started)).subset ?_)
          rintro b (rfl | ⟨z, hz, rfl⟩)
          · exact .inl rfl
          · exact .inr ⟨z, hz, rfl⟩
        · exact ih
      | @dispStarted y q =>
        simp only [Function.update_apply]; split
        · rename_i h; subst h
          exact ih.union ((Set.toFinite ({.joined, .maker q} : Set (PAtom Ag Atom Vol A))).subset
            fun b hb => hb)
        · exact ih
      | _ =>
        simp only [Function.update_apply]; split
        · rename_i h; subst h
          first | exact ih | exact ih.insert _
        · exact ih

/-- The classes of the own acts of `x` that an atom of its agent state is for. -/
def atomCls (x : Ag) : PAtom Ag Atom Vol A → Set (Cls Ag Vol A)
  | .asked k _ g => {.request x k g}
  | .line e g _ => {.request x e.num g, .vote x e}
  | .again e g => {.consent x e g}
  | .recd μ => {.clear x μ} ∪ match μ with
    | .req p k g => {.consent x ⟨p, k, 0⟩ g}
    | .cancel p k _ => {.closeCancel x p k}
    | .att e _ => {.lineUp x e}
    | .commit e _ | .abort e | .retry e => {.close x e}
    | _ => ∅
  | _ => ∅

theorem atomCls_finite (x : Ag) (b : PAtom Ag Atom Vol A) : (atomCls x b).Finite := by
  cases b
  case recd μ => cases μ <;> simp only [atomCls] <;> exact Set.toFinite _
  all_goals simp only [atomCls]; exact Set.toFinite _

/-- "At each step the agent goal puts up finitely many own acts." -/
theorem CRun.up_finite [Finite Ag] (wf : S.WF) (hS : S.Finitary) (r : CRun P) (n : ℕ) (x : Ag) :
    {κ | r.IsUp n x κ}.Finite := by
  have hs := r.st_finite wf n x
  generalize hst : (r.state n x).st = s at hs
  let I : Set Vol := {i | .willing i ∈ s} ∪ {i | ∃ e g, .busy e g (some i) ∈ s}
  have hI : I.Finite := by
    refine (hs.preimage (f := PAtom.willing) fun a _ b _ h => by injection h).union ?_
    refine ((hs.preimage (f := fun q : Att Ag × A × Vol => PAtom.busy q.1 q.2.1 (some q.2.2))
      (fun a _ b _ h => by simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))).image fun q => q.2.2).subset ?_
    rintro i ⟨e, g, h⟩; exact ⟨(e, g, i), h, rfl⟩
  have hG := hS x _ I (PLoc.app_finite hs) hI
  have hP : {g | ∃ k a, .asked k a g ∈ s}.Finite := by
    refine ((hs.preimage (f := fun q : ℕ × ℕ × A => PAtom.asked q.1 q.2.1 q.2.2) (fun a _ b _ h => by
      injection h with h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3))).image fun q => q.2.2).subset ?_
    rintro g ⟨k, a, h⟩; exact ⟨(k, a, g), h, rfl⟩
  refine ((((hs.biUnion fun b _ => atomCls_finite x b).union
    (hG.image (Cls.ask x))).union (Set.finite_range (Cls.meet x))).image Sum.inl |>.union (hP.image Sum.inr)).subset ?_
  rintro κ ⟨l, ⟨hl, -⟩, hc⟩
  cases hl with
  | meet => cases hc; exact .inl ⟨_, .inr ⟨_, rfl⟩, rfl⟩
  | @loc l D N hj hv hf =>
    rw [hst] at hf
    have A1 : ∀ b ∈ s, ∀ κ₀ ∈ atomCls x b, (Sum.inl κ₀ : OCls Ag Vol A) ∈ Sum.inl ''
        (((⋃ b ∈ s, atomCls x b) ∪ Cls.ask x '' {g | x ∈ S.initiators g ∧ S.cond g x s.app ∧
          (S.guards g ≠ ∅ → S.vol g ∈ I)}) ∪ Set.range (Cls.meet x)) ∪ Sum.inr '' {g | ∃ k a, .asked k a g ∈ s} :=
      fun b hb κ₀ h => .inl ⟨κ₀, .inl (.inl (Set.mem_biUnion hb h)), rfl⟩
    cases hf <;> simp only [PLabel.ocls, PLabel.cls, Rule.cls, Option.map_some, Option.some.injEq] at hc <;>
      subst hc
    case ask g k h1 h2 h3 h4 h5 =>
      refine .inl ⟨_, .inl (.inr ⟨g, ⟨?_, h3.1, fun hg => ?_⟩, rfl⟩), rfl⟩
      · rcases h1 with h1 | ⟨h1, rfl⟩
        · exact h1.2
        · exact wf.proposer g h1
      · rcases h1 with h1 | ⟨h1, -⟩
        · rcases h3.2 h1.1 with h | ⟨e, g', h⟩
          · exact .inl h
          · exact .inr ⟨e, g', h⟩
        · exact absurd h1 hg
    case willing | willingReq | willingAgain | withdraw => simp [Rule.vol] at hv
    case giveUp h _ => exact .inr ⟨_, ⟨_, _, h⟩, rfl⟩
    case voteYes h _ _ _ => refine A1 _ h _ ?_; split <;> simp [atomCls]
    all_goals first
      | exact A1 _ ‹PAtom.asked _ _ _ ∈ s› _ (by simp [atomCls])
      | exact A1 _ ‹PAtom.recd (.req _ _ _) ∈ s› _ (by simp [atomCls])
      | exact A1 _ ‹PAtom.recd (.att _ _) ∈ s› _ (by simp [atomCls])
      | exact A1 _ ‹PAtom.recd (.commit _ _) ∈ s› _ (by simp [atomCls])
      | exact A1 _ ‹PAtom.recd (.abort _) ∈ s› _ (by simp [atomCls])
      | exact A1 _ ‹PAtom.recd (.retry _) ∈ s› _ (by simp [atomCls])
      | exact A1 _ ‹PAtom.recd (.cancel _ _ _) ∈ s› _ (by simp [atomCls])
      | exact A1 _ ‹PAtom.again _ _ ∈ s› _ (by simp [atomCls])
      | exact A1 _ ‹PAtom.line _ _ _ ∈ s› _ (by simp [atomCls])
      | exact A1 _ ‹PAtom.recd _ ∈ s› _ (.inl rfl)

theorem Order.Rules.correct [Finite Ag] (wf : S.WF) (hS : S.Finitary) {r : CRun P} {σ : Order r} (h : σ.Rules) :
    σ.Correct := { h with finite := fun n x _ => r.up_finite wf hS n x }

end Grassroots.IVMAT
