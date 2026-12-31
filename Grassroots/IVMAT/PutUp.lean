/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct), of the proof of Lemma (Own Acts): "At each step the agent goal puts up finitely many own
acts."
Source: EShapiro2/IVMAT, commit 48e5add, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.OwnActs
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
  cases h
  case commit => exact key _ _ (ha _) (by rintro b ⟨y, -, -, rfl⟩; trivial)
  case attempt => exact key _ _ (Set.toFinite _) (by rintro b ⟨y, -, -, rfl⟩; trivial)
  case abortNo => exact key _ _ (Set.toFinite _) (by rintro b ⟨y, -, -, rfl⟩; trivial)
  case abortUnwilling => exact key _ _ (Set.toFinite _) (by rintro b ⟨y, -, -, rfl⟩; trivial)
  case abortWithdrawal =>
    refine Set.finite_empty.subset ?_
    rintro b ⟨⟨y, -, -, rfl⟩, h⟩; exact h trivial
  case giveUp =>
    refine Set.finite_empty.subset ?_
    rintro b ⟨⟨y, -, -, rfl⟩, h⟩; exact h trivial
  case abortWound =>
    refine Set.finite_empty.subset ?_
    rintro b ⟨⟨y, -, -, rfl⟩, h⟩; exact h trivial
  case wound => exact key _ _ (Set.toFinite _) (by rintro b ⟨-, rfl⟩; trivial)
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
  | .prop k _ _ => {.proposal x k}
  | .busy r => {.wound x r}
  | .refused _ r _ => {.retract x r}
  | .declined _ r _ => {.retract x r}
  | .recd μ => {.clear x μ} ∪ match μ with
    | .att r _ => {.vote x r}
    | .no r _ _ => {.retract x r}
    | .commit r _ => {.close x r}
    | .abort r => {.close x r}
    | _ => ∅
  | _ => ∅

theorem atomCls_finite (x : Ag) (b : PAtom Ag Atom Vol A) : (atomCls x b).Finite := by
  cases b
  case recd μ => cases μ <;> simp only [atomCls] <;> exact Set.toFinite _
  all_goals simp only [atomCls]; exact Set.toFinite _

/-- The classes of Decide, for the attempt that `x` is busy with. -/
def busyCls (x : Ag) : PAtom Ag Atom Vol A → Set (Cls Ag Vol A)
  | .busy r => {.decide x r}
  | _ => ∅

theorem busyCls_finite (x : Ag) (b : PAtom Ag Atom Vol A) : (busyCls x b).Finite := by
  cases b <;> simp only [busyCls] <;> exact Set.toFinite _

/-- "At each step the agent goal puts up finitely many own acts." -/
theorem CRun.up_finite [Finite Ag] (wf : S.WF) (hS : S.Finitary) (r : CRun P) (n : ℕ) (x : Ag) :
    {κ | r.IsUp n x κ}.Finite := by
  have hs := r.st_finite wf n x
  generalize hst : (r.state n x).st = s at hs
  let I : Set Vol := {i | .willing i ∈ s} ∪ {i | ∃ r' g', .recd (.att r' g') ∈ s ∧ S.vol g' = i}
  have hI : I.Finite := by
    refine (hs.preimage (f := PAtom.willing) fun a _ b _ h => by injection h).union ?_
    refine ((hs.preimage (f := fun q : Att Ag × A => PAtom.recd (.att q.1 q.2))
      (fun a _ b _ h => by
        injection h with h; injection h with h1 h2; exact Prod.ext h1 h2)).image fun q => S.vol q.2).subset ?_
    rintro i ⟨r', g', h, rfl⟩; exact ⟨(r', g'), h, rfl⟩
  let G : Set A := {g | x ∈ S.initiators g ∧ S.condInit g x s.app ∧ (S.guards g ≠ ∅ → S.vol g ∈ I)} ∪
    {g | ∃ r', .heard r' g ∈ s}
  have hG : G.Finite := by
    refine (hS x _ I (PLoc.app_finite hs) hI).union ?_
    refine ((hs.preimage (f := fun q : Att Ag × A => PAtom.heard q.1 q.2)
      (fun a _ b _ h => by injection h with h1 h2; exact Prod.ext h1 h2)).image fun q => q.2).subset ?_
    rintro g ⟨r', h⟩; exact ⟨(r', g), h, rfl⟩
  have hP : {g | ∃ k a, .prop k a g ∈ s}.Finite := by
    refine ((hs.preimage (f := fun q : ℕ × ℕ × A => PAtom.prop q.1 q.2.1 q.2.2) (fun a _ b _ h => by
      injection h with h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3))).image fun q => q.2.2).subset ?_
    rintro g ⟨k, a, h⟩; exact ⟨(k, a, g), h, rfl⟩
  refine (((((hs.biUnion fun b _ => atomCls_finite x b).union (hs.biUnion fun b _ => busyCls_finite x b)).union
    (hG.image (Cls.propose x))).union (Set.finite_range (Cls.meet x))).image Sum.inl |>.union (hP.image Sum.inr)).subset ?_
  rintro κ ⟨l, ⟨hl, -, -⟩, hc⟩
  cases hl with
  | meet => cases hc; exact .inl ⟨_, .inr ⟨_, rfl⟩, rfl⟩
  | @loc l D N hj hv hf =>
    rw [hst] at hf
    by_cases hgu : ∃ g, l.GivesUp g
    · obtain ⟨g, hgu⟩ := hgu
      cases l <;> simp only [Rule.GivesUp] at hgu <;> subst hgu <;> cases hc <;> cases hf <;>
        exact .inr ⟨_, ⟨_, _, ‹PAtom.prop _ _ _ ∈ s›⟩, rfl⟩
    obtain ⟨κ₀, hκ, rfl⟩ : ∃ κ₀, l.cls x = some κ₀ ∧ κ = .inl κ₀ := by
      cases l <;> first | (cases hc; exact ⟨_, rfl, rfl⟩) | exact absurd ⟨_, rfl⟩ hgu
    refine .inl ⟨κ₀, .inl ?_, rfl⟩
    have A1 : ∀ b ∈ s, κ₀ ∈ atomCls x b → κ₀ ∈ ⋃ b ∈ s, atomCls x b :=
      fun b hb h => Set.mem_biUnion hb h
    have A2 : ∀ b ∈ s, κ₀ ∈ busyCls x b → κ₀ ∈ ⋃ b ∈ s, busyCls x b :=
      fun b hb h => Set.mem_biUnion hb h
    cases hf <;> simp only [Rule.cls, Option.some.injEq, reduceCtorEq] at hκ <;> subst hκ
    case propose g k h1 h2 h3 h4 h4c h5 h6 h7 =>
      refine .inr ⟨g, ?_, rfl⟩
      rcases h4 with ⟨h4, h4'⟩ | ⟨-, h4⟩
      · refine .inl ⟨h4, h4', fun hg => ?_⟩
        have hx : x ∈ S.guards g := h1.elim id fun h => absurd h.1 hg
        rcases h3 hx with h | ⟨r', g', -, h, -, h'⟩
        · exact .inl h
        · exact .inr ⟨r', g', h, h'⟩
      · exact .inr h4
    case willing | willingAtt | willingHeard | willingAgain | withdraw => simp [Rule.vol] at hv
    case attempt h _ _ _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case voteYes h _ _ _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case voteNo h _ _ _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case voteUnwilling h _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case commit h _ _ _ _ => exact .inl (.inr (A2 _ h (by simp [Rule.cls, busyCls])))
    case abortNo h _ _ => exact .inl (.inr (A2 _ h (by simp [Rule.cls, busyCls])))
    case abortUnwilling h _ _ => exact .inl (.inr (A2 _ h (by simp [Rule.cls, busyCls])))
    case abortWithdrawal h _ _ => exact .inl (.inr (A2 _ h (by simp [Rule.cls, busyCls])))
    case abortWound h _ _ _ _ _ _ => exact .inl (.inr (A2 _ h (by simp [Rule.cls, busyCls])))
    case closeVoter h _ _ _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case closeRecipient h => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case closeAbort h _ _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case closeAbortFree h _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case closeAbortVoted h _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case wound h _ _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case dropUnwilling h _ _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case dropNo h _ _ _ _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case retract h _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case retracted h => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case retractOwn h _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case retractDecline h _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))
    case clear h _ => exact .inl (.inl (A1 _ h (by simp [Rule.cls, atomCls])))

theorem Order.Rules.correct [Finite Ag] (wf : S.WF) (hS : S.Finitary) {r : CRun P} {σ : Order r} (h : σ.Rules) :
    σ.Correct := { h with finite := fun n x _ => r.up_finite wf hS n x }

end Grassroots.IVMAT
