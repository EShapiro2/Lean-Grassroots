/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Sections 3 and 4: runs of the protocol, its liveness
classes, correct runs with stopped agents, and what a run has done.
Source: EShapiro2/IVMAT, commit 59d396a, sections/cvgi.tex and sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.MessagesKept
import Grassroots.IVMAT.Safety

set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- `P` holds in every state of a suffix. -/
def Ev (P : ℕ → Prop) : Prop := ∃ N, ∀ n ≥ N, P n

theorem Ev.and {P Q : ℕ → Prop} (h : Ev P) (h' : Ev Q) : Ev fun n => P n ∧ Q n := by
  obtain ⟨N, h⟩ := h
  obtain ⟨N', h'⟩ := h'
  exact ⟨max N N', fun n hn => ⟨h n (le_trans (le_max_left _ _) hn),
    h' n (le_trans (le_max_right _ _) hn)⟩⟩

theorem Ev.mono {P Q : ℕ → Prop} (h : Ev P) (hq : ∀ n, P n → Q n) : Ev Q := by
  obtain ⟨N, h⟩ := h
  exact ⟨N, fun n hn => hq n (h n hn)⟩

theorem Ev.from {P : ℕ → Prop} (h : Ev P) (m : ℕ) : ∃ N ≥ m, ∀ n ≥ N, P n := by
  obtain ⟨N, h⟩ := h
  exact ⟨max N m, le_max_right _ _, fun n hn => h n (le_trans (le_max_left _ _) hn)⟩

theorem Ev.all {ι : Type} {s : Set ι} (hs : s.Finite) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ s, Ev (P i)) : Ev fun n => ∀ i ∈ s, P i n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ _ ih =>
    refine ((h a (by simp)).and (ih fun i hi => h i (by simp [hi]))).mono ?_
    rintro n ⟨h1, h2⟩ i (rfl | hi)
    · exact h1
    · exact h2 i hi

/-- The liveness classes of `M(𝒢)`, of Definition (Equivalent Acts): "Two acts of the same agent are equivalent if they
are: 1. both by Willing, or both by Withdraw, of the same volition; 2. by Ask, with the same term `g`; 3. by Consent, with
the same name `(p, k, a)`; 4. both by Line up, or both by Close, of the same attempt, or by Close of the same
cancellation; 5. by Vote, on the same attempt by another agent; or 6. each by Attempt, by Decide, by Cancel or by Vote on
an attempt by the agent itself, of the same request.  Each other act of `M(𝒢)` is equivalent to itself."  The classes of
items 2, 3 and 6 have the act `g` of the request, since a name has one act.
Difference: representation.  Decision 236. -/
inductive Cls (Ag Vol A : Type)
  | join (x : Ag)
  | meet (x y : Ag)
  | comm (x : Ag) (μ : Msg Ag A) (y : Ag)
  | willing (x : Ag) (i : Vol)
  | withdraw (x : Ag) (i : Vol)
  | ask (x : Ag) (g : A)
  | consent (x : Ag) (e : Att Ag) (g : A)
  | lineUp (x : Ag) (e : Att Ag)
  | close (x : Ag) (e : Att Ag)
  | closeCancel (x p : Ag) (k : ℕ)
  | vote (x : Ag) (e : Att Ag)
  | request (x : Ag) (k : ℕ) (g : A)
  | clear (x : Ag) (μ : Msg Ag A)

/-- The act of a class of item 2 or of item 6. -/
def Cls.act : Cls Ag Vol A → Option A
  | .ask _ g | .request _ _ g => some g
  | _ => none

section
variable [LinearOrder Ag]

/-- The liveness class of a local act.  The giving up of a proposer is of none. -/
def Rule.cls (x : Ag) : Rule Ag Vol A → Option (Cls Ag Vol A)
  | .willing i => some (.willing x i)
  | .withdraw i => some (.withdraw x i)
  | .ask g => some (.ask x g)
  | .consent e g => some (.consent x e g)
  | .cancel k g => some (.request x k g)
  | .giveUp _ _ => none
  | .attempt k g => some (.request x k g)
  | .lineUp e => some (.lineUp x e)
  | .voteYes e g => some (if e.by_ = x then .request x e.num g else .vote x e)
  | .voteNo e => some (.vote x e)
  | .commit e g => some (.request x e.num g)
  | .abort e g => some (.request x e.num g)
  | .closeCommit e _ => some (.close x e)
  | .closeAbort e => some (.close x e)
  | .closeRetry e => some (.close x e)
  | .closeCancel p k => some (.closeCancel x p k)
  | .clear μ => some (.clear x μ)

/-- The liveness class of a transition by Act; Will and Unwill are of no liveness class. -/
def PLabel.cls (S : Sys Ag Atom Vol A) : PLabel Ag Vol A → Option (Cls Ag Vol A)
  | .will _ _ => none
  | .unwill _ _ => none
  | .join x => some (.join x)
  | .meet x y => some (.meet x y)
  | .create g => some (.willing (S.starter g) (S.vol g))
  | .communicate x μ y => some (.comm x μ y)
  | .loc x l => l.cls x

/-- The transitions by which an agent gives up the act `g`: by Cancel with no test. -/
def GivesUp (g : A) : PLabel Ag Vol A → Prop
  | .loc _ (.giveUp _ g') => g' = g
  | _ => False

/-- "A transition of `M(𝒢)` over `P` by Will or by Unwill of `(x, i)` is of the agent `x`, and a
transition by Act is of each participant of its act." -/
def PLabel.agents (S : Sys Ag Atom Vol A) : PLabel Ag Vol A → Set Ag
  | .will x _ => {x}
  | .unwill x _ => {x}
  | .join x => {x}
  | .meet x y => {x, y}
  | .create g => insert (S.starter g) (S.created g)
  | .communicate x _ y => {x, y}
  | .loc x _ => {x}

end

section Runs
variable [LinearOrder Ag] (S : Sys Ag Atom Vol A)

/-- A run of `M(𝒢)` over `P`; a finite run repeats its last state, with no label. -/
structure PRun where
  state : ℕ → PState Ag Atom Vol A
  label : ℕ → Option (PLabel Ag Vol A)
  init : state 0 = .initial
  step : ∀ n l, label n = some l → PStep S (state n) l (state (n + 1))
  stop : ∀ n, label n = none → state (n + 1) = state n ∧ label (n + 1) = none

/-- "The transitions that take equivalent acts are a liveness class."  "A transition by which an agent gives up an act is
of no liveness class" (Section 10). -/
abbrev InCls (κ : Cls Ag Vol A) (l : PLabel Ag Vol A) : Prop := l.cls S = some κ

/-- A transition of a liveness class gives up no act. -/
theorem InCls.keeps {κ : Cls Ag Vol A} {l : PLabel Ag Vol A} (h : InCls S κ l) (g : A) : ¬ GivesUp g l := by
  cases l with
  | loc x l => cases l <;> simp [GivesUp]; cases h
  | _ => exact id

/-- "A liveness class is enabled apart from `S` in a state if a transition of the class that is of
no agent of `S` may be taken in it."  The set `S` of the paper is here `T`. -/
def EnabledApart (T : Set Ag) (κ : Cls Ag Vol A) (s : PState Ag Atom Vol A) : Prop :=
  ∃ l s', InCls S κ l ∧ PStep S s l s' ∧ ∀ x ∈ l.agents S, x ∉ T

variable {S}

/-- The local state of an agent in a state of a run. -/
abbrev PRun.at (r : PRun S) (n : ℕ) (x : Ag) : PLoc Ag Atom Vol A := (r.state n).conf x

/-- "A run is correct if it has no suffix in every state of which some liveness class is enabled and in which no
transition of that class is taken."  A run here is of `M⁺(𝒢)`, and one of `M(𝒢)` is a run in which no act is given up.
Difference: representation.  Decision 241. -/
structure PRun.Correct (r : PRun S) : Prop where
  none : ∀ n l, r.label n = some l → ∀ g, ¬ GivesUp g l
  fair : ∀ κ N, (∀ n ≥ N, EnabledApart S ∅ κ (r.state n)) → ∃ n ≥ N, ∃ l, r.label n = some l ∧ InCls S κ l

/-- What the proof of Lemma (Termination) uses of a run that is correct with `T` stopped: no class of Ask or of
Consent, which Section 9 needs, and not that each free act is given up finitely many times. -/
structure PRun.NearCorrect (r : PRun S) (T : Set Ag) : Prop where
  /-- "The agents of `S` stop in a run of `M⁺(𝒢)` over `P` if the run has a state after which none of its transitions is of
  an agent of `S`." -/
  stops : ∃ N, ∀ n ≥ N, ∀ l, r.label n = some l → ∀ x ∈ l.agents S, x ∉ T
  fair : ∀ κ N, (∀ x g, κ ≠ .ask x g) → (∀ x e g, κ ≠ .consent x e g) → (∀ n ≥ N, EnabledApart S T κ (r.state n)) →
    (∀ n ≥ N, ∀ l, r.label n = some l → ¬ InCls S κ l) → ∃ g, κ.act = some g ∧ ∃ v ∈ S.voters g, v ∈ T
  /-- "each attempt of an act with a voter in `S`, by an agent that is not in `S`, ends" -/
  ends : ∀ e g, e.by_ ∉ T → (∃ v ∈ S.voters g, v ∈ T) → ∀ n y, .sent e y ∈ r.at n e.by_ →
    .asked e.num e.try_ g ∈ r.at n e.by_ → ∃ m ≥ n, ∀ z, .sent e z ∉ r.at m e.by_

/-- Each liveness class of no act, or of the act `g`, has what a correct run has: what the proof of Proposition
(Liveness with Stopped Agents) uses for `g`. -/
def PRun.CorrectOn (r : PRun S) (T : Set Ag) (g : A) : Prop :=
  ∀ κ N, (∀ g', κ.act = some g' → g' = g) → (∀ x e g', κ = .consent x e g' → g' = g) →
    (∀ n ≥ N, EnabledApart S T κ (r.state n)) →
    (∀ n ≥ N, ∀ l, r.label n = some l → ¬ InCls S κ l) → ∃ g, κ.act = some g ∧ ∃ v ∈ S.voters g, v ∈ T

theorem PRun.reach (r : PRun S) (n : ℕ) : PReach S (r.state n) := by
  induction n with
  | zero => rw [r.init]; exact .init
  | succ n ih =>
    cases h : r.label n with
    | none => rw [(r.stop n h).1]; exact ih
    | some l => exact .step ih (r.step n l h)

/-- What stays until a transition of a liveness class, and enables the class, leads to a
transition of the class. -/
theorem PRun.leads_of {r : PRun S} {T : Set Ag} (κ : Cls Ag Vol A)
    (hr : ∀ N, (∀ n ≥ N, EnabledApart S T κ (r.state n)) →
      ¬ ∀ n ≥ N, ∀ l, r.label n = some l → ¬ InCls S κ l)
    (P : ℕ → Prop) {n : ℕ} (h0 : P n)
    (hst : ∀ m ≥ n, P m → (∀ l, r.label m = some l → ¬ InCls S κ l) → P (m + 1))
    (hen : ∀ m ≥ n, P m → EnabledApart S T κ (r.state m)) :
    ∃ m ≥ n, P m ∧ ∃ l, r.label m = some l ∧ l.cls S = some κ := by
  by_contra hno
  push Not at hno
  have hP : ∀ m ≥ n, P m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h0
    | succ m hm ih => exact hst m hm ih (fun l hl => hno m hm ih l hl)
  exact hr n (fun m hm => hen m hm (hP m hm)) fun m hm l hl => hno m hm (hP m hm) l hl

theorem PRun.NearCorrect.leads {r : PRun S} {T : Set Ag} (hr : r.NearCorrect T) (κ : Cls Ag Vol A)
    (P : ℕ → Prop) {n : ℕ} (h0 : P n)
    (hst : ∀ m ≥ n, P m → (∀ l, r.label m = some l → ¬ InCls S κ l) → P (m + 1))
    (hen : ∀ m ≥ n, P m → EnabledApart S T κ (r.state m))
    (hκ : (∀ x g, κ ≠ .ask x g) ∧ ∀ x e g, κ ≠ .consent x e g := by simp)
    (ha : ∀ g, κ.act = some g → ∀ v ∈ S.voters g, v ∉ T := by simp [Cls.act]) :
    ∃ m ≥ n, P m ∧ ∃ l, r.label m = some l ∧ l.cls S = some κ :=
  r.leads_of κ (fun N h1 h2 => by
    obtain ⟨g, h3, v, h4, h5⟩ := hr.fair κ N hκ.1 hκ.2 h1 h2
    exact ha g h3 v h4 h5) P h0 hst hen

theorem PRun.CorrectOn.leads {r : PRun S} {T : Set Ag} {g₀ : A} (hr : r.CorrectOn T g₀) (κ : Cls Ag Vol A)
    (P : ℕ → Prop) {n : ℕ} (h0 : P n)
    (hst : ∀ m ≥ n, P m → (∀ l, r.label m = some l → ¬ InCls S κ l) → P (m + 1))
    (hen : ∀ m ≥ n, P m → EnabledApart S T κ (r.state m))
    (ha : ∀ g, κ.act = some g → ∀ v ∈ S.voters g, v ∉ T := by simp [Cls.act])
    (hκ : ∀ g', κ.act = some g' → g' = g₀ := by simp [Cls.act])
    (hκ' : ∀ x e g', κ = .consent x e g' → g' = g₀ := by intro _ _ _ h; cases h <;> rfl) :
    ∃ m ≥ n, P m ∧ ∃ l, r.label m = some l ∧ l.cls S = some κ :=
  r.leads_of κ (fun N h1 h2 => by
    obtain ⟨g, h3, v, h4, h5⟩ := hr κ N hκ hκ' h1 h2
    exact ha g h3 v h4 h5) P h0 hst hen

/-! ## What a transition removes and adds -/

theorem PStep.lost {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (hs : PStep S s l s') {x : Ag}
    {b : PAtom Ag Atom Vol A} (h : b ∈ s.conf x) (h' : b ∉ s'.conf x) :
    (∃ μ y, l = .communicate x μ y ∧ b = .send μ y) ∨
      ∃ l' D N, l = .loc x l' ∧ Fires S x (s.conf x) l' D N ∧ b ∈ D := by
  cases hs with
  | will => exact absurd h h'
  | unwill => exact absurd h h'
  | join => simp only [Function.update_apply] at h'; split at h' <;> simp_all
  | meet => simp only [Function.update_apply] at h'; split at h' <;> simp_all
  | create => simp_all
  | communicate hxy => simp only [mem_comm hxy] at h'; left; grind
  | loc _ hf => simp only [mem_upd] at h'; right; grind

theorem PStep.gained {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (hs : PStep S s l s')
    {x : Ag} {b : PAtom Ag Atom Vol A} (h : b ∉ s.conf x) (h' : b ∈ s'.conf x) (hb : ¬ b.Other) :
    (∃ μ y, l = .communicate y μ x ∧ b = .recd μ ∧ .send μ x ∈ s.conf y) ∨
      ∃ l' D N, l = .loc x l' ∧ Fires S x (s.conf x) l' D N ∧ b ∈ N := by
  cases hs with
  | will => exact absurd h' h
  | unwill => exact absurd h' h
  | join =>
    simp only [Function.update_apply] at h'
    split at h' <;> cases b <;> simp_all [PAtom.Other]
  | meet =>
    simp only [Function.update_apply] at h'
    split at h' <;> cases b <;> simp_all [PAtom.Other]
  | create => cases b <;> simp_all [PAtom.Other]
  | communicate hxy _ _ hm => simp only [mem_comm hxy] at h'; left; grind
  | loc _ hf => simp only [mem_upd] at h'; right; grind

theorem PRun.lost (r : PRun S) {n : ℕ} {x : Ag} {b : PAtom Ag Atom Vol A} (h : b ∈ r.at n x)
    (h' : b ∉ r.at (n + 1) x) :
    (∃ μ y, r.label n = some (.communicate x μ y) ∧ b = .send μ y) ∨
      ∃ l D N, r.label n = some (.loc x l) ∧ Fires S x (r.at n x) l D N ∧ b ∈ D := by
  cases hl : r.label n with
  | none => rw [PRun.at, (r.stop n hl).1] at h'; exact absurd h h'
  | some l => simpa using (r.step n l hl).lost h h'

theorem PRun.gained (r : PRun S) {n : ℕ} {x : Ag} {b : PAtom Ag Atom Vol A} (h : b ∉ r.at n x)
    (h' : b ∈ r.at (n + 1) x) (hb : ¬ b.Other) :
    (∃ μ y, r.label n = some (.communicate y μ x) ∧ b = .recd μ ∧ .send μ x ∈ r.at n y) ∨
      ∃ l D N, r.label n = some (.loc x l) ∧ Fires S x (r.at n x) l D N ∧ b ∈ N := by
  cases hl : r.label n with
  | none => rw [PRun.at, (r.stop n hl).1] at h'; exact absurd h' h
  | some l => simpa using (r.step n l hl).gained h h' hb

/-! ## What the run has done -/

/-- The attempts, the attempts that were committed and those that were aborted or cancelled, after a transition from
`c` to `c'`. -/
def Hist.after (H : Hist Ag A) (c c' : PConf Ag Atom Vol A) : Option (PLabel Ag Vol A) → Hist Ag A
  | some (.loc x (.attempt k g)) =>
      { H with atts := H.atts ∪ {q | q.1.by_ = x ∧ q.1.num = k ∧ q.2 = g ∧ .asked k q.1.try_ g ∈ c' x} }
  | some (.loc x l) => H.next x (c x) ∅ l
  | _ => H

def PRun.hist (r : PRun S) : ℕ → Hist Ag A
  | 0 => ⟨∅, ∅, ∅⟩
  | n + 1 => (r.hist n).after (r.state n).conf (r.state (n + 1)).conf (r.label n)

theorem Hist.after_loc {c : PConf Ag Atom Vol A} {H : Hist Ag A} (h : Inv S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N) :
    H.after c (Function.update c x ((c x \ D) ∪ N)) (some (.loc x l)) = H.next x (c x) N l := by
  cases l <;> try rfl
  have au := h.asked_unique x
  have so := h.sent_ok x
  cases hf with
  | @attempt g k y h1 =>
    simp only [Hist.after, Hist.next, mem_upd, Hist.mk.injEq, and_true]
    ext ⟨⟨p, k', a⟩, g'⟩
    simp [sendTo]
    grind
  | @attemptNext g k a y z h1 =>
    simp only [Hist.after, Hist.next, mem_upd, Hist.mk.injEq, and_true]
    ext ⟨⟨p, k', a'⟩, g'⟩
    simp [sendTo]
    grind
  | @attemptOn g k a y z h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨-, ⟨g₁, h8, h9, -⟩, -⟩ := so _ _ h4
    obtain rfl := (au _ _ _ _ _ h8 h1).2
    simp only [Hist.after, Hist.next, mem_upd, Hist.mk.injEq, and_true]
    ext ⟨⟨p, k', a'⟩, g'⟩
    simp [sendTo]
    grind

theorem PRun.facts (wf : S.WF) (r : PRun S) (n : ℕ) :
    Inv S (r.state n).conf (r.hist n) ∧ Msgs S (r.state n).conf (r.hist n) := by
  induction n with
  | zero => rw [r.init]; exact ⟨Inv.initial, Msgs.initial⟩
  | succ n ih =>
    obtain ⟨h, K⟩ := ih
    show Inv S _ ((r.hist n).after _ _ (r.label n)) ∧ Msgs S _ ((r.hist n).after _ _ (r.label n))
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ⟨h, K⟩
    | some l =>
      have hs := r.step n l hl
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hs with
      | will => exact ⟨h, K⟩
      | unwill => exact ⟨h, K⟩
      | join =>
        refine ⟨h.other ?_, K.other ?_⟩ <;>
        · intro y b hb
          simp only [Function.update_apply]
          split
          · subst_vars; cases b <;> simp_all [PAtom.Other]
          · rfl
      | meet =>
        refine ⟨h.other ?_, K.other ?_⟩ <;>
        · intro y b hb
          simp only [Function.update_apply]
          split
          · subst_vars; cases b <;> simp_all [PAtom.Other]
          · rfl
      | create =>
        refine ⟨h.other ?_, K.other ?_⟩ <;>
        · intro y b hb
          cases b <;> simp_all [PAtom.Other]
      | communicate hxy _ _ hm => exact ⟨h.communicate hxy hm, K.communicate h hxy hm⟩
      | loc _ hf =>
        rw [Hist.after_loc h hf]
        exact ⟨h.loc wf hf, K.loc wf h hf⟩

theorem PRun.hist_mono (r : PRun S) {m n : ℕ} (h : m ≤ n) :
    (r.hist m).atts ⊆ (r.hist n).atts ∧ (r.hist m).com ⊆ (r.hist n).com ∧
      (r.hist m).abt ⊆ (r.hist n).abt := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨subset_rfl, subset_rfl, subset_rfl⟩
  | succ n _ ih =>
    have : (r.hist n).atts ⊆ (r.hist (n + 1)).atts ∧ (r.hist n).com ⊆ (r.hist (n + 1)).com ∧
        (r.hist n).abt ⊆ (r.hist (n + 1)).abt := by
      simp only [PRun.hist, Hist.after]
      split
      · simp
      · simp only [Hist.next]; split <;> simp
      · simp
    exact ⟨ih.1.trans this.1, ih.2.1.trans this.2.1, ih.2.2.trans this.2.2⟩

/-! ## A run over time -/

/-- What is there stays, or is removed by a transition. -/
theorem PRun.stays_or_lost (r : PRun S) {x : Ag} {b : PAtom Ag Atom Vol A} {m : ℕ}
    (h : b ∈ r.at m x) : ∀ m' ≥ m, b ∈ r.at m' x ∨
      ∃ j, m ≤ j ∧ j < m' ∧ b ∈ r.at j x ∧ b ∉ r.at (j + 1) x := by
  intro m' hm'
  induction m', hm' using Nat.le_induction with
  | base => exact .inl h
  | succ m' hm' ih =>
    rcases ih with ih | ⟨j, h1, h2, h3⟩
    · by_cases h4 : b ∈ r.at (m' + 1) x
      · exact .inl h4
      · exact .inr ⟨m', hm', by omega, ih, h4⟩
    · exact .inr ⟨j, h1, by omega, h3⟩

theorem PRun.at_loc (r : PRun S) {n : ℕ} {x : Ag} {l : Rule Ag Vol A}
    (hl : r.label n = some (.loc x l)) : ∃ D N, Fires S x (r.at n x) l D N ∧
      (r.state (n + 1)).conf = Function.update (r.state n).conf x ((r.at n x \ D) ∪ N) ∧
      ∀ v, l.vol x = some v → (x, v) ∈ (r.state n).wills := by
  have hs := r.step n _ hl
  simp only [PRun.at]
  generalize r.state n = s at *
  generalize r.state (n + 1) = s' at *
  cases hs with
  | loc _ hf hv => exact ⟨_, _, hf, rfl, hv⟩

theorem PRun.enabled_loc (r : PRun S) {T : Set Ag} {n : ℕ} {x : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hx : x ∉ T) (hj : .joined ∈ r.at n x)
    (hf : Fires S x (r.at n x) l D N) (hv : l.vol x = none) {κ : Cls Ag Vol A} (hκ : l.cls x = some κ) :
    EnabledApart S T κ (r.state n) :=
  ⟨.loc x l, _, hκ, PStep.loc (c := (r.state n).conf) (w := (r.state n).wills) hj hf
    (by simp [hv]), by rintro z rfl; exact hx⟩

end Runs

end Grassroots.IVMAT
