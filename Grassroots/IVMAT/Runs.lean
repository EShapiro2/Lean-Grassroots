/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Sections 3 and 4: runs of the
protocol, its liveness classes, correct runs with stopped agents, and what a run has done.
Source: EShapiro2/IVMAT, commit 48e5add, sections/cvgi.tex and sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Messages
import Grassroots.IVMAT.Safety

set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- The liveness classes of `𝒢^P`: "The transitions that take equivalent acts, other than those that
give up an act, are a liveness class" (Definition Runs of the Protocol). -/
inductive Cls (Ag Vol A : Type)
  | join (x : Ag)
  | meet (x y : Ag)
  | comm (x : Ag) (μ : Msg Ag A) (y : Ag)
  | willing (x : Ag) (i : Vol)
  | withdraw (x : Ag) (i : Vol)
  | propose (x : Ag) (g : A)
  | proposal (x : Ag) (k : ℕ)
  | vote (x : Ag) (r : Att Ag)
  | decide (x : Ag) (r : Att Ag)
  | close (x : Ag) (r : Att Ag)
  | wound (x : Ag) (r : Att Ag)
  | retract (x : Ag) (r : Att Ag)
  | clear (x : Ag) (μ : Msg Ag A)

/-- "The transitions that take equivalent acts, other than those that give up an act, are a liveness class". -/
def Rule.cls (x : Ag) : Rule Ag Vol A → Option (Cls Ag Vol A)
  | .willing i => some (.willing x i)
  | .withdraw i => some (.withdraw x i)
  | .propose g => some (.propose x g)
  | .attempt k => some (.proposal x k)
  | .drop k => some (.proposal x k)
  | .voteYes r => some (.vote x r)
  | .voteNo r => some (.vote x r)
  | .voteUnwilling r => some (.vote x r)
  | .commit r _ => some (.decide x r)
  | .abort r _ => some (.decide x r)
  | .giveUp _ _ => none
  | .dropGiveUp _ _ => none
  | .closeCommit r _ => some (.close x r)
  | .closeAbort r => some (.close x r)
  | .wound r => some (.wound x r)
  | .retract r => some (.retract x r)
  | .clear μ => some (.clear x μ)

/-- The transitions that give up the act `g`: Decide and Drop, the giving up. -/
def Rule.GivesUp (g : A) : Rule Ag Vol A → Prop
  | .giveUp _ g' => g' = g
  | .dropGiveUp _ g' => g' = g
  | _ => False

/-- The liveness class of a transition by Act; Will and Unwill are of no liveness class. -/
def PLabel.cls (S : Sys Ag Atom Vol A) : PLabel Ag Vol A → Option (Cls Ag Vol A)
  | .will _ _ => none
  | .unwill _ _ => none
  | .join x => some (.join x)
  | .meet x y => some (.meet x y)
  | .create g => some (.willing (S.starter g) (S.vol g))
  | .communicate x μ y => some (.comm x μ y)
  | .loc x l => l.cls x

/-- "A transition of `𝒢^P` over `P` by Will or by Unwill of `(x, i)` is of the agent `x`, and a
transition by Act is of each participant of its act." -/
def PLabel.agents (S : Sys Ag Atom Vol A) : PLabel Ag Vol A → Set Ag
  | .will x _ => {x}
  | .unwill x _ => {x}
  | .join x => {x}
  | .meet x y => {x, y}
  | .create g => insert (S.starter g) (S.created g)
  | .communicate x _ y => {x, y}
  | .loc x _ => {x}

section Runs
variable [LinearOrder Ag] (S : Sys Ag Atom Vol A)

/-- A run of `𝒢^P` over `P`; a finite run repeats its last state, with no label. -/
structure PRun where
  state : ℕ → PState Ag Atom Vol A
  label : ℕ → Option (PLabel Ag Vol A)
  init : state 0 = .initial
  step : ∀ n l, label n = some l → PStep S (state n) l (state (n + 1))
  stop : ∀ n, label n = none → state (n + 1) = state n ∧ label (n + 1) = none

/-- "A liveness class is enabled apart from `S` in a state if a transition of the class that is of
no agent of `S` may be taken in it."  The set `S` of the paper is here `T`. -/
def EnabledApart (T : Set Ag) (κ : Cls Ag Vol A) (s : PState Ag Atom Vol A) : Prop :=
  ∃ l s', l.cls S = some κ ∧ PStep S s l s' ∧ ∀ x ∈ l.agents S, x ∉ T

variable {S}

/-- "correct with `S` stopped" (Definition Stops, Correct with Stopped Agents). -/
structure PRun.CorrectWith (r : PRun S) (T : Set Ag) : Prop where
  stops : ∃ N, ∀ n ≥ N, ∀ l, r.label n = some l → ∀ x ∈ l.agents S, x ∉ T
  /-- "it has no suffix in every state of which some liveness class, other than one of Propose of an act with a voter
  in `S`, is enabled apart from `S` and in which no transition of that class is taken" -/
  fair : ¬ ∃ κ N, (∀ x g, κ = .propose x g → ∀ v ∈ S.voters g, v ∉ T) ∧
    (∀ n ≥ N, EnabledApart S T κ (r.state n)) ∧ ∀ n ≥ N, ∀ l, r.label n = some l → l.cls S ≠ some κ
  /-- "each act with no voter in `S` is given up in it finitely many times" -/
  given : ∀ g, (∀ x ∈ S.voters g, x ∉ T) →
    ∃ N, ∀ n ≥ N, ∀ x l, r.label n = some (.loc x l) → ¬ l.GivesUp g
  /-- "each proposal of an act with no guard and with a voter in `S`, by an agent that is not in `S`, is removed" -/
  ends : ∀ p, p ∉ T → ∀ g, S.guards g = ∅ → (∃ v ∈ S.voters g, v ∈ T) → ∀ n k a,
    .prop k a g ∈ (r.state n).conf p → ∃ m ≥ n, ∀ a', .prop k a' g ∉ (r.state m).conf p

/-- What the proof of Lemma (Termination) uses of a run that is correct with `T` stopped: it "uses no class of
Propose" (Section 9). -/
structure PRun.NearCorrect (r : PRun S) (T : Set Ag) : Prop where
  stops : ∃ N, ∀ n ≥ N, ∀ l, r.label n = some l → ∀ x ∈ l.agents S, x ∉ T
  fair : ¬ ∃ κ N, (∀ x g, κ ≠ .propose x g) ∧ (∀ n ≥ N, EnabledApart S T κ (r.state n)) ∧
    ∀ n ≥ N, ∀ l, r.label n = some l → l.cls S ≠ some κ
  given : ∀ g, (∀ x ∈ S.voters g, x ∉ T) →
    ∃ N, ∀ n ≥ N, ∀ x l, r.label n = some (.loc x l) → ¬ l.GivesUp g

theorem PRun.CorrectWith.near {r : PRun S} {T : Set Ag} (h : r.CorrectWith T) : r.NearCorrect T :=
  ⟨h.stops, fun ⟨κ, N, h0, h1, h2⟩ => h.fair ⟨κ, N, fun x g e => (h0 x g e).elim, h1, h2⟩, h.given⟩

/-- The local state of an agent in a state of a run. -/
abbrev PRun.at (r : PRun S) (n : ℕ) (x : Ag) : PLoc Ag Atom Vol A := (r.state n).conf x

theorem PRun.reach (r : PRun S) (n : ℕ) : PReach S (r.state n) := by
  induction n with
  | zero => rw [r.init]; exact .init
  | succ n ih =>
    cases h : r.label n with
    | none => rw [(r.stop n h).1]; exact ih
    | some l => exact .step ih (r.step n l h)

/-- What stays until a transition of a liveness class, and enables the class, leads to a
transition of the class. -/
theorem PRun.NearCorrect.leads {r : PRun S} {T : Set Ag} (hr : r.NearCorrect T) (κ : Cls Ag Vol A)
    (P : ℕ → Prop) {n : ℕ} (h0 : P n)
    (hst : ∀ m ≥ n, P m → (∀ l, r.label m = some l → l.cls S ≠ some κ) → P (m + 1))
    (hen : ∀ m ≥ n, P m → EnabledApart S T κ (r.state m)) (hκ : ∀ x g, κ ≠ .propose x g := by simp) :
    ∃ m ≥ n, P m ∧ ∃ l, r.label m = some l ∧ l.cls S = some κ := by
  by_contra hno
  push Not at hno
  have hP : ∀ m ≥ n, P m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h0
    | succ m hm ih => exact hst m hm ih (fun l hl => hno m hm ih l hl)
  exact hr.fair ⟨κ, n, hκ, fun m hm => hen m hm (hP m hm), fun m hm l hl => hno m hm (hP m hm) l hl⟩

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

/-- The attempts, the attempts that were committed and those that were aborted, after a
transition to `c'`. -/
def Hist.after (H : Hist Ag A) (c' : PConf Ag Atom Vol A) : Option (PLabel Ag Vol A) → Hist Ag A
  | some (.loc x (.attempt _)) =>
      { H with atts := H.atts ∪ {q | q.1.by_ = x ∧ .recd (.att q.1 q.2) ∈ c' x} }
  | some (.loc _ (.commit r _)) => { H with com := insert r H.com }
  | some (.loc _ (.abort r _)) => { H with abt := insert r H.abt }
  | some (.loc _ (.giveUp r _)) => { H with abt := insert r H.abt }
  | _ => H

def PRun.hist (r : PRun S) : ℕ → Hist Ag A
  | 0 => ⟨∅, ∅, ∅⟩
  | n + 1 => (r.hist n).after (r.state (n + 1)).conf (r.label n)

theorem Hist.after_loc {c : PConf Ag Atom Vol A} {H : Hist Ag A} (h : Inv S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N) :
    H.after (Function.update c x ((c x \ D) ∪ N)) (some (.loc x l)) = H.next N l := by
  cases l <;> try rfl
  cases hf with
  | attempt =>
    simp only [Hist.after, Hist.next, mem_upd, Hist.mk.injEq, and_true]
    ext ⟨r, g⟩
    have := h.rec_att x r g
    simp
    grind

theorem PRun.facts (wf : S.WF) (r : PRun S) (n : ℕ) :
    Inv S (r.state n).conf (r.hist n) ∧ Msgs S (r.state n).conf (r.hist n) := by
  induction n with
  | zero => rw [r.init]; exact ⟨Inv.initial, Msgs.initial⟩
  | succ n ih =>
    obtain ⟨h, K⟩ := ih
    show Inv S _ ((r.hist n).after _ (r.label n)) ∧ Msgs S _ ((r.hist n).after _ (r.label n))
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
      split <;> simp
    exact ⟨ih.1.trans this.1, ih.2.1.trans this.2.1, ih.2.2.trans this.2.2⟩

end Runs

end Grassroots.IVMAT
