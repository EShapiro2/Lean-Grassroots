/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters):
Proposition (Completeness), item 1 of Theorem (Sufficient Voters), and Corollary (Strong
Consistency).
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Turns
import Grassroots.IVMAT.Induced
import Mathlib.Basic.Countable.Basic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

open Grassroots.Calculus (Closed once blockStart once_some once_closed blockStart_succ block_cover
  once_zero)

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A}

/-! ## The acts that a run takes -/

def SLabel.takes : SLabel Ag Vol A → List A
  | .act g => [g]
  | _ => []

/-- The act that the transition of number `k` of a sequence takes, if there is one. -/
def actAt (ρ : ℕ → Option (SState Ag Atom Vol)) (lab : ℕ → Option (SLabel Ag Vol A)) (k : ℕ) : List A :=
  match ρ (k + 1) with
  | none => []
  | some _ => ((lab k).map SLabel.takes).getD []

/-- The acts that the first `n` transitions of a sequence take, in their order. -/
def acts (ρ : ℕ → Option (SState Ag Atom Vol)) (lab : ℕ → Option (SLabel Ag Vol A)) (n : ℕ) : List A :=
  (List.range n).flatMap (actAt ρ lab)

/-- Two sequences take the same acts, in the same order: the acts of each finite part of one are the
first acts of a finite part of the other.
Difference: representation.  Decision 128. -/
def SameActs (ρ : ℕ → Option (SState Ag Atom Vol)) (lab : ℕ → Option (SLabel Ag Vol A))
    (ρ' : ℕ → Option (SState Ag Atom Vol)) (lab' : ℕ → Option (SLabel Ag Vol A)) : Prop :=
  (∀ n, ∃ m, acts ρ lab n <+: acts ρ' lab' m) ∧ ∀ m, ∃ n, acts ρ' lab' m <+: acts ρ lab n

variable [LinearOrder Ag] {Δ : Ag → Set Atom}

theorem PRun.takes_succ (r : PRun S) (n : ℕ) :
    r.takes (n + 1) = r.takes n ++ ((r.label n).map PLabel.takes).getD [] := by
  simp [PRun.takes, List.range_succ]

theorem takes_const (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hs : S.Suffice) (ha : Acts S) (r : PRun S)
    {m n : ℕ} (h : m ≤ n) (hc : ∀ j, m ≤ j → j ≤ n → sigma S (r.state j) = sigma S (r.state m)) :
    r.takes n = r.takes m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [r.takes_succ, ih fun j h1 h2 => hc j h1 (by omega)]
    cases hl : r.label n with
    | none => simp
    | some l =>
      cases l with
      | loc x l =>
        cases l with
        | commit r₁ g =>
          refine absurd ?_ (commit_changes wf hΔ hs ha (r.reach n) (r.step n _ hl))
          rw [hc (n + 1) (by omega) le_rfl, hc n hn (by omega)]
        | _ => simp [PLabel.takes]
      | _ => simp [PLabel.takes]

theorem InducedLabel.takes {c : PConf Ag Atom Vol A} {l : PLabel Ag Vol A} {l' : SLabel Ag Vol A}
    (h : InducedLabel S c l l') : l'.takes = l.takes := by
  cases h <;> rfl

/-- The acts of the sequence that a run induces are those of the run. -/
theorem induced_acts (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hs : S.Suffice) (ha : Acts S) (r : PRun S)
    (k m : ℕ) (h : blockStart (fun n => sigma S (r.state n)) k = some m) :
    acts (induced r) (inducedLab r) k = r.takes m := by
  induction k generalizing m with
  | zero => simp [blockStart] at h; subst h; rfl
  | succ k ih =>
    cases hk : blockStart (fun n => sigma S (r.state n)) k with
    | none => simp [blockStart, hk] at h
    | some m₀ =>
      obtain ⟨h1, h2, h3⟩ := blockStart_succ hk h
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have e1 : r.takes n = r.takes m₀ := takes_const wf hΔ hs ha r (by omega)
        fun j h4 h5 => h3 j h4 (by omega)
      rw [r.takes_succ, e1, ← ih m₀ hk]
      simp only [acts, List.range_succ, List.flatMap_append]
      congr 1
      have hsome : induced r (k + 1) = some (sigma S (r.state (n + 1))) := by
        simp [induced, once, h]
      have hsome' : induced r k = some (sigma S (r.state m₀)) := by
        simp [induced, once, hk]
      obtain ⟨l₀, hl₀, -⟩ := (induced_isRun wf hΔ hs r).step k _ _ hsome' hsome
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, actAt, hsome]
      rw [hl₀]
      simp only [inducedLab, h] at hl₀
      split at hl₀
      · rename_i hex
        obtain ⟨h5, h6, h7⟩ := hex.choose_spec.choose_spec
        rw [h5]
        simp only [Option.some.injEq] at hl₀
        simp only [Option.map_some, Option.getD_some]
        rw [← hl₀, h6.takes]
      · exact absurd hl₀ (by simp)

theorem induced_acts_ex (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hs : S.Suffice) (ha : Acts S) (r : PRun S) :
    (∀ k, ∃ n, acts (induced r) (inducedLab r) k = r.takes n) ∧
      ∀ n, ∃ k, r.takes n = acts (induced r) (inducedLab r) k := by
  constructor
  · intro k
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      cases hk : blockStart (fun n => sigma S (r.state n)) (k + 1) with
      | none =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨n, ?_⟩
        have : induced r (k + 1) = none := by simp [induced, once, hk]
        rw [← hn]; simp [acts, List.range_succ, actAt, this]
      | some m => exact ⟨m, induced_acts wf hΔ hs ha r _ m hk⟩
  · intro n
    obtain ⟨k, m, -, h1, h2, h3⟩ := block_cover (f := fun n => sigma S (r.state n)) (k₀ := 0) rfl n
      (Nat.zero_le n)
    refine ⟨k, ?_⟩
    rw [induced_acts wf hΔ hs ha r k m h1]
    exact takes_const wf hΔ hs ha r h2 h3

/-! ## The states of `ρ`, after its last state too -/

/-- "If `ρ` is finite, with last state `(c^n, W^n)`, let `(c^j, W^j)` be that state for each `j > n`." -/
def tot (ρ : ℕ → Option (SState Ag Atom Vol)) : ℕ → SState Ag Atom Vol
  | 0 => .initial
  | j + 1 => (ρ (j + 1)).getD (tot ρ j)

variable {ρ : ℕ → Option (SState Ag Atom Vol)} {lab : ℕ → Option (SLabel Ag Vol A)}

theorem tot_some (h : S.IsRun ρ lab) {j : ℕ} {s : SState Ag Atom Vol} (hs : ρ j = some s) :
    tot ρ j = s := by
  cases j with
  | zero => rw [h.init] at hs; exact Option.some.inj hs
  | succ j => simp [tot, hs]

theorem tot_step (h : S.IsRun ρ lab) (j : ℕ) :
    (ρ (j + 1) = none ∧ tot ρ (j + 1) = tot ρ j) ∨
      ρ j ≠ none ∧ ρ (j + 1) ≠ none ∧ ∃ l, lab j = some l ∧ S.Step (tot ρ j) l (tot ρ (j + 1)) := by
  cases h1 : ρ (j + 1) with
  | none => left; simp [tot, h1]
  | some s' =>
    right
    cases h0 : ρ j with
    | none => rw [h.closed j h0] at h1; exact absurd h1 (by simp)
    | some s =>
      obtain ⟨l, h2, h3⟩ := h.step j s s' h0 h1
      exact ⟨by simp, by simp, l, h2, by rw [tot_some h h0, tot_some h h1]; exact h3⟩

/-- What the proof needs of the states of runs of `𝒢`. -/
structure Known (S : Sys Ag Atom Vol A) (s : SState Ag Atom Vol) : Prop where
  wills : ∀ z ∈ s.wills, S.person z.1 ∨ S.operated z.1 ∧ (s.conf z.1).Nonempty
  undertook : ∀ x, ¬ S.person x → (s.conf x).Nonempty → ∃ a ∈ s.conf x, S.undertaking a
  reached : S.Reach s

theorem Known.step (wf : S.WF) (F : Firsts S) {s s' : SState Ag Atom Vol} {l : SLabel Ag Vol A}
    (h : Known S s) (hs : S.Step s l s') : Known S s' := by
  have hreach := h.reached.step hs
  cases hs with
  | will h1 h2 h3 =>
    refine ⟨?_, h.undertook, hreach⟩
    rintro z (rfl | hz)
    · exact h2
    · exact h.wills z hz
  | unwill h1 => exact ⟨fun z hz => h.wills z hz.1, h.undertook, hreach⟩
  | @act _ g hm =>
    have key : ∀ x, ¬ S.person x → (s.conf x).Nonempty →
        ∃ a ∈ S.produce s.conf g x, S.undertaking a := by
      intro x h1 h2
      obtain ⟨a, h3, h4⟩ := h.undertook x h1 h2
      exact ⟨a, .inl ⟨h3, fun hd => wf.permanent g x _ a hd h4⟩, h4⟩
    refine ⟨?_, ?_, hreach⟩
    · intro z hz
      by_cases hp : S.person z.1
      · exact .inl hp
      · obtain ⟨h1, h2⟩ := (h.wills z hz.1).resolve_left hp
        obtain ⟨a, h3, -⟩ := key z.1 hp h2
        exact .inr ⟨h1, a, h3⟩
    · intro x h1 h2
      by_cases h3 : (s.conf x).Nonempty
      · exact key x h1 h3
      · by_cases hx : x ∈ S.parts g
        · rcases F.part g x _ hx (hm.ready x hx) with h4 | h4 | ⟨a, h4, -⟩
          · obtain ⟨a, h5, h6⟩ := F.creates g x h4 (s.conf x); exact ⟨a, .inr h5, h6⟩
          · exact absurd ((h.wills _ (hm.willed x h4)).resolve_left h1).2 h3
          · exact absurd ⟨a, h4⟩ h3
        · simp only [Sys.produce, wf.add_parts g x _ hx, wf.del_parts g x _ hx] at h2
          simp at h2; exact absurd h2 h3

theorem Known.initial : Known S .initial :=
  ⟨fun _ h => absurd h id, fun _ _ h => absurd h Set.not_nonempty_empty, .init⟩

theorem Known.reach (wf : S.WF) (F : Firsts S) {s : SState Ag Atom Vol} (h : S.Reach s) : Known S s := by
  induction h with
  | init => exact .initial
  | step _ hs ih => exact ih.step wf F hs

theorem Known.willed {s : SState Ag Atom Vol} (h : Known S s) {g : A}
    (hw : ∀ y ∈ S.guards g, (y, S.vol g) ∈ s.wills) : Willed S s.conf g :=
  ⟨fun y hy => h.wills _ (hw y hy), h.undertook, _, h.reached⟩

theorem Known.tot (wf : S.WF) (F : Firsts S) (h : S.IsRun ρ lab) (j : ℕ) : Known S (tot ρ j) := by
  induction j with
  | zero => exact .initial
  | succ j ih =>
    rcases tot_step h j with ⟨-, h1⟩ | ⟨-, -, l, -, h1⟩
    · rw [h1]; exact ih
    · exact ih.step wf F h1

/-! ## The first stage: each person undertakes `M(𝒢)` -/

theorem stage_zero [Finite Ag] : ∃ L s, Exec S .initial L s ∧ Seg.takes L = [] ∧
    Stage S s (SState.initial (Vol := Vol) : SState Ag Atom Vol).conf := by
  set q : Set Ag → PConf Ag Atom Vol A := fun Y x => {b | x ∈ Y ∧ b = .joined} with hq
  have hd : Goes S ⟨q ∅, ∅⟩ [] ⟨q {x | S.person x}, ∅⟩ :=
    Goes.each (S := S) (s := fun Y => ⟨q Y, ∅⟩) {x | S.person x} (by
      intro Y y hy hyY
      have s1 : PStep S ⟨q Y, ∅⟩ (.will y (.join y)) ⟨q Y, insert (y, .join y) ∅⟩ :=
        .will .join (.inl hy) id
      have s2 := PStep.join (S := S) (c := q Y) (w := insert (y, .join y) ∅) hy (.inl rfl)
      have e : ({v ∈ (insert (y, .join y) ∅ : Set (Ag × PVol Ag Vol A)) | v.2 ≠ .join y} : Set _) = ∅ := by
        ext v; simp; rintro rfl; rfl
      rw [e] at s2
      have e2 : Function.update (q Y) y (insert .joined (q Y y)) = q (insert y Y) := by
        funext x
        by_cases hx : x = y
        · subst hx; ext b; simp [hq]
        · ext b; simp [hq, Function.update_apply, hx]
      rw [e2] at s2
      exact (Goes.one s1).trans (Goes.one s2))
  have e0 : (⟨q ∅, ∅⟩ : PState Ag Atom Vol A) = .initial := by
    simp only [PState.initial, hq]; congr 1; funext x; simp
  rw [e0] at hd
  obtain ⟨L, h1, h2⟩ := hd
  refine ⟨L, _, h1, h2, ⟨h1.reach .init, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x i ⟨-, h⟩; simp at h
  · intro l t hl hs
    cases hs with
    | communicate _ _ _ h => simp [hq] at h
    | loc _ hf =>
      cases hf <;> first | exact hl.2.elim | simp_all [hq]
    | _ => exact hl.elim
  · intro x; ext a; simp [hq, PLoc.app, SState.initial]
  · intro x hx; exact ⟨hx, rfl⟩
  · rintro x ⟨hx, -⟩; exact .inl hx

/-! ## One stage -/

/-- The liveness classes of Ask and of Consent of the act `g`. -/
def Cls.Of (κ : Cls Ag Vol A) (g : A) : Prop := (∃ x, κ = .ask x g) ∨ ∃ x e, κ = .consent x e g

/-- "First, `r` has the failing round of each act `g` with no guard that is not ready in `c^j` and whose number is at
most `j`." -/
theorem fails [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (ha : Acts S) (F : Firsts S) {s : PState Ag Atom Vol A}
    {c : Ag → Set Atom} (h : Stage S s c) (hc : ∀ x, ¬ S.person x → (c x).Nonempty → ∃ a ∈ c x, S.undertaking a)
    {V : Set A} (hV : V.Finite) :
    ∃ L t, Exec S s L t ∧ Seg.takes L = [] ∧ Stage S t c ∧ ∀ g ∈ V, S.guards g = ∅ →
      ¬ (S.firstTerm g ∧ S.AtVoters c g) → ∀ κ : Cls Ag Vol A, κ.Of g → Fair S κ s L := by
  induction V, hV using Set.Finite.induction_on with
  | empty => exact ⟨[], s, rfl, rfl, h, fun _ h => h.elim⟩
  | @insert g V _ _ ih =>
    obtain ⟨L, t, h1, h2, h3, h4⟩ := ih
    by_cases hg : S.guards g = ∅ ∧ ¬ (S.firstTerm g ∧ S.AtVoters c g)
    · obtain ⟨L', u, k1, k2, k3⟩ := free_round wf M hΔ hh ha F h3 hc hg.1
      obtain ⟨k4, k5, -⟩ := k2.resolve_right fun k => hg.2 ⟨k.2.1, k.2.2.1.atVoters wf hΔ⟩
      refine ⟨L ++ L', u, h1.append k1, by
        rw [Seg.takes, List.flatMap_append]; exact congrArg₂ (· ++ ·) h2 k4, k5, ?_⟩
      rintro g' (rfl | hg') h5 h6 κ h7
      · exact (k3 κ h7).right h1
      · exact (h4 g' hg' h5 h6 κ h7).left
    · refine ⟨L, t, h1, h2, h3, ?_⟩
      rintro g' (rfl | hg') h5 h6 κ h7
      · exact absurd ⟨h5, h6⟩ hg
      · exact h4 g' hg' h5 h6 κ h7

/-- From `u_j` to `u_{j+1}`. -/
theorem one_stage [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (ha : Acts S) (F : Firsts S) (h : S.IsRun ρ lab)
    (hf : ∀ j g, ρ (j + 1) ≠ none → lab j = some (.act g) → S.firstTerm g) {V : Set A} (hV : V.Finite)
    (j : ℕ) (s : PState Ag Atom Vol A) (hq : Stage S s (tot ρ j).conf) :
    ∃ L t, Exec S s L t ∧ Seg.takes L = actAt ρ lab j ∧ Stage S t (tot ρ (j + 1)).conf ∧
      ∀ g, S.guards g = ∅ → (g ∈ V ∧ ¬ (S.firstTerm g ∧ S.AtVoters (tot ρ j).conf g) ∨
        ρ (j + 1) ≠ none ∧ lab j = some (.act g)) → ∀ κ : Cls Ag Vol A, κ.Of g → Fair S κ s L := by
  have K := Known.tot wf F h j
  obtain ⟨L, t, h1, h2, h3, h4⟩ := fails wf M hΔ hh ha F hq K.undertook hV
  have same : actAt ρ lab j = [] → (tot ρ (j + 1)).conf = (tot ρ j).conf →
      (∀ g, ρ (j + 1) ≠ none → lab j ≠ some (.act g)) → _ := fun e1 e2 e3 =>
    (⟨L, t, h1, h2.trans e1.symm, e2 ▸ h3, fun g h5 h6 => by
      rcases h6 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · exact h4 g h6 h5 h7
      · exact absurd h7 (e3 g h6)⟩ : ∃ L t, Exec S s L t ∧ Seg.takes L = actAt ρ lab j ∧
      Stage S t (tot ρ (j + 1)).conf ∧
      ∀ g, S.guards g = ∅ → (g ∈ V ∧ ¬ (S.firstTerm g ∧ S.AtVoters (tot ρ j).conf g) ∨
        ρ (j + 1) ≠ none ∧ lab j = some (.act g)) → ∀ κ : Cls Ag Vol A, κ.Of g → Fair S κ s L)
  rcases tot_step h j with ⟨h5, h6⟩ | ⟨-, h5, l, h6, h7⟩
  · exact same (by simp [actAt, h5]) (by rw [h6]) fun g h => absurd h5 h
  · have hf' := fun g => hf j g h5
    obtain ⟨s', h5⟩ := Option.ne_none_iff_exists'.1 h5
    have e0 : actAt ρ lab j = l.takes := by simp [actAt, h5, h6]
    generalize tot ρ j = a at *
    generalize tot ρ (j + 1) = b at *
    cases h7 with
    | will => exact same e0 rfl fun g _ e => by rw [h6] at e; cases e
    | unwill => exact same e0 rfl fun g _ e => by rw [h6] at e; cases e
    | @act _ g hm =>
      have hv : S.AtVoters a.conf g := fun m hm' => hm.ready m (wf.voters_parts g hm')
      have hg := hf' g h6
      obtain ⟨L', u, k1, k2, k3, k4⟩ : ∃ L' u, Exec S t L' u ∧ Seg.takes L' = [g] ∧
          Stage S u (S.produce a.conf g) ∧ (S.guards g = ∅ → ∀ κ : Cls Ag Vol A, κ.Of g → Fair S κ t L') := by
        by_cases hu : S.guards g = ∅
        · obtain ⟨L', u, k1, k2, k3⟩ := free_round wf M hΔ hh ha F h3 K.undertook hu
          obtain ⟨k4, -, -, k5⟩ := k2.resolve_left fun k => k.2.2 hg hv
          exact ⟨L', u, k1, k4, k5, fun _ => k3⟩
        · obtain ⟨L', u, k1, k2, -, k3⟩ := guarded_round wf M hΔ hh ha F h3 hu hg (K.willed hm.willed) hv
          exact ⟨L', u, k1, k2, k3, fun h => absurd h hu⟩
      refine ⟨L ++ L', u, h1.append k1, ?_, k3, fun g' h8 h9 κ h10 => ?_⟩
      · rw [e0, Seg.takes, List.flatMap_append]; exact congrArg₂ (· ++ ·) h2 k2
      · rcases h9 with ⟨h9, h11⟩ | ⟨-, h9⟩
        · exact (h4 g' h9 h8 h11 κ h10).left
        · rw [h6] at h9; cases h9; exact (k4 h8 κ h10).right h1

/-- "So the class is of Ask, of Consent or of a request, of an act `g` with no guard": of Ask or of Consent, since in our
quiet states each request that may be taken has been taken. -/
theorem Quiet.enabled [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) {s : PState Ag Atom Vol A} (Q : Quiet S s) {κ : Cls Ag Vol A}
    (he : EnabledApart S ∅ κ s) : ∃ g, S.guards g = ∅ ∧ κ.Of g := by
  rcases Q.still.enabled Q.wills he with ⟨x, g, rfl⟩ | ⟨x, e, g, rfl, -, h1⟩
  · refine ⟨g, ?_, .inl ⟨x, rfl⟩⟩
    obtain ⟨t, h1⟩ := enabled_ask he
    cases h1 with
    | loc _ hf => cases hf with
      | ask h1 _ _ h2 =>
        rcases h1 with h1 | h1
        · rcases h2.2 h1.1 with h3 | ⟨e, g', h3⟩
          · exact absurd h3 (Q.willing _ _)
          · exact absurd h3 ((Q.still.no_attempt wf M Q.reach Q.wills hΔ hh _ e).2.2 _ _)
        · exact h1.1
  · exact ⟨g, h1, .inr ⟨x, e, rfl⟩⟩

/-! ## Completeness -/

/-- "Otherwise `g` may be taken in every state of a suffix of `ρ`.  …  So `ρ` is infinite and, being
correct, takes `g` in that suffix." -/
theorem not_ready_or_taken (h : S.IsRun ρ lab) (hc : S.CorrectFor ρ lab {g | S.firstTerm g}) {g : A}
    (hf : S.firstTerm g) (hu : S.guards g = ∅) (J : ℕ) : ∃ j ≥ J, ¬ S.Ready (tot ρ j).conf g ∨
      ρ (j + 1) ≠ none ∧ lab j = some (.act g) := by
  by_contra hno
  push Not at hno
  have may : ∀ j ≥ J, S.MayBeTaken (tot ρ j) g := fun j hj => ⟨(hno j hj).1, by simp [hu]⟩
  have hclosed : ∀ n m, n ≤ m → ρ n = none → ρ m = none := fun n m hnm hn => h.closed.of_le hn hnm
  -- a state of `ρ` from which on the act is ready
  obtain ⟨k₀, h0, hk⟩ : ∃ k₀, ρ k₀ ≠ none ∧ ∀ k ≥ k₀, ρ k ≠ none → S.MayBeTaken (tot ρ k) g ∧
      (ρ (k + 1) ≠ none → lab k ≠ some (.act g)) := by
    by_cases hJ : ρ J = none
    · classical
      have hex : ∃ n, ρ n = none := ⟨J, hJ⟩
      have h1 := Nat.find_spec hex
      have h2 := fun m => Nat.find_min hex (m := m)
      obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
        cases h3 : Nat.find hex with
        | zero => rw [h3, h.init] at h1; exact absurd h1 (by simp)
        | succ n => exact ⟨n, rfl⟩
      rw [hn] at h1
      have hlast : ∀ m ≥ n, tot ρ m = tot ρ n := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => rfl
        | succ m hm ih =>
          rw [← ih]; simp [tot, hclosed (n + 1) (m + 1) (by omega) h1]
      refine ⟨n, h2 n (by omega), fun k hk h3 => ?_⟩
      have : k = n := by
        by_contra hne; exact h3 (hclosed (n + 1) k (by omega) h1)
      subst this
      refine ⟨?_, fun h4 => absurd h1 h4⟩
      have h5 : k ≤ J := by
        by_contra h5; exact h2 J (by omega) hJ
      rw [← hlast J h5]; exact may J le_rfl
    · exact ⟨J, hJ, fun k hk _ => ⟨may k hk, (hno k hk).2⟩⟩
  refine hc ⟨g, hf, k₀, h0, fun k hkk => ⟨fun s hs => ?_, fun h1 h2 => ?_⟩⟩
  · rw [← tot_some h hs]; exact (hk k hkk (by rw [hs]; simp)).1
  · have h3 : ρ k ≠ none := fun h3 => h1 (h.closed k h3)
    exact (hk k hkk h3).2 h1 h2

/-- Proposition (Completeness): "For each correct run `ρ` of `𝒢` over `P`, some correct run `r` of
`M(𝒢)` over `P` is such that `σ(r)` takes the acts that `ρ` takes, in their order."
Difference: representation.  Decision 235. -/
theorem completeness [Finite Ag] [Countable A] (wf : S.WF) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (hs : S.Suffice) (ha : Acts S) (F : Firsts S)
    (M : Names S) (h : S.IsRun ρ lab) (hf : ∀ j g, ρ (j + 1) ≠ none → lab j = some (.act g) → S.firstTerm g)
    (hc : S.CorrectFor ρ lab {g | S.firstTerm g}) :
    ∃ r : PRun S, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) := by
  obtain ⟨f, hinj⟩ := exists_injective_nat A
  have hV : ∀ j, {g : A | f g ≤ j}.Finite := fun j => (Set.finite_le_nat j).preimage hinj.injOn
  obtain ⟨L₀, s₀, z1, z2, z3⟩ := stage_zero (S := S)
  choose L nx hL1 hL2 hnx hL3 using fun (j : ℕ) (s : {s // Stage S s (tot ρ j).conf}) =>
    one_stage wf M hΔ hh ha F h hf (hV j) j s.1 s.2
  let Q : ∀ j, {s // Stage S s (tot ρ j).conf} := fun j =>
    Nat.rec (motive := fun j => {s // Stage S s (tot ρ j).conf}) ⟨s₀, z3⟩
      (fun j q => ⟨nx j q, hnx j q⟩) j
  let U : ℕ → PState Ag Atom Vol A := fun j => match j with
    | 0 => .initial
    | j + 1 => (Q j).1
  let segs : ℕ → Seg Ag Atom Vol A := fun j => match j with
    | 0 => L₀
    | j + 1 => L j (Q j)
  have h0 : U 0 = .initial := rfl
  have hU : ∀ j, Exec S (U j) (segs j) (U (j + 1)) := by
    intro j
    cases j with
    | zero => exact z1
    | succ j => exact hL1 j (Q j)
  have htakes : ∀ j, (List.range (j + 1)).flatMap (fun j => (segs j).takes) = acts ρ lab j := by
    intro j
    induction j with
    | zero => simp [segs, z2, acts]
    | succ j ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      simp only [acts, List.range_succ, List.flatMap_append]
      simp [segs, hL2]
  refine ⟨stageRun h0 hU, stageRun_correct h0 hU ?_, ?_⟩
  · -- fairness
    intro κ J hen
    obtain ⟨g, hu, hκ⟩ := (Q J).2.quiet.enabled wf M hΔ hh (hen (J + 1) (by omega)).1
    obtain ⟨j, hj, hV', hor⟩ : ∃ j ≥ J, f g ≤ j ∧ (¬ (S.firstTerm g ∧ S.AtVoters (tot ρ j).conf g) ∨
        ρ (j + 1) ≠ none ∧ lab j = some (.act g)) := by
      by_cases hg : S.firstTerm g
      · obtain ⟨j, hj, hn⟩ := not_ready_or_taken h hc hg hu (max J (f g))
        refine ⟨j, le_trans (le_max_left _ _) hj, le_trans (le_max_right _ _) hj, hn.imp (fun hn k => hn ?_) id⟩
        exact hs _ (Known.tot wf F h j).reached g (by simp [hu]) k.2
      · exact ⟨max J (f g), le_max_left _ _, le_max_right _ _, .inl fun k => hg k.1⟩
    have hE := hen (j + 1) (by omega)
    rcases hL3 j (Q j) g hu (hor.imp (fun k => ⟨hV', k⟩) id) κ hκ with h1 | ⟨x, h1, h2 | h2⟩
    · exact absurd hE.1 h1
    · exact absurd (hE.2 x h1) h2
    · exact ⟨j + 1, by omega, x, h1, h2⟩
  · -- the acts
    obtain ⟨t1, t2⟩ := stageRun_takes h0 hU
    obtain ⟨i1, i2⟩ := induced_acts_ex wf hΔ hs ha (stageRun h0 hU)
    have pre : ∀ j, (List.range j).flatMap (fun j => (segs j).takes) <+: acts ρ lab j := by
      intro j
      rw [← htakes j, List.range_succ, List.flatMap_append]
      exact List.prefix_append _ _
    constructor
    · intro n
      obtain ⟨m, hm⟩ := t2 (n + 1)
      obtain ⟨k, hk⟩ := i2 m
      refine ⟨k, ?_⟩
      rw [← hk, ← hm, htakes]
    · intro m
      obtain ⟨n, hn⟩ := i1 m
      obtain ⟨j, hj⟩ := t1 n
      exact ⟨j, by rw [hn]; exact hj.trans (pre j)⟩

/-- Theorem (Sufficient Voters), item 1: "If the voters suffice, then `M` with `σ` is a
correct and complete implementation of `𝒢`" (Definition Implementation, Correct, Complete).
Difference: representation.  Decision 235. -/
theorem sufficient_voters [Finite Ag] [Countable A] (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    (hΔ : S.HasDeliveries Δ) (C : Contracts S Δ) (F : Firsts S) (M : Names S) :
    (∀ r : PRun S, S.IsRun (induced r) (inducedLab r)) ∧
    (∀ r : PRun S, r.CorrectWith ∅ → S.CorrectFor (induced r) (inducedLab r) {g | S.firstTerm g}) ∧
    ∀ ρ lab, S.IsRun ρ lab → (∀ j g, ρ (j + 1) ≠ none → lab j = some (.act g) → S.firstTerm g) →
      S.CorrectFor ρ lab {g | S.firstTerm g} →
      ∃ r : PRun S, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) :=
  ⟨induced_isRun wf hΔ C.suffice,
    fun r hr => (liveness (M := M) (Δ := Δ) ⟨wf, hΔ, hh, hr.near⟩ hr C).2,
    fun _ _ h hf hc => completeness wf hΔ hh C.suffice C.acts F M h hf hc⟩

/-- Corollary (Strong Consistency): "With each participant of each act a voter of it, `M`
with `σ` is a correct and complete implementation of `𝒢`."
Difference: representation.  Decision 235. -/
theorem strong_consistency_complete [Finite Ag] [Countable A] (wf : S.WF) (ha : Acts S) (F : Firsts S)
    (M : Names S) (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (hv : ∀ g, S.voters g = S.parts g)
    (I : Lits S (fun _ => ∅)) :
    (∀ r : PRun S, S.IsRun (induced r) (inducedLab r)) ∧
    (∀ r : PRun S, r.CorrectWith ∅ → S.CorrectFor (induced r) (inducedLab r) {g | S.firstTerm g}) ∧
    ∀ ρ lab, S.IsRun ρ lab → (∀ j g, ρ (j + 1) ≠ none → lab j = some (.act g) → S.firstTerm g) →
      S.CorrectFor ρ lab {g | S.firstTerm g} →
      ∃ r : PRun S, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) :=
  sufficient_voters (Δ := fun _ => ∅) wf hh (strong_deliveries wf hv) ⟨ha, ⟨I⟩, strong_suffice hv⟩ F M

end Grassroots.IVMAT
