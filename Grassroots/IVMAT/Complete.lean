/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters):
Proposition (Completeness), item 1 of Theorem (Sufficient Voters), and Corollary (Strong
Consistency).
Source: EShapiro2/IVMAT, commit f1a2b1f, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Phases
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

/-- The transition of Decide with the commit changes the value of `σ`. -/
theorem commit_changes (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hs : S.Suffice) (ha : Acts S)
    {s s' : PState Ag Atom Vol A} {x : Ag} {r : Att Ag} {g : A} (h : PReach S s)
    (hst : PStep S s (.loc x (.commit r g)) s') : sigma S s' ≠ sigma S s := by
  have h3 := (safety wf hΔ hs h hst).2.2 x r g rfl
  intro e
  rw [e] at h3
  generalize sigma S s = t at h3
  have key : ∀ t', S.Step t (.act g) t' → t' ≠ t := by
    intro t' h4 e'
    cases h4 with
    | act hm =>
      by_cases hu : S.guards g = ∅
      · obtain ⟨y, hy, hc⟩ := ha.consumes g hu
        have := hm.ready y hy
        have e2 : S.produce t.conf g = t.conf := congrArg SState.conf e'
        rw [← e2] at this
        exact hc _ this
      · obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.1 hu
        have := hm.willed y hy
        have e2 : {x ∈ t.wills | x.2 ≠ S.vol g} = t.wills := congrArg SState.wills e'
        rw [← e2] at this
        exact this.2 rfl
  exact key _ h3 rfl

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

theorem Known.step (wf : S.WF) (F : Firsts S) {s s' : SState Ag Atom Vol} {l : SLabel Ag Vol A}
    (h : Known S s) (hs : S.Step s l s') : Known S s' := by
  cases hs with
  | will h1 h2 h3 =>
    refine ⟨?_, h.undertook⟩
    rintro z (rfl | hz)
    · exact h2
    · exact h.wills z hz
  | unwill h1 => exact ⟨fun z hz => h.wills z hz.1, h.undertook⟩
  | @act _ g hm =>
    have key : ∀ x, ¬ S.person x → (s.conf x).Nonempty →
        ∃ a ∈ S.produce s.conf g x, S.undertaking a := by
      intro x h1 h2
      obtain ⟨a, h3, h4⟩ := h.undertook x h1 h2
      exact ⟨a, .inl ⟨h3, fun hd => wf.permanent g x a hd h4⟩, h4⟩
    refine ⟨?_, ?_⟩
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
          · obtain ⟨a, h5, h6⟩ := F.creates g x h4; exact ⟨a, .inr h5, h6⟩
          · exact absurd ((h.wills _ (hm.willed x h4)).resolve_left h1).2 h3
          · exact absurd ⟨a, h4⟩ h3
        · simp only [Sys.produce, wf.add_parts g x hx, wf.del_parts g x hx] at h2
          simp at h2; exact absurd h2 h3

theorem Known.initial : Known S .initial :=
  ⟨fun _ h => absurd h id, fun _ _ h => absurd h Set.not_nonempty_empty⟩

theorem Known.reach (wf : S.WF) (F : Firsts S) {s : SState Ag Atom Vol} (h : S.Reach s) : Known S s := by
  induction h with
  | init => exact .initial
  | step _ hs ih => exact ih.step wf F hs

theorem Known.willed {s : SState Ag Atom Vol} (h : Known S s) {g : A}
    (hw : ∀ y ∈ S.guards g, (y, S.vol g) ∈ s.wills) : Willed S s.conf g :=
  ⟨fun y hy => h.wills _ (hw y hy), h.undertook⟩

theorem Known.tot (wf : S.WF) (F : Firsts S) (h : S.IsRun ρ lab) (j : ℕ) : Known S (tot ρ j) := by
  induction j with
  | zero => exact .initial
  | succ j ih =>
    rcases tot_step h j with ⟨-, h1⟩ | ⟨-, -, l, -, h1⟩
    · rw [h1]; exact ih
    · exact ih.step wf F h1

/-! ## The first stage: each person undertakes `𝒢^P` -/

theorem stage_zero [Finite Ag] : ∃ q, Stage S q (SState.initial (Vol := Vol) : SState Ag Atom Vol).conf ∧
    (∀ p g r y, .refused g r y ∉ q p) ∧ Does S ∅ .initial [] ⟨q, ∅⟩ := by
  set q : Set Ag → PConf Ag Atom Vol A := fun Y x => {b | x ∈ Y ∧ b = .joined} with hq
  have hd : Goes S ⟨q ∅, ∅⟩ [] ⟨q {x | S.person x}, ∅⟩ :=
    Goes.each (S := S) (s := fun Y => ⟨q Y, ∅⟩) {x | S.person x} (by
      intro Y y hy hyY
      have s1 : PStep S ⟨q Y, ∅⟩ (.will y (.join y)) ⟨q Y, insert (y, .join y) ∅⟩ := .will (.inl hy) id
      have s2 := PStep.join (S := S) (c := q Y) (w := insert (y, .join y) ∅) hy
        (by simp [hq, hyY]) (.inl rfl)
      have e : ({v ∈ (insert (y, .join y) ∅ : Set (Ag × PVol Ag Vol A)) | v.2 ≠ .join y} : Set _) = ∅ := by
        ext v; simp; rintro rfl; rfl
      rw [e] at s2
      refine (Goes.one s1).trans (Goes.one (s2.to ?_))
      funext x
      by_cases hx : x = y
      · subst hx; ext b; simp [hq]
      · ext b; simp [hq, Function.update_apply, hx])
  have e0 : (⟨q ∅, ∅⟩ : PState Ag Atom Vol A) = .initial := by
    simp only [PState.initial, hq]; congr 1; funext x; simp
  rw [e0] at hd
  refine ⟨q {x | S.person x}, ⟨hd.reach .init, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, .of hd⟩
  · rintro x b ⟨-, rfl⟩; trivial
  · intro x; ext a; simp [hq, PLoc.app, SState.initial]
  · intro x hx; exact ⟨hx, rfl⟩
  · intro x hx _; ext b; simp [hq, hx]
  · rintro p g r y ⟨-, h⟩; simp at h
  · rintro p g r y ⟨-, h⟩; simp at h
  · simp [hq]
  · rintro p g r y ⟨-, h⟩; simp at h

/-! ## One stage -/

/-- The classes that have a transition in the stage of number `j`. -/
def classes (S : Sys Ag Atom Vol A) (q : PConf Ag Atom Vol A) (c : Ag → Set Atom) (V : Set (Ag × A)) :
    Set (Cls Ag Vol A) :=
  {κ | (∃ g r y, .refused g r y ∈ q r.by_ ∧ S.cond g y (c y) ∧ κ = .retract y r) ∨
    ∃ p g, (p, g) ∈ V ∧ MayNow S q p g ∧ ¬ S.Ready c g ∧ κ = .propose p g}

theorem one_stage [Finite Ag] (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    (ha : Acts S) (F : Firsts S) (M : Names S) (h : S.IsRun ρ lab) {V : Set (Ag × A)} (hV : V.Finite)
    (j : ℕ) (q : PConf Ag Atom Vol A) (hq : Stage S q (tot ρ j).conf) :
    ∃ q', Stage S q' (tot ρ (j + 1)).conf ∧
      Does S (classes S q (tot ρ j).conf V) ⟨q, ∅⟩ (actAt ρ lab j) ⟨q', ∅⟩ := by
  obtain ⟨q₁, a1, a2, a3, a4⟩ := retracts M wf hq
  obtain ⟨q₂, b1, b2, b3⟩ := fails M wf ha F a1 a2 hV
  have hd := (a4.trans b3).mono (K' := classes S q (tot ρ j).conf V) (by
    rintro κ (h1 | ⟨p, g, h1, ⟨h2, h3, h4, h5⟩, h6, rfl⟩)
    · exact .inl h1
    · refine .inr ⟨p, g, h1, ⟨h2, h3, ?_, fun r y hh => h5 r y (a3 _ _ _ _ hh)⟩, h6, rfl⟩
      rw [a1.app, ← hq.app]; exact h4)
  rcases tot_step h j with ⟨h1, h2⟩ | ⟨-, h1, l, h2, h3⟩
  · refine ⟨q₂, by rw [h2]; exact b1, ?_⟩
    simp only [actAt, h1]; exact hd
  · obtain ⟨s', h1⟩ := Option.ne_none_iff_exists'.1 h1
    simp only [actAt, h1, h2, Option.map_some, Option.getD_some]
    have K := Known.tot wf F h j
    generalize tot ρ j = s at *
    generalize tot ρ (j + 1) = t at *
    cases h3 with
    | will => exact ⟨q₂, b1, hd⟩
    | unwill => exact ⟨q₂, b1, hd⟩
    | @act _ g hm =>
      obtain ⟨q₃, c1, -, c3⟩ := act_stage M wf hh ha F b1 (K.willed hm.willed) hm.ready (by
        intro p r y hr
        obtain ⟨-, -, h4, -⟩ := b1.refused _ _ _ _ hr
        exact b2 _ _ _ _ hr (hm.ready y (wf.voters_parts g h4)))
      exact ⟨q₃, c1, (hd.trans c3).mono (fun _ h => .inl h)⟩

/-! ## The classes that are enabled in a quiet state -/

/-- "So in a quiet state only liveness classes of Propose of an act with no guard and of Retract are
enabled." -/
theorem enabled_quiet {q : PConf Ag Atom Vol A} {c : Ag → Set Atom} (h : Stage S q c)
    {κ : Cls Ag Vol A} (he : EnabledApart S ∅ κ ⟨q, ∅⟩) :
    (∃ g r y, .refused g r y ∈ q r.by_ ∧ S.cond g y (c y) ∧ κ = .retract y r) ∨
      ∃ p g, MayNow S q p g ∧ κ = .propose p g := by
  obtain ⟨l, s', hl, hs, -⟩ := he
  cases hs with
  | will => simp [PLabel.cls] at hl
  | unwill => simp [PLabel.cls] at hl
  | join _ _ hw => exact absurd hw id
  | meet _ _ _ _ _ hw => exact absurd hw id
  | create _ _ _ _ _ _ _ _ hw => exact absurd hw id
  | communicate _ _ _ hm => exact absurd (h.quiet _ _ hm) id
  | @loc _ _ x l D N hj hf hw =>
    simp only [PLabel.cls, Option.some.injEq] at hl
    have Q := h.quiet x
    cases hf with
    | willing => exact absurd (hw _ rfl) id
    | willingAtt => exact absurd (hw _ rfl) id
    | willingHeard => exact absurd (hw _ rfl) id
    | willingAgain => exact absurd (hw _ rfl) id
    | withdraw => exact absurd (hw _ rfl) id
    | @propose g k hp _ hg hi _ hr _ =>
      right
      refine ⟨x, g, ?_, hl.symm⟩
      have hu : S.guards g = ∅ := by
        rcases hp with hp | hp
        · rcases hg hp with h1 | ⟨r, g', h1, -⟩
          · exact absurd (Q _ h1) id
          · exact absurd (Q _ h1) id
        · exact hp.1
      rcases hi with ⟨h1, h2⟩ | ⟨-, r, h2⟩
      · exact ⟨hu, h1, h2, hr⟩
      · exact absurd (Q _ h2) id
    | attempt h1 => exact absurd (Q _ h1) id
    | voteYes _ _ h1 => exact absurd (Q _ h1) id
    | voteNo _ _ h1 => exact absurd (Q _ h1) id
    | voteUnwilling _ _ h1 => exact absurd (Q _ h1) id
    | commit _ h1 => exact absurd (Q _ h1) id
    | abortNo _ h1 => exact absurd (Q _ h1) id
    | abortUnwilling _ h1 => exact absurd (Q _ h1) id
    | abortWithdrawal _ _ h1 => exact absurd (Q _ h1) id
    | abortWound _ h1 => exact absurd (Q _ h1) id
    | closeVoter _ _ h1 => exact absurd (Q _ h1) id
    | closeRecipient _ _ h1 => exact absurd (Q _ h1) id
    | closeAbort _ _ h1 => exact absurd (Q _ h1) id
    | closeAbortFree _ h1 => exact absurd (Q _ h1) id
    | closeAbortVoted _ h1 => exact absurd (Q _ h1) id
    | wound h1 => exact absurd (Q _ h1) id
    | dropUnwilling h1 => exact absurd (Q _ h1) id
    | dropNo h1 => exact absurd (Q _ h1) id
    | @retract g r h1 h2 h3 h4 =>
      left
      refine ⟨g, r, x, (h.nos _ _ _ _ h3).2, ?_, hl.symm⟩
      rw [← h.app]; exact h4
    | retracted _ h1 => exact absurd (Q _ h1) id
    | retractOwn _ h1 => exact absurd rfl (h.refused _ _ _ _ h1).2.2.2.1
    | retractDecline _ h1 => exact absurd (Q _ h1) id
    | clear h1 h2 h3 =>
      rcases h2 with ⟨g, y, rfl | rfl⟩ | ⟨y, rfl | rfl⟩
      · exact absurd (Q _ h3) id
      · obtain ⟨e1, e2⟩ := h.nos _ _ _ _ h3
        obtain ⟨-, -, -, h4, -⟩ := h.refused _ _ _ _ e2
        exact absurd (e1.trans h1.symm) h4
      · exact absurd (Q _ h3) id
      · exact absurd (Q _ h3) id

/-! ## Completeness -/

/-- An act with no guard that is ready in each state of a suffix of `ρ` is against the correctness of
`ρ`. -/
theorem not_always_ready (ha : Acts S) (h : S.IsRun ρ lab) (hc : S.CorrectFor ρ lab Set.univ) {g : A}
    (hu : S.guards g = ∅) (J : ℕ) : ∃ j ≥ J, ¬ S.Ready (tot ρ j).conf g := by
  by_contra hno
  push Not at hno
  have may : ∀ j ≥ J, S.MayBeTaken (tot ρ j) g := fun j hj => ⟨hno j hj, by simp [hu]⟩
  have hclosed : ∀ n m, n ≤ m → ρ n = none → ρ m = none := fun n m hnm hn => h.closed.of_le hn hnm
  -- a state of `ρ` from which on the act is ready
  obtain ⟨k₀, h0, hk⟩ : ∃ k₀, ρ k₀ ≠ none ∧ ∀ k ≥ k₀, ρ k ≠ none → S.MayBeTaken (tot ρ k) g ∧
      (ρ (k + 1) ≠ none → S.MayBeTaken (tot ρ (k + 1)) g) := by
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
    · exact ⟨J, hJ, fun k hk _ => ⟨may k hk, fun _ => may (k + 1) (by omega)⟩⟩
  refine hc ⟨g, trivial, k₀, h0, fun k hkk => ⟨fun s hs => ?_, fun h1 h2 => ?_⟩⟩
  · rw [← tot_some h hs]; exact (hk k hkk (by rw [hs]; simp)).1
  · have h3 : ρ k ≠ none := fun h3 => h1 (h.closed k h3)
    have h4 := (hk k hkk h3).2 h1
    rcases tot_step h k with ⟨h5, -⟩ | ⟨-, -, l, h5, h6⟩
    · exact h1 h5
    · rw [h2] at h5; cases h5
      obtain ⟨x, hx, hcx⟩ := ha.consumes g hu
      generalize tot ρ k = s at *
      generalize tot ρ (k + 1) = t at *
      cases h6 with
      | act hm => exact hcx _ (h4.ready x hx)

/-- Proposition (Completeness): "For each correct run `ρ` of `𝒢` over `P`, some correct run `r` of
`𝒢^P` over `P` is such that `σ(r)` takes the acts that `ρ` takes, in their order." -/
theorem completeness [Finite Ag] [Countable A] (wf : S.WF) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (hs : S.Suffice) (ha : Acts S) (F : Firsts S)
    (M : Names S) (h : S.IsRun ρ lab) (hc : S.CorrectFor ρ lab Set.univ) :
    ∃ r : PRun S, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) := by
  have : Countable Ag := Finite.to_countable
  obtain ⟨f, hf⟩ := exists_injective_nat (Ag × A)
  have hV : ∀ j, {z : Ag × A | f z ≤ j}.Finite := fun j =>
    (Set.finite_le_nat j).preimage hf.injOn
  obtain ⟨q₀, z1, -, L₀, z2, z3, -⟩ := stage_zero (S := S)
  choose nx hnx L hL1 hL2 hL3 using fun (j : ℕ) (q : {q // Stage S q (tot ρ j).conf}) =>
    one_stage wf hh ha F M h (hV j) j q.1 q.2
  let Q : ∀ j, {q // Stage S q (tot ρ j).conf} := fun j =>
    Nat.rec (motive := fun j => {q // Stage S q (tot ρ j).conf}) ⟨q₀, z1⟩
      (fun j q => ⟨nx j q, hnx j q⟩) j
  let U : ℕ → PState Ag Atom Vol A := fun j => match j with
    | 0 => .initial
    | j + 1 => ⟨(Q j).1, ∅⟩
  let segs : ℕ → Seg Ag Atom Vol A := fun j => match j with
    | 0 => L₀
    | j + 1 => L j (Q j)
  have h0 : U 0 = .initial := rfl
  have hU : ∀ j, Exec S (U j) (segs j) (U (j + 1)) := by
    intro j
    cases j with
    | zero => exact z2
    | succ j => exact hL1 j (Q j)
  have htakes : ∀ j, (List.range (j + 1)).flatMap (fun j => (segs j).takes) = acts ρ lab j := by
    intro j
    induction j with
    | zero => simp [segs, z3, acts]
    | succ j ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      simp only [acts, List.range_succ, List.flatMap_append]
      simp [segs, hL2]
  refine ⟨stageRun h0 hU, stageRun_correct h0 hU ?_, ?_⟩
  · -- fairness
    intro κ J hen
    have st : ∀ j ≥ J, ∀ κ', κ' ∈ classes S (Q j).1 (tot ρ j).conf {z | f z ≤ j} → κ' = κ →
        ∃ j ≥ J, ∃ x ∈ segs j, x.1.cls S = some κ := by
      rintro j hj κ' hκ rfl
      obtain ⟨x, hx, hx'⟩ := hL3 j (Q j) κ' hκ
      exact ⟨j + 1, by omega, x, hx, hx'⟩
    have hen' : ∀ j ≥ J, _ := fun j hj => enabled_quiet (Q j).2 (hen (j + 1) (by omega))
    rcases hen' J le_rfl with h1 | ⟨p, g, h1, rfl⟩
    · exact st J le_rfl κ (.inl h1) rfl
    · obtain ⟨j, hj, hn⟩ := not_always_ready ha h hc h1.1 (max J (f (p, g)))
      have hjJ : J ≤ j := le_trans (le_max_left _ _) hj
      rcases hen' j hjJ with h2 | ⟨p', g', h2, e⟩
      · exact st j hjJ _ (.inl h2) rfl
      · cases e
        exact st j hjJ _ (.inr ⟨p, g, le_trans (le_max_right _ _) hj, h2, hn, rfl⟩) rfl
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

/-- Theorem (Sufficient Voters), item 1: "If the voters suffice, then the mapping with `σ` is a
correct and complete implementation of `𝒢`" (Definition Implementation, Correct, Complete). -/
theorem sufficient_voters [Finite Ag] [Countable A] (wf : S.WF) (hd : Heads S Δ)
    (hΔ : S.HasDeliveries Δ) (C : Contracts S Δ) (F : Firsts S) (M : Names S) :
    (∀ r : PRun S, S.IsRun (induced r) (inducedLab r)) ∧
    (∀ r : PRun S, r.CorrectWith ∅ → S.CorrectFor (induced r) (inducedLab r) Set.univ) ∧
    ∀ ρ lab, S.IsRun ρ lab → S.CorrectFor ρ lab Set.univ →
      ∃ r : PRun S, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) :=
  ⟨induced_isRun wf hΔ C.suffice,
    fun r hr => (liveness (M := M) (Δ := Δ) ⟨wf, hΔ, hd, hr⟩ C).2,
    fun _ _ h hc => completeness wf hΔ hd.of_cond C.suffice C.acts F M h hc⟩

/-- Corollary (Strong Consistency): "With each participant of each act a voter of it, the mapping
with `σ` is a correct and complete implementation of `𝒢`." -/
theorem strong_consistency_complete [Finite Ag] [Countable A] (wf : S.WF) (ha : Acts S) (F : Firsts S)
    (M : Names S) (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (hv : ∀ g, S.voters g = S.parts g) :
    (∀ r : PRun S, S.IsRun (induced r) (inducedLab r)) ∧
    (∀ r : PRun S, r.CorrectWith ∅ → S.CorrectFor (induced r) (inducedLab r) Set.univ) ∧
    ∀ ρ lab, S.IsRun ρ lab → S.CorrectFor ρ lab Set.univ →
      ∃ r : PRun S, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) :=
  sufficient_voters (Δ := fun _ => ∅) wf ⟨hh, fun g x _ s D hD h => by
    rw [Set.subset_empty_iff.1 hD, Set.union_empty]; exact h⟩ (strong_deliveries wf hv)
    ⟨ha, ⟨strongTests⟩, strong_suffice hv⟩ F M

end Grassroots.IVMAT
