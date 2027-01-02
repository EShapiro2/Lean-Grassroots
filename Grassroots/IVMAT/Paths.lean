/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): finite sequences of
transitions by which no agent wills or asks, for the proof of Proposition (Completeness).
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Stages

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag]

/-- The transitions of a round: none by which an agent wills, asks for an act or gives up an act, and none by Consent
for an act with no guard that is not in `G`. -/
def PLabel.In (S : Sys Ag Atom Vol A) (G : Set A) (c : PConf Ag Atom Vol A) : PLabel Ag Vol A → Prop
  | .communicate _ _ _ => True
  | .loc x l => (∀ g, ¬ GivesUp S c g (.loc x l)) ∧ match l with
    | .willing _ | .withdraw _ | .ask _ => False
    | .consent _ h => h ∈ G ∨ S.guards h ≠ ∅
    | _ => True
  | _ => False

theorem PLabel.In.keeps {G : Set A} {c : PConf Ag Atom Vol A} {l : PLabel Ag Vol A} (h : l.In S G c) :
    ∀ g, ¬ GivesUp S c g l := by
  cases l with
  | loc => exact h.1
  | communicate => exact fun _ h => h
  | _ => exact h.elim

theorem PLabel.In.vol {G : Set A} {c : PConf Ag Atom Vol A} {x : Ag} {l : Rule Ag Vol A}
    (h : (PLabel.loc x l).In S G c) : l.vol x = none := by
  cases l <;> first | rfl | exact h.2.elim

/-- `L` has the labels and the states of a finite sequence of such transitions from `s` to `s'`. -/
inductive Path (S : Sys Ag Atom Vol A) (G : Set A) : PState Ag Atom Vol A → Seg Ag Atom Vol A →
    PState Ag Atom Vol A → Prop
  | nil {s} : Path S G s [] s
  | cons {s l t L s'} : PStep S s l t → l.In S G s.conf → Path S G t L s' → Path S G s ((l, t) :: L) s'

variable {G : Set A} {s t u : PState Ag Atom Vol A} {L L' : Seg Ag Atom Vol A}

theorem Path.append (h : Path S G s L t) (h' : Path S G t L' u) : Path S G s (L ++ L') u := by
  induction h with
  | nil => exact h'
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih h')

theorem Path.exec (h : Path S G s L t) : Exec S s L t := by
  induction h with
  | nil => rfl
  | cons h1 h2 _ ih => exact ⟨⟨h1, h2.keeps⟩, ih⟩

theorem Exec.reach (h : Exec S s L t) (hs : PReach S s) : PReach S t := by
  induction L generalizing s with
  | nil => cases h; exact hs
  | cons a L ih => exact ih h.2 (.step hs h.1.1)

theorem Path.reach (h : Path S G s L t) (hs : PReach S s) : PReach S t := h.exec.reach hs

theorem PStep.wills {l : PLabel Ag Vol A} (hs : PStep S s l t) (hl : l.In S G s.conf) (hw : s.wills = ∅) :
    t.wills = ∅ := by
  cases hs with
  | communicate => exact hw
  | loc _ _ _ => simp only at hw ⊢; rw [hw]; ext z; simp
  | _ => exact hl.elim

theorem Path.wills (h : Path S G s L t) (hw : s.wills = ∅) : t.wills = ∅ := by
  induction h with
  | nil => exact hw
  | cons h1 h2 _ ih => exact ih (h1.wills h2 hw)

/-- No transition of a round may be taken. -/
def Still (S : Sys Ag Atom Vol A) (G : Set A) (s : PState Ag Atom Vol A) : Prop :=
  ∀ l t, l.In S G s.conf → ¬ PStep S s l t

/-! ## Each finite sequence is of a run -/

/-- A finite part of a run is followed by each transition that may be taken. -/
theorem PRun.extend (r : PRun S) {n : ℕ} {l : PLabel Ag Vol A} {s' : PState Ag Atom Vol A}
    (hs : PStep S (r.state n) l s') (h2 : ∀ k < n, r.label k ≠ none) :
    ∃ r' : PRun S, (∀ k ≤ n, r'.state k = r.state k) ∧ (∀ k < n, r'.label k = r.label k) ∧ r'.label n = some l ∧
      r'.state (n + 1) = s' ∧ r'.label (n + 1) = none := by
  refine ⟨⟨fun k => if k ≤ n then r.state k else s',
    fun k => if k < n then r.label k else if k = n then some l else none, by simp [r.init], ?_, ?_⟩,
    fun k hk => by simp [hk], fun k hk => by simp [hk], by simp, by simp, by simp⟩
  · intro k l' hl
    beta_reduce at hl ⊢
    rcases lt_trichotomy k n with h | h | h
    · rw [ite_eq_left h] at hl
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact r.step k l' hl
    · subst h
      simp at hl
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), ← hl]; exact hs
    · simp [show ¬ k < n by omega, show k ≠ n by omega] at hl
  · intro k hl
    beta_reduce at hl ⊢
    rcases lt_trichotomy k n with h | h | h
    · rw [ite_eq_left h] at hl; exact absurd hl (h2 k h)
    · subst h; simp at hl
    · simp [show ¬ k + 1 < n by omega, show k + 1 ≠ n by omega, show ¬ k ≤ n by omega,
        show ¬ k + 1 ≤ n by omega]

/-- Each state that is reached is of a run, that stops there. -/
theorem PReach.run (h : PReach S s) :
    ∃ (r : PRun S) (n : ℕ), r.state n = s ∧ (∀ k < n, r.label k ≠ none) ∧ r.label n = none := by
  induction h with
  | init => exact ⟨⟨fun _ => .initial, fun _ => none, rfl, by simp, by simp⟩, 0, rfl, by simp, rfl⟩
  | @step s l s' _ hs ih =>
    obtain ⟨r, n, rfl, h2, -⟩ := ih
    obtain ⟨r', -, h3, h4, h5, h6⟩ := r.extend hs h2
    refine ⟨r', n + 1, h5, fun k hk => ?_, h6⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · rw [h3 k h]; exact h2 k h
    · rw [h4]; simp

theorem PRun.stopped (r : PRun S) {n : ℕ} (h : r.label n = none) : ∀ m ≥ n, r.label m = none ∧ r.state m = r.state n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ m hm ih => exact ⟨(r.stop m ih.1).2, (r.stop m ih.1).1.trans ih.2⟩

/-- The run that has the transitions of `L` from the state `n₀` on, and then stops. -/
theorem Path.run (h : Path S G s L t) (hs : PReach S s) : ∃ (r : PRun S) (n₀ n₁ : ℕ), n₀ ≤ n₁ ∧ r.state n₀ = s ∧
    r.state n₁ = t ∧ (∀ k < n₁, r.label k ≠ none) ∧ r.label n₁ = none ∧ ∀ i ≥ n₀, ∃ L₁ L₂, L = L₁ ++ L₂ ∧
      Path S G s L₁ (r.state i) ∧ Path S G (r.state i) L₂ t ∧ ∀ l, r.label i = some l → ∃ t' L₃, L₂ = (l, t') :: L₃ := by
  obtain ⟨r, n, hr, h1, h2⟩ := hs.run
  -- the transitions of `L` are added one by one
  have key : ∀ L₂ L₁ u, L = L₁ ++ L₂ → Path S G s L₁ u → Path S G u L₂ t → ∀ (r : PRun S) (n₀ n : ℕ), n₀ ≤ n →
      r.state n₀ = s → r.state n = u → (∀ k < n, r.label k ≠ none) → r.label n = none →
      (∀ i ≥ n₀, i < n → ∃ L₁ L₂, L = L₁ ++ L₂ ∧ Path S G s L₁ (r.state i) ∧ Path S G (r.state i) L₂ t ∧
        ∀ l, r.label i = some l → ∃ t' L₃, L₂ = (l, t') :: L₃) →
      ∃ (r : PRun S) (n₀ n₁ : ℕ), n₀ ≤ n₁ ∧ r.state n₀ = s ∧
        r.state n₁ = t ∧ (∀ k < n₁, r.label k ≠ none) ∧ r.label n₁ = none ∧ ∀ i ≥ n₀, ∃ L₁ L₂, L = L₁ ++ L₂ ∧
          Path S G s L₁ (r.state i) ∧ Path S G (r.state i) L₂ t ∧
            ∀ l, r.label i = some l → ∃ t' L₃, L₂ = (l, t') :: L₃ := by
    intro L₂
    induction L₂ with
    | nil =>
      intro L₁ u e p1 p2 r n₀ n hn hs hu h1 h2 h3
      cases p2
      refine ⟨r, n₀, n, hn, hs, hu, h1, h2, fun i hi => ?_⟩
      by_cases hin : i < n
      · exact h3 i hi hin
      · obtain ⟨e1, e2⟩ := r.stopped h2 i (by omega)
        refine ⟨L₁, [], e, by rw [e2, hu]; exact p1, by rw [e2, hu]; exact .nil, fun l hl => ?_⟩
        rw [e1] at hl; exact absurd hl (by simp)
    | cons a L₂ ih =>
      intro L₁ u e p1 p2 r n₀ n hn hs hu h1 h2 h3
      cases p2 with
      | @cons _ l v _ _ p3 p4 p5 =>
        subst hu
        obtain ⟨r', g1, g2, g3, g4, g5⟩ := r.extend p3 h1
        refine ih (L₁ ++ [(l, v)]) v (by simp [e]) (p1.append (.cons p3 p4 .nil)) p5 r' n₀ (n + 1) (by omega)
          (by rw [g1 _ hn, hs]) g4 (fun k hk => ?_) g5 fun i hi hin => ?_
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
          · rw [g2 k h]; exact h1 k h
          · rw [g3]; simp
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hin with h | rfl
          · rw [g1 i h.le, g2 i h]; exact h3 i hi h
          · rw [g1 i le_rfl, g3]
            exact ⟨L₁, _, e, p1, .cons p3 p4 p5, fun l' hl => by cases hl; exact ⟨_, _, rfl⟩⟩
  exact key L [] s rfl .nil h r n n le_rfl hr hr h1 h2 (by omega)

/-- A round ends: "Each round is finite." -/
theorem exhaust [Finite Ag] (wf : S.WF) (hs : PReach S s) (hw : s.wills = ∅) (G : Set A) :
    ∃ L t, Path S G s L t ∧ Still S G t := by
  by_contra hno
  push Not at hno
  have next : ∀ t : {t // ∃ L, Path S G s L t}, ∃ (l : PLabel Ag Vol A) (t' : {t // ∃ L, Path S G s L t}),
      PStep S t.1 l t'.1 ∧ l.In S G t.1.conf := by
    rintro ⟨t, L, h⟩
    have h1 := hno L t h
    unfold Still at h1
    push Not at h1
    obtain ⟨l, t', h2, h3⟩ := h1
    exact ⟨l, ⟨t', _, h.append (.cons h3 h2 .nil)⟩, h3, h2⟩
  choose lb nx h1 h2 using next
  let f : ℕ → {t // ∃ L, Path S G s L t} := fun n => Nat.rec ⟨s, [], .nil⟩ (fun _ t => nx t) n
  obtain ⟨r, n, hr, h3, -⟩ := hs.run
  let r' : PRun S :=
    { state := fun k => if k < n then r.state k else (f (k - n)).1
      label := fun k => if k < n then r.label k else some (lb (f (k - n)))
      init := by
        by_cases h : 0 < n
        · simp [h, r.init]
        · obtain rfl : n = 0 := by omega
          simp only [lt_irrefl, ite_false]; exact hr.symm.trans r.init
      step := by
        intro k l hl
        beta_reduce at hl ⊢
        by_cases h : k < n
        · rw [ite_eq_left h] at hl ⊢
          have h4 := r.step k l hl
          by_cases h' : k + 1 < n
          · rwa [ite_eq_left h']
          · rw [ite_eq_right h', show k + 1 - n = 0 by omega]
            rw [show k + 1 = n by omega, hr] at h4; exact h4
        · rw [ite_eq_right h] at hl ⊢
          rw [ite_eq_right (by omega), show k + 1 - n = (k - n) + 1 by omega]
          cases hl; exact h1 _
      stop := by
        intro k hl
        beta_reduce at hl
        by_cases h : k < n
        · rw [ite_eq_left h] at hl; exact absurd hl (h3 k h)
        · rw [ite_eq_right h] at hl; exact absurd hl (by simp) }
  have h4 : ∀ k ≥ n, ∀ l, r'.label k = some l → l.In S G (r'.state k).conf := by
    intro k hk l hl
    change (if k < n then r.label k else some (lb (f (k - n)))) = some l at hl
    change l.In S G (if k < n then r.state k else (f (k - n)).1).conf
    rw [ite_eq_right (by omega)] at hl ⊢
    cases hl; exact h2 _
  obtain ⟨m, hm⟩ := rest_of_no_ask (r := r') ⟨wf, fun g => ⟨n, fun k hk l hl => (h4 k hk l hl).keeps g⟩⟩
    ⟨n, fun k hk x v hl => h4 k hk _ hl⟩ ⟨n, fun k hk x g hl => (h4 k hk _ hl).2⟩
  change (if m < n then r.label m else some (lb (f (m - n)))) = none at hm
  split at hm
  · exact h3 m ‹_› hm
  · exact absurd hm (by simp)

/-! ## A state in which no transition of a round may be taken -/

/-- "So in a quiet state the liveness classes that are enabled are of Ask, of Consent …, each of an act of `𝒢` with no
guard." -/
theorem Still.enabled (h : Still S G s) (hw : s.wills = ∅) {κ : Cls Ag Vol A} (he : EnabledApart S ∅ κ s) :
    (∃ x g, κ = .ask x g) ∨ ∃ x e g, κ = .consent x e g ∧ g ∉ G ∧ S.guards g = ∅ := by
  obtain ⟨l, t, ⟨h1, h2⟩, hs, -⟩ := he
  by_contra hno
  push Not at hno
  refine h l t ?_ hs
  cases hs with
  | will => simp [PLabel.cls] at h1
  | unwill => simp [PLabel.cls] at h1
  | join _ h3 => simp only at hw; rw [hw] at h3; exact absurd h3 id
  | meet _ _ _ _ _ h3 => simp only at hw; rw [hw] at h3; exact absurd h3 id
  | create _ _ _ _ _ _ _ _ h3 => simp only at hw; rw [hw] at h3; exact absurd h3 id
  | communicate => trivial
  | @loc _ _ x l D N _ hf h3 =>
    refine ⟨h2, ?_⟩
    simp only at hw; subst hw
    cases l with
    | willing => exact h3 _ rfl
    | withdraw => exact h3 _ rfl
    | ask g => simp [PLabel.cls, Rule.cls] at h1; exact hno.1 _ _ h1.symm
    | consent e g =>
      simp [PLabel.cls, Rule.cls] at h1
      by_cases hg : g ∈ G
      · exact .inl hg
      · exact .inr (hno.2 _ _ _ h1.symm hg).ne_empty
    | _ => trivial

/-- A run that stops in such a state is correct but for Ask and Consent. -/
theorem Still.near (h : Still S G s) (hw : s.wills = ∅) {r : PRun S} {n : ℕ} (hn : r.state n = s)
    (hl : r.label n = none) : r.NearCorrect ∅ where
  stops := ⟨0, fun _ _ _ _ _ _ => id⟩
  given g := ⟨n, fun m hm l h => by rw [(r.stopped hl m hm).1] at h; exact absurd h (by simp)⟩
  ends _ _ _ h := by obtain ⟨_, _, h⟩ := h; exact h.elim
  fair κ N h1 h2 h3 _ := by
    have h4 := h3 (max n N) (le_max_right _ _)
    rw [(r.stopped hl _ (le_max_left _ _)).2, hn] at h4
    rcases h.enabled hw h4 with ⟨x, g, rfl⟩ | ⟨x, e, g, rfl, -⟩
    · exact absurd rfl (h1 x g)
    · exact absurd rfl (h2 x e g)

end Grassroots.IVMAT
