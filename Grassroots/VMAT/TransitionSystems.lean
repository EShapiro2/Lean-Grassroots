/-
Volition-Guarded Multiagent Atomic Transactions, Section 2.2, Definition (Transition System,
Computation, Run, Safe, Live, Correct) and Lemma (Extension).
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/transition-systems.tex and sections/appendix-proofs.tex.
-/
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Grassroots.Calculus.Sequences

namespace Grassroots.VMAT

open Grassroots.Calculus (Closed SeqFinite SeqPrefix)

variable {σ : Type}

/-- "A transition system is a tuple `TS = (S, s₀, T, ∼)`": the states, the initial state, the
correct transitions, each "a pair `(s, s')` of non-identical states", and "a partial equivalence
relation on `T`: a symmetric and transitive relation on `T`, not necessarily reflexive.  Its
domain `{t ∈ T : t ∼ t}` is partitioned into countably many liveness classes `T/∼`."
"`S` is an arbitrary non-empty set, referred to as the set of states."  "Some `s₀ ∈ S` is the
designated initial state."  "`T ⊆ S²` is a set of correct transitions over `S`"
Difference: representation.  Decision 60. -/
structure TransSys (σ : Type) where
  states : Set σ
  init : σ
  init_mem : init ∈ states
  T : Set (σ × σ)
  T_states : ∀ t, t ∈ T → t.1 ∈ states ∧ t.2 ∈ states
  T_ne : ∀ t, t ∈ T → t.1 ≠ t.2
  rel : σ × σ → σ × σ → Prop
  rel_T : ∀ t t', rel t t' → t ∈ T ∧ t' ∈ T
  symm : ∀ t t', rel t t' → rel t' t
  trans : ∀ t t' t'', rel t t' → rel t' t'' → rel t t''
  countable : {K : Set (σ × σ) | ∃ t, rel t t ∧ K = {t' | rel t t'}}.Countable

namespace TransSys
variable (TS : TransSys σ)

/-- "A computation of `TS` is a (nonempty, potentially infinite) sequence of states."
Difference: representation.  Decision 59. -/
structure IsComputation (r : ℕ → Option σ) : Prop where
  closed : Closed r
  nonempty : r 0 ≠ none
  mem : ∀ n s, r n = some s → s ∈ TS.states

/-- "A prefix of a computation is a finite initial segment of it."  It is `SeqPrefix` of
`Grassroots/Calculus/Sequences.lean`.
Difference: representation.  Decision 66. -/
abbrev Prefix (t u : ℕ → Option σ) : Prop := SeqPrefix t u

/-- "It is a run of `TS` if `s₁ = s₀`."
Difference: none. -/
def IsRun (r : ℕ → Option σ) : Prop := TS.IsComputation r ∧ r 0 = some TS.init

/-- "A computation `r` is safe … if `sᵢ → sᵢ₊₁ ∈ T` for every two consecutive states."
Difference: none. -/
def Safe (r : ℕ → Option σ) : Prop :=
  ∀ n s s', r n = some s → r (n + 1) = some s' → (s, s') ∈ TS.T

/-- "`s →* s' ⊆ T` denotes the existence of a safe computation from `s` to `s'` (empty if
`s = s'`)."
Difference: none. -/
def Reach : σ → σ → Prop := Relation.ReflTransGen (fun s s' => (s, s') ∈ TS.T)

/-- "A class `[t] ∈ T/∼` is enabled in a state `s` if `s → s' ∈ [t]` for some `s' ∈ S`."
Difference: none. -/
def ClassEnabled (t : σ × σ) (s : σ) : Prop := ∃ s', TS.rel t (s, s')

/-- "A run is live if no class `[t] ∈ T/∼` is enabled in every state of some suffix of `r` with no
member of `[t]` occurring in the suffix."
Difference: representation.  Decision 59. -/
def Live (r : ℕ → Option σ) : Prop :=
  ¬ ∃ t, TS.rel t t ∧ ∃ n, r n ≠ none ∧ (∀ m s, n ≤ m → r m = some s → TS.ClassEnabled t s) ∧
    ∀ m s s', n ≤ m → r m = some s → r (m + 1) = some s' → ¬ TS.rel t (s, s')

/-- "A run is correct if it is safe and live."
Difference: none. -/
def Correct (r : ℕ → Option σ) : Prop := TS.Safe r ∧ TS.Live r

/-! ## Lemma (Extension) -/

section Extension
variable (f : Set (σ × σ) → ℕ)

/-- The class with the number of stage `m` is enabled in `s`. -/
def En (s : σ) (m : ℕ) : Prop :=
  ∃ s' t, TS.rel t (s, s') ∧ f {t' | TS.rel t t'} = (Nat.unpair m).1

open Classical in
/-- The next state, and the next stage: the first stage from `n` whose class is enabled is
taken. -/
noncomputable def extNext (x : σ × ℕ) : Option (σ × ℕ) :=
  if h : ∃ m, x.2 ≤ m ∧ TS.En f x.1 m then
    some (Classical.choose (Nat.find_spec h).2, Nat.find h + 1)
  else none

theorem extNext_some {x y : σ × ℕ} (h : TS.extNext f x = some y) :
    ∃ m t, x.2 ≤ m ∧ y.2 = m + 1 ∧ TS.rel t (x.1, y.1) ∧
      f {t' | TS.rel t t'} = (Nat.unpair m).1 ∧ ∀ k, x.2 ≤ k → TS.En f x.1 k → m ≤ k := by
  classical
  unfold extNext at h
  split_ifs at h with hex
  have hy := Option.some.inj h
  have hsp := Nat.find_spec hex
  obtain ⟨t, hc⟩ := Classical.choose_spec hsp.2
  refine ⟨Nat.find hex, t, hsp.1, by rw [← hy], ?_, ?_, ?_⟩
  · rw [← hy]; exact hc.1
  · exact hc.2
  · intro k hk hen
    exact Nat.find_min' hex ⟨hk, hen⟩

theorem extNext_none {x : σ × ℕ} (h : TS.extNext f x = none) (m : ℕ) (hm : x.2 ≤ m) :
    ¬ TS.En f x.1 m := by
  classical
  unfold extNext at h
  split_ifs at h with hex
  exact fun hen => hex ⟨m, hm, hen⟩

/-- The extension of a state, with its stages. -/
noncomputable def extSeq (s : σ) : ℕ → Option (σ × ℕ)
  | 0 => some (s, 0)
  | k + 1 => (extSeq s k).bind (TS.extNext f)

theorem extSeq_closed (s : σ) : Closed (TS.extSeq f s) := by
  intro n hn
  simp [extSeq, hn]

end Extension

/-- Lemma (Extension): "Every finite safe run of a transition system is a prefix of a correct run
of it."
Difference: representation.  Decisions 59, 60, 66.
Implies: `TS.IsRun r` and `TS.Safe r` are that `r` is a safe run of the transition system, and
`SeqFinite r` that it is finite.  `SeqPrefix r r'` is that `r` is a prefix of `r'`, by decision
66.  The liveness classes are countably many, by decision 59. -/
theorem extension {r : ℕ → Option σ} (hrun : TS.IsRun r) (hsafe : TS.Safe r)
    (hfin : SeqFinite r) :
    ∃ r', TS.IsRun r' ∧ TS.Correct r' ∧ SeqPrefix r r' := by
  classical
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 TS.countable
  -- the length of `r`
  have hex : ∃ n, r n = none := by
    obtain ⟨n, hn⟩ := hfin
    exact ⟨n, hn n le_rfl⟩
  have hLpos : Nat.find hex ≠ 0 := fun h0 => hrun.1.nonempty (h0 ▸ Nat.find_spec hex)
  obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero hLpos
  have hnone : ∀ m, L + 1 ≤ m → r m = none := fun m hm =>
    hrun.1.closed.of_le (by have := Nat.find_spec hex; rwa [hL] at this) hm
  have hsome : ∀ m, m ≤ L → r m ≠ none := fun m hm =>
    Nat.find_min hex (by omega)
  obtain ⟨last, hlast⟩ := Option.ne_none_iff_exists'.1 (hsome L le_rfl)
  set x := TS.extSeq f last with hx
  set r' : ℕ → Option σ := fun m => if m < L then r m else (x (m - L)).map Prod.fst with hr'
  have hr'lt : ∀ m, m < L → r' m = r m := fun m hm => by simp [hr', hm]
  have hr'ge : ∀ d, r' (L + d) = (x d).map Prod.fst := fun d => by simp [hr']
  have hr'L : r' L = r L := by
    have := hr'ge 0
    simpa [hx, extSeq, hlast] using this
  have hxcl : Closed x := TS.extSeq_closed f last
  -- each step of the extension is a transition of a class
  have hstep : ∀ d y z, x d = some y → x (d + 1) = some z →
      ∃ m t, y.2 ≤ m ∧ z.2 = m + 1 ∧ TS.rel t (y.1, z.1) ∧
        f {t' | TS.rel t t'} = (Nat.unpair m).1 ∧ ∀ k, y.2 ≤ k → TS.En f y.1 k → m ≤ k := by
    intro d y z hy hz
    have : TS.extNext f y = some z := by
      have h := hz
      simp only [hx, extSeq] at h
      rw [show TS.extSeq f last d = some y from hy] at h
      simpa using h
    exact TS.extNext_some f this
  have hsafe' : TS.Safe r' := by
    intro n s s' hs hs'
    rcases Nat.lt_or_ge (n + 1) L with hlt | hge
    · rw [hr'lt n (by omega)] at hs
      rw [hr'lt (n + 1) hlt] at hs'
      exact hsafe n s s' hs hs'
    · rcases Nat.lt_or_ge n L with hlt | hge'
      · have hn1 : n + 1 = L := by omega
        rw [hr'lt n hlt] at hs
        rw [hn1, hr'L] at hs'
        exact hsafe n s s' hs (hn1 ▸ hs')
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge'
        rw [hr'ge] at hs
        rw [show L + d + 1 = L + (d + 1) by omega, hr'ge] at hs'
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hs
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hs'
        obtain ⟨m, t, -, -, hrel, -, -⟩ := hstep d y z hy hz
        exact (TS.rel_T _ _ hrel).2
  have hrun' : TS.IsRun r' := by
    have h0 : r' 0 = r 0 := by
      rcases Nat.eq_zero_or_pos L with h | h
      · subst h; exact hr'L
      · exact hr'lt 0 h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro n hn
      rcases Nat.lt_or_ge n L with hlt | hge
      · rw [hr'lt n hlt] at hn
        exact absurd hn (hsome n (by omega))
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [hr'ge] at hn
        rw [show L + d + 1 = L + (d + 1) by omega, hr'ge]
        have : x d = none := by simpa using hn
        simp [hxcl d this]
    · rw [h0]; exact hrun.1.nonempty
    · intro n
      induction n with
      | zero =>
        intro s hs
        rw [h0] at hs
        exact hrun.1.mem 0 s hs
      | succ n ih =>
        intro s hs
        rcases Option.eq_none_or_eq_some (r' n) with hn | ⟨s0, hn⟩
        · rcases Nat.lt_or_ge (n + 1) L with hlt | hge
          · rw [hr'lt (n + 1) hlt] at hs
            exact hrun.1.mem _ s hs
          · rcases Nat.lt_or_ge n L with hlt' | hge'
            · rw [hr'lt n hlt'] at hn
              exact absurd hn (hsome n (by omega))
            · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge'
              rw [hr'ge] at hn
              rw [show L + d + 1 = L + (d + 1) by omega, hr'ge] at hs
              have : x d = none := by simpa using hn
              simp [hxcl d this] at hs
        · exact (TS.T_states _ (hsafe' n s0 s hn hs)).2
    · rw [h0]; exact hrun.2
  refine ⟨r', hrun', ⟨hsafe', ?_⟩, ⟨L + 1, hnone, ?_⟩⟩
  · -- live
    rintro ⟨t, htt, n, hn, hen, hno⟩
    -- move the suffix into the extension
    obtain ⟨d0, y0, hy0, hen', hno'⟩ : ∃ d0 y0, x d0 = some y0 ∧
        (∀ d y, d0 ≤ d → x d = some y → TS.ClassEnabled t y.1) ∧
        ∀ d y z, d0 ≤ d → x d = some y → x (d + 1) = some z → ¬ TS.rel t (y.1, z.1) := by
      have key : ∀ d0, n ≤ L + d0 → ∀ y0, x d0 = some y0 → ∃ d0 y0, x d0 = some y0 ∧
          (∀ d y, d0 ≤ d → x d = some y → TS.ClassEnabled t y.1) ∧
          ∀ d y z, d0 ≤ d → x d = some y → x (d + 1) = some z → ¬ TS.rel t (y.1, z.1) := by
        intro d0 hd0 y0 hy0
        refine ⟨d0, y0, hy0, ?_, ?_⟩
        · intro d y hd hy
          exact hen (L + d) y.1 (by omega) (by rw [hr'ge, hy]; rfl)
        · intro d y z hd hy hz
          exact hno (L + d) y.1 z.1 (by omega) (by rw [hr'ge, hy]; rfl)
            (by rw [show L + d + 1 = L + (d + 1) by omega, hr'ge, hz]; rfl)
      rcases Nat.lt_or_ge n L with hlt | hge
      · exact key 0 (by omega) (last, 0) (by simp [hx, extSeq])
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [hr'ge] at hn
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
          (fun h : x d = none => hn (by rw [h]; rfl))
        exact key d le_rfl y hy
    set j := f {t' | TS.rel t t'} with hj
    set M := Nat.pair j y0.2 with hM
    have hMj : (Nat.unpair M).1 = j := by simp [hM]
    have hMge : y0.2 ≤ M := Nat.right_le_pair _ _
    have hgrow : ∀ d, ∃ y, x (d0 + d) = some y ∧ y0.2 + d ≤ y.2 ∧ y.2 ≤ M := by
      intro d
      induction d with
      | zero => exact ⟨y0, hy0, by omega, hMge⟩
      | succ d ih =>
        obtain ⟨y, hy, hlo, hhi⟩ := ih
        obtain ⟨s', hs'⟩ := hen' (d0 + d) y (by omega) hy
        have henM : TS.En f y.1 M := ⟨s', t, hs', by rw [hMj]⟩
        rcases Option.eq_none_or_eq_some (x (d0 + d + 1)) with hnx | ⟨z, hz⟩
        · have : TS.extNext f y = none := by
            have h := hnx
            simp only [hx, extSeq] at h
            rw [show TS.extSeq f last (d0 + d) = some y from hy] at h
            simpa using h
          exact absurd henM (TS.extNext_none f this M hhi)
        · obtain ⟨m, t1, hm, hz2, hrel, hfm, hmin⟩ := hstep (d0 + d) y z hy hz
          have hmM : m ≤ M := hmin M hhi henM
          refine ⟨z, by rw [← hz]; rfl, by omega, ?_⟩
          rcases Nat.lt_or_ge m M with hlt | hge
          · omega
          · have hmeq : m = M := by omega
            exfalso
            have hft : f {t' | TS.rel t1 t'} = f {t' | TS.rel t t'} := by
              rw [hfm, hmeq, hMj]
            have h11 : TS.rel t1 t1 := TS.trans _ _ _ hrel (TS.symm _ _ hrel)
            have hcl := hf ⟨t1, h11, rfl⟩ ⟨t, htt, rfl⟩ hft
            have : TS.rel t t1 := by
              have h1 : t1 ∈ {t' | TS.rel t1 t'} := h11
              rw [hcl] at h1
              exact h1
            exact hno' (d0 + d) y z (by omega) hy hz (TS.trans _ _ _ this hrel)
    obtain ⟨y, -, hlo, hhi⟩ := hgrow (M + 1)
    omega
  · intro m hm
    rcases Nat.lt_or_ge m L with hlt | hge
    · exact (hr'lt m hlt).symm
    · have : m = L := by omega
      subst this
      exact hr'L.symm

end TransSys

end Grassroots.VMAT
