/-
Sequences, finite or infinite: the subsequence that a selection keeps, and interleavings.
They serve Definition (Activity) and Corollary (Grassroots contracts) of the Grassroots Contracts
Calculus, Section 5.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 29b5f61d,
sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

namespace Grassroots.Calculus

variable {α β γ : Type}

/-! ## Sequences

A sequence, finite or infinite, is a function from `ℕ` to `Option β`; a finite sequence has no
element from its length on. -/

/-- The sequence has no element after its end. -/
def Closed (l : ℕ → Option β) : Prop := ∀ n, l n = none → l (n + 1) = none

theorem Closed.of_le {l : ℕ → Option β} (h : Closed l) {n m : ℕ} (hn : l n = none) (hm : n ≤ m) :
    l m = none := by
  induction m, hm using Nat.le_induction with
  | base => exact hn
  | succ m _ ih => exact h m ih

/-- The sequence is finite. -/
def SeqFinite (s : ℕ → Option β) : Prop := ∃ n, ∀ m, n ≤ m → s m = none

/-- The finite sequence `t` is a prefix of `u`. -/
def SeqPrefix (t u : ℕ → Option β) : Prop := ∃ n, (∀ m, n ≤ m → t m = none) ∧ ∀ m, m < n → t m = u m

/-- A sequence of numbers that grows and is bounded is constant from some place on. -/
theorem exists_stable (g : ℕ → ℕ) (hmono : ∀ n, g n ≤ g (n + 1)) (B : ℕ) (hB : ∀ n, g n ≤ B) :
    ∃ n0, ∀ n, n0 ≤ n → g n = g n0 := by
  by_contra hcon
  push Not at hcon
  have hm : ∀ {m n}, m ≤ n → g m ≤ g n := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact ih.trans (hmono n)
  have : ∀ c, ∃ n, c ≤ g n := by
    intro c
    induction c with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ c ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn', hne⟩ := hcon n
      have := hm hn'
      exact ⟨n', by omega⟩
  obtain ⟨n, hn⟩ := this (B + 1)
  have := hB n
  omega

/-! ## The subsequence that a selection keeps -/

section Subsequence
variable {sel : β → Option α} {l : ℕ → Option β}

/-- The sequence `l` has at `m` an element that `sel` keeps. -/
def Kept (sel : β → Option α) (l : ℕ → Option β) (m : ℕ) : Prop :=
  ∃ b, l m = some b ∧ sel b ≠ none

open Classical in
/-- The number of the kept elements before `n`. -/
noncomputable def cnt (sel : β → Option α) (l : ℕ → Option β) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt sel l n + if Kept sel l n then 1 else 0

theorem cnt_succ_of_kept {n : ℕ} (h : Kept sel l n) : cnt sel l (n + 1) = cnt sel l n + 1 := by
  simp [cnt, h]

theorem cnt_succ_of_not_kept {n : ℕ} (h : ¬ Kept sel l n) : cnt sel l (n + 1) = cnt sel l n := by
  simp [cnt, h]

theorem cnt_le_succ (n : ℕ) : cnt sel l n ≤ cnt sel l (n + 1) := by
  simp [cnt]

theorem cnt_mono {m n : ℕ} (h : m ≤ n) : cnt sel l m ≤ cnt sel l n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (cnt_le_succ n)

theorem le_of_kept_of_cnt_eq {M i : ℕ} (hM : Kept sel l M) (h : cnt sel l M = cnt sel l i) :
    i ≤ M := by
  by_contra hlt
  have h1 : M + 1 ≤ i := by omega
  have h2 := cnt_mono (sel := sel) (l := l) h1
  rw [cnt_succ_of_kept hM] at h2
  omega

theorem kept_unique {m m' : ℕ} (hm : Kept sel l m) (hm' : Kept sel l m')
    (h : cnt sel l m = cnt sel l m') : m = m' :=
  le_antisymm (le_of_kept_of_cnt_eq hm' h.symm) (le_of_kept_of_cnt_eq hm h)

open Classical in
/-- The subsequence of `l` that has the elements that `sel` keeps, each as `sel` gives it. -/
noncomputable def subseq (sel : β → Option α) (l : ℕ → Option β) (k : ℕ) : Option α :=
  if h : ∃ m, Kept sel l m ∧ cnt sel l m = k then (l (Classical.choose h)).bind sel else none

theorem subseq_cnt {m : ℕ} {b : β} {x : α} (hb : l m = some b) (hx : sel b = some x) :
    subseq sel l (cnt sel l m) = some x := by
  have hk : Kept sel l m := ⟨b, hb, by simp [hx]⟩
  unfold subseq
  split
  · rename_i h
    have e : Classical.choose h = m :=
      kept_unique (Classical.choose_spec h).1 hk (Classical.choose_spec h).2
    rw [e, hb]
    simpa using hx
  · rename_i h
    exact absurd ⟨m, hk, rfl⟩ h

theorem subseq_eq_some {k : ℕ} {x : α} :
    subseq sel l k = some x ↔ ∃ m b, l m = some b ∧ sel b = some x ∧ cnt sel l m = k := by
  constructor
  · intro h
    unfold subseq at h
    split at h
    · rename_i hex
      obtain ⟨⟨b, hb, -⟩, hc⟩ := Classical.choose_spec hex
      rw [hb] at h
      exact ⟨_, b, hb, by simpa using h, hc⟩
    · cases h
  · rintro ⟨m, b, hb, hx, rfl⟩
    exact subseq_cnt hb hx

theorem Kept.subseq_ne_none {m : ℕ} (h : Kept sel l m) : subseq sel l (cnt sel l m) ≠ none := by
  obtain ⟨b, hb, hs⟩ := h
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hs
  rw [subseq_cnt hb hx]
  simp

theorem exists_kept_of_subseq_ne_none {k : ℕ} (h : subseq sel l k ≠ none) :
    ∃ m, Kept sel l m ∧ cnt sel l m = k := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨m, b, hb, hs, hc⟩ := subseq_eq_some.1 hx
  exact ⟨m, ⟨b, hb, by simp [hs]⟩, hc⟩

/-- The subsequence of a subsequence. -/
theorem subseq_subseq (sel : β → Option α) (sel' : α → Option γ) (l : ℕ → Option β) :
    subseq sel' (subseq sel l) = subseq (fun b => (sel b).bind sel') l := by
  have hc : ∀ m, cnt sel' (subseq sel l) (cnt sel l m) = cnt (fun b => (sel b).bind sel') l m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      by_cases hk : Kept sel l m
      · obtain ⟨b, hb, hs⟩ := hk
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hs
        have hsub := subseq_cnt hb ha
        rw [cnt_succ_of_kept ⟨b, hb, hs⟩]
        by_cases hk' : sel' a = none
        · have h1 : ¬ Kept sel' (subseq sel l) (cnt sel l m) := by
            rintro ⟨a', ha', hs'⟩
            rw [hsub] at ha'
            cases ha'
            exact hs' hk'
          have h2 : ¬ Kept (fun b => (sel b).bind sel') l m := by
            rintro ⟨b', hb', hs'⟩
            rw [hb] at hb'
            cases hb'
            exact hs' (by simp [ha, hk'])
          rw [cnt_succ_of_not_kept h1, cnt_succ_of_not_kept h2, ih]
        · have h1 : Kept sel' (subseq sel l) (cnt sel l m) := ⟨a, hsub, hk'⟩
          have h2 : Kept (fun b => (sel b).bind sel') l m := ⟨b, hb, by simpa [ha] using hk'⟩
          rw [cnt_succ_of_kept h1, cnt_succ_of_kept h2, ih]
      · have h2 : ¬ Kept (fun b => (sel b).bind sel') l m := by
          rintro ⟨b, hb, hs⟩
          apply hk
          refine ⟨b, hb, ?_⟩
          intro h
          exact hs (by simp [h])
        rw [cnt_succ_of_not_kept hk, cnt_succ_of_not_kept h2, ih]
  funext k
  apply Option.ext
  intro x
  rw [subseq_eq_some, subseq_eq_some]
  constructor
  · rintro ⟨n, a, hn, hx, rfl⟩
    obtain ⟨m, b, hb, ha, rfl⟩ := subseq_eq_some.1 hn
    exact ⟨m, b, hb, by simp [ha, hx], (hc m).symm⟩
  · rintro ⟨m, b, hb, hx, rfl⟩
    cases ha : sel b with
    | none => simp [ha] at hx
    | some a =>
      rw [ha] at hx
      exact ⟨cnt sel l m, a, subseq_cnt hb ha, by simpa using hx, hc m⟩

/-- Below the number of the kept elements before `n`, each place of the subsequence is of a kept
element before `n`. -/
theorem exists_kept_of_lt_cnt {n k : ℕ} (h : k < cnt sel l n) :
    ∃ m, m < n ∧ Kept sel l m ∧ cnt sel l m = k := by
  induction n with
  | zero => simp [cnt] at h
  | succ n ih =>
    by_cases hk : k < cnt sel l n
    · obtain ⟨m, hm, h1, h2⟩ := ih hk
      exact ⟨m, by omega, h1, h2⟩
    · by_cases hn : Kept sel l n
      · rw [cnt_succ_of_kept hn] at h
        exact ⟨n, by omega, hn, by omega⟩
      · rw [cnt_succ_of_not_kept hn] at h
        exact absurd h hk

/-- Two sequences with the same elements before `n` have the same subsequence below the number
of the kept elements before `n`. -/
theorem subseq_eq_of_agree {l l' : ℕ → Option β} {n : ℕ} (h : ∀ m, m < n → l m = l' m) :
    ∀ k, k < cnt sel l n → subseq sel l k = subseq sel l' k := by
  have hc : ∀ m, m ≤ n → cnt sel l m = cnt sel l' m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have e := h m (by omega)
      have hk : Kept sel l m ↔ Kept sel l' m := by unfold Kept; rw [e]
      by_cases hkm : Kept sel l m
      · rw [cnt_succ_of_kept hkm, cnt_succ_of_kept (hk.1 hkm), ih (by omega)]
      · rw [cnt_succ_of_not_kept hkm, cnt_succ_of_not_kept (fun h' => hkm (hk.2 h')),
          ih (by omega)]
  intro k hk
  obtain ⟨m, hm, ⟨b, hb, hs⟩, rfl⟩ := exists_kept_of_lt_cnt hk
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hs
  rw [subseq_cnt hb hx, hc m (by omega)]
  exact (subseq_cnt ((h m hm) ▸ hb) hx).symm

/-- A sequence whose subsequence is finite has no kept element from some place on. -/
theorem exists_bound_of_subseq_finite (h : SeqFinite (subseq sel l)) :
    ∃ M, ∀ m, M ≤ m → ¬ Kept sel l m := by
  obtain ⟨N, hN⟩ := h
  have hb : ∀ m, cnt sel l m ≤ N := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      by_cases hk : Kept sel l m
      · rw [cnt_succ_of_kept hk]
        by_contra hlt
        exact hk.subseq_ne_none (hN _ (by omega))
      · rw [cnt_succ_of_not_kept hk]; exact ih
  obtain ⟨M, hM⟩ := exists_stable (cnt sel l) cnt_le_succ N hb
  refine ⟨M, fun m hm hk => ?_⟩
  have h1 := hM m hm
  have h2 := hM (m + 1) (by omega)
  rw [cnt_succ_of_kept hk] at h2
  omega

end Subsequence

/-! ## Interleavings -/

/-- An interleaving of two sequences `l` and `l'`: a sequence whose elements "are those of" `l`
"and of" `l'`, "each in its order".  Before its place `m` it has the first `f m` elements of `l`
and the first `f' m` of `l'`; `side m` is the sequence of its element `m`, and `none` once both
have ended.  It has each element of `l` and of `l'`. -/
structure SeqInterleaving (l l' : ℕ → Option β) where
  f : ℕ → ℕ
  f' : ℕ → ℕ
  side : ℕ → Option Bool
  f_zero : f 0 = 0
  f'_zero : f' 0 = 0
  left : ∀ m, side m = some false → l (f m) ≠ none ∧ f (m + 1) = f m + 1 ∧ f' (m + 1) = f' m
  right : ∀ m, side m = some true → l' (f' m) ≠ none ∧ f' (m + 1) = f' m + 1 ∧ f (m + 1) = f m
  stop : ∀ m, side m = none →
    l (f m) = none ∧ l' (f' m) = none ∧ f (m + 1) = f m ∧ f' (m + 1) = f' m
  fair : ∀ k, l k ≠ none → ∃ m, k < f m
  fair' : ∀ k, l' k ≠ none → ∃ m, k < f' m

namespace SeqInterleaving
variable {l l' : ℕ → Option β} (J : SeqInterleaving l l')

/-- The sequence of the interleaving. -/
def seq (m : ℕ) : Option β :=
  match J.side m with
  | some false => l (J.f m)
  | some true => l' (J.f' m)
  | none => none

theorem side_none_succ {m : ℕ} (h : J.side m = none) : J.side (m + 1) = none := by
  obtain ⟨h1, h2, h3, h4⟩ := J.stop m h
  cases hs : J.side (m + 1) with
  | none => rfl
  | some b =>
    cases b with
    | false => exact absurd (h3 ▸ h1) (J.left _ hs).1
    | true => exact absurd (h4 ▸ h2) (J.right _ hs).1

theorem side_none_of_le {m n : ℕ} (h : J.side m = none) (hm : m ≤ n) : J.side n = none := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact J.side_none_succ ih

theorem side_ne_none_of_le {m n : ℕ} (h : J.side n ≠ none) (hm : m ≤ n) : J.side m ≠ none :=
  fun hm0 => h (J.side_none_of_le hm0 hm)

theorem f_le_succ (m : ℕ) : J.f m ≤ J.f (m + 1) := by
  cases hs : J.side m with
  | none => rw [(J.stop m hs).2.2.1]
  | some b =>
    cases b with
    | false => rw [(J.left m hs).2.1]; omega
    | true => rw [(J.right m hs).2.2]

theorem f'_le_succ (m : ℕ) : J.f' m ≤ J.f' (m + 1) := by
  cases hs : J.side m with
  | none => rw [(J.stop m hs).2.2.2]
  | some b =>
    cases b with
    | false => rw [(J.left m hs).2.2]
    | true => rw [(J.right m hs).2.1]; omega

theorem f_add_f' {m : ℕ} (h : J.side m ≠ none) : J.f m + J.f' m = m ∧
    J.f (m + 1) + J.f' (m + 1) = m + 1 := by
  induction m with
  | zero =>
    have h0 : J.f 0 + J.f' 0 = 0 := by rw [J.f_zero, J.f'_zero]
    refine ⟨h0, ?_⟩
    cases hs : J.side 0 with
    | none => exact absurd hs h
    | some b =>
      cases b with
      | false => rw [(J.left 0 hs).2.1, (J.left 0 hs).2.2]; omega
      | true => rw [(J.right 0 hs).2.1, (J.right 0 hs).2.2]; omega
  | succ m ih =>
    have h0 := (ih (J.side_ne_none_of_le h (Nat.le_succ m))).2
    refine ⟨h0, ?_⟩
    cases hs : J.side (m + 1) with
    | none => exact absurd hs h
    | some b =>
      cases b with
      | false => rw [(J.left _ hs).2.1, (J.left _ hs).2.2]; omega
      | true => rw [(J.right _ hs).2.1, (J.right _ hs).2.2]; omega

/-- An interleaving of two finite sequences is finite. -/
theorem seq_finite (h : SeqFinite l) (h' : SeqFinite l') : SeqFinite J.seq := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨n', hn'⟩ := h'
  have hf : ∀ m, J.f m ≤ n := by
    intro m
    induction m with
    | zero => rw [J.f_zero]; exact Nat.zero_le _
    | succ m ih =>
      cases hs : J.side m with
      | none => rw [(J.stop m hs).2.2.1]; exact ih
      | some b =>
        cases b with
        | false =>
          rw [(J.left m hs).2.1]
          by_contra hlt
          exact (J.left m hs).1 (hn _ (by omega))
        | true => rw [(J.right m hs).2.2]; exact ih
  have hf' : ∀ m, J.f' m ≤ n' := by
    intro m
    induction m with
    | zero => rw [J.f'_zero]; exact Nat.zero_le _
    | succ m ih =>
      cases hs : J.side m with
      | none => rw [(J.stop m hs).2.2.2]; exact ih
      | some b =>
        cases b with
        | false => rw [(J.left m hs).2.2]; exact ih
        | true =>
          rw [(J.right m hs).2.1]
          by_contra hlt
          exact (J.right m hs).1 (hn' _ (by omega))
  refine ⟨n + n', fun m hm => ?_⟩
  unfold seq
  cases hs : J.side m with
  | none => rfl
  | some b =>
    have hsum := (J.f_add_f' (by rw [hs]; simp)).1
    have h1 := hf m
    have h2 := hf' m
    cases b with
    | false =>
      show l (J.f m) = none
      exact hn _ (by omega)
    | true =>
      show l' (J.f' m) = none
      exact hn' _ (by omega)

end SeqInterleaving

/-! ## An interleaving of two subsequences is the subsequence of an interleaving

"Take an interleaving of the two runs whose speech acts have the interleaving of the two
activities as their projection on `G`."  The two sequences are `ls false` and `ls true`.  At each
place the interleaving takes the next element of a sequence that can move: its next element is
not kept, or it is kept and is the next element of the interleaving `J` of the subsequences.  The
places take turns in which sequence they prefer, so each element of each sequence is taken. -/

section Lift
variable (sel : β → Option α) (ls : Bool → ℕ → Option β)
  (J : SeqInterleaving (subseq sel (ls false)) (subseq sel (ls true)))

/-- The number of the elements of the subsequence `b` before the place `j` of `J`. -/
def Jf (b : Bool) : ℕ → ℕ := if b then J.f' else J.f

/-- A place of the construction: the number of the elements taken of each sequence, and of
`J`. -/
structure Pos where
  p : Bool → ℕ
  j : ℕ

/-- The sequence `b` can move. -/
def Can (x : Pos) (b : Bool) : Prop :=
  ∃ y, ls b (x.p b) = some y ∧ (sel y = none ∨ J.side x.j = some b)

open Classical in
/-- The sequence that moves, with `par` preferred. -/
noncomputable def choice (par : Bool) (x : Pos) : Option Bool :=
  if Can sel ls J x par then some par else if Can sel ls J x (!par) then some (!par) else none

open Classical in
/-- The place after a move. -/
noncomputable def adv (x : Pos) : Option Bool → Pos
  | some b => ⟨Function.update x.p b (x.p b + 1), if Kept sel (ls b) (x.p b) then x.j + 1 else x.j⟩
  | none => x

/-- The sequence that the place `m` prefers. -/
def par (m : ℕ) : Bool := decide (m % 2 = 1)

/-- The places. -/
noncomputable def pos : ℕ → Pos
  | 0 => ⟨fun _ => 0, 0⟩
  | m + 1 => adv sel ls (pos m) (choice sel ls J (par m) (pos m))

/-- The sequence that moves at the place `m`. -/
noncomputable def sd (m : ℕ) : Option Bool := choice sel ls J (par m) (pos sel ls J m)

variable {sel ls J}

theorem Jf_side_some {b : Bool} {j : ℕ} (h : J.side j = some b) :
    subseq sel (ls b) (Jf sel ls J b j) ≠ none ∧ Jf sel ls J b (j + 1) = Jf sel ls J b j + 1 ∧
      Jf sel ls J (!b) (j + 1) = Jf sel ls J (!b) j := by
  cases b with
  | false => exact J.left j h
  | true => exact J.right j h

theorem Jf_side_none {j : ℕ} (h : J.side j = none) (b : Bool) :
    subseq sel (ls b) (Jf sel ls J b j) = none := by
  cases b with
  | false => exact (J.stop j h).1
  | true => exact (J.stop j h).2.1

theorem Jf_mono (b : Bool) {j j' : ℕ} (h : j ≤ j') : Jf sel ls J b j ≤ Jf sel ls J b j' := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    cases b with
    | false => exact J.f_le_succ n
    | true => exact J.f'_le_succ n

theorem Jf_fair (b : Bool) {k : ℕ} (h : subseq sel (ls b) k ≠ none) : ∃ j, k < Jf sel ls J b j := by
  cases b with
  | false => exact J.fair k h
  | true => exact J.fair' k h

theorem seq_of_side {b : Bool} {j : ℕ} (h : J.side j = some b) :
    J.seq j = subseq sel (ls b) (Jf sel ls J b j) := by
  unfold SeqInterleaving.seq
  rw [h]
  cases b <;> rfl

theorem choice_some {par : Bool} {x : Pos} {b : Bool} (h : choice sel ls J par x = some b) :
    Can sel ls J x b := by
  unfold choice at h
  split_ifs at h with h1 h2
  · cases h; exact h1
  · cases h; exact h2

theorem choice_none {par : Bool} {x : Pos} (h : choice sel ls J par x = none) (b : Bool) :
    ¬ Can sel ls J x b := by
  unfold choice at h
  split_ifs at h with h1 h2
  rcases Bool.eq_or_eq_not b par with rfl | rfl
  · exact h1
  · exact h2

theorem choice_pref {par : Bool} {x : Pos} (h : Can sel ls J x par) :
    choice sel ls J par x = some par := by
  simp [choice, h]

theorem choice_of_only {par : Bool} {x : Pos} {b : Bool} (h : Can sel ls J x b)
    (h' : ¬ Can sel ls J x (!b)) : choice sel ls J par x = some b := by
  rcases Bool.eq_or_eq_not par b with rfl | rfl
  · exact choice_pref h
  · simp [choice, h, h']

theorem adv_p_self (x : Pos) (b : Bool) : (adv sel ls x (some b)).p b = x.p b + 1 := by
  simp [adv]

theorem adv_p_other (x : Pos) (b : Bool) : (adv sel ls x (some b)).p (!b) = x.p (!b) := by
  simp [adv]

theorem adv_j_kept {x : Pos} {b : Bool} (h : Kept sel (ls b) (x.p b)) :
    (adv sel ls x (some b)).j = x.j + 1 := by
  simp [adv, h]

theorem adv_j_not_kept {x : Pos} {b : Bool} (h : ¬ Kept sel (ls b) (x.p b)) :
    (adv sel ls x (some b)).j = x.j := by
  simp [adv, h]

/-- The place agrees with `J`: the kept elements taken of each sequence are the elements taken of
its subsequence in `J`. -/
def Inv (sel : β → Option α) (ls : Bool → ℕ → Option β)
    (J : SeqInterleaving (subseq sel (ls false)) (subseq sel (ls true))) (x : Pos) : Prop :=
  ∀ b, cnt sel (ls b) (x.p b) = Jf sel ls J b x.j

variable (hcl : ∀ b, Closed (ls b))
include hcl

theorem can_of_side {x : Pos} (hinv : Inv sel ls J x) {b : Bool} (h : J.side x.j = some b) :
    Can sel ls J x b := by
  obtain ⟨M, hM, hc⟩ := exists_kept_of_subseq_ne_none (Jf_side_some h).1
  have hle : x.p b ≤ M := le_of_kept_of_cnt_eq hM (hc.trans (hinv b).symm)
  obtain ⟨y, hy, -⟩ := hM
  cases hx : ls b (x.p b) with
  | none => rw [(hcl b).of_le hx hle] at hy; cases hy
  | some y' => exact ⟨y', hx, Or.inr h⟩

theorem ended_of_not_can {x : Pos} (hinv : Inv sel ls J x) (hno : ∀ b, ¬ Can sel ls J x b)
    (b : Bool) : ls b (x.p b) = none := by
  have hside : J.side x.j = none := by
    cases hs : J.side x.j with
    | none => rfl
    | some b' => exact absurd (can_of_side hcl hinv hs) (hno b')
  cases hx : ls b (x.p b) with
  | none => rfl
  | some y =>
    exfalso
    cases hsel : sel y with
    | none => exact hno b ⟨y, hx, Or.inl hsel⟩
    | some z =>
      have h1 := subseq_cnt hx hsel
      rw [hinv b, Jf_side_none hside b] at h1
      cases h1

omit hcl in
theorem inv_adv {x : Pos} (hinv : Inv sel ls J x) {par : Bool} {c : Option Bool}
    (h : choice sel ls J par x = c) : Inv sel ls J (adv sel ls x c) := by
  cases c with
  | none => exact hinv
  | some b =>
    obtain ⟨y, hy, hor⟩ := choice_some h
    by_cases hk : Kept sel (ls b) (x.p b)
    · have hside : J.side x.j = some b := by
        rcases hor with h0 | h0
        · obtain ⟨y', hy', hs'⟩ := hk
          rw [hy] at hy'
          cases hy'
          exact absurd h0 hs'
        · exact h0
      obtain ⟨-, h1, h2⟩ := Jf_side_some hside
      intro b'
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      · rw [adv_p_self, adv_j_kept hk, cnt_succ_of_kept hk, hinv b', h1]
      · rw [adv_p_other, adv_j_kept hk, hinv (!b), h2]
    · intro b'
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      · rw [adv_p_self, adv_j_not_kept hk, cnt_succ_of_not_kept hk, hinv b']
      · rw [adv_p_other, adv_j_not_kept hk, hinv (!b)]

omit hcl in
theorem inv_pos (m : ℕ) : Inv sel ls J (pos sel ls J m) := by
  induction m with
  | zero =>
    intro b
    cases b with
    | false => exact J.f_zero.symm
    | true => exact J.f'_zero.symm
  | succ m ih => exact inv_adv ih rfl

omit hcl in
theorem pos_succ_none {m : ℕ} (h : sd sel ls J m = none) :
    pos sel ls J (m + 1) = pos sel ls J m := by
  show adv sel ls (pos sel ls J m) (sd sel ls J m) = _
  rw [h]; rfl

omit hcl in
theorem pos_succ_some {m : ℕ} {b : Bool} (h : sd sel ls J m = some b) :
    pos sel ls J (m + 1) = adv sel ls (pos sel ls J m) (some b) := by
  show adv sel ls (pos sel ls J m) (sd sel ls J m) = _
  rw [h]

omit hcl in
/-- One move: the sequence `b` stays, or it moves by one. -/
theorem pos_succ_p (m : ℕ) (b : Bool) :
    (pos sel ls J (m + 1)).p b = (pos sel ls J m).p b ∨
      (sd sel ls J m = some b ∧ (pos sel ls J (m + 1)).p b = (pos sel ls J m).p b + 1) := by
  cases hs : sd sel ls J m with
  | none => left; rw [pos_succ_none hs]
  | some b' =>
    rw [pos_succ_some hs]
    rcases Bool.eq_or_eq_not b b' with rfl | rfl
    · right; exact ⟨rfl, adv_p_self _ _⟩
    · left; exact adv_p_other _ _

omit hcl in
theorem pos_p_mono (b : Bool) {m m' : ℕ} (h : m ≤ m') :
    (pos sel ls J m).p b ≤ (pos sel ls J m').p b := by
  induction m', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rcases pos_succ_p (sel := sel) (ls := ls) (J := J) n b with h1 | ⟨-, h1⟩ <;> omega

omit hcl in
theorem pos_j_le_succ (m : ℕ) : (pos sel ls J m).j ≤ (pos sel ls J (m + 1)).j := by
  cases hs : sd sel ls J m with
  | none => rw [pos_succ_none hs]
  | some b =>
    rw [pos_succ_some hs]
    by_cases hk : Kept sel (ls b) ((pos sel ls J m).p b)
    · rw [adv_j_kept hk]; omega
    · rw [adv_j_not_kept hk]

omit hcl in
theorem pos_j_mono {m m' : ℕ} (h : m ≤ m') : (pos sel ls J m).j ≤ (pos sel ls J m').j := by
  induction m', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (pos_j_le_succ n)

omit hcl in
theorem par_or (b : Bool) (m : ℕ) : par m = b ∨ par (m + 1) = b := by
  unfold par
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> cases b <;> simp <;> omega

/-- Each element of each sequence is taken. -/
theorem fair_side (b : Bool) (k : ℕ) (hk : ls b k ≠ none) : ∃ m, k < (pos sel ls J m).p b := by
  by_contra hcon
  push Not at hcon
  -- the sequence `b` stays at `i0` from `m0` on
  obtain ⟨m0, hm0⟩ := exists_stable (fun m => (pos sel ls J m).p b)
    (fun m => pos_p_mono b (Nat.le_succ m)) k hcon
  set i0 := (pos sel ls J m0).p b with hi0
  have hi0k : i0 ≤ k := hcon m0
  obtain ⟨y, hy⟩ : ∃ y, ls b i0 = some y := by
    cases hx : ls b i0 with
    | none => exact absurd ((hcl b).of_le hx hi0k) hk
    | some y => exact ⟨y, rfl⟩
  have hnotb : ∀ m, m0 ≤ m → sd sel ls J m ≠ some b := by
    intro m hm hs
    have h1 := hm0 m hm
    have h2 := hm0 (m + 1) (by omega)
    rw [pos_succ_some hs, adv_p_self] at h2
    omega
  -- its next element is kept
  have hnocan : ∀ m, m0 ≤ m → par m = b → ¬ Can sel ls J (pos sel ls J m) b := by
    intro m hm hp hc
    apply hnotb m hm
    have := choice_pref (par := par m) (x := pos sel ls J m) (hp ▸ hc)
    rw [hp] at this
    unfold sd
    rw [hp]; exact this
  have hsel : sel y ≠ none := by
    intro h0
    rcases par_or b m0 with hp | hp
    · exact hnocan m0 le_rfl hp ⟨y, hy, Or.inl h0⟩
    · refine hnocan (m0 + 1) (by omega) hp ⟨y, ?_, Or.inl h0⟩
      have := hm0 (m0 + 1) (by omega)
      rw [this]; exact hy
  have hK : Kept sel (ls b) i0 := ⟨y, hy, hsel⟩
  -- so `J` stays from some place on
  obtain ⟨j0, hj0⟩ := Jf_fair (J := J) b hK.subseq_ne_none
  have hjb : ∀ m, (pos sel ls J (m0 + m)).j ≤ j0 := by
    intro m
    by_contra hlt
    have h1 := Jf_mono (J := J) b (show j0 ≤ (pos sel ls J (m0 + m)).j by omega)
    have h2 := inv_pos (sel := sel) (ls := ls) (J := J) (m0 + m) b
    have h3 := hm0 (m0 + m) (by omega)
    rw [h3] at h2
    omega
  obtain ⟨d1, hd1⟩ := exists_stable (fun m => (pos sel ls J (m0 + m)).j)
    (fun m => pos_j_le_succ (m0 + m)) j0 hjb
  set m1 := m0 + d1 with hm1
  set j1 := (pos sel ls J m1).j with hj1
  have hp1 : ∀ m, m1 ≤ m → (pos sel ls J m).p b = i0 := fun m hm => hm0 m (by omega)
  have hjj : ∀ m, m1 ≤ m → (pos sel ls J m).j = j1 := by
    intro m hm
    have := hd1 (m - m0) (by omega)
    rw [show m0 + (m - m0) = m by omega] at this
    exact this
  -- the next element of `J` is of the other sequence
  have hsideb : J.side j1 ≠ some b := by
    intro hs
    rcases par_or b m1 with hp | hp
    · refine hnocan m1 (by omega) hp ⟨y, ?_, Or.inr ?_⟩
      · rw [hp1 m1 le_rfl]; exact hy
      · exact hs
    · refine hnocan (m1 + 1) (by omega) hp ⟨y, ?_, Or.inr ?_⟩
      · rw [hp1 (m1 + 1) (by omega)]; exact hy
      · rw [hjj (m1 + 1) (by omega)]; exact hs
  have hside : J.side j1 = some (!b) := by
    cases hs : J.side j1 with
    | none =>
      have h1 := Jf_side_none hs b
      have h2 := inv_pos (sel := sel) (ls := ls) (J := J) m1 b
      rw [hp1 m1 le_rfl] at h2
      rw [← hj1] at h2
      rw [← h2] at h1
      exact absurd h1 hK.subseq_ne_none
    | some c =>
      rcases Bool.eq_or_eq_not c b with rfl | rfl
      · exact absurd hs hsideb
      · rfl
  have hsd : ∀ m, m1 ≤ m → sd sel ls J m = some (!b) := by
    intro m hm
    apply choice_of_only
    · exact can_of_side hcl (inv_pos m) (by rw [hjj m hm]; exact hside)
    · rw [Bool.not_not]
      rintro ⟨y', hy', hor⟩
      rw [hp1 m hm, hy] at hy'
      cases hy'
      rcases hor with h0 | h0
      · exact hsel h0
      · rw [hjj m hm] at h0; exact hsideb h0
  have hadv : ∀ d, (pos sel ls J (m1 + d)).p (!b) = (pos sel ls J m1).p (!b) + d := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, pos_succ_some (hsd (m1 + d) (by omega)), adv_p_self, ih]
      omega
  -- and it is taken: a contradiction
  obtain ⟨M, hM, hc⟩ := exists_kept_of_subseq_ne_none (Jf_side_some hside).1
  have hinv := inv_pos (sel := sel) (ls := ls) (J := J) m1 (!b)
  rw [← hj1] at hinv
  have hle : (pos sel ls J m1).p (!b) ≤ M := le_of_kept_of_cnt_eq hM (hc.trans hinv.symm)
  have hpM : (pos sel ls J (m1 + (M - (pos sel ls J m1).p (!b)))).p (!b) = M := by
    rw [hadv]; omega
  have hstep := pos_succ_some (hsd (m1 + (M - (pos sel ls J m1).p (!b))) (by omega))
  have hjn := congrArg Pos.j hstep
  rw [adv_j_kept (by rw [hpM]; exact hM), hjj _ (by omega), hjj _ (by omega)] at hjn
  omega

/-- The interleaving of the two sequences. -/
noncomputable def lift : SeqInterleaving (ls false) (ls true) where
  f m := (pos sel ls J m).p false
  f' m := (pos sel ls J m).p true
  side := sd sel ls J
  f_zero := rfl
  f'_zero := rfl
  left := by
    intro m h
    obtain ⟨y, hy, -⟩ := choice_some h
    refine ⟨by rw [hy]; simp, ?_, ?_⟩
    · rw [pos_succ_some h]; exact adv_p_self _ _
    · rw [pos_succ_some h]; exact adv_p_other _ false
  right := by
    intro m h
    obtain ⟨y, hy, -⟩ := choice_some h
    refine ⟨by rw [hy]; simp, ?_, ?_⟩
    · rw [pos_succ_some h]; exact adv_p_self _ _
    · rw [pos_succ_some h]; exact adv_p_other _ true
  stop := by
    intro m h
    have hno := choice_none h
    refine ⟨ended_of_not_can hcl (inv_pos m) hno false, ended_of_not_can hcl (inv_pos m) hno true,
      ?_, ?_⟩
    · rw [pos_succ_none h]
    · rw [pos_succ_none h]
  fair := fair_side hcl false
  fair' := fair_side hcl true

theorem lift_seq_some {m : ℕ} {b : Bool} (h : sd sel ls J m = some b) :
    (lift (J := J) hcl).seq m = ls b ((pos sel ls J m).p b) := by
  unfold SeqInterleaving.seq
  show (match sd sel ls J m with
    | some false => ls false ((pos sel ls J m).p false)
    | some true => ls true ((pos sel ls J m).p true)
    | none => none) = _
  rw [h]
  cases b <;> rfl

theorem lift_seq_none {m : ℕ} (h : sd sel ls J m = none) : (lift (J := J) hcl).seq m = none := by
  unfold SeqInterleaving.seq
  show (match sd sel ls J m with
    | some false => ls false ((pos sel ls J m).p false)
    | some true => ls true ((pos sel ls J m).p true)
    | none => none) = _
  rw [h]

theorem lift_cnt (m : ℕ) : cnt sel (lift (J := J) hcl).seq m = (pos sel ls J m).j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases hs : sd sel ls J m with
    | none =>
      have hk : ¬ Kept sel (lift (J := J) hcl).seq m := by
        rintro ⟨y, hy, -⟩
        rw [lift_seq_none hcl hs] at hy
        cases hy
      rw [cnt_succ_of_not_kept hk, pos_succ_none hs, ih]
    | some b =>
      have hkk : Kept sel (lift (J := J) hcl).seq m ↔ Kept sel (ls b) ((pos sel ls J m).p b) := by
        unfold Kept
        rw [lift_seq_some hcl hs]
      rw [pos_succ_some hs]
      by_cases hk : Kept sel (ls b) ((pos sel ls J m).p b)
      · rw [cnt_succ_of_kept (hkk.2 hk), adv_j_kept hk, ih]
      · rw [cnt_succ_of_not_kept (fun h => hk (hkk.1 h)), adv_j_not_kept hk, ih]

omit hcl in
/-- Between a place where the sequence `b` is at most at `M` and a place where it is past `M`,
it moves from `M`. -/
theorem exists_step (b : Bool) {m0 m1 M : ℕ} (h0 : (pos sel ls J m0).p b ≤ M)
    (h1 : M < (pos sel ls J m1).p b) :
    ∃ m, m0 ≤ m ∧ (pos sel ls J m).p b = M ∧ sd sel ls J m = some b := by
  induction m1 with
  | zero =>
    have : (pos sel ls J 0).p b = 0 := rfl
    omega
  | succ m1 ih =>
    by_cases hlt : M < (pos sel ls J m1).p b
    · exact ih hlt
    · rcases pos_succ_p (sel := sel) (ls := ls) (J := J) m1 b with h2 | ⟨h2, h3⟩
      · omega
      · refine ⟨m1, ?_, by omega, h2⟩
        by_contra hm
        have := pos_p_mono (sel := sel) (ls := ls) (J := J) b (show m1 + 1 ≤ m0 by omega)
        omega

/-- Each place of `J` with an element is reached, and its element is then taken. -/
theorem reach_j (k : ℕ) (hk : J.side k ≠ none) :
    ∃ m b, (pos sel ls J m).j = k ∧ sd sel ls J m = some b ∧ J.side k = some b ∧
      Kept sel (ls b) ((pos sel ls J m).p b) := by
  have key : ∀ k m0, (pos sel ls J m0).j = k → J.side k ≠ none →
      ∃ m b, (pos sel ls J m).j = k ∧ sd sel ls J m = some b ∧ J.side k = some b ∧
        Kept sel (ls b) ((pos sel ls J m).p b) := by
    intro k m0 hm0 hk
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hk
    obtain ⟨hne, hf1, -⟩ := Jf_side_some hb
    obtain ⟨M, hM, hc⟩ := exists_kept_of_subseq_ne_none hne
    have hinv0 := inv_pos (sel := sel) (ls := ls) (J := J) m0 b
    rw [hm0] at hinv0
    have hle : (pos sel ls J m0).p b ≤ M := le_of_kept_of_cnt_eq hM (hc.trans hinv0.symm)
    obtain ⟨m1, hm1⟩ := fair_side (J := J) hcl b M (by obtain ⟨y, hy, -⟩ := hM; rw [hy]; simp)
    obtain ⟨m, hm, hpm, hsm⟩ := exists_step b hle hm1
    refine ⟨m, b, ?_, hsm, hb, by rw [hpm]; exact hM⟩
    have hinv := inv_pos (sel := sel) (ls := ls) (J := J) m b
    rw [hpm, hc] at hinv
    have hge := pos_j_mono (sel := sel) (ls := ls) (J := J) hm
    rw [hm0] at hge
    by_contra hne'
    have := Jf_mono (J := J) b (show k + 1 ≤ (pos sel ls J m).j by omega)
    omega
  induction k with
  | zero => exact key 0 0 rfl hk
  | succ k ih =>
    obtain ⟨m, b, hj, hs, -, hkept⟩ := ih (J.side_ne_none_of_le hk (Nat.le_succ k))
    refine key (k + 1) (m + 1) ?_ hk
    rw [pos_succ_some hs, adv_j_kept hkept, hj]

/-- The subsequence of the interleaving is the interleaving of the subsequences. -/
theorem lift_subseq : subseq sel (lift (J := J) hcl).seq = J.seq := by
  funext k
  apply Option.ext
  intro x
  constructor
  · intro h
    obtain ⟨m, y, hy, hx, hc⟩ := subseq_eq_some.1 h
    rw [lift_cnt] at hc
    cases hs : sd sel ls J m with
    | none => rw [lift_seq_none hcl hs] at hy; cases hy
    | some b =>
      rw [lift_seq_some hcl hs] at hy
      obtain ⟨y', hy', hor⟩ := choice_some hs
      rw [hy] at hy'
      cases hy'
      have hside : J.side k = some b := by
        rcases hor with h0 | h0
        · rw [hx] at h0; cases h0
        · rw [← hc]; exact h0
      rw [seq_of_side hside, ← hc, ← inv_pos (sel := sel) (ls := ls) (J := J) m b]
      exact subseq_cnt hy hx
  · intro h
    have hk : J.side k ≠ none := by
      intro h0
      unfold SeqInterleaving.seq at h
      rw [h0] at h
      cases h
    obtain ⟨m, b, hj, hs, hside, y, hy, hsel⟩ := reach_j hcl k hk
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hsel
    have h1 := subseq_cnt hy hz
    rw [inv_pos (sel := sel) (ls := ls) (J := J) m b, hj, ← seq_of_side hside, h] at h1
    cases h1
    exact subseq_eq_some.2 ⟨m, y, by rw [lift_seq_some hcl hs]; exact hy, hz,
      by rw [lift_cnt, hj]⟩

end Lift

/-- An interleaving of the subsequences of two sequences is the subsequence of an interleaving of
the two sequences. -/
theorem exists_interleaving_of_subseq (sel : β → Option α) {l l' : ℕ → Option β} (hl : Closed l)
    (hl' : Closed l') {s s' : ℕ → Option α} (hs : s = subseq sel l) (hs' : s' = subseq sel l')
    (J : SeqInterleaving s s') : ∃ I : SeqInterleaving l l', subseq sel I.seq = J.seq := by
  subst hs hs'
  have hcl : ∀ b, Closed ((fun b => if b then l' else l : Bool → ℕ → Option β) b) := by
    intro b
    cases b
    · exact hl
    · exact hl'
  exact ⟨lift (sel := sel) (ls := fun b => if b then l' else l) (J := J) hcl, lift_subseq hcl⟩

end Grassroots.Calculus
