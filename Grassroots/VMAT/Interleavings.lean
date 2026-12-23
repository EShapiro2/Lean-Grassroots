/-
Volition-Guarded Multiagent Atomic Transactions: an interleaving of two runs is a safe run, and a
live run, of a third system.  The two arguments, Safety and Liveness, of the proof of the
Proposition on oblivious transactions-based protocols, which the proofs of Lemma (Interleaving
Safety) and of the Proposition on oblivious volitional protocols repeat.
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b, sections/appendix-proofs.tex.
-/
import Grassroots.VMAT.Protocols

namespace Grassroots.VMAT

open Grassroots.Calculus (Closed SeqFinite SeqPrefix)

variable {Ag A : Type} [Inhabited A]

open Classical in
/-- The configuration with `c` at the agents of `P` and `d` at the other agents. -/
noncomputable def glue (P : Set Ag) (c d : Ag → A) : Ag → A := fun p => if p ∈ P then c p else d p

omit [Inhabited A] in
theorem glue_mem {P : Set Ag} {c d : Ag → A} {p : Ag} (hp : p ∈ P) : glue P c d p = c p := by
  simp [glue, hp]

omit [Inhabited A] in
theorem glue_not_mem {P : Set Ag} {c d : Ag → A} {p : Ag} (hp : p ∉ P) : glue P c d p = d p := by
  simp [glue, hp]

namespace IsInterleavingBy
variable {P P' : Set Ag} {r r' e : ℕ → Option (Ag → A)} {i j : ℕ → ℕ}

theorem e_ne_none_of_le (h : IsInterleavingBy P P' r r' e i j) {a b : ℕ} (hb : e b ≠ none)
    (hab : a ≤ b) : e a ≠ none := fun ha => hb (h.closed.of_le ha hab)

theorem i_mono (h : IsInterleavingBy P P' r r' e i j) {a b : ℕ} (hb : e b ≠ none) (hab : a ≤ b) :
    i a ≤ i b := by
  induction b with
  | zero => have : a = 0 := by omega
            rw [this]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with hlt | hge
    · have := ih (h.e_ne_none_of_le hb (by omega)) (by omega)
      rcases h.step b hb with hs | hs <;> omega
    · have : a = b + 1 := by omega
      rw [this]

theorem j_mono (h : IsInterleavingBy P P' r r' e i j) {a b : ℕ} (hb : e b ≠ none) (hab : a ≤ b) :
    j a ≤ j b := by
  induction b with
  | zero => have : a = 0 := by omega
            rw [this]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with hlt | hge
    · have := ih (h.e_ne_none_of_le hb (by omega)) (by omega)
      rcases h.step b hb with hs | hs <;> omega
    · have : a = b + 1 := by omega
      rw [this]

/-- "The indices `i_ℓ` over the suffix cover a tail of `r`." -/
theorem cover (h : IsInterleavingBy P P' r r' e i j) {n m : ℕ} (hn : e n ≠ none) (hm : i n ≤ m)
    (hr : r m ≠ none) : ∃ k, n ≤ k ∧ e k ≠ none ∧ i k = m := by
  obtain ⟨k, hk, hik⟩ := h.all m hr
  rcases Nat.lt_or_ge k n with hlt | hge
  · have := h.i_mono hn (Nat.le_of_lt hlt)
    exact ⟨n, le_rfl, hn, by omega⟩
  · exact ⟨k, hge, hk, hik⟩

theorem cover' (h : IsInterleavingBy P P' r r' e i j) {n m : ℕ} (hn : e n ≠ none) (hm : j n ≤ m)
    (hr : r' m ≠ none) : ∃ k, n ≤ k ∧ e k ≠ none ∧ j k = m := by
  obtain ⟨k, hk, hjk⟩ := h.all' m hr
  rcases Nat.lt_or_ge k n with hlt | hge
  · have := h.j_mono hn (Nat.le_of_lt hlt)
    exact ⟨n, le_rfl, hn, by omega⟩
  · exact ⟨k, hge, hk, hjk⟩

/-- A transition of the tail of `r` is a `P`-step of the suffix. -/
theorem pstep (h : IsInterleavingBy P P' r r' e i j) {n m : ℕ} (hn : e n ≠ none) (hm : i n ≤ m)
    (hr : r (m + 1) ≠ none) :
    ∃ k, n ≤ k ∧ e (k + 1) ≠ none ∧ i k = m ∧ i (k + 1) = m + 1 ∧ j (k + 1) = j k := by
  classical
  have hex : ∃ k, e k ≠ none ∧ i k = m + 1 := h.all (m + 1) hr
  have hsp := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, h.i0] at hsp
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [hk] at hsp
  have hmin : ¬ (e k ≠ none ∧ i k = m + 1) := Nat.find_min hex (by omega)
  have hek : e k ≠ none := h.e_ne_none_of_le hsp.1 (by omega)
  have hstep : i (k + 1) = i k + 1 ∧ j (k + 1) = j k := by
    rcases h.step k hsp.1 with hs | hs
    · exact hs
    · exact absurd ⟨hek, by have := hsp.2; simp only [Nat.succ_eq_add_one] at this; omega⟩ hmin
  have hik : i k = m := by have := hsp.2; simp only [Nat.succ_eq_add_one] at this; omega
  refine ⟨k, ?_, hsp.1, hik, by omega, hstep.2⟩
  by_contra hlt
  have := h.i_mono hn (show k + 1 ≤ n by omega)
  omega

theorem pstep' (h : IsInterleavingBy P P' r r' e i j) {n m : ℕ} (hn : e n ≠ none) (hm : j n ≤ m)
    (hr : r' (m + 1) ≠ none) :
    ∃ k, n ≤ k ∧ e (k + 1) ≠ none ∧ j k = m ∧ j (k + 1) = m + 1 ∧ i (k + 1) = i k := by
  classical
  have hex : ∃ k, e k ≠ none ∧ j k = m + 1 := h.all' (m + 1) hr
  have hsp := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, h.j0] at hsp
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [hk] at hsp
  have hmin : ¬ (e k ≠ none ∧ j k = m + 1) := Nat.find_min hex (by omega)
  have hek : e k ≠ none := h.e_ne_none_of_le hsp.1 (by omega)
  have hstep : j (k + 1) = j k + 1 ∧ i (k + 1) = i k := by
    rcases h.step k hsp.1 with hs | hs
    · exact absurd ⟨hek, by have := hsp.2; simp only [Nat.succ_eq_add_one] at this; omega⟩ hmin
    · exact ⟨hs.2, hs.1⟩
  have hjk : j k = m := by have := hsp.2; simp only [Nat.succ_eq_add_one] at this; omega
  refine ⟨k, ?_, hsp.1, hjk, by omega, hstep.2⟩
  by_contra hlt
  have := h.j_mono hn (show k + 1 ≤ n by omega)
  omega

/-- `e_k` is the configuration of `r` at `i_k` with that of `r'` at `j_k`. -/
theorem eq_glue (h : IsInterleavingBy P P' r r' e i j)
    (hout' : ∀ d k, r' k = some d → ∀ p, p ∉ P' → d p = default) {k : ℕ} {ek : Ag → A}
    (hk : e k = some ek) : ∃ c d, r (i k) = some c ∧ r' (j k) = some d ∧ ek = glue P c d := by
  obtain ⟨c, d, hc, hd, h1, h2, h3⟩ := h.agree k ek hk
  refine ⟨c, d, hc, hd, ?_⟩
  funext p
  by_cases hp : p ∈ P
  · rw [glue_mem hp, h1 p hp]
  · rw [glue_not_mem hp]
    by_cases hp' : p ∈ P'
    · exact h2 p hp'
    · rw [h3 p hp hp', hout' d _ hd p hp']

end IsInterleavingBy

section Generic
variable {TP TP' TU : TransSys (Ag → A)} {P P' : Set Ag} {r r' e : ℕ → Option (Ag → A)}
  {i j : ℕ → ℕ}

/-- Safety: an interleaving of a safe run of the one system and a safe run of the other is a safe
run of the third, if each transition of the one, with the agents of the other stationary, is a
transition of the third. -/
theorem interleaving_safe (hr : TP.IsRun r) (hs : TP.Safe r) (hr' : TP'.IsRun r')
    (hs' : TP'.Safe r') (h : IsInterleavingBy P P' r r' e i j)
    (hout' : ∀ d, d ∈ TP'.states → ∀ p, p ∉ P' → d p = default)
    (hinit : glue P TP.init TP'.init = TU.init)
    (hl : ∀ c c' d, (c, c') ∈ TP.T → d ∈ TP'.states → (glue P c d, glue P c' d) ∈ TU.T)
    (hl' : ∀ c d d', c ∈ TP.states → (d, d') ∈ TP'.T → (glue P c d, glue P c d') ∈ TU.T) :
    TU.IsRun e ∧ TU.Safe e := by
  have hout : ∀ d k, r' k = some d → ∀ p, p ∉ P' → d p = default :=
    fun d k hd => hout' d (hr'.1.mem k d hd)
  have he0 : e 0 = some TU.init := by
    obtain ⟨k, hk, -⟩ := h.all 0 hr.1.nonempty
    obtain ⟨e0, he0⟩ := Option.ne_none_iff_exists'.1 (h.e_ne_none_of_le hk (Nat.zero_le k))
    obtain ⟨c, d, hc, hd, rfl⟩ := h.eq_glue hout he0
    rw [h.i0, hr.2] at hc
    rw [h.j0, hr'.2] at hd
    rw [he0, ← Option.some.inj hc, ← Option.some.inj hd, hinit]
  have hsafe : TU.Safe e := by
    intro n s s' hn hn'
    obtain ⟨c, d, hc, hd, rfl⟩ := h.eq_glue hout hn
    obtain ⟨c', d', hc', hd', rfl⟩ := h.eq_glue hout hn'
    rcases h.step n (by rw [hn']; simp) with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hi] at hc'
      rw [hj, hd] at hd'
      rw [← Option.some.inj hd']
      exact hl c c' d (hs _ c c' hc hc') (hr'.1.mem _ d hd)
    · rw [hi, hc] at hc'
      rw [hj] at hd'
      rw [← Option.some.inj hc']
      exact hl' c d d' (hr.1.mem _ c hc) (hs' _ d d' hd hd')
  refine ⟨⟨⟨h.closed, by rw [he0]; simp, ?_⟩, he0⟩, hsafe⟩
  intro n
  induction n with
  | zero =>
    intro s hs0
    rw [he0] at hs0
    rw [← Option.some.inj hs0]
    exact TU.init_mem
  | succ n ih =>
    intro s hsn
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.1
      (h.e_ne_none_of_le (by rw [hsn]; simp) (Nat.le_succ n))
    exact (TU.T_states _ (hsafe n s0 s hs0 hsn)).2

/-- The class of `x` in the third system is of the side of the first: its members enabled in a
configuration of an interleaving are of one class of the first system, enabled in its
configuration, and a transition of that class is, in the interleaving, a member of the class of
`x`. -/
def SideP (TP TP' TU : TransSys (Ag → A)) (P : Set Ag) (x : (Ag → A) × (Ag → A)) : Prop :=
  ∃ K : (Ag → A) × (Ag → A) → Prop, (∀ y y', K y → K y' → TP.rel y y') ∧
    (∀ c d, c ∈ TP.states → d ∈ TP'.states → TU.ClassEnabled x (glue P c d) →
      ∃ y, K y ∧ TP.ClassEnabled y c) ∧
    ∀ y c c' d, K y → TP.rel y (c, c') → d ∈ TP'.states → TU.rel x (glue P c d, glue P c' d)

/-- The class of `x` in the third system is of the side of the second. -/
def SideP' (TP TP' TU : TransSys (Ag → A)) (P : Set Ag) (x : (Ag → A) × (Ag → A)) : Prop :=
  ∃ K : (Ag → A) × (Ag → A) → Prop, (∀ y y', K y → K y' → TP'.rel y y') ∧
    (∀ c d, c ∈ TP.states → d ∈ TP'.states → TU.ClassEnabled x (glue P c d) →
      ∃ y, K y ∧ TP'.ClassEnabled y d) ∧
    ∀ y c d d', K y → TP'.rel y (d, d') → c ∈ TP.states → TU.rel x (glue P c d, glue P c d')

/-- Liveness: an interleaving of a live run of the one system and a live run of the other is a
live run of the third, if each class of the third is of the side of the one, or of the side of the
other, or is enabled in no configuration of the interleaving. -/
theorem interleaving_live (hr : TP.IsRun r) (hlive : TP.Live r) (hr' : TP'.IsRun r')
    (hlive' : TP'.Live r') (h : IsInterleavingBy P P' r r' e i j)
    (hout' : ∀ d, d ∈ TP'.states → ∀ p, p ∉ P' → d p = default)
    (hside : ∀ x, TU.rel x x → SideP TP TP' TU P x ∨ SideP' TP TP' TU P x ∨
      ∀ k ek, e k = some ek → ¬ TU.ClassEnabled x ek) : TU.Live e := by
  have hout : ∀ d k, r' k = some d → ∀ p, p ∉ P' → d p = default :=
    fun d k hd => hout' d (hr'.1.mem k d hd)
  rintro ⟨x, hxx, n, hn, hen, hno⟩
  obtain ⟨en, hen0⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨c0, d0, hc0, hd0, rfl⟩ := h.eq_glue hout hen0
  rcases hside x hxx with ⟨K, hK, hEn, hTk⟩ | ⟨K, hK, hEn, hTk⟩ | hnever
  · obtain ⟨y0, hy0, s0, hys0⟩ := hEn c0 d0 (hr.1.mem _ _ hc0) (hr'.1.mem _ _ hd0)
      (hen n _ le_rfl hen0)
    have hy00 : TP.rel y0 y0 := TP.trans _ _ _ hys0 (TP.symm _ _ hys0)
    apply hlive
    refine ⟨y0, hy00, i n, by rw [hc0]; simp, ?_, ?_⟩
    · intro m s hm hs
      obtain ⟨k, hk, hek, hik⟩ := h.cover hn hm (by rw [hs]; simp)
      obtain ⟨ek, hek'⟩ := Option.ne_none_iff_exists'.1 hek
      obtain ⟨c, d, hc, hd, rfl⟩ := h.eq_glue hout hek'
      rw [hik, hs] at hc
      rw [← Option.some.inj hc] at hek'
      obtain ⟨y, hy, s', hys'⟩ := hEn s d (hr.1.mem _ _ hs) (hr'.1.mem _ _ hd)
        (hen k _ hk hek')
      exact ⟨s', TP.trans _ _ _ (hK y0 y hy0 hy) hys'⟩
    · intro m s s' hm hs hs' hrel
      obtain ⟨k, hk, hek1, hik, hik1, hjk⟩ := h.pstep hn hm (by rw [hs']; simp)
      obtain ⟨ek1, hek1'⟩ := Option.ne_none_iff_exists'.1 hek1
      obtain ⟨ek, hek'⟩ := Option.ne_none_iff_exists'.1 (h.e_ne_none_of_le hek1 (Nat.le_succ k))
      obtain ⟨c, d, hc, hd, rfl⟩ := h.eq_glue hout hek'
      obtain ⟨c', d', hc', hd', rfl⟩ := h.eq_glue hout hek1'
      rw [hik, hs] at hc
      rw [hik1, hs'] at hc'
      rw [hjk, hd] at hd'
      rw [← Option.some.inj hc] at hek'
      rw [← Option.some.inj hc', ← Option.some.inj hd'] at hek1'
      exact hno k _ _ hk hek' hek1' (hTk y0 s s' d hy0 hrel (hr'.1.mem _ _ hd))
  · obtain ⟨y0, hy0, s0, hys0⟩ := hEn c0 d0 (hr.1.mem _ _ hc0) (hr'.1.mem _ _ hd0)
      (hen n _ le_rfl hen0)
    have hy00 : TP'.rel y0 y0 := TP'.trans _ _ _ hys0 (TP'.symm _ _ hys0)
    apply hlive'
    refine ⟨y0, hy00, j n, by rw [hd0]; simp, ?_, ?_⟩
    · intro m s hm hs
      obtain ⟨k, hk, hek, hjk⟩ := h.cover' hn hm (by rw [hs]; simp)
      obtain ⟨ek, hek'⟩ := Option.ne_none_iff_exists'.1 hek
      obtain ⟨c, d, hc, hd, rfl⟩ := h.eq_glue hout hek'
      rw [hjk, hs] at hd
      rw [← Option.some.inj hd] at hek'
      obtain ⟨y, hy, s', hys'⟩ := hEn c s (hr.1.mem _ _ hc) (hr'.1.mem _ _ hs)
        (hen k _ hk hek')
      exact ⟨s', TP'.trans _ _ _ (hK y0 y hy0 hy) hys'⟩
    · intro m s s' hm hs hs' hrel
      obtain ⟨k, hk, hek1, hjk, hjk1, hik⟩ := h.pstep' hn hm (by rw [hs']; simp)
      obtain ⟨ek1, hek1'⟩ := Option.ne_none_iff_exists'.1 hek1
      obtain ⟨ek, hek'⟩ := Option.ne_none_iff_exists'.1 (h.e_ne_none_of_le hek1 (Nat.le_succ k))
      obtain ⟨c, d, hc, hd, rfl⟩ := h.eq_glue hout hek'
      obtain ⟨c', d', hc', hd', rfl⟩ := h.eq_glue hout hek1'
      rw [hjk, hs] at hd
      rw [hjk1, hs'] at hd'
      rw [hik, hc] at hc'
      rw [← Option.some.inj hd] at hek'
      rw [← Option.some.inj hc', ← Option.some.inj hd'] at hek1'
      exact hno k _ _ hk hek' hek1' (hTk y0 c s s' hy0 hrel (hr.1.mem _ _ hc))
  · exact hnever n _ hen0 (hen n _ le_rfl hen0)

end Generic

end Grassroots.VMAT
