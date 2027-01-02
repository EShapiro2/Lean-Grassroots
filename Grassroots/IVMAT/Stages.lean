/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): a run
of `M(𝒢)` from stages, each a finite sequence of transitions.
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex, the proof of Proposition
(Completeness).
-/
import Grassroots.IVMAT.Rest

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag]

/-! ## Finite sequences of transitions -/

/-- The acts that a transition of `M(𝒢)` takes, by Decide with the commit. -/
def PLabel.takes : PLabel Ag Vol A → List A
  | .loc _ (.commit _ g) => [g]
  | _ => []

/-- `L` has the labels and the states of a finite sequence of transitions from `s` to `s'`,
none of which gives up an act. -/
def Exec (S : Sys Ag Atom Vol A) : PState Ag Atom Vol A → List (PLabel Ag Vol A × PState Ag Atom Vol A) →
    PState Ag Atom Vol A → Prop
  | s, [], s' => s = s'
  | s, (l, t) :: L, s' => (PStep S s l t ∧ ∀ g, ¬ GivesUp S s.conf g l) ∧ Exec S t L s'

theorem Exec.append {s t u : PState Ag Atom Vol A} {L L' : List (PLabel Ag Vol A × PState Ag Atom Vol A)}
    (h : Exec S s L t) (h' : Exec S t L' u) : Exec S s (L ++ L') u := by
  induction L generalizing s with
  | nil => cases h; exact h'
  | cons a L ih => exact ⟨h.1, ih h.2⟩

/-- A finite sequence of transitions from `s` to `s'` takes the acts `as`, in their order. -/
def Goes (S : Sys Ag Atom Vol A) (s : PState Ag Atom Vol A) (as : List A) (s' : PState Ag Atom Vol A) : Prop :=
  ∃ L, Exec S s L s' ∧ L.flatMap (fun x => x.1.takes) = as

theorem Goes.refl (s : PState Ag Atom Vol A) : Goes S s [] s := ⟨[], rfl, rfl⟩

theorem Goes.trans {s t u : PState Ag Atom Vol A} {as bs : List A} (h : Goes S s as t)
    (h' : Goes S t bs u) : Goes S s (as ++ bs) u := by
  obtain ⟨L, h1, rfl⟩ := h
  obtain ⟨L', h2, rfl⟩ := h'
  exact ⟨L ++ L', h1.append h2, by simp⟩

theorem Goes.one {s t : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (h : PStep S s l t)
    (hk : ∀ g, ¬ GivesUp S s.conf g l := by exact fun _ => id) : Goes S s l.takes t := ⟨[(l, t)], ⟨⟨h, hk⟩, rfl⟩, by simp⟩

theorem Goes.quietly {s t u : PState Ag Atom Vol A} {as : List A} (h : Goes S s [] t)
    (h' : Goes S t as u) : Goes S s as u := h.trans h'

/-- A finite set of agents is taken in one by one. -/
theorem Goes.each [Finite Ag] {s : Set Ag → PState Ag Atom Vol A} (V : Set Ag)
    (h : ∀ Y y, y ∈ V → y ∉ Y → Goes S (s Y) [] (s (insert y Y))) : Goes S (s ∅) [] (s V) := by
  have key : ∀ F : Set Ag, F ⊆ V → Goes S (s ∅) [] (s F) := by
    intro F
    induction F, Set.toFinite F using Set.Finite.induction_on with
    | empty => exact fun _ => .refl _
    | @insert a F hn _ ih =>
      intro hF
      exact (ih fun x hx => hF (.inr hx)).trans (h F a (hF (.inl rfl)) hn)
  exact key V subset_rfl

/-- A list of labels with the states that they lead to. -/
abbrev Seg (Ag Atom Vol A : Type) := List (PLabel Ag Vol A × PState Ag Atom Vol A)

/-- The acts that the transitions of a list take. -/
def Seg.takes (L : Seg Ag Atom Vol A) : List A := L.flatMap fun x => x.1.takes

/-! ## The stages one after the other, with idle steps -/

/-- The state, the rest of the stage, and the number of the next stage. -/
structure Mach (Ag Atom Vol A : Type) where
  cur : PState Ag Atom Vol A
  rest : Seg Ag Atom Vol A
  next : ℕ

variable (segs : ℕ → Seg Ag Atom Vol A)

/-- One transition of the stage, or the start of the next stage. -/
def Mach.go (m : Mach Ag Atom Vol A) : Mach Ag Atom Vol A :=
  match m.rest with
  | [] => ⟨m.cur, segs m.next, m.next + 1⟩
  | (_, t) :: L => ⟨t, L, m.next⟩

def Mach.lab (m : Mach Ag Atom Vol A) : Option (PLabel Ag Vol A) := m.rest.head?.map Prod.fst

def machs : ℕ → Mach Ag Atom Vol A
  | 0 => ⟨.initial, [], 0⟩
  | n + 1 => (machs n).go segs

variable {segs} {U : ℕ → PState Ag Atom Vol A}

theorem machs_exec (h0 : U 0 = .initial) (hU : ∀ j, Exec S (U j) (segs j) (U (j + 1))) (n : ℕ) :
    Exec S (machs segs n).cur (machs segs n).rest (U (machs segs n).next) := by
  induction n with
  | zero => exact h0.symm
  | succ n ih =>
    simp only [machs, Mach.go]
    generalize machs segs n = m at *
    obtain ⟨c, L, k⟩ := m
    cases L with
    | nil =>
      have e : c = U k := ih
      subst e; exact hU k
    | cons a L => exact ih.2

theorem machs_step (h0 : U 0 = .initial) (hU : ∀ j, Exec S (U j) (segs j) (U (j + 1))) (n : ℕ) :
    (∀ l, (machs segs n).lab = some l → PStep S (machs segs n).cur l (machs segs (n + 1)).cur) ∧
      ((machs segs n).lab = none → (machs segs (n + 1)).cur = (machs segs n).cur) := by
  have ih := machs_exec h0 hU n
  simp only [machs, Mach.go]
  generalize machs segs n = m at *
  obtain ⟨c, L, k⟩ := m
  cases L with
  | nil => simp [Mach.lab]
  | cons a L => simpa [Mach.lab] using ih.1.1

/-- No transition of the stages gives up an act. -/
theorem machs_keeps (h0 : U 0 = .initial) (hU : ∀ j, Exec S (U j) (segs j) (U (j + 1))) (n : ℕ)
    {l : PLabel Ag Vol A} (h : (machs segs n).lab = some l) : ∀ g, ¬ GivesUp S (machs segs n).cur.conf g l := by
  have ih := machs_exec h0 hU n
  generalize machs segs n = m at *
  obtain ⟨c, L, k⟩ := m
  cases L with
  | nil => simp [Mach.lab] at h
  | cons a L => simp [Mach.lab] at h; exact h ▸ ih.1.2

/-- The rest of a stage is run. -/
theorem machs_run (n : ℕ) {L L' : Seg Ag Atom Vol A} (h : (machs segs n).rest = L ++ L') :
    (machs segs (n + L.length)).rest = L' ∧ (machs segs (n + L.length)).next = (machs segs n).next := by
  induction L generalizing n with
  | nil => exact ⟨h, rfl⟩
  | cons a L ih =>
    have h1 : (machs segs (n + 1)).rest = L ++ L' ∧
        (machs segs (n + 1)).next = (machs segs n).next := by
      simp only [machs, Mach.go]
      rw [h]; simp
    have := ih (n + 1) h1.1
    simp only [List.length_cons]
    rw [show n + (L.length + 1) = n + 1 + L.length by omega]
    exact ⟨this.1, this.2.trans h1.2⟩

/-- Each stage starts, and after each step. -/
theorem machs_start (j : ℕ) : ∃ n, (machs segs n).rest = [] ∧ (machs segs n).next = j := by
  induction j with
  | zero => exact ⟨0, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨n, h1, h2⟩ := ih
    have h3 : (machs segs (n + 1)).rest = segs j ++ [] ∧ (machs segs (n + 1)).next = j + 1 := by
      simp only [machs, Mach.go]; rw [h1]; simp [h2]
    have := machs_run (n + 1) h3.1
    exact ⟨_, this.1, this.2.trans h3.2⟩

theorem machs_next_mono {m n : ℕ} (h : m ≤ n) : (machs segs m).next ≤ (machs segs n).next := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    simp only [machs, Mach.go]
    split <;> simp

theorem machs_takes (n : ℕ) :
    (List.range n).flatMap (fun k => ((machs segs k).lab.map PLabel.takes).getD []) ++
      (machs segs n).rest.takes = (List.range (machs segs n).next).flatMap fun j => (segs j).takes := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.append_assoc]
    have e : (List.flatMap (fun k => ((machs segs k).lab.map PLabel.takes).getD []) [n]) =
        ((machs segs n).lab.map PLabel.takes).getD [] := by simp
    rw [e]
    simp only [machs, Mach.go]
    generalize machs segs n = m at *
    obtain ⟨c, L, k⟩ := m
    cases L with
    | nil =>
      simp only [Seg.takes, List.flatMap_nil, List.append_nil] at ih
      rw [ih]
      simp [Mach.lab, List.range_succ, Seg.takes]
    | cons a L =>
      simp only at ih ⊢
      rw [← ih]; simp [Mach.lab, Seg.takes]

/-! ## The run without the idle steps -/

section Skip
variable (f : ℕ → Option (PLabel Ag Vol A))

open Classical in
/-- The next step from `n` on that is not idle, if there is one. -/
noncomputable def skip (n : ℕ) : ℕ :=
  if h : ∃ m, n ≤ m ∧ f m ≠ none then Nat.find h else n

theorem skip_ge (n : ℕ) : n ≤ skip f n := by
  classical
  unfold skip; split
  · rename_i h; exact (Nat.find_spec h).1
  · exact le_rfl

theorem skip_idle {n k : ℕ} (h1 : n ≤ k) (h2 : k < skip f n) : f k = none := by
  classical
  unfold skip at h2; split at h2
  · rename_i h
    have := Nat.find_min h h2
    push Not at this; exact this h1
  · omega

theorem skip_none {n : ℕ} (h : f (skip f n) = none) : ∀ k ≥ n, f k = none := by
  classical
  unfold skip at h; split at h
  · rename_i h'; exact absurd h (Nat.find_spec h').2
  · rename_i h'; push Not at h'; exact h'

/-- The step of each transition of the run. -/
noncomputable def pos : ℕ → ℕ
  | 0 => skip f 0
  | k + 1 => if f (pos k) = none then pos k else skip f (pos k + 1)

theorem pos_none {k : ℕ} (h : f (pos f k) = none) : ∀ n ≥ pos f k, f n = none := by
  cases k with
  | zero => exact fun n hn => skip_none f h n (by omega)
  | succ k =>
    simp only [pos] at h ⊢
    split at h
    · rename_i h'
      simp only [h', ite_true]
      exact pos_none h'
    · rename_i h'
      simp only [h', ite_false]
      intro n hn
      exact skip_none f h n ((skip_ge f _).trans hn)

theorem pos_ge_or (k : ℕ) : k ≤ pos f k ∨ f (pos f k) = none := by
  induction k with
  | zero => left; omega
  | succ k ih =>
    simp only [pos]
    split
    · exact .inr ‹_›
    · have := skip_ge f (pos f k + 1)
      left; rcases ih with ih | ih
      · omega
      · contradiction

/-- Each step that is not idle is of the run. -/
theorem pos_hits {n : ℕ} (h : f n ≠ none) : ∃ k, pos f k = n := by
  have key : ∀ k, (∃ i ≤ k, pos f i = n) ∨ n > pos f k := by
    intro k
    induction k with
    | zero =>
      rcases lt_trichotomy n (pos f 0) with h' | h' | h'
      · exact absurd (skip_idle f (Nat.zero_le n) h') h
      · exact .inl ⟨0, le_rfl, h'.symm⟩
      · exact .inr h'
    | succ k ih =>
      rcases ih with ⟨i, hi, h'⟩ | h'
      · exact .inl ⟨i, by omega, h'⟩
      · have h1 : f (pos f k) ≠ none := fun h2 => h (pos_none f h2 n (by omega))
        have e : pos f (k + 1) = skip f (pos f k + 1) := by simp [pos, h1]
        rcases lt_trichotomy n (pos f (k + 1)) with h'' | h'' | h''
        · rw [e] at h''; exact absurd (skip_idle f (by omega) h'') h
        · exact .inl ⟨k + 1, le_rfl, h''.symm⟩
        · exact .inr h''
  rcases key n with ⟨i, -, hi⟩ | h'
  · exact ⟨i, hi⟩
  · rcases pos_ge_or f n with h2 | h2
    · omega
    · exact absurd (pos_none f h2 n (by omega)) h

end Skip

/-- A property of the states that idle steps keep. -/
theorem idle_const {st : ℕ → PState Ag Atom Vol A} {f : ℕ → Option (PLabel Ag Vol A)}
    (hs : ∀ n, f n = none → st (n + 1) = st n) {n m : ℕ} (h : n ≤ m) (hi : ∀ k, n ≤ k → k < m → f k = none) :
    st m = st n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [hs m (hi m h (by omega)), ih fun k h1 h2 => hi k h1 (by omega)]

/-- The run of the stages. -/
noncomputable def stageRun (h0 : U 0 = .initial) (hU : ∀ j, Exec S (U j) (segs j) (U (j + 1))) : PRun S where
  state k := (machs segs (pos (fun n => (machs segs n).lab) k)).cur
  label k := (machs segs (pos (fun n => (machs segs n).lab) k)).lab
  init := idle_const (st := fun n => (machs segs n).cur) (fun n h => (machs_step h0 hU n).2 h)
    (skip_ge _ 0) fun k h1 h2 => skip_idle _ h1 h2
  step := by
    intro k l hl
    set f := fun n => (machs segs n).lab
    have h1 := (machs_step h0 hU (pos f k)).1 l hl
    have e : pos f (k + 1) = skip f (pos f k + 1) := by
      simp only [pos]; rw [ite_eq_right]; show ¬ (machs segs (pos f k)).lab = none; rw [hl]; simp
    have : (machs segs (pos f (k + 1))).cur = (machs segs (pos f k + 1)).cur := by
      rw [e]
      exact idle_const (st := fun n => (machs segs n).cur) (fun n h => (machs_step h0 hU n).2 h)
        (skip_ge _ _) fun k h1 h2 => skip_idle _ h1 h2
    rw [this]; exact h1
  stop := by
    intro k hl
    set f := fun n => (machs segs n).lab
    have e : pos f (k + 1) = pos f k := by simp only [pos]; rw [ite_eq_left hl]
    rw [e]; exact ⟨rfl, hl⟩

/-- A run of stages is correct if no liveness class is enabled in each state of each stage from some stage on with no
transition of the class in these stages. -/
theorem stageRun_correct (h0 : U 0 = .initial) (hU : ∀ j, Exec S (U j) (segs j) (U (j + 1)))
    (h : ∀ κ J, (∀ j ≥ J, EnabledApart S ∅ κ (U j) ∧ ∀ x ∈ segs j, EnabledApart S ∅ κ x.2) →
      ∃ j ≥ J, ∃ x ∈ segs j, x.1.cls S = some κ) : (stageRun h0 hU).CorrectWith ∅ where
  stops := ⟨0, fun _ _ _ _ _ _ => id⟩
  given g := ⟨0, fun n _ l hl => machs_keeps h0 hU _ hl g⟩
  ends _ _ _ h := by obtain ⟨_, _, h⟩ := h; exact h.elim
  fair := by
    rintro κ N h1 h2
    exfalso
    set f := fun n => (machs segs n).lab with hf
    have hs := fun n (h : f n = none) => (machs_step h0 hU n).2 h
    -- from the step of `N` on
    have h1' : ∀ n ≥ pos f N, EnabledApart S ∅ κ (machs segs n).cur := by
      intro n hn
      by_cases hnone : ∀ m ≥ n, f m = none
      · -- the run stops at the last state
        have hh : ∃ k ≥ N, pos f k ≥ n ∨ f (pos f k) = none :=
          ⟨max N n, le_max_left _ _, by
            rcases pos_ge_or f (max N n) with h | h
            · left; omega
            · exact .inr h⟩
        obtain ⟨k, hk, hh⟩ := hh
        have := h1 k hk
        change EnabledApart S ∅ κ (machs segs (pos f k)).cur at this
        rcases hh with hh | hh
        · rwa [idle_const (st := fun n => (machs segs n).cur) hs hh fun i h3 _ => hnone i h3] at this
        · rcases le_total (pos f k) n with h3 | h3
          · rwa [← idle_const (st := fun n => (machs segs n).cur) hs h3
              fun i h4 _ => pos_none f hh i h4] at this
          · rwa [idle_const (st := fun n => (machs segs n).cur) hs h3 fun i h3 _ => hnone i h3] at this
      · push Not at hnone
        classical
        obtain ⟨h3, h4⟩ := Nat.find_spec hnone
        obtain ⟨k, hk⟩ := pos_hits f h4
        have hkN : N ≤ k := by
          by_contra hlt
          have hmono : ∀ a b, a ≤ b → pos f a ≤ pos f b := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ b _ ih =>
              refine ih.trans ?_
              simp only [pos]; split
              · exact le_rfl
              · have := skip_ge f (pos f b + 1); omega
          have h5 := hmono (k + 1) N (by omega)
          have h6 : pos f (k + 1) = skip f (pos f k + 1) := by
            simp only [pos]; rw [ite_eq_right]; rw [hk]; exact h4
          have := skip_ge f (pos f k + 1)
          omega
        have := h1 k hkN
        change EnabledApart S ∅ κ (machs segs (pos f k)).cur at this
        rw [hk] at this
        rwa [idle_const (st := fun n => (machs segs n).cur) hs h3 fun i h5 h6 => by
          have := Nat.find_min hnone h6
          push Not at this; exact this h5] at this
    have h2 : ∀ n ≥ N, ∀ l, (stageRun h0 hU).label n = some l → l.cls S ≠ some κ := fun n hn l hl hc =>
      h2 n hn l hl ⟨hc, machs_keeps h0 hU _ hl⟩
    have h2' : ∀ n ≥ pos f N, ∀ l, f n = some l → l.cls S ≠ some κ := by
      intro n hn l hl
      obtain ⟨k, hk⟩ := pos_hits f (n := n) (by rw [hl]; simp)
      by_cases hkN : N ≤ k
      · exact h2 k hkN l (by show (machs segs (pos f k)).lab = _; rw [hk]; exact hl)
      · have : ∀ a b, a ≤ b → pos f a ≤ pos f b := by
          intro a b hab
          induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ b _ ih =>
            refine ih.trans ?_
            simp only [pos]; split
            · exact le_rfl
            · have := skip_ge f (pos f b + 1); omega
        have h3 := this k N (by omega)
        exact h2 N le_rfl l (by
          show (machs segs (pos f N)).lab = _
          rw [show pos f N = n by omega]; exact hl)
    -- a stage that starts after this step
    set J := (machs segs (pos f N)).next + 1 with hJ
    have start : ∀ j ≥ J, ∀ n, (machs segs n).next = j → pos f N ≤ n := by
      intro j hj n hn
      by_contra hlt
      have := machs_next_mono (segs := segs) (show n ≤ pos f N by omega)
      omega
    obtain ⟨j, hj, ⟨l, t⟩, hx, hl⟩ := h κ J fun j hj => by
      obtain ⟨n, h3, h4⟩ := machs_start (segs := segs) j
      have h5 := machs_exec h0 hU n
      rw [h3, h4] at h5
      have h6 := h1' n (start j hj n h4)
      rw [show (machs segs n).cur = U j from h5] at h6
      refine ⟨h6, fun x hx => ?_⟩
      obtain ⟨L, L', e⟩ := List.append_of_mem hx
      have h7 : (machs segs (n + 1)).rest = (L ++ [x]) ++ L' := by
        simp only [machs, Mach.go]; rw [h3]; simp [h4, e]
      have h8 : (machs segs (n + 1)).rest = L ++ (x :: L') := by rw [h7]; simp
      have h9 := (machs_run (n + 1) h8).1
      have h10 := h1' (n + 1 + L.length + 1) (by have := start j hj n h4; omega)
      simp only [machs, Mach.go] at h10 h9
      rw [h9] at h10
      exact h10
    obtain ⟨n, h3, h4⟩ := machs_start (segs := segs) j
    obtain ⟨L, L', e⟩ := List.append_of_mem hx
    have h5 : (machs segs (n + 1)).rest = L ++ (l, t) :: L' := by
      simp only [machs, Mach.go]; rw [h3]; simp [h4, e]
    have h6 := machs_run (n + 1) h5
    refine h2' (n + 1 + L.length) (by have := start j hj n h4; omega) l ?_ hl
    show (machs segs _).lab = _
    rw [Mach.lab, h6.1]; rfl

/-- The acts that a run of `M(𝒢)` takes by its first `n` transitions, in their order. -/
def PRun.takes (r : PRun S) (n : ℕ) : List A :=
  (List.range n).flatMap fun k => ((r.label k).map PLabel.takes).getD []

theorem flatMap_idle {f : ℕ → List A} {n m : ℕ} (h : n ≤ m) (hi : ∀ k, n ≤ k → k < m → f k = []) :
    (List.range m).flatMap f = (List.range n).flatMap f := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [List.range_succ, List.flatMap_append, ih fun k h1 h2 => hi k h1 (by omega)]
    simp [hi m h (by omega)]

/-- The run takes the acts of the stages, in their order. -/
theorem stageRun_takes (h0 : U 0 = .initial) (hU : ∀ j, Exec S (U j) (segs j) (U (j + 1))) :
    (∀ n, ∃ j, (stageRun h0 hU).takes n <+: (List.range j).flatMap fun j => (segs j).takes) ∧
      ∀ j, ∃ n, (List.range j).flatMap (fun j => (segs j).takes) = (stageRun h0 hU).takes n := by
  set f := fun n => (machs segs n).lab with hf
  set F := fun k => ((machs segs k).lab.map PLabel.takes).getD [] with hF
  have hF0 : ∀ k, f k = none → F k = [] := by
    intro k hk; show ((f k).map PLabel.takes).getD [] = []; rw [hk]; rfl
  have key : ∀ k, (stageRun h0 hU).takes k = (List.range (pos f k)).flatMap F := by
    intro k
    induction k with
    | zero =>
      refine Eq.symm (flatMap_idle (Nat.zero_le _) fun i h1 h2 => hF0 i (skip_idle f h1 h2))
    | succ k ih =>
      have e : (stageRun h0 hU).takes (k + 1) = (stageRun h0 hU).takes k ++ F (pos f k) := by
        simp only [PRun.takes, List.range_succ, List.flatMap_append]
        simp [stageRun, F, f]
      rw [e, ih]
      by_cases h : f (pos f k) = none
      · rw [hF0 _ h, List.append_nil]; simp only [pos]; rw [ite_eq_left h]
      · have e' : pos f (k + 1) = skip f (pos f k + 1) := by simp only [pos]; rw [ite_eq_right h]
        rw [e', flatMap_idle (skip_ge f _) fun i h1 h2 => hF0 i (skip_idle f h1 h2),
          List.range_succ, List.flatMap_append]
        simp
  constructor
  · intro n
    refine ⟨(machs segs (pos f n)).next, ?_⟩
    rw [key, ← machs_takes (pos f n)]
    exact List.prefix_append _ _
  · intro j
    obtain ⟨n, h1, h2⟩ := machs_start (segs := segs) j
    have h3 := machs_takes (segs := segs) n
    rw [h1, h2] at h3
    simp only [Seg.takes, List.flatMap_nil, List.append_nil] at h3
    have e : ∃ k, (List.range (pos f k)).flatMap F = (List.range n).flatMap F := by
      by_cases hn : ∀ m ≥ n, f m = none
      · refine ⟨n, ?_⟩
        rcases le_total n (pos f n) with h | h
        · exact flatMap_idle h fun i h4 _ => hF0 i (hn i h4)
        · rcases pos_ge_or f n with h' | h'
          · rw [show pos f n = n by omega]
          · exact (flatMap_idle h fun i h4 _ => hF0 i (pos_none f h' i h4)).symm
      · push Not at hn
        classical
        obtain ⟨h4, h5⟩ := Nat.find_spec hn
        obtain ⟨k, hk⟩ := pos_hits f h5
        refine ⟨k, ?_⟩
        rw [hk]
        exact flatMap_idle h4 fun i h6 h7 => hF0 i (by
          have := Nat.find_min hn h7
          push Not at this; exact this h6)
    obtain ⟨k, hk⟩ := e
    exact ⟨k, by rw [key, hk]; exact h3.symm⟩

end Grassroots.IVMAT
