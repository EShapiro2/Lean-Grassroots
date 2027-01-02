/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): Theorem (Compilation), item 2, and Corollary (Cascade).
Source: EShapiro2/IVMAT, commit 32623e3, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.InducedRun
import Grassroots.IVMAT.Kept
import Grassroots.IVMAT.Delivery
import Grassroots.IVMAT.Rest

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

open Grassroots.Calculus (block_step blockStart)

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A} {P : Dispatch S}

/-! ## Correct runs of the compiled program -/

/-- The own acts that an agent goal may take: "an act that is ready at the agent, or by Meet". -/
inductive OwnAct (S : Sys Ag Atom Vol A) (c : CConf Ag Atom Vol A) (x : Ag) : PLabel Ag Vol A → Prop
  | loc {l D N} : .joined ∈ (c x).st → l.vol x = none → Fires S x (c x).st l D N →
      OwnAct S c x (.loc x l)
  | meet {q} : q ∈ (c x).sent → q ∈ (c x).got → .met q ∉ (c x).st → OwnAct S c x (.meet x q)

/-- The agent goal puts up the own act. -/
def Up (P : Dispatch S) (c : CConf Ag Atom Vol A) (x : Ag) : PLabel Ag Vol A → Prop
  | .loc _ l => PutsUp P x (c x) l
  | _ => True

/-- "A step of an agent goal is a call of it."  At a call it has dispatched each input that it read. -/
def CRun.Step (r : CRun P) (n : ℕ) (x : Ag) : Prop := (r.state n x).pend = none

/-- The agent goal puts up the own act. -/
structure CRun.PutUp (r : CRun P) (n : ℕ) (x : Ag) (l : PLabel Ag Vol A) : Prop where
  own : OwnAct S (r.state n) x l
  up : Up P (r.state n) x l

/-- What the proof of item 2 uses of a correct run of the compiled program, by Lemma (Own Acts): "The agent
goal reads every input.  Let `r` have a suffix at each step of which
the agent may take an act of a given class of own acts, and let the agent goal put up an act of the
class at infinitely many steps.  Then it takes an act of the class".
Difference: representation.  Decision 166. -/
structure CRun.Correct (r : CRun P) : Prop where
  steps : ∀ n x, ∃ m ≥ n, r.Step m x
  reads : ∀ n x m y, (m, y) ∈ (r.state n x).out → ∃ k ≥ n, (m, y) ∉ (r.state k x).out
  own : ∀ x κ N, (∀ n ≥ N, r.Step n x → ∃ l, OwnAct S (r.state n) x l ∧ l.cls S = some κ) →
    (∀ m, ∃ n ≥ m, r.Step n x ∧ ∃ l, r.PutUp n x l ∧ l.cls S = some κ) →
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ

/-! ## The places of the configurations in the induced run -/

theorem onceRun_index {f : ℕ → PState Ag Atom Vol A} {lab : ℕ → Option (PLabel Ag Vol A)}
    (h0 : f 0 = .initial) (hm : ∀ n, Moves (S := S) (f n) (lab n) (f (n + 1))) :
    ∃ k : ℕ → ℕ, Monotone k ∧ ∀ n, (onceRun h0 hm).state (k n) = f n ∧
      (f (n + 1) ≠ f n → (onceRun h0 hm).label (k n) = lab n ∧ k (n + 1) = k n + 1) := by
  classical
  let k : ℕ → ℕ := fun n => Nat.rec 0 (fun n j => if f (n + 1) = f n then j else j + 1) n
  have ks : ∀ n, k (n + 1) = if f (n + 1) = f n then k n else k n + 1 := fun n => rfl
  have I : ∀ n, ∃ m ≤ n, blockStart f (k n) = some m ∧ ∀ j, m ≤ j → j ≤ n → f j = f m := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, le_rfl, rfl, fun j _ hj => ?_⟩
      rw [Nat.le_zero.1 hj]
    | succ n ih =>
      obtain ⟨m, h1, h2, h3⟩ := ih
      by_cases he : f (n + 1) = f n
      · refine ⟨m, by omega, by rw [ks, ite_eq_left he, h2], fun j hj hj' => ?_⟩
        rcases Nat.lt_or_ge n j with h | h
        · rw [show j = n + 1 by omega, he]; exact h3 n h1 le_rfl
        · exact h3 j hj h
      · refine ⟨n + 1, le_rfl, by rw [ks, ite_eq_right he]; exact block_step h2 h1 h3 he, fun j hj hj' => ?_⟩
        rw [show j = n + 1 by omega]
  refine ⟨k, monotone_nat_of_le_succ fun n => by rw [ks]; split <;> omega, fun n => ⟨?_, fun he => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨m, h1, h2, h3⟩ := I n
    show f (place f (k n)) = f n
    rw [place_eq f h2]; exact (h3 n h1 le_rfl).symm
  · obtain ⟨m, h1, h2, h3⟩ := I n
    show onceLab f lab (k n) = lab n
    simp [onceLab, block_step h2 h1 h3 he]
  · rw [ks, ite_eq_right he]

section Run
variable {r : CRun P}

/-- What the proofs of the cases use of the run. -/
structure Ctx (S : Sys Ag Atom Vol A) (M : Names S) (r : CRun P) : Prop where
  wf : S.WF
  new : r.CreatesNew
  ok : r.Correct

variable {M : Names S}

theorem Ctx.inv (C : Ctx S M r) (n : ℕ) : CInv S (r.state n) := (r.facts C.wf M C.new n).1
theorem Ctx.reach (C : Ctx S M r) (n : ℕ) : PReach S (tau P (r.state n)) := (r.facts C.wf M C.new n).2

/-- A transition of a liveness class changes the value of `τ`. -/
theorem Ctx.changes (C : Ctx S M r) {n : ℕ} {l : PLabel Ag Vol A} (hl : r.label n = some l)
    (hc : l.cls S ≠ none) : tau P (r.state (n + 1)) ≠ tau P (r.state n) := by
  rcases r.moves C.wf M C.new n with ⟨h, -⟩ | ⟨l', h, h'⟩
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h; exact h'.changes C.wf hc

/-- A class of `Q` that is enabled in a suffix of the induced run is taken in it, if it is so in `r`. -/
theorem Ctx.fair_of (C : Ctx S M r) {Q : Cls Ag Vol A → Prop}
    (H : ∀ κ N, Q κ → (∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n))) →
      ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ) {κ : Cls Ag Vol A} {N : ℕ} (h0 : Q κ)
    (h1 : ∀ n ≥ N, EnabledApart S ∅ κ ((r.induces C.wf M C.new).state n))
    (h2 : ∀ n ≥ N, ∀ l, (r.induces C.wf M C.new).label n = some l → l.cls S ≠ some κ) : False := by
  obtain ⟨m₀, hm⟩ := onceRun_cover (f := fun n => tau P (r.state n)) (lab := r.label)
    (by simp only [r.init]; exact tau_initial) (r.moves C.wf M C.new) N
  obtain ⟨n, hn, l, hl, hc⟩ := H κ m₀ h0 fun n hn => by
    obtain ⟨k, hk, hs, -⟩ := hm n hn
    have := h1 k hk
    rwa [show (r.induces C.wf M C.new).state k = tau P (r.state n) from hs] at this
  obtain ⟨k, hk, -, hk'⟩ := hm n hn
  exact h2 k hk l ((hk' (C.changes hl (by simp [hc]))).trans hl) hc

theorem Ctx.index' (C : Ctx S M r) : ∃ k : ℕ → ℕ, ∀ n, (r.induces C.wf M C.new).state (k n) = tau P (r.state n) := by
  obtain ⟨k, -, h⟩ := onceRun_index (f := fun n => tau P (r.state n)) (lab := r.label)
      (by simp only [r.init]; exact tau_initial) (r.moves C.wf M C.new)
  exact ⟨k, fun n => (h n).1⟩

theorem Ctx.index (C : Ctx S M r) : ∃ (R : PRun S) (k : ℕ → ℕ), Monotone k ∧
    ∀ n, R.state (k n) = tau P (r.state n) ∧
      ∀ l, r.label n = some l → l.cls S ≠ none → R.label (k n) = some l ∧ k (n + 1) = k n + 1 := by
  obtain ⟨k, h1, h2⟩ := onceRun_index (f := fun n => tau P (r.state n)) (lab := r.label)
      (by simp only [r.init]; exact tau_initial) (r.moves C.wf M C.new)
  refine ⟨_, k, h1, fun n => ⟨(h2 n).1, fun l hl hc => ?_⟩⟩
  obtain ⟨h3, h4⟩ := (h2 n).2 (C.changes hl hc)
  exact ⟨h3.trans hl, h4⟩

/-! ## What the agent goals reach -/

theorem CRun.mono (r : CRun P) {n m : ℕ} (h : n ≤ m) (x : Ag) :
    (.joined ∈ (r.state n x).st → .joined ∈ (r.state m x).st) ∧
      (r.state n x).sent ⊆ (r.state m x).sent ∧ (r.state n x).got ⊆ (r.state m x).got := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨id, .rfl, .rfl⟩
  | succ m _ ih =>
    obtain ⟨a, b, c⟩ := (r.step m).mono x
    exact ⟨a ∘ ih.1, ih.2.1.trans b, ih.2.2.trans c⟩

/-- "The agent goal of `x` dispatches each input that it reads", with the agent state that it had at the
reading. -/
theorem Ctx.dispatched (C : Ctx S M r) {n : ℕ} {x : Ag} {i : Input Ag Vol A}
    (hp : (r.state n x).pend = some i) : ∃ m ≥ n, (r.state m x).pend = some i ∧
      (r.state m x).st = (r.state n x).st ∧ (r.state m x).sent = (r.state n x).sent ∧
      (r.state (m + 1) x).pend = none := by
  obtain ⟨m, hm, h⟩ := C.ok.steps n x
  by_contra hno
  push Not at hno
  have : ∀ m ≥ n, (r.state m x).pend = some i ∧ (r.state m x).st = (r.state n x).st ∧
      (r.state m x).sent = (r.state n x).sent := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hp, rfl, rfl⟩
    | succ m hm ih =>
      rcases (r.step m).kept ih.1 with h1 | h1
      · exact ⟨h1.1, h1.2.1.trans ih.2.1, h1.2.2.1.trans ih.2.2⟩
      · exact absurd h1 (hno m hm ih.1 ih.2.1 ih.2.2)
  rw [CRun.Step, (this m hm).1] at h; cases h

/-- Each message is read and dispatched. -/
theorem Ctx.pend_done (C : Ctx S M r) {n : ℕ} {x q : Ag} {m : NMsg Ag A}
    (hp : (r.state n x).pend = some (.msg q m)) : ∃ k ≥ n,
      (∀ μ, m = .proto μ → .recd μ ∈ (r.state k x).st) ∧ (m = .hello → q ∈ (r.state k x).got) ∧
      (m = .started → .joined ∈ (r.state k x).st) := by
  obtain ⟨k, hk, h1, -, -, h2⟩ := C.dispatched hp
  exact ⟨k + 1, by omega, (r.step k).disp_msg h1 h2⟩

theorem Ctx.out_read (C : Ctx S M r) {n : ℕ} {x y : Ag} {m : NMsg Ag A}
    (h : (m, y) ∈ (r.state n x).out) : ∃ k ≥ n, (r.state (k + 1) y).pend = some (.msg x m) ∧
      ∀ μ, m = .proto μ → r.label k = some (.communicate x μ y) := by
  obtain ⟨k, hk, h1⟩ := C.ok.reads n x m y h
  by_contra hno
  push Not at hno
  have : ∀ k ≥ n, (m, y) ∈ (r.state k x).out := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k hk ih =>
      by_contra h2
      obtain ⟨h3, h4⟩ := (r.step k).out_lost ih h2
      obtain ⟨μ, h5, h6⟩ := hno k hk h3
      exact h6 (h4 μ h5)
  exact h1 (this k hk)

theorem Ctx.out_done (C : Ctx S M r) {n : ℕ} {x y : Ag} {m : NMsg Ag A}
    (h : (m, y) ∈ (r.state n x).out) : ∃ k ≥ n,
      (∀ μ, m = .proto μ → .recd μ ∈ (r.state k y).st) ∧ (m = .hello → x ∈ (r.state k y).got) ∧
      (m = .started → .joined ∈ (r.state k y).st) := by
  obtain ⟨k, hk, h1, -⟩ := C.out_read h
  obtain ⟨j, hj, h2⟩ := C.pend_done h1
  exact ⟨j, by omega, h2⟩

/-- The agent goal "reads each message `started`". -/
theorem Ctx.joins (C : Ctx S M r) {n : ℕ} {x : Ag} (h : .joined ∈ tauConf (r.state n) x) :
    ∃ N ≥ n, ∀ m ≥ N, .joined ∈ (r.state m x).st := by
  suffices ∃ N ≥ n, .joined ∈ (r.state N x).st by
    obtain ⟨N, hN, h⟩ := this
    exact ⟨N, hN, fun m hm => (r.mono hm x).1 h⟩
  rcases h with h | ⟨μ, y, h, -⟩ | ⟨q, μ, -, h⟩ | ⟨y, h | h, -⟩
  · exact ⟨n, le_rfl, h⟩
  · cases h
  · cases h
  · obtain ⟨k, hk, h1⟩ := C.out_done h; exact ⟨k, hk, h1.2.2 rfl⟩
  · obtain ⟨k, hk, h1⟩ := C.pend_done h; exact ⟨k, hk, h1.2.2 rfl⟩

/-- A message of the protocol that is in the record of an agent, or on its way to it, comes to be in
the agent state. -/
theorem Ctx.arrives (C : Ctx S M r) {n : ℕ} {x : Ag} {μ : Msg Ag A}
    (h : .recd μ ∈ tauConf (r.state n) x ∨ ∃ y, .send μ x ∈ tauConf (r.state n) y) :
    ∃ m ≥ n, .recd μ ∈ (r.state m x).st := by
  rcases h with h | ⟨z, h⟩
  · rcases h with h | ⟨μ, y, h, -⟩ | ⟨q, μ', h, h'⟩ | ⟨y, -, h | h⟩
    · exact ⟨n, le_rfl, h⟩
    · cases h
    · cases h'
      obtain ⟨k, hk, h1⟩ := C.pend_done h; exact ⟨k, hk, h1.1 _ rfl⟩
    · cases h
    · cases h
  · rcases h with h | ⟨μ', y, h, h'⟩ | ⟨q, μ', h, h'⟩ | ⟨y, -, h | h⟩
    · exact absurd h ((C.inv n).no_send _ _ _)
    · cases h
      obtain ⟨k, hk, h1⟩ := C.out_done h'; exact ⟨k, hk, h1.1 _ rfl⟩
    · cases h'
    · cases h
    · cases h

/-- "So in both cases `c′_x` is the agent state of `x` with atoms of `send`" (Lemma Ready). -/
theorem mem_tau_iff {c : CConf Ag Atom Vol A} (I : CInv S c) {x : Ag} (hj : .joined ∈ (c x).st)
    (hp : (c x).pend = none) {b : PAtom Ag Atom Vol A} (hb : ¬ b.IsSend) :
    b ∈ tauConf c x ↔ b ∈ (c x).st := by
  have hns := not_starts I (.inl hj)
  simp only [tauConf, Set.mem_ofPred_eq, hns, hp, false_and, exists_false, or_false, reduceCtorEq]
  refine ⟨?_, .inl⟩
  rintro (h | ⟨μ, y, rfl, -⟩)
  · exact h
  · exact absurd trivial hb

/-- Lemma (Ready), item 2: "If `g` is ready in `c′`, and `x` has read each message `started` that was
sent to it, then `g` is ready at `x` in the agent state of `x`." -/
theorem ready_of {c : CConf Ag Atom Vol A} (I : CInv S c) {x : Ag} (hj : .joined ∈ (c x).st)
    (hp : (c x).pend = none) {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A}
    (hf : Fires S x (tauConf c x) l D N) : Fires S x (c x).st l D N :=
  hf.congr fun _ hb => (mem_tau_iff I hj hp hb).symm

/-! ## The classes other than those of own acts -/

/-- "So the agent goal of `x` has read an answer whose dispatch takes an act with that volition (Definition), and
the reduction of the dispatch clause is enabled until it is taken." -/
theorem Ctx.answer (C : Ctx S M r) {n : ℕ} {x : Ag} {a : Ans Ag Vol A} {t : Take Ag Atom Vol A}
    (hp : (r.state n x).pend = some (.ans a))
    (ht : P.take x (r.state n x).st (r.state n x).sent a = some t) : ∃ m ≥ n,
    match t with
    | .join => r.label m = some (.join x)
    | .loc l D N => r.label m = some (.loc x l)
    | .create g => r.label m = some (.create g) ∧ x = S.starter g
    | .hello q => q ∈ (r.state (m + 1) x).sent := by
  obtain ⟨m, hm, h1, h2, h3, h4⟩ := C.dispatched hp
  have h5 := (r.step m).dispatches h1 h4
  rw [h2, h3, ht] at h5
  refine ⟨m, hm, ?_⟩
  cases t with
  | join => exact h5
  | loc => exact h5.1
  | create g => refine ⟨h5, ?_⟩; cases P.may _ _ _ _ _ ht; assumption
  | hello q => simp only at h5 ⊢; rw [h5]; exact .inl rfl

theorem Ctx.steps (C : Ctx S M r) (x : Ag) : ∀ n, ∃ m ≥ n, r.Step m x :=
  fun n => C.ok.steps n x

/-- A class of own acts of which an act is put up at each step of a suffix is taken in it. -/
theorem Ctx.own (C : Ctx S M r) {x : Ag} {κ : Cls Ag Vol A} {N : ℕ}
    (h : ∀ n ≥ N, r.Step n x → ∃ l, r.PutUp n x l ∧ l.cls S = some κ) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
  refine C.ok.own x κ N (fun n hn hp => ?_) fun m => ?_
  · obtain ⟨l, h1, h2⟩ := h n hn hp; exact ⟨l, h1.own, h2⟩
  · obtain ⟨n, hn, hp⟩ := C.steps x (max m N)
    exact ⟨n, by omega, hp, h n (by omega) hp⟩

theorem Ctx.hellos (C : Ctx S M r) (n : ℕ) : Hellos (r.state n) := by
  induction n with
  | zero => rw [r.init]; intro x q h; exact absurd h id
  | succ n ih => exact ih.step (r.step n)

/-- "Meet, by which `x` adds `met(q)`." -/
theorem Ctx.meets (C : Ctx S M r) {x q : Ag} {N : ℕ}
    (h : ∀ n ≥ N, EnabledApart S ∅ (.meet x q) (tau P (r.state n))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some (.meet x q) := by
  have key : ∀ n ≥ N, .met q ∉ (r.state n x).st ∧ x ∈ (r.state n q).sent ∧
      (q ∈ (r.state n x).sent ∨ ∃ a, (r.state n x).pend = some (.ans a) ∧
        P.take x (r.state n x).st (r.state n x).sent a = some (.hello q)) := by
    intro n hn
    obtain ⟨l, s', ⟨hl, -⟩, hs, -⟩ := h n hn
    cases l <;> simp [PLabel.cls] at hl
    case loc y l => cases l <;> simp [Rule.cls] at hl; split at hl <;> cases hl
    obtain ⟨rfl, rfl⟩ := hl
    generalize he : tau P (r.state n) = s at hs
    cases hs with
    | meet h1 h2 h3 h4 h5 h6 h7 =>
      simp only [tau, PState.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      simp only [tauWills, Set.mem_ofPred_eq] at h6 h7
      have k6 : ∀ (t : Take Ag Atom Vol A) z y y', t.vol S z ≠ some (.meet y y') :=
        fun t z y y' => vol_meet
      simp only [k6, and_false, exists_false, false_or, PVol.meet.injEq] at h6 h7
      grind
  obtain ⟨N₁, hN₁, h1⟩ : ∃ N₁ ≥ N, q ∈ (r.state N₁ x).sent := by
    rcases (key N le_rfl).2.2 with h1 | ⟨a, h1, h2⟩
    · exact ⟨N, le_rfl, h1⟩
    · obtain ⟨m, hm, h3⟩ := C.answer h1 h2; exact ⟨m + 1, by omega, h3⟩
  obtain ⟨N₂, hN₂, h2⟩ : ∃ N₂ ≥ N₁, q ∈ (r.state N₂ x).got := by
    rcases C.hellos N₁ q x (key N₁ hN₁).2.1 with h2 | h2 | h2
    · obtain ⟨k, hk, h3⟩ := C.out_done h2; exact ⟨k, hk, h3.2.1 rfl⟩
    · obtain ⟨k, hk, h3⟩ := C.pend_done h2; exact ⟨k, hk, h3.2.1 rfl⟩
    · exact ⟨N₁, le_rfl, h2⟩
  obtain ⟨n, hn, h3⟩ := C.own (x := x) (κ := .meet x q) (N := N₂) fun n hn _ =>
    ⟨.meet x q, ⟨.meet ((r.mono (by omega) x).2.1 h1) ((r.mono hn x).2.2 h2) (key n (by omega)).1,
      trivial⟩, rfl⟩
  exact ⟨n, by omega, h3⟩

/-- "Communicate of a message `μ` from `x` to `y`." -/
theorem Ctx.communicates (C : Ctx S M r) {x y : Ag} {μ : Msg Ag A} {N : ℕ}
    (h : EnabledApart S ∅ (.comm x μ y) (tau P (r.state N))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some (.comm x μ y) := by
  obtain ⟨l, s', ⟨hl, -⟩, hs, -⟩ := h
  cases l <;> simp [PLabel.cls] at hl
  case loc y l => cases l <;> simp [Rule.cls] at hl; split at hl <;> cases hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  generalize he : tau P (r.state N) = s at hs
  cases hs with
  | communicate h1 h2 h3 h4 =>
    simp only [tau, PState.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rcases h4 with h | ⟨μ', y, h, h'⟩ | ⟨q, μ', h, h'⟩ | ⟨y, -, h | h⟩
    · exact absurd h ((C.inv N).no_send _ _ _)
    · cases h
      obtain ⟨k, hk, -, h1⟩ := C.out_read h'
      exact ⟨k, hk, _, h1 _ rfl, rfl⟩
    · cases h'
    · cases h
    · cases h

/-- "An act with a guard, of one agent `x`." -/
theorem Ctx.guarded (C : Ctx S M r) {κ : Cls Ag Vol A} {x : Ag} {N : ℕ}
    (hκ : κ = .join x ∨ (∃ i, κ = .willing x i) ∨ ∃ i, κ = .withdraw x i)
    (h : EnabledApart S ∅ κ (tau P (r.state N))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
  obtain ⟨l, s', ⟨hl, -⟩, hs, -⟩ := h
  have key : ∃ a t v, (r.state N x).pend = some (.ans a) ∧
      P.take x (r.state N x).st (r.state N x).sent a = some t ∧ t.vol S x = some v ∧
      (v = .join x ∧ κ = .join x ∨ (∃ i, v = .willing x i ∧ κ = .willing x i) ∨
        (∃ i Z, v = .create x i Z ∧ κ = .willing x i) ∨ ∃ i, v = .withdraw x i ∧ κ = .withdraw x i) := by
    generalize he : tau P (r.state N) = s at hs
    cases hs with
    | will => cases hl
    | unwill => cases hl
    | join h1 h2 =>
      simp only [tau, PState.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      simp only [PLabel.cls, Option.some.injEq] at hl; subst hl
      simp at hκ; subst hκ
      simp [tauWills] at h2
      obtain ⟨a, h3, t, h4, h5⟩ := h2; exact ⟨a, t, _, h3, h4, h5, .inl ⟨rfl, rfl⟩⟩
    | meet => simp only [PLabel.cls, Option.some.injEq] at hl; subst hl; simp at hκ
    | communicate => simp only [PLabel.cls, Option.some.injEq] at hl; subst hl; simp at hκ
    | create h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      simp only [tau, PState.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      simp only [PLabel.cls, Option.some.injEq] at hl; subst hl
      rw [← h1] at hκ ⊢
      simp at hκ; subst hκ
      simp [tauWills] at h9
      obtain ⟨a, h3, t, h4, h5⟩ := h9
      exact ⟨a, t, _, h3, h4, h5, .inr (.inr (.inl ⟨_, _, rfl, rfl⟩))⟩
    | @loc c w y l D N h1 h2 h3 =>
      simp only [tau, PState.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      simp only [PLabel.cls] at hl
      cases l <;> simp [Rule.cls] at hl <;> (try split at hl) <;> subst hl <;> simp at hκ
      all_goals
        subst hκ
        have := h3 _ rfl
        simp [tauWills] at this
        obtain ⟨a, h3, t, h4, h5⟩ := this
        refine ⟨a, t, _, h3, h4, h5, ?_⟩
        simp [Rule.cls]
  obtain ⟨a, t, v, h1, h2, h3, h4⟩ := key
  obtain ⟨m, hm, h5⟩ := C.answer h1 h2
  refine ⟨m, hm, ?_⟩
  cases t with
  | join =>
    simp [Take.vol] at h3; subst h3; simp at h4; subst h4
    exact ⟨_, h5, rfl⟩
  | loc l D N =>
    refine ⟨_, h5, ?_⟩
    cases l <;> simp [Take.vol, Rule.vol] at h3 <;> subst h3 <;> simp at h4 <;> subst h4 <;> rfl
  | create g =>
    simp [Take.vol] at h3; subst h3; simp at h4; subst h4
    exact ⟨_, h5.1, by simp [PLabel.cls, ← h5.2]⟩
  | hello => simp [Take.vol] at h3

/-! ## Theorem (Compilation), item 2 -/

/-- "A class of own acts of `x`": an act of the class is ready at `x` in the agent state at each
later step. -/
theorem Ctx.ready_later (C : Ctx S M r) {κ : Cls Ag Vol A} {x : Ag} {N : ℕ}
    (hκ : ∀ l y, Rule.cls y l = some κ → y = x ∧ l.vol y = none)
    (hn : (∀ y, κ ≠ .join y) ∧ (∀ y z, κ ≠ .meet y z) ∧ (∀ y μ z, κ ≠ .comm y μ z) ∧ ∀ y i, κ ≠ .willing y i)
    (h : ∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n))) :
    ∃ N₁ ≥ N, (∀ n ≥ N₁, .joined ∈ (r.state n x).st) ∧ ∀ n ≥ N₁, r.Step n x →
      ∃ l D N, Rule.cls x l = some κ ∧ l.vol x = none ∧ Fires S x (r.state n x).st l D N := by
  have key : ∀ n ≥ N, .joined ∈ tauConf (r.state n) x ∧ ∃ l D N, Rule.cls x l = some κ ∧ l.vol x = none ∧
      Fires S x (tauConf (r.state n) x) l D N := by
    intro n hn'
    obtain ⟨l, s', ⟨hl, -⟩, hs, -⟩ := h n hn'
    cases l with
    | loc y l =>
      simp only [PLabel.cls, Option.some.injEq] at hl
      obtain ⟨rfl, hv⟩ := hκ _ _ hl
      generalize he : tau P (r.state n) = s at hs
      cases hs with
      | loc h1 h2 h3 =>
        simp only [tau, PState.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ⟨h1, l, _, _, hl, hv, h2⟩
    | _ => simp [PLabel.cls] at hl <;> subst hl <;> simp at hn
  obtain ⟨N₁, hN₁, h1⟩ := C.joins (key N le_rfl).1
  refine ⟨N₁, hN₁, h1, fun n hn' hp => ?_⟩
  obtain ⟨-, l, D, N, h2, h3, h4⟩ := key n (by omega)
  exact ⟨l, D, N, h2, h3, ready_of (C.inv n) (h1 n hn') hp h4⟩

theorem blockStart_ge {f : ℕ → PState Ag Atom Vol A} : ∀ {k m : ℕ}, blockStart f k = some m → k ≤ m := by
  intro k
  induction k with
  | zero => intro m _; omega
  | succ k ih =>
    intro m h
    cases h0 : blockStart f k with
    | none => rw [blockStart_closed f h0] at h; cases h
    | some m₀ =>
      have := ih h0
      have := (Grassroots.Calculus.blockStart_succ h0 h).1
      omega

/-- A class of own acts of `x`, each of which the state of the agent goal lets it put up from some step on, is taken.
-/
theorem Ctx.own_class (C : Ctx S M r) {κ : Cls Ag Vol A} {x : Ag} {N : ℕ}
    (h : ∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n)))
    (h1 : ∀ l y, Rule.cls y l = some κ → y = x ∧ l.vol y = none)
    (h2 : (∀ y, κ ≠ .join y) ∧ (∀ y z, κ ≠ .meet y z) ∧ (∀ y μ z, κ ≠ .comm y μ z) ∧ ∀ y i, κ ≠ .willing y i)
    (h3 : Ev fun n => r.Step n x → ∀ l D N, Fires S x (r.state n x).st l D N → Rule.cls x l = some κ →
      PutsUp P x (r.state n x) l) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
  obtain ⟨N', h3⟩ := h3
  obtain ⟨N₁, hN₁, h4, h5⟩ := C.ready_later (x := x) h1 h2 h
  obtain ⟨n, hn, h6⟩ := C.own (x := x) (κ := κ) (N := max N₁ N') fun n hn hp => by
    obtain ⟨l, D, N, h6, h7, h8⟩ := h5 n (by omega) hp
    exact ⟨.loc x l, ⟨.loc (h4 n (by omega)) h7 h8, h3 n (by omega) hp l D N h8 h6⟩, h6⟩
  exact ⟨n, by omega, h6⟩

/-- "The machines *find each act* in `r` if the following holds of each act that is of the machine or has two voters or
more.  If the liveness class of its Ask or of a request of it is enabled in every state of a suffix of `τ(r)`, or its
proposer attempts it infinitely often in `r`, then it is found in every configuration of a suffix of `r`."  It is found at
the proposer `x`.
Difference: none.  Decision 239. -/
def CRun.FindsEach (r : CRun P) : Prop :=
  ∀ x g, g ∈ P.mach ∨ S.Shared g →
    ((∃ κ N, (κ = .ask x g ∨ ∃ k, κ = .request x k g) ∧ ∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n))) ∨
      ∀ m, ∃ n ≥ m, ∃ k, r.label n = some (.loc x (.attempt k g))) →
    Ev fun n => g ∈ (r.state n x).found

/-- "The agent goal puts it up, unless it is Ask of an act of the machine, or the first or the next attempt of an act with
two voters or more, that is not found.  If the class is of Ask of an act of the machine, or of a request of an act with two
voters or more, the act is found at all steps but finitely many, since the machines find each act in `r`." -/
theorem CRun.FindsEach.puts_up {r : CRun P} (h : r.FindsEach) {x : Ag} {κ : Cls Ag Vol A} {N : ℕ}
    (hκ : ∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n))) :
    Ev fun n => ∀ l, Rule.cls x l = some κ → PutsUp P x (r.state n x) l := by
  have key : ∀ g, (g ∈ P.mach ∨ S.Shared g) → (κ = .ask x g ∨ ∃ k, κ = .request x k g) →
      Ev fun n => g ∈ (r.state n x).found := fun g hg e => h x g hg (.inl ⟨κ, N, e, hκ⟩)
  have all : ∀ g, (κ = .ask x g ∨ ∃ k, κ = .request x k g) →
      Ev fun n => (g ∈ P.mach ∨ S.Shared g) → g ∈ (r.state n x).found := fun g e => by
    by_cases hg : g ∈ P.mach ∨ S.Shared g
    · exact (key g hg e).mono fun n h _ => h
    · exact ⟨0, fun n _ h => absurd h hg⟩
  by_cases e : ∃ g, κ = .ask x g ∨ ∃ k, κ = .request x k g
  · obtain ⟨g, e⟩ := e
    refine (all g e).mono fun n h1 l h2 => ?_
    cases l <;> simp only [PutsUp, Rule.cls, Option.some.injEq, reduceCtorEq] at h2 ⊢
    · subst h2; simp at e; subst e; exact fun h => h1 (.inl h)
    · subst h2; simp at e; subst e; exact fun h _ => h1 (.inr h)
  · refine ⟨0, fun n _ l h2 => ?_⟩
    cases l <;> simp only [PutsUp, Rule.cls, Option.some.injEq, reduceCtorEq] at h2 ⊢
    · exact absurd ⟨_, .inl h2.symm⟩ e
    · exact absurd ⟨_, .inr ⟨_, h2.symm⟩⟩ e

/-- Each liveness class that is enabled in every state of a suffix is taken in it. -/
theorem Ctx.taken (C : Ctx S M r) (hu : r.FindsEach) {κ : Cls Ag Vol A} {N : ℕ}
    (h : ∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
  cases κ with
  | join x => exact C.guarded (.inl rfl) (h N le_rfl)
  | willing x i => exact C.guarded (.inr (.inl ⟨i, rfl⟩)) (h N le_rfl)
  | withdraw x i => exact C.guarded (.inr (.inr ⟨i, rfl⟩)) (h N le_rfl)
  | meet x q => exact C.meets h
  | comm x μ y => exact C.communicates (h N le_rfl)
  | _ x =>
    refine C.own_class (x := x) h ?_ (by simp)
      ((hu.puts_up h).mono fun n h _ l _ _ _ e => h l e)
    intro l y h; cases l <;> simp [Rule.cls] at h <;> first | exact ⟨h.1, rfl⟩ | (split at h <;> simp at h <;> exact ⟨h.1, rfl⟩)

/-- "Each request is given up at most once": between two transitions by which `x` gives up an act, `x` attempts it. -/
theorem PRun.attempt_between (wf : S.WF) (R : PRun S) {n₁ n₂ : ℕ} (hn : n₁ < n₂) {x : Ag} {k₁ k₂ : ℕ} {g : A}
    (h1 : R.label n₁ = some (.loc x (.giveUp k₁ g))) (h2 : R.label n₂ = some (.loc x (.giveUp k₂ g))) :
    ∃ n ≥ n₁, ∃ k, R.label n = some (.loc x (.attempt k g)) := by
  by_contra hno
  push Not at hno
  have key : ∀ n, n₁ + 1 ≤ n → ∀ k a y, .asked k a g ∈ R.at n x → .sent ⟨x, k, a⟩ y ∉ R.at n x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro k a y h3 _
      have I := (R.facts wf n₁).1
      obtain ⟨D, N, hf, he⟩ : ∃ D N, Fires S x (R.at n₁ x) (.giveUp k₁ g) D N ∧
          R.at (n₁ + 1) x = (R.at n₁ x \ D) ∪ N := by
        have h4 := R.step _ _ h1
        generalize hs : R.state n₁ = s at h4
        generalize hs' : R.state (n₁ + 1) = s' at h4
        cases h4 with
        | loc _ hf => exact ⟨_, _, by simpa [PRun.at, hs] using hf, by simp [PRun.at, hs, hs']⟩
      rw [he] at h3
      cases hf
      rcases h3 with ⟨h3, h4⟩ | h3
      · have := I.asked_act _ _ _ _ _ _ h3 ‹PAtom.asked k₁ _ g ∈ _›
        subst this
        have := (I.asked_unique _ _ _ _ _ _ h3 ‹PAtom.asked k _ g ∈ _›).1
        subst this; exact h4 (.inl rfl)
      · simp [cancelHead, toGuards] at h3
    | succ n hn ih =>
      intro k a y h3 h4
      have I := (R.facts wf n).1
      have I' := (R.facts wf (n + 1)).1
      by_cases h5 : .sent ⟨x, k, a⟩ y ∈ R.at n x
      · by_cases h6 : .asked k a g ∈ R.at n x
        · exact ih k a y h6 h5
        · rcases R.gained h6 h3 id with ⟨_, _, _, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
          · cases e
          · obtain ⟨-, ⟨g', h7, -⟩, -⟩ := I.sent_ok _ _ _ h5
            obtain ⟨m, h8, h9⟩ := I.asked_le _ _ _ _ h7
            have i1 := I.asked_unique; have i2 := I.count_unique
            cases hf <;> simp [cancelHead, toGuards, eq_sendTo] at hN <;>
              first | (exact hno n (by omega) _ (by grind)) | grind
      · rcases R.gained h5 h4 id with ⟨_, _, _, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
        · cases e
        · have i1 := I.asked_unique
          have hl' := hno n (by omega)
          have h7 : .asked k a g ∈ R.at n x ∨ .asked k a g ∈ N := by
            by_cases h6 : .asked k a g ∈ R.at n x
            · exact .inl h6
            · rcases R.gained h6 h3 id with ⟨_, _, _, e, -⟩ | ⟨l', D', N', hl2, hf', hN'⟩
              · cases e
              · rw [hl] at hl2; cases hl2
                right
                cases hf <;> simp [cancelHead, toGuards, eq_sendTo] at hN <;> cases hf' <;>
                  simp [cancelHead, toGuards, eq_sendTo] at hN' ⊢ <;> grind
          cases hf <;> simp [cancelHead, toGuards, eq_sendTo] at hN h7 <;> grind
  have I := (R.facts wf n₂).1
  have h4 := R.step _ _ h2
  generalize hs : R.state n₂ = s at h4
  generalize R.state (n₂ + 1) = s' at h4
  cases h4 with
  | loc _ hf =>
    cases hf with
    | giveUp h5 h6 => exact key n₂ hn _ _ _ (by simpa [PRun.at, hs] using h5) (by simpa [PRun.at, hs] using h6.2.1)

/-- An own act that is taken is one that the state of the agent goal lets it put up. -/
theorem CRun.puts_up (r : CRun P) {n : ℕ} {x : Ag} {l : Rule Ag Vol A} (hl : r.label n = some (.loc x l))
    (hv : l.vol x = none) : PutsUp P x (r.state n x) l := by
  have hs := r.step n
  generalize r.label n = o at *
  generalize r.state n = c at *
  generalize r.state (n + 1) = c' at *
  cases hs with
  | readAns => simp only [Option.map_eq_some_iff] at hl; obtain ⟨_, _, h⟩ := hl; cases h
  | @readMsg y q m => cases m <;> simp at hl
  | loc h1 h2 =>
    simp only [Option.some.injEq, PLabel.loc.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    have := P.may _ _ _ _ _ h2
    cases this <;> simp [Rule.vol] at hv
  | own =>
    simp only [Option.some.injEq, PLabel.loc.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    assumption
  | _ => simp at hl

/-- "Each act is given up finitely many times in `r`." -/
theorem Ctx.given [Finite Ag] (C : Ctx S M r) (hf : r.FindsEach) (g : A) :
    Ev fun n => ∀ x k, (r.induces C.wf M C.new).label n ≠ some (.loc x (.giveUp k g)) := by
  have tr : ∀ k l, (r.induces C.wf M C.new).label k = some l → ∃ m ≥ k, r.label m = some l := by
    intro k l hl
    change onceLab (fun n => tau P (r.state n)) r.label k = _ at hl
    cases h0 : blockStart (fun n => tau P (r.state n)) (k + 1) with
    | none => simp [onceLab, h0] at hl
    | some m' =>
      obtain ⟨m, l', rfl, -, -, h1, h2, -⟩ := onceLab_some (r.moves C.wf M C.new) h0
      rw [h1] at hl; cases hl
      have := blockStart_ge h0
      exact ⟨m, by omega, h2⟩
  have one : ∀ x, Ev fun n => ∀ k, (r.induces C.wf M C.new).label n ≠ some (.loc x (.giveUp k g)) := by
    intro x
    by_contra hno
    have inf : ∀ N, ∃ n ≥ N, ∃ k, (r.induces C.wf M C.new).label n = some (.loc x (.giveUp k g)) := by
      intro N; by_contra h; push Not at h; exact hno ⟨N, h⟩
    have up : ∀ N, ∃ m ≥ N, ∃ k, r.label m = some (.loc x (.giveUp k g)) := by
      intro N
      obtain ⟨n, hn, k, h⟩ := inf N
      obtain ⟨m, hm, h⟩ := tr n _ h
      exact ⟨m, by omega, k, h⟩
    obtain ⟨m, -, k, h⟩ := up 0
    obtain ⟨N, h1⟩ := hf x g (.inr (r.puts_up h rfl).1) <| .inr fun N => by
      obtain ⟨n₁, hn₁, k₁, h1⟩ := inf N
      obtain ⟨n₂, hn₂, k₂, h2⟩ := inf (n₁ + 1)
      obtain ⟨n, hn, k, h3⟩ := PRun.attempt_between C.wf _ (by omega) h1 h2
      obtain ⟨m, hm, h3⟩ := tr n _ h3
      exact ⟨m, by omega, k, h3⟩
    obtain ⟨m, hm, k, h⟩ := up N
    exact (r.puts_up h rfl).2 (h1 m hm)
  exact (Ev.all (s := Set.univ) Set.finite_univ fun x _ => one x).mono fun n h x => h x trivial

/-- Theorem (Compilation), item 2: "If also `r` is correct, and the machines find each act in `r`, then `τ(r)` is a correct
run of `M(𝒢)` over `P`."  Here of any contract `M(𝒢)` with the properties `wf`. -/
theorem compilation_of [Finite Ag] (wf : S.WF) (M : Names S) (r : CRun P) (hn : r.CreatesNew) (hc : r.Correct)
    (hf : r.FindsEach) : (r.induces wf M hn).CorrectWith ∅ := by
  have C : Ctx S M r := ⟨wf, hn, hc⟩
  have give : ∀ (l : PLabel Ag Vol A) g, GivesUp g l → ∃ x k, l = .loc x (.giveUp k g) := by
    intro l g hg
    cases l with
    | loc x l => cases l <;> simp [GivesUp] at hg; exact ⟨_, _, by rw [hg]⟩
    | _ => exact absurd hg id
  refine ⟨⟨0, fun _ _ _ _ _ _ => id⟩, fun κ N h1 h2 => ?_, fun g => ?_, fun _ _ _ ⟨_, _, h⟩ => h.elim⟩
  · refine (C.fair_of (Q := fun _ => True) (fun κ N _ h => C.taken hf h) trivial h1 fun n hn' l hl hl' => ?_).elim
    refine h2 n hn' l hl ⟨hl', fun g hg => ?_⟩
    obtain ⟨x, k, rfl⟩ := give l g hg
    cases hl'
  · obtain ⟨N, h⟩ := C.given hf g
    refine ⟨N, fun n hn' l hl hg => ?_⟩
    obtain ⟨x, k, rfl⟩ := give l g hg
    exact h n hn' x k hl

end Run

end Grassroots.IVMAT
