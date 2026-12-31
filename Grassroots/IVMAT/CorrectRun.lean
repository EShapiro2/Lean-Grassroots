/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): Theorem (Compilation), item 2, and Corollary (Cascade).
Source: EShapiro2/IVMAT, commit 3547faa, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.InducedRun
import Grassroots.IVMAT.Kept
import Grassroots.IVMAT.Begun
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

/-- Propose of `g` is ready at `x`. -/
def CRun.Can (r : CRun P) (n : ℕ) (x : Ag) (g : A) : Prop := OwnAct S (r.state n) x (.loc x (.propose g))

/-- Propose of `g` is ready at `x` since the step `m`. -/
structure CRun.Since (r : CRun P) (m n : ℕ) (x : Ag) (g : A) : Prop where
  le : m ≤ n
  step : r.Step m x
  can : ∀ k, m ≤ k → k ≤ n → r.Step k x → r.Can k x g
  new : ∀ m' < m, r.Step m' x → ∃ k, m' ≤ k ∧ k < m ∧ r.Step k x ∧ ¬ r.Can k x g

/-- The proposal, or the attempt, is in the agent state, of an act that conflicts with `g` at `x`. -/
def Held (S : Sys Ag Atom Vol A) (s : PLoc Ag Atom Vol A) (x : Ag) (g : A) : ℕ ⊕ Att Ag → Prop
  | .inl k => ∃ a g', .prop k a g' ∈ s ∧ S.conflict g' g x
  | .inr e => ∃ g', .recd (.att e g') ∈ s ∧ S.conflict g' g x

/-- "When Propose of an act `g` becomes ready, the agent may have proposals and attempts of acts that conflict
with `g` at it.  The agent goal puts up the Propose only once each of these has ended."  One of them
has not. -/
def CRun.Waits (r : CRun P) (n : ℕ) (x : Ag) (g : A) : Prop :=
  ∃ m, r.Since m n x g ∧ ∃ b, Held S (r.state m x).st x g b ∧ Held S (r.state n x).st x g b

/-- The agent goal puts up the own act. -/
structure CRun.PutUp (r : CRun P) (n : ℕ) (x : Ag) (l : PLabel Ag Vol A) : Prop where
  own : OwnAct S (r.state n) x l
  up : Up P (r.state n) x l
  waits : ∀ g, l = .loc x (.propose g) → ¬ r.Waits n x g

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

/-- "An approval question of an attempt is decided in `r` if the proposer of the attempt decides the
attempt in `r`, with the commit or with an abort."
Difference: none. -/
def CRun.Decided (r : CRun P) (e : Att Ag) : Prop :=
  ∃ n l, r.label n = some (.loc e.by_ l) ∧ l.cls e.by_ = some (.decide e.by_ e)

/-- "each approval question of an attempt in `r` is answered or decided".  "The
Willing of that volition by its implication with the attempt is ready at the agent", when the question is
asked.
Difference: none.  Decision 165. -/
def CRun.Answered (r : CRun P) : Prop :=
  ∀ n x e g D N, r.Step n x → S.Willer x → x ∈ S.guards g →
    .joined ∈ (r.state n x).st → .recd (.att e g) ∈ (r.state n x).st →
    .willing (S.vol g) ∉ (r.state n x).st → (e, g) ∉ (r.state n x).refd →
    Fires S x (r.state n x).st (.willing (S.vol g)) D N →
    r.Decided e ∨ ∃ m ≥ n, (r.state m x).pend = some (.ans (.yes e g)) ∨
      (r.state m x).pend = some (.ans (.no e g)) ∨ .recd (.att e g) ∉ (r.state m x).st ∨
      .willing (S.vol g) ∈ (r.state m x).st

/-- "The machines find each act in `r` if the following holds of each act of the machine.  If the act has two
voters or more, or the liveness class of its Propose is enabled in every state of a suffix of `τ(r)`, then the
act is found in every configuration of a suffix of `r`."
Difference: none. -/
def CRun.FindsEach (r : CRun P) : Prop :=
  ∀ x, ∀ g ∈ P.mach, (x ∈ S.voters g ∧ S.Shared g ∨
      ∃ N, ∀ n ≥ N, EnabledApart S ∅ (.propose x g) (tau P (r.state n))) →
    ∃ N, ∀ n ≥ N, g ∈ (r.state n x).found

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
variable {r : CRun P} {Δ : Ag → Set Atom}

/-- What the proofs of the cases use of the run. -/
structure Ctx (S : Sys Ag Atom Vol A) (M : Names S) (Δ : Ag → Set Atom) (r : CRun P) : Prop where
  wf : S.WF
  hΔ : S.HasDeliveries Δ
  heads : Heads S Δ
  F : Firsts S
  parts : ∀ g, S.created g ⊆ S.parts g
  new : r.CreatesNew
  ok : r.Correct

variable {M : Names S}

theorem Ctx.inv (C : Ctx S M Δ r) (n : ℕ) : CInv S (r.state n) := (r.facts C.wf M C.new n).1
theorem Ctx.reach (C : Ctx S M Δ r) (n : ℕ) : PReach S (tau P (r.state n)) := (r.facts C.wf M C.new n).2

/-- A transition of a liveness class changes the value of `τ`. -/
theorem Ctx.changes (C : Ctx S M Δ r) {n : ℕ} {l : PLabel Ag Vol A} (hl : r.label n = some l)
    (hc : l.cls S ≠ none) : tau P (r.state (n + 1)) ≠ tau P (r.state n) := by
  rcases r.moves C.wf M C.new n with ⟨h, -⟩ | ⟨l', h, h'⟩
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h; exact h'.changes C.wf hc

/-- A class of `Q` that is enabled in a suffix of the induced run is taken in it, if it is so in `r`. -/
theorem Ctx.fair_of (C : Ctx S M Δ r) {Q : Cls Ag Vol A → Prop}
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

theorem Ctx.index' (C : Ctx S M Δ r) : ∃ k : ℕ → ℕ, ∀ n, (r.induces C.wf M C.new).state (k n) = tau P (r.state n) := by
  obtain ⟨k, -, h⟩ := onceRun_index (f := fun n => tau P (r.state n)) (lab := r.label)
      (by simp only [r.init]; exact tau_initial) (r.moves C.wf M C.new)
  exact ⟨k, fun n => (h n).1⟩

theorem Ctx.index (C : Ctx S M Δ r) : ∃ (R : PRun S) (k : ℕ → ℕ), Monotone k ∧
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
      (r.state n x).sent ⊆ (r.state m x).sent ∧ (r.state n x).got ⊆ (r.state m x).got ∧
      (r.state n x).refd ⊆ (r.state m x).refd := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨id, .rfl, .rfl, .rfl⟩
  | succ m _ ih =>
    obtain ⟨a, b, c, d⟩ := (r.step m).mono x
    exact ⟨a ∘ ih.1, ih.2.1.trans b, ih.2.2.1.trans c, ih.2.2.2.trans d⟩

/-- "The agent goal dispatches each input that it reads", with the agent state that it had at the
reading. -/
theorem Ctx.dispatched (C : Ctx S M Δ r) {n : ℕ} {x : Ag} {i : Input Ag Vol A}
    (hp : (r.state n x).pend = some i) : ∃ m ≥ n, (r.state m x).pend = some i ∧
      (r.state m x).st = (r.state n x).st ∧ (r.state m x).sent = (r.state n x).sent ∧
      (r.state m x).refd = (r.state n x).refd ∧ (r.state (m + 1) x).pend = none := by
  obtain ⟨m, hm, h⟩ := C.ok.steps n x
  by_contra hno
  push Not at hno
  have : ∀ m ≥ n, (r.state m x).pend = some i ∧ (r.state m x).st = (r.state n x).st ∧
      (r.state m x).sent = (r.state n x).sent ∧ (r.state m x).refd = (r.state n x).refd := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hp, rfl, rfl, rfl⟩
    | succ m hm ih =>
      rcases (r.step m).kept ih.1 with h1 | h1
      · exact ⟨h1.1, h1.2.1.trans ih.2.1, h1.2.2.1.trans ih.2.2.1, h1.2.2.2.2.trans ih.2.2.2⟩
      · exact absurd h1 (hno m hm ih.1 ih.2.1 ih.2.2.1 ih.2.2.2)
  rw [CRun.Step, (this m hm).1] at h; cases h

/-- Each message is read and dispatched. -/
theorem Ctx.pend_done (C : Ctx S M Δ r) {n : ℕ} {x q : Ag} {m : NMsg Ag A}
    (hp : (r.state n x).pend = some (.msg q m)) : ∃ k ≥ n,
      (∀ μ, m = .proto μ → .recd μ ∈ (r.state k x).st) ∧ (m = .hello → q ∈ (r.state k x).got) ∧
      (m = .started → .joined ∈ (r.state k x).st) := by
  obtain ⟨k, hk, h1, -, -, -, h2⟩ := C.dispatched hp
  exact ⟨k + 1, by omega, (r.step k).disp_msg h1 h2⟩

theorem Ctx.out_read (C : Ctx S M Δ r) {n : ℕ} {x y : Ag} {m : NMsg Ag A}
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

theorem Ctx.out_done (C : Ctx S M Δ r) {n : ℕ} {x y : Ag} {m : NMsg Ag A}
    (h : (m, y) ∈ (r.state n x).out) : ∃ k ≥ n,
      (∀ μ, m = .proto μ → .recd μ ∈ (r.state k y).st) ∧ (m = .hello → x ∈ (r.state k y).got) ∧
      (m = .started → .joined ∈ (r.state k y).st) := by
  obtain ⟨k, hk, h1, -⟩ := C.out_read h
  obtain ⟨j, hj, h2⟩ := C.pend_done h1
  exact ⟨j, by omega, h2⟩

/-- "The agent goal reads each message `started`". -/
theorem Ctx.joins (C : Ctx S M Δ r) {n : ℕ} {x : Ag} (h : .joined ∈ tauConf (r.state n) x) :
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
theorem Ctx.arrives (C : Ctx S M Δ r) {n : ℕ} {x : Ag} {μ : Msg Ag A}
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

/-- "So the agent goal of `x` has read an answer whose dispatch takes an act with that volition, and
the reduction of the dispatch clause is enabled until it is taken." -/
theorem Ctx.answer (C : Ctx S M Δ r) {n : ℕ} {x : Ag} {a : Ans Ag Vol A} {t : Take Ag Atom Vol A}
    (hp : (r.state n x).pend = some (.ans a))
    (ht : P.take x (r.state n x).st (r.state n x).sent a = some t) : ∃ m ≥ n,
    match t with
    | .join => r.label m = some (.join x)
    | .loc l D N => r.label m = some (.loc x l)
    | .create g => r.label m = some (.create g) ∧ x = S.starter g
    | .hello q => q ∈ (r.state (m + 1) x).sent := by
  obtain ⟨m, hm, h1, h2, h3, -, h4⟩ := C.dispatched hp
  have h5 := (r.step m).dispatches h1 h4
  rw [h2, h3, ht] at h5
  refine ⟨m, hm, ?_⟩
  cases t with
  | join => exact h5
  | loc => exact h5.1
  | create g => refine ⟨h5, ?_⟩; cases P.may _ _ _ _ _ ht; assumption
  | hello q => simp only at h5 ⊢; rw [h5]; exact .inl rfl

theorem Ctx.steps (C : Ctx S M Δ r) (x : Ag) : ∀ n, ∃ m ≥ n, r.Step m x :=
  fun n => C.ok.steps n x

/-- A class of own acts of which an act is put up at each step of a suffix is taken in it. -/
theorem Ctx.own (C : Ctx S M Δ r) {x : Ag} {κ : Cls Ag Vol A} {N : ℕ}
    (h : ∀ n ≥ N, r.Step n x → ∃ l, r.PutUp n x l ∧ l.cls S = some κ) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
  refine C.ok.own x κ N (fun n hn hp => ?_) fun m => ?_
  · obtain ⟨l, h1, h2⟩ := h n hn hp; exact ⟨l, h1.own, h2⟩
  · obtain ⟨n, hn, hp⟩ := C.steps x (max m N)
    exact ⟨n, by omega, hp, h n (by omega) hp⟩

theorem Ctx.hellos (C : Ctx S M Δ r) (n : ℕ) : Hellos (r.state n) := by
  induction n with
  | zero => rw [r.init]; intro x q h; exact absurd h id
  | succ n ih => exact ih.step (r.step n)

/-- "Meet, by which `x` adds `met(q)`." -/
theorem Ctx.meets (C : Ctx S M Δ r) {x q : Ag} {N : ℕ}
    (h : ∀ n ≥ N, EnabledApart S ∅ (.meet x q) (tau P (r.state n))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some (.meet x q) := by
  have key : ∀ n ≥ N, .met q ∉ (r.state n x).st ∧ x ∈ (r.state n q).sent ∧
      (q ∈ (r.state n x).sent ∨ ∃ a, (r.state n x).pend = some (.ans a) ∧
        P.take x (r.state n x).st (r.state n x).sent a = some (.hello q)) := by
    intro n hn
    obtain ⟨l, s', hl, hs, -⟩ := h n hn
    cases l <;> simp [PLabel.cls] at hl
    case loc y l => cases l <;> simp [Rule.cls] at hl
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
    ⟨.meet x q, ⟨.meet ((r.mono (by omega) x).2.1 h1) ((r.mono hn x).2.2.1 h2) (key n (by omega)).1,
      trivial, nofun⟩, rfl⟩
  exact ⟨n, by omega, h3⟩

/-- "Communicate of a message `μ` from `x` to `y`." -/
theorem Ctx.communicates (C : Ctx S M Δ r) {x y : Ag} {μ : Msg Ag A} {N : ℕ}
    (h : EnabledApart S ∅ (.comm x μ y) (tau P (r.state N))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some (.comm x μ y) := by
  obtain ⟨l, s', hl, hs, -⟩ := h
  cases l <;> simp [PLabel.cls] at hl
  case loc y l => cases l <;> simp [Rule.cls] at hl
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
theorem Ctx.guarded (C : Ctx S M Δ r) {κ : Cls Ag Vol A} {x : Ag} {N : ℕ}
    (hκ : κ = .join x ∨ (∃ i, κ = .willing x i) ∨ ∃ i, κ = .withdraw x i)
    (h : EnabledApart S ∅ κ (tau P (r.state N))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
  obtain ⟨l, s', hl, hs, -⟩ := h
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
      cases l <;> simp [Rule.cls] at hl <;> subst hl <;> simp at hκ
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

/-! ## The vote unwilling -/

/-- What holds in the suffix in which "the one act of the class that is ready at each later step is the
vote unwilling of `x` on an attempt `e`" of the act `g`, and the agent goal does not put it up. -/
structure Waits (S : Sys Ag Atom Vol A) (a : AGoal Ag Atom Vol A) (x : Ag) (e : Att Ag) (g : A) : Prop where
  willer : S.Willer x
  guard : x ∈ S.guards g
  other : x ≠ e.by_
  att : .recd (.att e g) ∈ a.st
  unwilling : .willing (S.vol g) ∉ a.st
  refd : (e, g) ∉ a.refd

/-- A suffix from `m₁` in which `x` waits on `e` for `g`.  At each step `x` is free for `g`. -/
structure Suffix (S : Sys Ag Atom Vol A) (r : CRun P) (x : Ag) (e : Att Ag) (g : A)
    (m₁ : ℕ) : Prop where
  joined : ∀ n ≥ m₁, .joined ∈ (r.state n x).st
  waits : ∀ n ≥ m₁, Waits S (r.state n x) x e g
  free : ∀ n ≥ m₁, r.Step n x → Free S g x (r.state n x).st

/-- The facts of the messages and of the refusals, over the run. -/
theorem Ctx.hist (C : Ctx S M Δ r) : ∃ H : ℕ → Hist Ag A,
    (∀ n, Inv S (tauConf (r.state n)) (H n) ∧ Msgs S (tauConf (r.state n)) (H n) ∧
      Refs S (tauConf (r.state n)) (H n)) ∧
    (∀ n m, n ≤ m → (H n).atts ⊆ (H m).atts ∧ (H n).com ⊆ (H m).com ∧ (H n).abt ⊆ (H m).abt) ∧
    ∀ n e l, r.label n = some (.loc e.by_ l) → l.cls e.by_ = some (.decide e.by_ e) →
      e ∈ (H (n + 1)).com ∨ e ∈ (H (n + 1)).abt := by
  obtain ⟨R, k, hk, h⟩ := C.index
  have e0 : ∀ n, (R.state (k n)).conf = tauConf (r.state n) := fun n => by rw [(h n).1]; rfl
  refine ⟨fun n => R.hist (k n), fun n => ?_, fun n m hnm => R.hist_mono (hk hnm), fun n e l hl hc => ?_⟩
  · rw [← e0]; exact ⟨(R.facts C.wf _).1, (R.facts C.wf _).2, R.refs_of C.wf _⟩
  · obtain ⟨h1, h2⟩ := (h n).2 _ hl (by simp [PLabel.cls, hc])
    simp only [h2, PRun.hist, h1]
    cases l <;> simp [Rule.cls] at hc <;> subst hc <;> simp [Hist.after]

theorem Ctx.att_unique (C : Ctx S M Δ r) {x : Ag} {e : Att Ag} {g g' : A} {n n' : ℕ}
    (h : .recd (.att e g) ∈ (r.state n x).st) (h' : .recd (.att e g') ∈ (r.state n' x).st) : g' = g := by
  obtain ⟨H, h1, h2, -⟩ := C.hist
  have a := (h2 _ _ (le_max_left n n')).1 ((h1 n).1.rec_att _ _ _ (st_tau h)).1
  have b := (h2 _ _ (le_max_right n n')).1 ((h1 n').1.rec_att _ _ _ (st_tau h')).1
  exact (h1 _).1.atts_fun _ _ _ b a

variable {x : Ag} {e : Att Ag} {g : A} {m₁ : ℕ}

theorem Waits.voter (C : Ctx S M Δ r) {a : AGoal Ag Atom Vol A} (W : Waits S a x e g) : x ∈ S.voters g :=
  C.wf.guards_voters g W.guard

/-- An act of `x` at a step: its implication, and what it makes of the agent state. -/
theorem CRun.act (r : CRun P) {n : ℕ} {l : PLabel Ag Vol A} {κ : Cls Ag Vol A} (hl : r.label n = some l)
    (hc : l.cls S = some κ) (hκ : ∀ l' : Rule Ag Vol A, ∀ y, l'.cls y = some κ → y = x)
    (hn : (∀ y, κ ≠ .join y) ∧ (∀ y z, κ ≠ .meet y z) ∧ (∀ y μ z, κ ≠ .comm y μ z) ∧ ∀ y i, κ ≠ .willing y i) :
    ∃ l' D N, r.label n = some (.loc x l') ∧ l'.cls x = some κ ∧ Fires S x (r.state n x).st l' D N ∧
      (r.state (n + 1) x).st = ((r.state n x).st \ D) ∪ {b ∈ N | ¬ b.IsSend} := by
  cases l with
  | loc y l' =>
    simp only [PLabel.cls] at hc
    obtain rfl := hκ _ _ hc
    obtain ⟨D, N, h1, h2, -⟩ := (r.step n).at_loc hl
    exact ⟨l', D, N, hl, hc, h1, h2⟩
  | _ => simp [PLabel.cls] at hc <;> subst hc <;> simp at hn

/-- An own act is taken at a step. -/
theorem CRun.at_step (r : CRun P) {n : ℕ} {l : Rule Ag Vol A} (hl : r.label n = some (.loc x l))
    (hv : l.vol x = none) : r.Step n x := by
  have hs := r.step n
  show (r.state n x).pend = none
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
  | own h1 =>
    simp only [Option.some.injEq, PLabel.loc.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact h1
  | _ => simp at hl

/-- An own act that is taken is one that the state of the agent goal lets it put up. -/
theorem CRun.puts_up (r : CRun P) {n : ℕ} {l : Rule Ag Vol A} (hl : r.label n = some (.loc x l))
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

theorem Rule.cls_plain {l : Rule Ag Vol A} {y : Ag} {κ : Cls Ag Vol A} (h : l.cls x = some κ)
    (hκ : (∃ r', κ = .close y r') ∨ (∃ r', κ = .retract y r')) : l.vol x = none := by
  rcases hκ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases l <;> simp [Rule.cls] at h <;> rfl

/-- In the suffix the attempt is not closed at `x`. -/
theorem Suffix.no_close (C : Ctx S M Δ r) (Z : Suffix S r x e g m₁) {n : ℕ} (hn : n ≥ m₁)
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hl : r.label n = some (.loc x l)) (hf : Fires S x (r.state n x).st l D N)
    (hc : l.cls x = some (.close x e)) (hs : (r.state (n + 1) x).st = ((r.state n x).st \ D) ∪ {b ∈ N | ¬ b.IsSend}) :
    False := by
  have W := Z.waits n hn
  have W' := Z.waits (n + 1) (by omega)
  obtain ⟨H, h1, h2, -⟩ := C.hist
  have hv0 := Rule.cls_plain hc (.inl ⟨_, rfl⟩)
  have hfree := Z.free n hn (r.at_step hl hv0)
  cases hf <;> simp [Rule.cls] at hc
  case closeVoter _ _ _ _ _ hb _ => exact hfree e g (hc ▸ hb) W.att (C.wf.conflict_refl (W.voter C))
  case closeRecipient g' r' hv hv' hm =>
    subst hc
    have a := ((h1 n).1.commit_rec _ _ _ (st_tau hm)).1
    have b := ((h1 n).1.rec_att _ _ _ (st_tau W.att)).1
    rw [(h1 n).1.atts_fun _ _ _ a b] at hv'
    exact hv' (W.voter C)
  case closeAbort hb => exact hfree e g (hc ▸ hb) W.att (C.wf.conflict_refl (W.voter C))
  case closeAbortFree g' r' _ _ _ ha _ =>
    subst hc
    have := C.att_unique W.att ha
    subst this
    have := W'.att
    rw [hs] at this; simp at this
  case closeAbortVoted r' _ _ hv =>
    subst hc
    exact (h1 n).2.1.voted_att _ _ _ (st_tau hv) (st_tau W.att)

/-- "Let it be decided. … So `e` is aborted, and the abort of `e` arrives at `x`, as above.  Close of
`e` is then put up at each step, and is taken, and no vote on `e` is ready after it." -/
theorem Suffix.undecided (C : Ctx S M Δ r) (Z : Suffix S r x e g m₁) : ¬ r.Decided e := by
  rintro ⟨j, l, hl, hc⟩
  obtain ⟨H, h1, h2, h3⟩ := C.hist
  have hdec := h3 j e l hl hc
  obtain ⟨n₂, hn₂, hp⟩ := C.steps x (max (j + 1) m₁)
  have W := Z.waits n₂ (by omega)
  have hj := Z.joined n₂ (by omega)
  have hm := h2 (j + 1) n₂ (by omega)
  have hat := ((h1 n₂).1.rec_att _ _ _ (st_tau W.att)).1
  have hfree : .busy e ∉ tauConf (r.state n₂) x := fun hb =>
    Z.free n₂ (by omega) hp e g ((mem_tau_iff (C.inv n₂) hj hp id).1 hb) W.att (C.wf.conflict_refl (W.voter C))
  have hv := W.voter C
  rcases hdec with hdec | hdec
  · rcases (h1 n₂).2.1.committed e g x hat (hm.2.1 hdec) hv W.other with h | h | h
    · exact hfree (((h1 n₂).1.commit_rec _ _ _ h).2.2.2.2.1 hv)
    · exact hfree (((h1 n₂).1.commit_send _ _ _ _ h).2.2.2.2.2 hv)
    · exact h.1 (st_tau W.att)
  · obtain ⟨n₃, hn₃, h4⟩ : ∃ n₃ ≥ n₂, .recd (.abort e) ∈ (r.state n₃ x).st := by
      refine C.arrives ?_
      rcases (h1 n₂).2.1.aborted e g x hat (hm.2.2 hdec) hv W.other with h | h | h
      · exact .inl h
      · exact .inr ⟨_, h⟩
      · exact absurd (st_tau W.att) h.1
    have stay : ∀ n ≥ n₃, .recd (.abort e) ∈ (r.state n x).st := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact h4
      | succ n hn ih =>
        by_contra h5
        obtain ⟨l, D, N, hl, hf, hD, hs, -⟩ := (r.step n).st_lost ih h5
        refine Z.no_close C (by omega) hl hf ?_ hs
        cases hf <;> simp at hD <;> first | (subst hD; rfl) | skip
        case clear h _ _ => subst hD; simp at h
    obtain ⟨n, hn, l, hl, hc⟩ := C.own (x := x) (κ := .close x e) (N := n₃) fun n hn hp => by
      have W := Z.waits n (by omega)
      exact ⟨.loc x (.closeAbort e), ⟨.loc (Z.joined n (by omega)) rfl
        (.closeAbortFree (W.voter C) W.other (stay n hn) W.att fun hb =>
          Z.free n (by omega) hp e g hb W.att (C.wf.conflict_refl (W.voter C))), trivial, nofun⟩, rfl⟩
    obtain ⟨l', D, N, h8, h5, h6, h7⟩ := r.act (x := x) hl hc
      (by intro l' y h; cases l' <;> simp [Rule.cls] at h <;> exact h.1) (by simp)
    exact Z.no_close C (by omega) h8 h6 h5 h7

/-- "In each state of the suffix `x` is free for the act of `e`, since each vote of `x` on `e` requires it.  So
`x` decides no attempt of an act with the volition `i` in the suffix, and gets no new decline with `i`.  Its
declines are finitely many, and it removes each that has `i`, by Retract, which is put up at each
step." -/
theorem Suffix.declines (C : Ctx S M Δ r) (Z : Suffix S r x e g m₁) :
    ∃ N ≥ m₁, ∀ n ≥ N, ∀ g' e' y, S.vol g' = S.vol g → .declined g' e' y ∉ (r.state n x).st := by
  let D : ℕ → Set (A × Att Ag × Ag) := fun n =>
    {q | S.vol q.1 = S.vol g ∧ .declined q.1 q.2.1 q.2.2 ∈ (r.state n x).st}
  have fin : ∀ n, (D n).Finite := by
    have : ∀ n, {q : A × Att Ag × Ag | .declined q.1 q.2.1 q.2.2 ∈ (r.state n x).st}.Finite := by
      intro n
      induction n with
      | zero => rw [r.init]; simp [CConf.initial]
      | succ n ih => exact (r.step n).declines x ih
    exact fun n => (this n).subset fun q hq => hq.2
  have anti : ∀ n ≥ m₁, D (n + 1) ⊆ D n := by
    rintro n hn q ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h3
    obtain ⟨l, D, N, hl, hf, hN⟩ := (r.step n).declined_new h3 h2
    cases hf <;> simp at hN
    case abortUnwilling g₁ e₁ y₁ hby ha hb _ _ =>
      obtain ⟨h4, -, -⟩ := hN
      rw [h4] at h1
      exact Z.free n hn (r.at_step hl rfl) _ _ hb ha
        (C.wf.conflict_symm _ _ _ (C.wf.conflict_vol _ _ _ ((Z.waits n hn).voter C) h1.symm))
  have anti' : ∀ n ≥ m₁, ∀ m ≥ n, D m ⊆ D n := by
    intro n hn m hm
    induction m, hm using Nat.le_induction with
    | base => exact .rfl
    | succ m hm ih => exact (anti m (by omega)).trans ih
  suffices ∀ k, ∀ n ≥ m₁, (fin n).toFinset.card ≤ k → ∃ N ≥ n, D N = ∅ by
    obtain ⟨N, hN, h⟩ := this _ m₁ le_rfl le_rfl
    refine ⟨N, hN, fun n hn g' e' y h1 h2 => ?_⟩
    have := anti' N hN n hn (show (g', e', y) ∈ D n from ⟨h1, h2⟩)
    rw [h] at this; exact this
  intro k
  induction k with
  | zero => intro n hn h; exact ⟨n, le_rfl, by
      have : (fin n).toFinset = ∅ := Finset.card_eq_zero.1 (by omega)
      simpa using this⟩
  | succ k ih =>
    intro n hn hk
    by_cases h0 : D n = ∅
    · exact ⟨n, le_rfl, h0⟩
    suffices ∃ m ≥ n, ∃ q ∈ D n, q ∉ D m by
      obtain ⟨m, hm, q, h1, h2⟩ := this
      have : (fin m).toFinset.card < (fin n).toFinset.card :=
        Finset.card_lt_card ((Set.Finite.toFinset_ssubset_toFinset (hs := fin m) (ht := fin n)).2
          ⟨anti' n hn m hm, fun h => h2 (h h1)⟩)
      obtain ⟨N, hN, h⟩ := ih m (by omega) (by omega)
      exact ⟨N, by omega, h⟩
    by_contra hno
    push Not at hno
    obtain ⟨⟨g', e', y⟩, hq⟩ := Set.nonempty_iff_ne_empty.2 h0
    have hq' := fun m hm => hno m hm _ hq
    obtain ⟨H, h1, h2, -⟩ := C.hist
    have hby : e'.by_ = x := ((h1 n).2.2.declined _ _ _ _ (st_tau hq.2)).1
    obtain ⟨m, hm, l, hl, hc⟩ := C.own (x := x) (κ := .retract x e') (N := n) fun m hm hp => by
      have W := Z.waits m (by omega)
      have h3 := hq' m hm
      exact ⟨.loc x (.retract e'), ⟨.loc (Z.joined m (by omega)) rfl
        (.retractDecline hby h3.2 (by rw [show S.vol g' = S.vol g from h3.1]; exact W.unwilling)), trivial, nofun⟩, rfl⟩
    obtain ⟨l', D', N, -, h5, h6, h7⟩ := r.act (x := x) hl hc
      (by intro l' y h; cases l' <;> simp [Rule.cls] at h <;> exact h.1) (by simp)
    have h8 := (hq' m hm).2
    have nr : ∀ g'' y', .refused g'' e' y' ∉ (r.state m x).st := fun g'' y' h9 =>
      (h1 m).2.2.refused_declined _ _ _ _ _ _ (st_tau h9) (st_tau h8)
    cases h6 <;> simp [Rule.cls] at h5 <;> subst h5
    case retract _ h _ _ => exact h hby.symm
    case retracted h => exact nr _ _ h
    case retractOwn h _ => exact nr _ _ h
    case retractDecline g'' _ y' hb h9 h10 =>
      have hg : g'' = g' := (h1 m).1.atts_fun _ _ _ ((h1 m).2.2.declined _ _ _ _ (st_tau h9)).2.2
        ((h1 m).2.2.declined _ _ _ _ (st_tau h8)).2.2
      subst hg
      have h11 : (g'', _, y') ∈ D n := anti' n hn m hm ⟨hq.1, h9⟩
      have h12 := hno (m + 1) (by omega) _ h11
      have := h12.2
      rw [h7] at this; simp at this

/-- A voter that has the transaction of an act may take Close of it. -/
theorem Ctx.close_ready (C : Ctx S M Δ r) {n : ℕ} {e₁ : Att Ag} {g₁ : A} (hj : .joined ∈ (r.state n x).st)
    (hp : r.Step n x) (h : .recd (.commit e₁ g₁) ∈ (r.state n x).st) (hv : x ∈ S.voters g₁) :
    Fires S x (r.state n x).st (.closeCommit e₁ g₁)
      (.app '' S.del g₁ x (r.state n x).st.app ∪ {.willing (S.vol g₁), .recd (.att e₁ g₁), .recd (.yes e₁ g₁ x), .busy e₁,
          .recd (.commit e₁ g₁), .recd (.wound e₁ x)} ∪ Set.range .unchanged) (.app '' S.add g₁ x (r.state n x).st.app) := by
  obtain ⟨R, k, -, hR⟩ := C.index
  have e0 : R.at (k n) x = tauConf (r.state n) x := by rw [PRun.at, (hR n).1]; rfl
  have I := (R.facts C.wf (k n)).1
  have back : ∀ {b : PAtom Ag Atom Vol A}, ¬ b.IsSend → b ∈ R.at (k n) x → b ∈ (r.state n x).st := fun hb h =>
    (mem_tau_iff (C.inv n) hj hp hb).1 (e0 ▸ h)
  have hc : .recd (.commit e₁ g₁) ∈ R.at (k n) x := e0 ▸ st_tau h
  obtain ⟨ha, -, -, hne, hb, -⟩ := I.commit_rec _ _ _ hc
  replace hb := hb hv
  obtain ⟨g₂, h1, h2⟩ := I.busy_rec _ _ hb
  have : g₂ = g₁ := I.atts_fun _ _ _ (I.rec_att _ _ _ h1).1 ha
  subst this
  have h3 := R.heads C.wf C.hΔ C.heads (k n) x _ _ hb h1
  have h4 : (R.at (k n) x).app = (r.state n x).st.app := Set.ext fun a => ⟨back id, fun h => e0 ▸ st_tau h⟩
  exact .closeVoter hv hne h (back id h1) (back id (h2 hne)) (back id hb) (h4 ▸ h3)

/-- "So no act with the volition `i` creates `x`.  So `x` is present from some step on." -/
theorem Suffix.present (C : Ctx S M Δ r) (Z : Suffix S r x e g m₁)
    (hg : ∀ g', S.vol g' = S.vol g → x ∉ S.created g') :
    ∃ N ≥ m₁, ∀ n ≥ N, Present S x (r.state n x).st := by
  suffices ∃ N ≥ m₁, Present S x (r.state N x).st by
    obtain ⟨N, hN, h⟩ := this
    refine ⟨N, hN, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      rcases ih with h1 | ⟨a, h1, h2⟩
      · exact .inl h1
      · refine .inr ⟨a, h1, ?_⟩
        by_contra h3
        obtain ⟨l, D, N, -, hf, hD, -⟩ := (r.step n).st_lost h2 h3
        cases hf <;> simp at hD <;> exact C.wf.permanent _ _ _ _ hD h1
  by_contra hno
  push Not at hno
  obtain ⟨H, h1, h2, -⟩ := C.hist
  have W := Z.waits m₁ le_rfl
  have hx : x ∈ M.ofAct (.recd (.att e g) : PAtom Ag Atom Vol A) :=
    M.parts _ (C.wf.voters_parts _ (W.voter C))
  rcases (C.reach m₁).begun C.wf C.F C.parts M x _ (st_tau W.att) x hx with (h | h) | ⟨g', h, h'⟩
  · refine hno m₁ le_rfl (h.imp id fun ⟨a, h3, h4⟩ => ⟨a, h3, ?_⟩)
    rcases h4 with h | ⟨_, _, h, -⟩ | ⟨_, _, -, h⟩ | ⟨y, -, h | h⟩
    · exact h
    all_goals cases h
  · obtain ⟨e₁, g₁, h3, h4⟩ := h
    obtain ⟨n₂, hn₂, h5⟩ := C.arrives h3
    -- its Close makes `x` present
    have cl : ∀ n ≥ n₂, .recd (.commit e₁ g₁) ∈ (r.state n x).st → ∀ l D N,
        r.label n = some (.loc x l) → Fires S x (r.state n x).st l D N → l.cls x = some (.close x e₁) →
        (r.state (n + 1) x).st = ((r.state n x).st \ D) ∪ {b ∈ N | ¬ b.IsSend} → False := by
      intro n hn h6 l D N hl hf hc hs
      have hv0 := Rule.cls_plain hc (.inl ⟨_, rfl⟩)
      have c1 := (h1 n).1.commit_rec _ _ _ (st_tau h6)
      have nab : .recd (.abort e₁) ∉ (r.state n x).st := fun h7 =>
        (h1 n).1.dec_once _ c1.2.1 ((h1 n).1.abort_rec _ _ (st_tau h7))
      cases hf <;> simp [Rule.cls] at hc <;> subst hc
      case closeVoter g₂ _ _ _ hm _ _ _ _ =>
        have : g₂ = g₁ := (h1 n).1.atts_fun _ _ _ ((h1 n).1.commit_rec _ _ _ (st_tau hm)).1 c1.1
        subst this
        obtain ⟨a, h8, h9⟩ := h4 (r.state n x).st.app
        refine hno (n + 1) (by omega) (.inr ⟨a, h9, ?_⟩)
        rw [hs]; exact .inr ⟨⟨a, h8, rfl⟩, id⟩
      case closeRecipient g₂ _ hp hv hm =>
        have : g₂ = g₁ := (h1 n).1.atts_fun _ _ _ ((h1 n).1.commit_rec _ _ _ (st_tau hm)).1 c1.1
        subst this
        obtain ⟨a, h8, h9⟩ := h4 (r.state n x).st.app
        refine hno (n + 1) (by omega) (.inr ⟨a, h9, ?_⟩)
        rw [hs]; exact .inr ⟨⟨a, h8, rfl⟩, id⟩
      case closeAbort h7 _ _ _ => exact nab h7
      case closeAbortFree h7 _ _ => exact nab h7
      case closeAbortVoted h7 _ => exact nab h7
    have stay : ∀ n ≥ n₂, .recd (.commit e₁ g₁) ∈ (r.state n x).st := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact h5
      | succ n hn ih =>
        by_contra h6
        obtain ⟨l, D, N, hl, hf, hD, hs, -⟩ := (r.step n).st_lost ih h6
        refine cl n hn ih l D N hl hf ?_ hs
        cases hf <;> simp at hD <;> first | (obtain ⟨rfl, rfl⟩ := hD; rfl) | skip
        case clear h _ _ => subst hD; simp at h
    obtain ⟨n, hn, l, hl, hc⟩ := C.own (x := x) (κ := .close x e₁) (N := n₂) fun n hn hp => by
      have h6 := stay n hn
      have c1 := (h1 n).1.commit_rec _ _ _ (st_tau h6)
      by_cases hv : x ∈ S.voters g₁
      · exact ⟨.loc x (.closeCommit e₁ g₁), ⟨.loc (Z.joined n (by omega)) rfl
          (C.close_ready (Z.joined n (by omega)) hp h6 hv), trivial, nofun⟩, rfl⟩
      · exact ⟨.loc x (.closeCommit e₁ g₁), ⟨.loc (Z.joined n (by omega)) rfl
          (.closeRecipient c1.2.2.1 hv h6), trivial, nofun⟩, rfl⟩
    obtain ⟨l', D, N, h10, h7, h8, h9⟩ := r.act (x := x) hl hc
      (by intro l' y h; cases l' <;> simp [Rule.cls] at h <;> exact h.1) (by simp)
    exact cl n hn (stay n hn) l' D N h10 h8 h7 h9
  · exact hg g' h h'

/-- "Each case is a contradiction." -/
theorem Suffix.false (C : Ctx S M Δ r) (Z : Suffix S r x e g m₁) (hA : r.Answered)
    (hg : ∀ g', S.vol g' = S.vol g → x ∉ S.created g') : False := by
  obtain ⟨N₁, hN₁, h1⟩ := Z.declines C
  obtain ⟨N₂, hN₂, h2⟩ := Z.present C hg
  obtain ⟨n, hn, hp⟩ := C.steps x (max N₁ N₂)
  have ready : ∀ m ≥ n, Fires S x (r.state m x).st (.willing (S.vol g)) ∅ {.willing (S.vol g)} :=
    fun m hm => .willingAtt (Z.waits m (by omega)).guard (Z.waits m (by omega)).att
      (fun g' r' y hv => h1 m (by omega) g' r' y hv) (h2 m (by omega))
  have W := Z.waits n (by omega)
  rcases hA n x e g _ _ hp W.willer W.guard (Z.joined n (by omega)) W.att W.unwilling W.refd (ready n le_rfl)
    with h | ⟨m, hm, h | h | h | h⟩
  · exact Z.undecided C h
  · -- the answer yes: the dispatch takes Willing
    obtain ⟨k, hk, h3, h4, h5, -, h6⟩ := C.dispatched h
    have h7 := (r.step k).dispatches h3 h6
    have W' := Z.waits k (by omega)
    cases ht : P.take x (r.state k x).st (r.state k x).sent (.yes e g) with
    | none =>
      exact P.drops _ _ _ _ ht _ (.yes W'.willer (Z.joined k (by omega)) W'.att W'.guard (ready k (by omega)))
    | some t =>
      rw [ht] at h7
      cases P.may _ _ _ _ _ ht with
      | @yes _ _ D N _ _ _ _ hf =>
        refine (Z.waits (k + 1) (by omega)).unwilling ?_
        rw [h7.2]
        refine .inr ⟨?_, id⟩
        generalize hi : S.vol g = i at hf ⊢
        cases hf <;> rfl
  · -- the answer no: its person refused the attempt
    obtain ⟨k, hk, h3, h4, h5, -, h6⟩ := C.dispatched h
    have h7 := (r.step k).dispatches h3 h6
    cases ht : P.take x (r.state k x).st (r.state k x).sent (.no e g) with
    | none =>
      rw [ht] at h7
      exact (Z.waits (k + 1) (by omega)).refd (h7.2 (by simp) (.inr rfl))
    | some t => cases P.may _ _ _ _ _ ht
  · exact h (Z.waits m (by omega)).att
  · exact (Z.waits m (by omega)).unwilling h

/-! ## Theorem (Compilation), item 2 -/

/-- "A class of own acts of `x`": an act of the class is ready at `x` in the agent state at each
later step. -/
theorem Ctx.ready_later (C : Ctx S M Δ r) {κ : Cls Ag Vol A} {N : ℕ}
    (hκ : ∀ l y, Rule.cls y l = some κ → y = x ∧ l.vol y = none)
    (hn : (∀ y, κ ≠ .join y) ∧ (∀ y z, κ ≠ .meet y z) ∧ (∀ y μ z, κ ≠ .comm y μ z) ∧ ∀ y i, κ ≠ .willing y i)
    (h : ∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n))) :
    ∃ N₁ ≥ N, (∀ n ≥ N₁, .joined ∈ (r.state n x).st) ∧ ∀ n ≥ N₁, r.Step n x →
      ∃ l D N, Rule.cls x l = some κ ∧ l.vol x = none ∧ Fires S x (r.state n x).st l D N := by
  have key : ∀ n ≥ N, .joined ∈ tauConf (r.state n) x ∧ ∃ l D N, Rule.cls x l = some κ ∧ l.vol x = none ∧
      Fires S x (tauConf (r.state n) x) l D N := by
    intro n hn'
    obtain ⟨l, s', hl, hs, -⟩ := h n hn'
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

/-- "Otherwise the one act of the class that is ready at each later step is the vote unwilling of
`x` on an attempt `e`." -/
theorem Ctx.votes (C : Ctx S M Δ r) (hA : r.Answered)
    (hg : ∀ g g', ∀ x ∈ S.guards g, S.vol g' = S.vol g → x ∉ S.created g') {N : ℕ}
    (h : ∀ n ≥ N, EnabledApart S ∅ (.vote x e) (tau P (r.state n))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some (.vote x e) := by
  obtain ⟨N₁, hN₁, h1, h2⟩ := C.ready_later (x := x)
    (by intro l y h; cases l <;> simp [Rule.cls] at h <;> exact ⟨h.1, rfl⟩) (by simp) h
  by_cases hup : ∀ m, ∃ n ≥ m, r.Step n x ∧ ∃ l, r.PutUp n x l ∧ l.cls S = some (.vote x e)
  · obtain ⟨n, hn, h3⟩ := C.ok.own x _ N₁ (fun n hn hp => by
      obtain ⟨l, D, N, h3, h4, h5⟩ := h2 n hn hp
      exact ⟨.loc x l, .loc (h1 n hn) h4 h5, by simp [PLabel.cls, h3]⟩) hup
    exact ⟨n, by omega, h3⟩
  push Not at hup
  obtain ⟨m₀, h3⟩ := hup
  obtain ⟨m₁, hm₁, hp₁⟩ := C.steps x (max N₁ m₀)
  have at_step : ∀ n ≥ m₁, r.Step n x → ∃ g, Waits S (r.state n x) x e g ∧ Free S g x (r.state n x).st := by
    intro n hn hp
    obtain ⟨l, D, N, h4, h5, h6⟩ := h2 n (by omega) hp
    have h7 : ¬ PutsUp P x (r.state n x) l := fun h => by
      refine h3 n (by omega) hp (.loc x l) ⟨.loc (h1 n (by omega)) h5 h6, h, ?_⟩ (by simp [PLabel.cls, h4])
      rintro g e'
      cases e'; simp [Rule.cls] at h4
    cases h6 <;> simp [Rule.cls] at h4 <;> subst h4
    case voteYes => exact absurd trivial h7
    case voteNo => exact absurd trivial h7
    case voteUnwilling g _ k1 k2 k3 k4 k5 =>
      simp only [PutsUp, not_or, not_not, not_exists, not_and] at h7
      exact ⟨g, ⟨h7.1, k1, k2, k3, k4, fun h => h7.2 g h k3⟩, k5⟩
  obtain ⟨g, W, -⟩ := at_step m₁ le_rfl hp₁
  have waits : ∀ n ≥ m₁, Waits S (r.state n x) x e g := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact W
    | succ n hn ih =>
      by_cases hp : (r.state (n + 1) x).pend = none
      · obtain ⟨g', W', -⟩ := at_step (n + 1) (by omega) hp
        have := C.att_unique W.att W'.att
        subst this; exact W'
      · obtain ⟨h4, h5⟩ := (r.step n).still hp
        exact ⟨ih.willer, ih.guard, ih.other, h4 ▸ ih.att, h4 ▸ ih.unwilling, h5 ▸ ih.refd⟩
  have Z : Suffix S r x e g m₁ := ⟨fun n hn => h1 n (by omega), waits, fun n hn hp => by
    obtain ⟨g', W', hf⟩ := at_step n hn hp
    have := C.att_unique W.att W'.att
    subst this; exact hf⟩
  exact (Z.false C hA fun g' => hg g g' x W.guard).elim

/-! ## The run `τ(r)` is correct, but for the classes of Propose -/

/-- An attempt that left the record of an agent does not return: it is in it in no state of a suffix. -/
theorem att_ends [Finite Ag] {R : PRun S} (L : Live S M Δ R ∅) (x : Ag) (e : Att Ag) :
    Ev fun n => ∀ g, .recd (.att e g) ∉ R.at n x := by
  by_cases h0 : ∃ n₀ g, .recd (.att e g) ∈ R.at n₀ x
  swap
  · push Not at h0; exact ⟨0, fun n _ g => h0 n g⟩
  obtain ⟨n₀, g, h0⟩ := h0
  have hat := ((R.inv L n₀).rec_att _ _ _ h0).1
  have h1 := (termination L (R.atts_act L hat) (not_holds_empty g)).2.1 x id e.try_
  have h2 : ∃ n ≥ n₀, .recd (.att e g) ∈ R.at n x ∧ .recd (.att e g) ∉ R.at (n + 1) x := by
    by_contra h2
    push Not at h2
    refine h1 ⟨n₀, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact h0
    | succ n hn ih => exact h2 n hn ih
  obtain ⟨n, hn, h3, h4⟩ := h2
  have hat' := (R.hist_mono (by omega : n₀ ≤ n)).1 hat
  have I := R.inv L n
  have G : Gone R (n + 1) x e := by
    refine ⟨⟨g, (R.hist_mono (Nat.le_succ n)).1 hat'⟩, fun g' h5 => ?_, fun z g' h5 => ?_⟩
    · have := (R.inv L (n + 1)).atts_fun _ _ _ ((R.inv L (n + 1)).rec_att _ _ _ h5).1
        ((R.hist_mono (Nat.le_succ n)).1 hat')
      subst this; exact h4 h5
    · by_cases h6 : .send (.att e g') x ∈ R.at n z
      · have := I.atts_fun _ _ _ (I.send_att _ _ _ _ h6).1 hat'
        subst this; exact ((R.msgs L n).send_att _ _ _ _ h6).2.1 h3
      · rcases R.gained h6 h5 id with ⟨μ, w, _, e', -⟩ | ⟨l, D, N, _, hf, hN⟩
        · exact absurd e' (by simp)
        · cases hf <;> simp at hN
          case attempt g₁ k₁ a₁ hp _ _ _ _ =>
            obtain ⟨-, -, rfl, rfl⟩ := hN
            have := (I.atts_prop _ _ _ _ hat' ‹PAtom.prop _ _ _ ∈ _›).1
            simp only at this; omega
  exact ⟨n + 1, fun m hm => (G.stays L hm).2.1⟩

/-- What holds of the states of `τ(r)` in a suffix holds of the values of `τ` in a suffix of `r`. -/
theorem Ctx.ev (C : Ctx S M Δ r) {Q : PState Ag Atom Vol A → Prop}
    (h : Ev fun k => Q ((r.induces C.wf M C.new).state k)) : Ev fun n => Q (tau P (r.state n)) := by
  obtain ⟨K, h⟩ := h
  obtain ⟨m₀, hm⟩ := onceRun_cover (f := fun n => tau P (r.state n)) (lab := r.label)
      (by simp only [r.init]; exact tau_initial) (r.moves C.wf M C.new) K
  refine ⟨m₀, fun n hn => ?_⟩
  obtain ⟨k, hk, hs, -⟩ := hm n hn
  have h1 : Q ((r.induces C.wf M C.new).state k) := h k hk
  rwa [show (r.induces C.wf M C.new).state k = tau P (r.state n) from hs] at h1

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

/-- "Each act is given up finitely many times in `r`, since the machines find each act in `r`, and the agent
goal gives up only an act with two voters or more that is not found." -/
theorem Ctx.given [Finite Ag] (C : Ctx S M Δ r) (hf : r.FindsEach) (g : A) :
    ∃ N, ∀ n ≥ N, ∀ x l, r.label n = some (.loc x l) → ¬ l.GivesUp g := by
  have one : ∀ x, ∃ N, ∀ n ≥ N, ∀ l, r.label n = some (.loc x l) → ¬ l.GivesUp g := by
    intro x
    by_cases h : S.guards g = ∅ ∧ x ∈ S.voters g ∧ S.Shared g
    · obtain ⟨N, h1⟩ := hf x g (P.shared g h.1 h.2.2) (.inl h.2)
      refine ⟨N, fun n hn l hl hg => ?_⟩
      cases l <;> simp only [Rule.GivesUp] at hg <;> subst hg <;>
        exact (r.puts_up hl rfl).2 (h1 n hn)
    · refine ⟨0, fun n _ l hl hg => h ?_⟩
      obtain ⟨H, h1, -⟩ := C.hist
      obtain ⟨D, N, hfi, -⟩ := (r.step n).at_loc hl
      cases l <;> simp only [Rule.GivesUp] at hg <;> subst hg <;>
        have h2 := (r.puts_up hl rfl).1 <;> cases hfi
      · exact ⟨‹_›, (h1 n).1.prop_voter _ _ _ _ (st_tau ‹PAtom.prop _ _ _ ∈ _›), h2⟩
      · exact ⟨‹_›, (h1 n).1.prop_voter _ _ _ _ (st_tau ‹PAtom.prop _ _ _ ∈ _›), h2⟩
  choose N hN using one
  obtain ⟨B, hB⟩ := (Set.finite_range N).bddAbove
  exact ⟨B, fun n hn x l hl => hN x n ((hB ⟨x, rfl⟩).trans hn) l hl⟩

theorem Ctx.given_once [Finite Ag] (C : Ctx S M Δ r) (hf : r.FindsEach) (g : A) :
    ∃ N, ∀ n ≥ N, ∀ x l, (r.induces C.wf M C.new).label n = some (.loc x l) → ¬ l.GivesUp g := by
  obtain ⟨N, h⟩ := C.given hf g
  refine ⟨N, fun k hk x l hl => ?_⟩
  change onceLab (fun n => tau P (r.state n)) r.label k = _ at hl
  cases h0 : blockStart (fun n => tau P (r.state n)) (k + 1) with
  | none => simp [onceLab, h0] at hl
  | some m' =>
    obtain ⟨m, l', rfl, -, -, h1, h2, -⟩ := onceLab_some (r.moves C.wf M C.new) h0
    rw [h1] at hl; cases hl
    have := blockStart_ge h0
    exact h m (by omega) x l h2

/-! ## The classes of own acts -/

/-- A class of own acts of `x`, each of which the state of the agent goal lets it put up from some step on, and
no Propose of which waits, is taken. -/
theorem Ctx.own_class (C : Ctx S M Δ r) {κ : Cls Ag Vol A} {N : ℕ}
    (h : ∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n)))
    (h1 : ∀ l y, Rule.cls y l = some κ → y = x ∧ l.vol y = none)
    (h2 : (∀ y, κ ≠ .join y) ∧ (∀ y z, κ ≠ .meet y z) ∧ (∀ y μ z, κ ≠ .comm y μ z) ∧ ∀ y i, κ ≠ .willing y i)
    (h3 : Ev fun n => r.Step n x → ∀ l D N, Fires S x (r.state n x).st l D N → Rule.cls x l = some κ →
      PutsUp P x (r.state n x) l ∧ ∀ g, l = .propose g → ¬ r.Waits n x g) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
  obtain ⟨N', h3⟩ := h3
  obtain ⟨N₁, hN₁, h4, h5⟩ := C.ready_later (x := x) h1 h2 h
  obtain ⟨n, hn, h6⟩ := C.own (x := x) (κ := κ) (N := max N₁ N') fun n hn hp => by
    obtain ⟨l, D, N, h6, h7, h8⟩ := h5 n (by omega) hp
    obtain ⟨h9, h10⟩ := h3 n (by omega) hp l D N h8 h6
    exact ⟨.loc x l, ⟨.loc (h4 n (by omega)) h7 h8, h9, fun g e => h10 g (by cases e; rfl)⟩, h6⟩
  exact ⟨n, by omega, h6⟩

/-- "We have shown of each other class that `x` takes a transition of it." -/
theorem Ctx.other_class (C : Ctx S M Δ r) (hA : r.Answered) (hf : r.FindsEach)
    (hg : ∀ g g', ∀ x ∈ S.guards g, S.vol g' = S.vol g → x ∉ S.created g') {κ : Cls Ag Vol A} {N : ℕ}
    (hκ : ∀ x g, κ ≠ .propose x g) (h : ∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
  cases κ with
  | join x => exact C.guarded (.inl rfl) (h N le_rfl)
  | willing x i => exact C.guarded (.inr (.inl ⟨i, rfl⟩)) (h N le_rfl)
  | withdraw x i => exact C.guarded (.inr (.inr ⟨i, rfl⟩)) (h N le_rfl)
  | meet x q => exact C.meets h
  | comm x μ y => exact C.communicates (h N le_rfl)
  | vote x e => exact C.votes hA hg h
  | propose x g => exact absurd rfl (hκ x g)
  | proposal x k =>
    refine C.own_class (x := x) h (by intro l y h; cases l <;> simp [Rule.cls] at h <;> exact ⟨h.1, rfl⟩) (by simp) ?_
    -- the act of the proposal
    obtain ⟨R, k', hk', hR⟩ := C.index
    have act : ∀ {n m a a' g g'}, .prop k a g ∈ (r.state n x).st → .prop k a' g' ∈ (r.state m x).st → g = g' := by
      intro n m a a' g g' h1 h2
      have e0 : ∀ n, R.at (k' n) x = tauConf (r.state n) x := fun n => by rw [PRun.at, (hR n).1]; rfl
      exact act_unique (r := R) C.wf ⟨k' n, a, e0 n ▸ st_tau h1⟩ ⟨k' m, a', e0 m ▸ st_tau h2⟩
    by_cases hex : ∃ n a g, .prop k a g ∈ (r.state n x).st ∧ S.guards g = ∅ ∧ S.Shared g
    · obtain ⟨n₀, a₀, g, h1, h2, h3⟩ := hex
      obtain ⟨H, h4, -⟩ := C.hist
      obtain ⟨N', h5⟩ := hf x g (P.shared g h2 h3) (.inl ⟨(h4 n₀).1.prop_voter _ _ _ _ (st_tau h1), h3⟩)
      refine ⟨N', fun n hn _ l D N hfi hl => ⟨?_, by rintro g rfl; simp [Rule.cls] at hl⟩⟩
      cases l <;> simp [Rule.cls] at hl
      · subst hl; intro a' g' h6 _ _; rw [← act h1 h6]; exact h5 n hn
      · trivial
    · refine ⟨0, fun n _ _ l D N hfi hl => ⟨?_, by rintro g rfl; simp [Rule.cls] at hl⟩⟩
      cases l <;> simp [Rule.cls] at hl
      · subst hl; exact fun a' g' h6 h7 h8 => absurd ⟨n, a', g', h6, h7, h8⟩ hex
      · trivial
  | _ x =>
    refine C.own_class (x := x) h (by intro l y h; cases l <;> simp [Rule.cls] at h <;> exact ⟨h.1, rfl⟩) (by simp)
      ⟨0, fun n _ _ l D N hfi hl => ⟨?_, by rintro g rfl; simp [Rule.cls] at hl⟩⟩
    cases l <;> simp [Rule.cls] at hl <;> exact trivial

/-- The run `τ(r)` has what the proof of Lemma (Termination) uses. -/
theorem Ctx.near [Finite Ag] (C : Ctx S M Δ r) (hA : r.Answered) (hf : r.FindsEach)
    (hg : ∀ g g', ∀ x ∈ S.guards g, S.vol g' = S.vol g → x ∉ S.created g') :
    (r.induces C.wf M C.new).NearCorrect ∅ where
  stops := ⟨0, fun _ _ _ _ _ _ => id⟩
  fair := by
    rintro ⟨κ, N, h0, h1, h2⟩
    exact C.fair_of (fun κ N h h' => C.other_class hA hf hg h h') h0 h1 h2
  given g _ := C.given_once hf g

/-- "If a class of Propose waits for proposals and attempts to end, they are finitely many. … So each of them
ends, and the agent goal then puts up the Propose at each step." -/
theorem Ctx.waits_end [Finite Ag] (C : Ctx S M Δ r) (hA : r.Answered) (hf : r.FindsEach)
    (hg : ∀ g g', ∀ x ∈ S.guards g, S.vol g' = S.vol g → x ∉ S.created g') {g : A} {N : ℕ}
    (h : ∀ n ≥ N, r.Step n x → r.Can n x g) : Ev fun n => ¬ r.Waits n x g := by
  classical
  have L : Live S M Δ (r.induces C.wf M C.new) ∅ := ⟨C.wf, C.hΔ, C.heads, C.near hA hf hg⟩
  -- the step from which Propose is ready at each step
  have hex : ∃ m, r.Step m x ∧ ∀ n ≥ m, r.Step n x → r.Can n x g := by
    obtain ⟨m, hm, h1⟩ := C.steps x N
    exact ⟨m, h1, fun n hn => h n (by omega)⟩
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ : ∃ m, (r.Step m x ∧ ∀ n ≥ m, r.Step n x → r.Can n x g) ∧
      ∀ m' < m, ¬ (r.Step m' x ∧ ∀ n ≥ m', r.Step n x → r.Can n x g) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' hm' => Nat.find_min hex hm'⟩
  have since : ∀ n ≥ m, ∀ m', r.Since m' n x g → m' = m := by
    intro n hn m' hs
    have h4 : m ≤ m' := by
      by_contra h4
      refine h3 m' (by omega) ⟨hs.step, fun n' hn' hp => ?_⟩
      rcases le_total n' n with h5 | h5
      · exact hs.can n' hn' h5 hp
      · exact h2 n' (by omega) hp
    rcases h4.eq_or_lt with h4 | h4
    · exact h4.symm
    · obtain ⟨k, h5, -, h6, h7⟩ := hs.new m h4 h1
      exact absurd (h2 k h5 h6) h7
  -- what it waits for is finite
  have fin : (r.state m x).st.Finite := by
    obtain ⟨R, k, -, hR⟩ := C.index
    have h5 := R.at_finite C.wf (k m) x
    rw [PRun.at, (hR m).1] at h5
    exact h5.subset fun b hb => st_tau hb
  have finB : {b | Held S (r.state m x).st x g b}.Finite := by
    have f1 : {k : ℕ | ∃ a g', .prop k a g' ∈ (r.state m x).st}.Finite := by
      refine ((fin.preimage (f := fun q : ℕ × ℕ × A => PAtom.prop q.1 q.2.1 q.2.2) fun a _ b _ h => by
        simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)).image fun q => q.1).subset ?_
      rintro k ⟨a, g', h⟩; exact ⟨(k, a, g'), h, rfl⟩
    have f2 : {e : Att Ag | ∃ g', .recd (.att e g') ∈ (r.state m x).st}.Finite := by
      refine ((fin.preimage (f := fun q : Att Ag × A => PAtom.recd (.att q.1 q.2)) fun a _ b _ h => by
        simp at h; exact Prod.ext h.1 h.2).image fun q => q.1).subset ?_
      rintro e ⟨g', h⟩; exact ⟨(e, g'), h, rfl⟩
    refine ((f1.image Sum.inl).union (f2.image Sum.inr)).subset ?_
    rintro (k | e) hb
    · obtain ⟨a, g', hb, -⟩ := hb; exact .inl ⟨k, ⟨a, g', hb⟩, rfl⟩
    · obtain ⟨g', hb, -⟩ := hb; exact .inr ⟨e, ⟨g', hb⟩, rfl⟩
  -- each of them ends
  have ends : ∀ b ∈ {b | Held S (r.state m x).st x g b}, Ev fun n => ¬ Held S (r.state n x).st x g b := by
    rintro (k | e) hb
    · obtain ⟨a, g', hb, -⟩ := hb
      obtain ⟨k', hR⟩ := C.index'
      have hact : ActOf (r.induces C.wf M C.new) x k g' :=
        ⟨k' m, a, by rw [PRun.at, hR m]; exact st_tau hb⟩
      have h5 := (termination L hact (not_holds_empty g')).2.2 id
      refine (C.ev (Q := fun s => ∀ a g', .prop k a g' ∉ s.conf x) h5).mono fun n h6 => ?_
      rintro ⟨a', g'', h7, -⟩; exact h6 _ _ (st_tau h7)
    · refine (C.ev (Q := fun s => ∀ g', .recd (.att e g') ∉ s.conf x) (att_ends L x e)).mono fun n h6 => ?_
      rintro ⟨g'', h7, -⟩; exact h6 _ (st_tau h7)
  obtain ⟨N', hN', h6⟩ := (Ev.all finB ends).from m
  refine ⟨N', fun n hn => ?_⟩
  rintro ⟨m', hs, b, h7, h8⟩
  obtain rfl := since n (by omega) m' hs
  exact h6 n hn b h7 h8

/-- Theorem (Compilation), item 2: "If also `r` is correct, each approval question of an attempt in
`r` is answered or decided, and the machines find each act in `r`, then `τ(r)` is a correct run of
`𝒢^P` over `P`."
Before the theorem: "Let the voters have deliveries".  Difference: none.  Decision 219. -/
theorem compilation_correct [Finite Ag] (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hH : Heads S Δ) (M : Names S)
    (F : Firsts S) (hcp : ∀ g, S.created g ⊆ S.parts g)
    (hg : ∀ g g', ∀ x ∈ S.guards g, S.vol g' = S.vol g → x ∉ S.created g')
    (r : CRun P) (hn : r.CreatesNew) (hc : r.Correct) (hA : r.Answered) (hf : r.FindsEach) :
    (r.induces wf M hn).CorrectWith ∅ := by
  have C : Ctx S M Δ r := ⟨wf, hΔ, hH, F, hcp, hn, hc⟩
  refine ⟨⟨0, fun _ _ _ _ _ _ => id⟩, ?_, fun g _ => C.given_once hf g, fun _ _ _ _ ⟨_, _, h⟩ => h.elim⟩
  rintro ⟨κ, N, -, h1, h2⟩
  refine C.fair_of (Q := fun _ => True) (fun κ N _ h => ?_) trivial h1 h2
  by_cases hκ : ∀ x g, κ ≠ .propose x g
  · exact C.other_class hA hf hg hκ h
  · push Not at hκ
    obtain ⟨x, g, rfl⟩ := hκ
    have h1 : ∀ l y, Rule.cls y l = some (.propose x g : Cls Ag Vol A) → y = x ∧ l.vol y = none := by
      intro l y h; cases l <;> simp [Rule.cls] at h <;> exact ⟨h.1, rfl⟩
    obtain ⟨N₁, hN₁, h4, h5⟩ := C.ready_later (x := x) h1 (by simp) h
    have hw := C.waits_end (x := x) (g := g) (N := N₁) hA hf hg fun n hn hp => by
      obtain ⟨l, D, N, h6, h7, h8⟩ := h5 n hn hp
      cases l <;> simp [Rule.cls] at h6
      subst h6; exact .loc (h4 n hn) h7 h8
    have hm : Ev fun n => g ∈ P.mach → g ∈ (r.state n x).found := by
      by_cases hm : g ∈ P.mach
      · obtain ⟨N', h6⟩ := hf x g hm (.inr ⟨N, h⟩); exact ⟨N', fun n hn _ => h6 n hn⟩
      · exact ⟨0, fun n _ h => absurd h hm⟩
    refine C.own_class (x := x) h h1 (by simp) ((hw.and hm).mono ?_)
    rintro n ⟨h6, h7⟩ - l D N - hl
    cases l <;> simp [Rule.cls] at hl
    subst hl
    exact ⟨h7, by rintro g' ⟨⟩; exact h6⟩

/-- Corollary (Cascade): "If also `r` is correct, each approval question of an attempt in `r` is
answered or decided, and the machines find each act in `r`, then `σ(τ(r))` is a correct run of `𝒢` over
`P`."
Difference: representation.  Decision 166. -/
theorem cascade_correct [Finite Ag] {Δ : Ag → Set Atom} (wf : S.WF) (hH : Heads S Δ)
    (hΔ : S.HasDeliveries Δ) (K : Contracts S Δ) (M : Names S) (F : Firsts S)
    (hg : ∀ g g', ∀ x ∈ S.guards g, S.vol g' = S.vol g → x ∉ S.created g')
    (r : CRun P) (hn : r.CreatesNew) (hc : r.Correct) (hA : r.Answered) (hf : r.FindsEach) :
    S.CorrectFor (induced (r.induces wf M hn)) (inducedLab (r.induces wf M hn)) Set.univ :=
  have h := compilation_correct wf hΔ hH M F K.acts.created_parts hg r hn hc hA hf
  (liveness (M := M) ⟨wf, hΔ, hH, h.near⟩ h K).2

end Run

end Grassroots.IVMAT
