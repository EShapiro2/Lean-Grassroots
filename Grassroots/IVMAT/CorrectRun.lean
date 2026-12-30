/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): Theorem (Compilation), item 2, and Corollary (Cascade).
Source: EShapiro2/IVMAT, commit 70d17c5, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.InducedRun
import Grassroots.IVMAT.Kept
import Grassroots.IVMAT.Begun
import Grassroots.IVMAT.Delivery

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

/-- The own acts with which the dispatch goes on: "it next takes Attempt of the act, and then Decide
with the commit", and "after the commit it goes on in the same way with another act of the machine". -/
def Rule.Goes : Rule Ag Vol A → Prop
  | .propose _ => True
  | .attempt _ => True
  | .commit _ _ => True
  | _ => False

/-- "A step of an agent goal is a call of it at which its dispatch does not go on with acts of the
machine."  The relation `on n x` is that it goes on, in the configuration `n` at `x`. -/
def CRun.Step (r : CRun P) (on : ℕ → Ag → Prop) (n : ℕ) (x : Ag) : Prop :=
  (r.state n x).pend = none ∧ ¬ on n x

/-- What the proof of item 2 uses of a correct run of the compiled program: how the dispatch goes on,
and Lemma (Own Acts): "The agent goal reads every input.  Let `r` have a suffix at each step of which
the agent may take an act of a given class of own acts, and let the agent goal put up an act of the
class at infinitely many steps.  Then it takes an act of the class".
Difference: representation.  Decision 166. -/
structure CRun.Correct (r : CRun P) (on : ℕ → Ag → Prop) : Prop where
  /-- The dispatch goes on only with acts of the machine, and only after one. -/
  goes : ∀ n x l, r.label n = some (.loc x l) → l.vol x = none → on n x → l.Goes
  goes_on : ∀ n x, on (n + 1) x → (∃ l, r.label n = some (.loc x l) ∧ l.Goes) ∨
    on n x ∧ (r.state (n + 1) x).st = (r.state n x).st ∧ (r.state (n + 1) x).refd = (r.state n x).refd
  steps : ∀ n x, ∃ m ≥ n, r.Step on m x
  reads : ∀ n x m y, (m, y) ∈ (r.state n x).out → ∃ k ≥ n, (m, y) ∉ (r.state k x).out
  own : ∀ x κ N, (∀ n ≥ N, r.Step on n x → ∃ l, OwnAct S (r.state n) x l ∧ l.cls S = some κ) →
    (∀ m, ∃ n ≥ m, r.Step on n x ∧
      ∃ l, OwnAct S (r.state n) x l ∧ l.cls S = some κ ∧ Up P (r.state n) x l) →
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ

/-- "An approval question of an attempt is decided in `r` if the proposer of the attempt decides the
attempt in `r`, with the commit or with an abort."
Difference: none. -/
def CRun.Decided (r : CRun P) (e : Att Ag) : Prop :=
  ∃ n l, r.label n = some (.loc e.by_ l) ∧ l.cls e.by_ = .decide e.by_ e

/-- "each approval question of an attempt in `r` is answered or decided".  The question is asked
only if a yes has an effect: the Willing with the attempt is ready.
Difference: the paper asks the question also if a yes has no effect.  Decision 165. -/
def CRun.Answered (r : CRun P) (on : ℕ → Ag → Prop) : Prop :=
  ∀ n x e g D N, r.Step on n x → S.Willer x → x ∈ S.guards g →
    .joined ∈ (r.state n x).st → .recd (.att e g) ∈ (r.state n x).st →
    .willing (S.vol g) ∉ (r.state n x).st → (e, g) ∉ (r.state n x).refd →
    Fires S x (r.state n x).st (.willing (S.vol g)) D N →
    r.Decided e ∨ ∃ m ≥ n, (r.state m x).pend = some (.ans (.yes e g)) ∨
      (r.state m x).pend = some (.ans (.no e g)) ∨ .recd (.att e g) ∉ (r.state m x).st ∨
      .willing (S.vol g) ∈ (r.state m x).st

/-- "The machines find each act in `r` if the following holds of each act of the machine.  If the
liveness class of its Propose is enabled in every state of a suffix of `τ(r)`, then the act is found
in every configuration of a suffix of `r`."
Difference: none. -/
def CRun.FindsEach (r : CRun P) : Prop :=
  ∀ x, ∀ g ∈ P.mach, (∃ N, ∀ n ≥ N, EnabledApart S ∅ (.propose x g) (tau P (r.state n))) →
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
variable {r : CRun P} {on : ℕ → Ag → Prop}

/-- What the proofs of the cases use of the run. -/
structure Ctx (S : Sys Ag Atom Vol A) (M : Names S) (r : CRun P) (on : ℕ → Ag → Prop) : Prop where
  wf : S.WF
  F : Firsts S
  parts : ∀ g, S.created g ⊆ S.parts g
  new : r.CreatesNew
  ok : r.Correct on

variable {M : Names S}

theorem Ctx.inv (C : Ctx S M r on) (n : ℕ) : CInv S (r.state n) := (r.facts C.wf M C.new n).1
theorem Ctx.reach (C : Ctx S M r on) (n : ℕ) : PReach S (tau P (r.state n)) := (r.facts C.wf M C.new n).2

/-- A transition of a liveness class changes the value of `τ`. -/
theorem Ctx.changes (C : Ctx S M r on) {n : ℕ} {l : PLabel Ag Vol A} (hl : r.label n = some l)
    (hc : l.cls S ≠ none) : tau P (r.state (n + 1)) ≠ tau P (r.state n) := by
  rcases r.moves C.wf M C.new n with ⟨h, -⟩ | ⟨l', h, h'⟩
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h; exact h'.changes hc

/-- The induced run is correct if a class that is enabled in a suffix of `r` is taken in it. -/
theorem Ctx.correct_of (C : Ctx S M r on)
    (H : ∀ κ N, (∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n))) →
      ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ) :
    (r.induces C.wf M C.new).CorrectWith ∅ where
  stops := ⟨0, fun _ _ _ _ _ _ => id⟩
  fair := by
    rintro ⟨κ, N, h1, h2⟩
    obtain ⟨m₀, hm⟩ := onceRun_cover (f := fun n => tau P (r.state n)) (lab := r.label)
      (by simp only [r.init]; exact tau_initial) (r.moves C.wf M C.new) N
    obtain ⟨n, hn, l, hl, hc⟩ := H κ m₀ fun n hn => by
      obtain ⟨k, hk, hs, -⟩ := hm n hn
      have := h1 k hk
      rwa [show (r.induces C.wf M C.new).state k = tau P (r.state n) from hs] at this
    obtain ⟨k, hk, -, hk'⟩ := hm n hn
    exact h2 k hk l ((hk' (C.changes hl (by simp [hc]))).trans hl) hc

theorem Ctx.index (C : Ctx S M r on) : ∃ (R : PRun S) (k : ℕ → ℕ), Monotone k ∧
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
theorem Ctx.dispatched (C : Ctx S M r on) {n : ℕ} {x : Ag} {i : Input Ag Vol A}
    (hp : (r.state n x).pend = some i) : ∃ m ≥ n, (r.state m x).pend = some i ∧
      (r.state m x).st = (r.state n x).st ∧ (r.state m x).sent = (r.state n x).sent ∧
      (r.state m x).refd = (r.state n x).refd ∧ (r.state (m + 1) x).pend = none := by
  obtain ⟨m, hm, h, -⟩ := C.ok.steps n x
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
  rw [(this m hm).1] at h; cases h

/-- Each message is read and dispatched. -/
theorem Ctx.pend_done (C : Ctx S M r on) {n : ℕ} {x q : Ag} {m : NMsg Ag A}
    (hp : (r.state n x).pend = some (.msg q m)) : ∃ k ≥ n,
      (∀ μ, m = .proto μ → .recd μ ∈ (r.state k x).st) ∧ (m = .hello → q ∈ (r.state k x).got) ∧
      (m = .started → .joined ∈ (r.state k x).st) := by
  obtain ⟨k, hk, h1, -, -, -, h2⟩ := C.dispatched hp
  exact ⟨k + 1, by omega, (r.step k).disp_msg h1 h2⟩

theorem Ctx.out_read (C : Ctx S M r on) {n : ℕ} {x y : Ag} {m : NMsg Ag A}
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

theorem Ctx.out_done (C : Ctx S M r on) {n : ℕ} {x y : Ag} {m : NMsg Ag A}
    (h : (m, y) ∈ (r.state n x).out) : ∃ k ≥ n,
      (∀ μ, m = .proto μ → .recd μ ∈ (r.state k y).st) ∧ (m = .hello → x ∈ (r.state k y).got) ∧
      (m = .started → .joined ∈ (r.state k y).st) := by
  obtain ⟨k, hk, h1, -⟩ := C.out_read h
  obtain ⟨j, hj, h2⟩ := C.pend_done h1
  exact ⟨j, by omega, h2⟩

/-- "The agent goal reads each message `started`". -/
theorem Ctx.joins (C : Ctx S M r on) {n : ℕ} {x : Ag} (h : .joined ∈ tauConf (r.state n) x) :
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
theorem Ctx.arrives (C : Ctx S M r on) {n : ℕ} {x : Ag} {μ : Msg Ag A}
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
theorem Ctx.answer (C : Ctx S M r on) {n : ℕ} {x : Ag} {a : Ans Ag Vol A} {t : Take Ag Atom Vol A}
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

theorem Ctx.steps (C : Ctx S M r on) (x : Ag) : ∀ n, ∃ m ≥ n, r.Step on m x :=
  fun n => C.ok.steps n x

/-- A class of own acts of which an act is put up at each step of a suffix is taken in it. -/
theorem Ctx.own (C : Ctx S M r on) {x : Ag} {κ : Cls Ag Vol A} {N : ℕ}
    (h : ∀ n ≥ N, r.Step on n x → ∃ l, OwnAct S (r.state n) x l ∧ l.cls S = some κ ∧
      Up P (r.state n) x l) : ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
  refine C.ok.own x κ N (fun n hn hp => ?_) fun m => ?_
  · obtain ⟨l, h1, h2, -⟩ := h n hn hp; exact ⟨l, h1, h2⟩
  · obtain ⟨n, hn, hp⟩ := C.steps x (max m N)
    exact ⟨n, by omega, hp, h n (by omega) hp⟩

theorem Ctx.hellos (C : Ctx S M r on) (n : ℕ) : Hellos (r.state n) := by
  induction n with
  | zero => rw [r.init]; intro x q h; exact absurd h id
  | succ n ih => exact ih.step (r.step n)

/-- "Meet, by which `x` adds `met(q)`." -/
theorem Ctx.meets (C : Ctx S M r on) {x q : Ag} {N : ℕ}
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
    ⟨.meet x q, .meet ((r.mono (by omega) x).2.1 h1) ((r.mono hn x).2.2.1 h2) (key n (by omega)).1,
      rfl, trivial⟩
  exact ⟨n, by omega, h3⟩

/-- "Communicate of a message `μ` from `x` to `y`." -/
theorem Ctx.communicates (C : Ctx S M r on) {x y : Ag} {μ : Msg Ag A} {N : ℕ}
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
theorem Ctx.guarded (C : Ctx S M r on) {κ : Cls Ag Vol A} {x : Ag} {N : ℕ}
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
      simp only [PLabel.cls, Option.some.injEq] at hl; subst hl
      cases l <;> simp [Rule.cls] at hκ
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

/-- A suffix from `m₁` in which `x` waits on `e` for `g`.  At each step `x` is free. -/
structure Suffix (S : Sys Ag Atom Vol A) (r : CRun P) (on : ℕ → Ag → Prop) (x : Ag) (e : Att Ag) (g : A)
    (m₁ : ℕ) : Prop where
  joined : ∀ n ≥ m₁, .joined ∈ (r.state n x).st
  waits : ∀ n ≥ m₁, Waits S (r.state n x) x e g
  free : ∀ n ≥ m₁, r.Step on n x → Free (r.state n x).st

/-- The facts of the messages and of the refusals, over the run. -/
theorem Ctx.hist (C : Ctx S M r on) : ∃ H : ℕ → Hist Ag A,
    (∀ n, Inv S (tauConf (r.state n)) (H n) ∧ Msgs S (tauConf (r.state n)) (H n) ∧
      Refs S (tauConf (r.state n)) (H n)) ∧
    (∀ n m, n ≤ m → (H n).atts ⊆ (H m).atts ∧ (H n).com ⊆ (H m).com ∧ (H n).abt ⊆ (H m).abt) ∧
    ∀ n e l, r.label n = some (.loc e.by_ l) → l.cls e.by_ = .decide e.by_ e →
      e ∈ (H (n + 1)).com ∨ e ∈ (H (n + 1)).abt := by
  obtain ⟨R, k, hk, h⟩ := C.index
  have e0 : ∀ n, (R.state (k n)).conf = tauConf (r.state n) := fun n => by rw [(h n).1]; rfl
  refine ⟨fun n => R.hist (k n), fun n => ?_, fun n m hnm => R.hist_mono (hk hnm), fun n e l hl hc => ?_⟩
  · rw [← e0]; exact ⟨(R.facts C.wf _).1, (R.facts C.wf _).2, R.refs_of C.wf _⟩
  · obtain ⟨h1, h2⟩ := (h n).2 _ hl (by simp [PLabel.cls])
    simp only [h2, PRun.hist, h1]
    cases l <;> simp [Rule.cls] at hc <;> subst hc <;> simp [Hist.after]

theorem Ctx.att_unique (C : Ctx S M r on) {x : Ag} {e : Att Ag} {g g' : A} {n n' : ℕ}
    (h : .recd (.att e g) ∈ (r.state n x).st) (h' : .recd (.att e g') ∈ (r.state n' x).st) : g' = g := by
  obtain ⟨H, h1, h2, -⟩ := C.hist
  have a := (h2 _ _ (le_max_left n n')).1 ((h1 n).1.rec_att _ _ _ (st_tau h)).1
  have b := (h2 _ _ (le_max_right n n')).1 ((h1 n').1.rec_att _ _ _ (st_tau h')).1
  exact (h1 _).1.atts_fun _ _ _ b a

variable {x : Ag} {e : Att Ag} {g : A} {m₁ : ℕ}

theorem Waits.voter (C : Ctx S M r on) {a : AGoal Ag Atom Vol A} (W : Waits S a x e g) : x ∈ S.voters g :=
  C.wf.guards_voters g W.guard

/-- An act of `x` at a step: its implication, and what it makes of the agent state. -/
theorem CRun.act (r : CRun P) {n : ℕ} {l : PLabel Ag Vol A} {κ : Cls Ag Vol A} (hl : r.label n = some l)
    (hc : l.cls S = some κ) (hκ : ∀ l' : Rule Ag Vol A, ∀ y, l'.cls y = κ → y = x)
    (hn : (∀ y, κ ≠ .join y) ∧ (∀ y z, κ ≠ .meet y z) ∧ (∀ y μ z, κ ≠ .comm y μ z) ∧ ∀ y i, κ ≠ .willing y i) :
    ∃ l' D N, r.label n = some (.loc x l') ∧ l'.cls x = κ ∧ Fires S x (r.state n x).st l' D N ∧
      (r.state (n + 1) x).st = ((r.state n x).st \ D) ∪ {b ∈ N | ¬ b.IsSend} := by
  cases l with
  | loc y l' =>
    simp only [PLabel.cls, Option.some.injEq] at hc
    obtain rfl := hκ _ _ hc
    obtain ⟨D, N, h1, h2, -⟩ := (r.step n).at_loc hl
    exact ⟨l', D, N, hl, hc, h1, h2⟩
  | _ => simp [PLabel.cls] at hc <;> subst hc <;> simp at hn

/-- An own act with which the dispatch does not go on is taken at a step. -/
theorem Ctx.at_step (C : Ctx S M r on) {n : ℕ} {l : Rule Ag Vol A} (hl : r.label n = some (.loc x l))
    (hv : l.vol x = none) (hg : ¬ l.Goes) : r.Step on n x := by
  refine ⟨?_, fun h => hg (C.ok.goes n x l hl hv h)⟩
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
  | own h1 =>
    simp only [Option.some.injEq, PLabel.loc.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact h1
  | _ => simp at hl

/-- After it the next call is a step. -/
theorem Ctx.then_step (C : Ctx S M r on) {n : ℕ} {l : Rule Ag Vol A} (hl : r.label n = some (.loc x l))
    (hv : l.vol x = none) (hg : ¬ l.Goes) : r.Step on (n + 1) x := by
  obtain ⟨-, -, -, -, h1, -⟩ := (r.step n).at_loc hl
  refine ⟨h1, fun h => ?_⟩
  rcases C.ok.goes_on n x h with ⟨l', h2, h3⟩ | ⟨h2, -⟩
  · rw [hl] at h2; cases h2; exact hg h3
  · exact (C.at_step hl hv hg).2 h2

theorem Rule.cls_plain {l : Rule Ag Vol A} {y : Ag} {κ : Cls Ag Vol A} (h : l.cls x = κ)
    (hκ : (∃ r', κ = .close y r') ∨ (∃ r', κ = .retract y r')) : l.vol x = none ∧ ¬ l.Goes := by
  rcases hκ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases l <;> simp [Rule.cls] at h <;> exact ⟨rfl, id⟩

/-- In the suffix the attempt is not closed at `x`. -/
theorem Suffix.no_close (C : Ctx S M r on) (Z : Suffix S r on x e g m₁) {n : ℕ} (hn : n ≥ m₁)
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hl : r.label n = some (.loc x l)) (hf : Fires S x (r.state n x).st l D N)
    (hc : l.cls x = .close x e) (hs : (r.state (n + 1) x).st = ((r.state n x).st \ D) ∪ {b ∈ N | ¬ b.IsSend}) :
    False := by
  have W := Z.waits n hn
  have W' := Z.waits (n + 1) (by omega)
  obtain ⟨H, h1, h2, -⟩ := C.hist
  obtain ⟨hv0, hg0⟩ := Rule.cls_plain hc (.inl ⟨_, rfl⟩)
  have hfree := Z.free n hn (C.at_step hl hv0 hg0)
  cases hf <;> simp [Rule.cls] at hc
  case closeVoter _ _ _ _ _ hb _ => exact hfree _ hb
  case closeRecipient g' r' hv hv' hm =>
    subst hc
    have a := ((h1 n).1.commit_rec _ _ _ (st_tau hm)).1
    have b := ((h1 n).1.rec_att _ _ _ (st_tau W.att)).1
    rw [(h1 n).1.atts_fun _ _ _ a b] at hv'
    exact hv' (W.voter C)
  case closeAbort hb => exact hfree _ hb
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
theorem Suffix.undecided (C : Ctx S M r on) (Z : Suffix S r on x e g m₁) : ¬ r.Decided e := by
  rintro ⟨j, l, hl, hc⟩
  obtain ⟨H, h1, h2, h3⟩ := C.hist
  have hdec := h3 j e l hl hc
  obtain ⟨n₂, hn₂, hp⟩ := C.steps x (max (j + 1) m₁)
  have W := Z.waits n₂ (by omega)
  have hj := Z.joined n₂ (by omega)
  have hm := h2 (j + 1) n₂ (by omega)
  have hat := ((h1 n₂).1.rec_att _ _ _ (st_tau W.att)).1
  have hfree : ∀ e', .busy e' ∉ tauConf (r.state n₂) x := fun e' hb =>
    Z.free n₂ (by omega) hp e' ((mem_tau_iff (C.inv n₂) hj hp.1 id).1 hb)
  have hv := W.voter C
  rcases hdec with hdec | hdec
  · rcases (h1 n₂).2.1.committed e g x hat (hm.2.1 hdec) hv W.other with h | h | h
    · exact hfree _ (((h1 n₂).1.commit_rec _ _ _ h).2.2.2.2.1 hv)
    · exact hfree _ (((h1 n₂).1.commit_send _ _ _ _ h).2.2.2.2.2 hv)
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
      exact ⟨.loc x (.closeAbort e), .loc (Z.joined n (by omega)) rfl
        (.closeAbortFree (W.voter C) W.other (stay n hn) W.att (Z.free n (by omega) hp e)), rfl, trivial⟩
    obtain ⟨l', D, N, h8, h5, h6, h7⟩ := r.act (x := x) hl hc
      (by intro l' y h; cases l' <;> simp [Rule.cls] at h <;> exact h.1) (by simp)
    exact Z.no_close C (by omega) h8 h6 h5 h7

/-- "At each step of the suffix `x` is free, so it attempts nothing and gets no new decline.  Its
declines are finitely many, and it removes each that has `i`, by Retract, which is put up at each
step." -/
theorem Suffix.declines (C : Ctx S M r on) (Z : Suffix S r on x e g m₁) :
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
    case abortUnwilling hb _ _ => exact Z.free n hn (C.at_step hl rfl id) _ hb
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
      exact ⟨.loc x (.retract e'), .loc (Z.joined m (by omega)) rfl
        (.retractDecline hby h3.2 (by rw [show S.vol g' = S.vol g from h3.1]; exact W.unwilling)), rfl, trivial⟩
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

/-- "The agent `x` is present from some step on: it is a person, or an act that was taken created
it, and the transaction of that act arrives at `x` and is closed." -/
theorem Suffix.present (C : Ctx S M r on) (Z : Suffix S r on x e g m₁)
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
    -- the transaction is of an act that `x` is a recipient of
    have rcp : ∀ n ≥ m₁, r.Step on n x → .recd (.commit e₁ g₁) ∈ (r.state n x).st → x ∉ S.voters g₁ := by
      intro n hn hp h6 h7
      have h8 := ((h1 n).1.commit_rec _ _ _ (st_tau h6)).2.2.2.2.1 h7
      rcases h8 with h | ⟨_, _, h, -⟩ | ⟨_, _, -, h⟩ | ⟨y, -, h | h⟩
      · exact Z.free n hn hp _ h
      all_goals cases h
    -- its Close makes `x` present
    have cl : ∀ n ≥ n₂, .recd (.commit e₁ g₁) ∈ (r.state n x).st → ∀ l D N,
        r.label n = some (.loc x l) → Fires S x (r.state n x).st l D N → l.cls x = .close x e₁ →
        (r.state (n + 1) x).st = ((r.state n x).st \ D) ∪ {b ∈ N | ¬ b.IsSend} → False := by
      intro n hn h6 l D N hl hf hc hs
      obtain ⟨hv0, hg0⟩ := Rule.cls_plain hc (.inl ⟨_, rfl⟩)
      have c1 := (h1 n).1.commit_rec _ _ _ (st_tau h6)
      have hfree := Z.free n (by omega) (C.at_step hl hv0 hg0)
      have nab : .recd (.abort e₁) ∉ (r.state n x).st := fun h7 =>
        (h1 n).1.dec_once _ c1.2.1 ((h1 n).1.abort_rec _ _ (st_tau h7))
      cases hf <;> simp [Rule.cls] at hc <;> subst hc
      case closeVoter hb _ => exact hfree _ hb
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
      exact ⟨.loc x (.closeCommit e₁ g₁), .loc (Z.joined n (by omega)) rfl
        (.closeRecipient c1.2.2.1 (rcp n (by omega) hp h6) h6), rfl, trivial⟩
    obtain ⟨l', D, N, h10, h7, h8, h9⟩ := r.act (x := x) hl hc
      (by intro l' y h; cases l' <;> simp [Rule.cls] at h <;> exact h.1) (by simp)
    exact cl n hn (stay n hn) l' D N h10 h8 h7 h9
  · exact hg g' h h'

/-- "Each case is a contradiction." -/
theorem Suffix.false (C : Ctx S M r on) (Z : Suffix S r on x e g m₁) (hA : r.Answered on)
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
      exact (Z.waits (k + 1) (by omega)).refd (h7.2 (by simp) (.inr ⟨rfl, (Z.waits k (by omega)).att⟩))
    | some t => cases P.may _ _ _ _ _ ht
  · exact h (Z.waits m (by omega)).att
  · exact (Z.waits m (by omega)).unwilling h

/-! ## Theorem (Compilation), item 2 -/

/-- "A class of own acts of `x`": an act of the class is ready at `x` in the agent state at each
later step. -/
theorem Ctx.ready_later (C : Ctx S M r on) {κ : Cls Ag Vol A} {N : ℕ}
    (hκ : ∀ l y, Rule.cls y l = κ → y = x ∧ l.vol y = none)
    (hn : (∀ y, κ ≠ .join y) ∧ (∀ y z, κ ≠ .meet y z) ∧ (∀ y μ z, κ ≠ .comm y μ z) ∧ ∀ y i, κ ≠ .willing y i)
    (h : ∀ n ≥ N, EnabledApart S ∅ κ (tau P (r.state n))) :
    ∃ N₁ ≥ N, (∀ n ≥ N₁, .joined ∈ (r.state n x).st) ∧ ∀ n ≥ N₁, r.Step on n x →
      ∃ l D N, Rule.cls x l = κ ∧ l.vol x = none ∧ Fires S x (r.state n x).st l D N := by
  have key : ∀ n ≥ N, .joined ∈ tauConf (r.state n) x ∧ ∃ l D N, Rule.cls x l = κ ∧ l.vol x = none ∧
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
  exact ⟨l, D, N, h2, h3, ready_of (C.inv n) (h1 n hn') hp.1 h4⟩

/-- An agent that may vote is free, in each state and not only at a step: each vote requires it. -/
theorem vote_free {c : CConf Ag Atom Vol A} (h : EnabledApart S ∅ (.vote x e) (tau P c)) :
    Free (c x).st := by
  obtain ⟨l, s', hl, hs, -⟩ := h
  cases l with
  | loc y l =>
    generalize he : tau P c = s at hs
    cases hs with
    | loc h1 h2 h3 =>
      simp only [tau, PState.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      simp only [PLabel.cls, Option.some.injEq] at hl
      have key : ∀ y, Free (tauConf c y) → Free (c y).st := fun y h r hr => h r (.inl hr)
      cases h2 <;> simp [Rule.cls] at hl <;> obtain ⟨rfl, -⟩ := hl <;> exact key _ (by assumption)
  | _ => simp [PLabel.cls] at hl

/-- "Otherwise the one act of the class that is ready at each later step is the vote unwilling of
`x` on an attempt `e`." -/
theorem Ctx.votes (C : Ctx S M r on) (hA : r.Answered on)
    (hg : ∀ g g', ∀ x ∈ S.guards g, S.vol g' = S.vol g → x ∉ S.created g') {N : ℕ}
    (h : ∀ n ≥ N, EnabledApart S ∅ (.vote x e) (tau P (r.state n))) :
    ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some (.vote x e) := by
  obtain ⟨N₁, hN₁, h1, h2⟩ := C.ready_later (x := x)
    (by intro l y h; cases l <;> simp [Rule.cls] at h <;> exact ⟨h.1, rfl⟩) (by simp) h
  by_cases hup : ∀ m, ∃ n ≥ m, r.Step on n x ∧
      ∃ l, OwnAct S (r.state n) x l ∧ l.cls S = some (.vote x e) ∧ Up P (r.state n) x l
  · obtain ⟨n, hn, h3⟩ := C.ok.own x _ N₁ (fun n hn hp => by
      obtain ⟨l, D, N, h3, h4, h5⟩ := h2 n hn hp
      exact ⟨.loc x l, .loc (h1 n hn) h4 h5, by simp [PLabel.cls, h3]⟩) hup
    exact ⟨n, by omega, h3⟩
  push Not at hup
  obtain ⟨m₀, h3⟩ := hup
  obtain ⟨m₁, hm₁, hp₁⟩ := C.steps x (max N₁ m₀)
  have at_step : ∀ n ≥ m₁, r.Step on n x → ∃ g, Waits S (r.state n x) x e g ∧ Free (r.state n x).st := by
    intro n hn hp
    obtain ⟨l, D, N, h4, h5, h6⟩ := h2 n (by omega) hp
    have h7 := h3 n (by omega) hp (.loc x l) (.loc (h1 n (by omega)) h5 h6) (by simp [PLabel.cls, h4])
    cases h6 <;> simp [Rule.cls] at h4 <;> subst h4
    case voteYes => exact absurd trivial h7
    case voteNo => exact absurd trivial h7
    case voteUnwilling g _ k1 k2 k3 k4 k5 =>
      simp only [Up, PutsUp, not_or, not_not, not_exists, not_and] at h7
      exact ⟨g, ⟨h7.1, k1, k2, k3, k4, fun h => h7.2 g h k3⟩, k5⟩
  obtain ⟨g, W, -⟩ := at_step m₁ le_rfl hp₁
  have waits : ∀ n ≥ m₁, Waits S (r.state n x) x e g := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact W
    | succ n hn ih =>
      by_cases hp : (r.state (n + 1) x).pend = none
      · by_cases ho : on (n + 1) x
        · rcases C.ok.goes_on n x ho with ⟨l, hl, hgo⟩ | ⟨-, h4, h5⟩
          · -- the dispatch goes on: it changes nothing of `e`
            obtain ⟨D, N, hf, hs, -, -⟩ := (r.step n).at_loc hl
            have hatt : .recd (.att e g) ∈ (r.state (n + 1) x).st := by
              rw [hs]
              refine .inl ⟨ih.att, fun hD => ?_⟩
              cases hf <;> simp [Rule.Goes] at hgo <;> simp at hD
              case commit hb _ _ _ _ _ _ => exact ih.other (hD.1 ▸ hb.symm)
            have hwill : .willing (S.vol g) ∉ (r.state (n + 1) x).st := by
              rw [hs]
              rintro (h | h)
              · exact ih.unwilling h.1
              · cases hf <;> simp [Rule.Goes] at hgo <;> simp at h
            have hrefd : (r.state (n + 1) x).refd = (r.state n x).refd := (r.step n).loc_refd hl
            exact ⟨ih.willer, ih.guard, ih.other, hatt, hwill, hrefd ▸ ih.refd⟩
          · exact ⟨ih.willer, ih.guard, ih.other, h4 ▸ ih.att, h4 ▸ ih.unwilling, h5 ▸ ih.refd⟩
        · obtain ⟨g', W', -⟩ := at_step (n + 1) (by omega) ⟨hp, ho⟩
          have := C.att_unique W.att W'.att
          subst this; exact W'
      · obtain ⟨h4, h5⟩ := (r.step n).still hp
        exact ⟨ih.willer, ih.guard, ih.other, h4 ▸ ih.att, h4 ▸ ih.unwilling, h5 ▸ ih.refd⟩
  have Z : Suffix S r on x e g m₁ := ⟨fun n hn => h1 n (by omega), waits, fun n hn hp => by
    obtain ⟨_, -, hf⟩ := at_step n hn hp; exact hf⟩
  exact (Z.false C hA fun g' => hg g g' x W.guard).elim

/-- Theorem (Compilation), item 2: "If also `r` is correct, each approval question of an attempt in
`r` is answered or decided, and the machines find each act in `r`, then `τ(r)` is a correct run of
`𝒢^P` over `P`."
Difference: representation.  Decision 166. -/
theorem compilation_correct (wf : S.WF) (M : Names S) (F : Firsts S)
    (hcp : ∀ g, S.created g ⊆ S.parts g)
    (hg : ∀ g g', ∀ x ∈ S.guards g, S.vol g' = S.vol g → x ∉ S.created g')
    (r : CRun P) (hn : r.CreatesNew) (hc : r.Correct on) (hA : r.Answered on) (hf : r.FindsEach) :
    (r.induces wf M hn).CorrectWith ∅ := by
  have C : Ctx S M r on := ⟨wf, F, hcp, hn, hc⟩
  refine C.correct_of fun κ N h => ?_
  have own : ∀ x, (∀ l y, Rule.cls y l = κ → y = x ∧ l.vol y = none) →
      ((∀ y, κ ≠ .join y) ∧ (∀ y z, κ ≠ .meet y z) ∧ (∀ y μ z, κ ≠ .comm y μ z) ∧ ∀ y i, κ ≠ .willing y i) →
      (∃ N', ∀ n ≥ N', ∀ l, Rule.cls x l = κ → PutsUp P x (r.state n x) l) →
      ∃ n ≥ N, ∃ l, r.label n = some l ∧ l.cls S = some κ := by
    rintro x h1 h2 ⟨N', h3⟩
    obtain ⟨N₁, hN₁, h4, h5⟩ := C.ready_later (x := x) h1 h2 h
    obtain ⟨n, hn, h6⟩ := C.own (x := x) (κ := κ) (N := max N₁ N') fun n hn hp => by
      obtain ⟨l, D, N, h6, h7, h8⟩ := h5 n (by omega) hp
      exact ⟨.loc x l, .loc (h4 n (by omega)) h7 h8, by simp [PLabel.cls, h6], h3 n (by omega) l h6⟩
    exact ⟨n, by omega, h6⟩
  cases κ with
  | join x => exact C.guarded (.inl rfl) (h N le_rfl)
  | willing x i => exact C.guarded (.inr (.inl ⟨i, rfl⟩)) (h N le_rfl)
  | withdraw x i => exact C.guarded (.inr (.inr ⟨i, rfl⟩)) (h N le_rfl)
  | meet x q => exact C.meets h
  | comm x μ y => exact C.communicates (h N le_rfl)
  | vote x e => exact C.votes hA hg h
  | propose x g =>
    refine own x (by intro l y h; cases l <;> simp [Rule.cls] at h <;> exact ⟨h.1, rfl⟩) (by simp) ?_
    by_cases hm : g ∈ P.mach
    · obtain ⟨N', h1⟩ := hf x g hm ⟨N, h⟩
      refine ⟨N', fun n hn l hl => ?_⟩
      cases l <;> simp [Rule.cls] at hl
      subst hl; exact fun _ => h1 n hn
    · refine ⟨0, fun n _ l hl => ?_⟩
      cases l <;> simp [Rule.cls] at hl
      subst hl; exact fun h => absurd h hm
  | _ x =>
    refine own x (by intro l y h; cases l <;> simp [Rule.cls] at h <;> exact ⟨h.1, rfl⟩) (by simp)
      ⟨0, fun n _ l hl => ?_⟩
    cases l <;> simp [Rule.cls] at hl <;> exact trivial

/-- Corollary (Cascade): "If also `r` is correct, each approval question of an attempt in `r` is
answered or decided, and the machines find each act in `r`, then `σ(τ(r))` is a correct run of `𝒢` over
`P`."
Difference: representation.  Decision 166. -/
theorem cascade_correct [Finite Ag] {Δ : Ag → Set Atom} (wf : S.WF) (hH : Heads S Δ)
    (hΔ : S.HasDeliveries Δ) (K : Contracts S Δ) (M : Names S) (F : Firsts S)
    (hg : ∀ g g', ∀ x ∈ S.guards g, S.vol g' = S.vol g → x ∉ S.created g')
    (r : CRun P) (hn : r.CreatesNew) (hc : r.Correct on) (hA : r.Answered on) (hf : r.FindsEach) :
    S.CorrectFor (induced (r.induces wf M hn)) (inducedLab (r.induces wf M hn)) Set.univ :=
  (liveness (M := M) ⟨wf, hΔ, hH, compilation_correct wf M F K.acts.created_parts hg r hn hc hA hf⟩ K).2

end Run

end Grassroots.IVMAT
