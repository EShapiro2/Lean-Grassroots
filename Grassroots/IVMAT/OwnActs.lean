/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): Lemma (Own Acts), over the order in which the dispatch takes the own acts (Section 8).
Source: EShapiro2/IVMAT, commit 3547faa, sections/compilation-correct.tex and
sections/compilation.tex.
-/
import Grassroots.IVMAT.CorrectRun

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A} {P : Dispatch S}

/-! ## The dispatch -/

/-- The classes of the own acts: "A class of own acts is a liveness class", and "the acts that give up one act
are a class too". -/
abbrev OCls (Ag Vol A : Type) := Cls Ag Vol A ⊕ A

def PLabel.ocls (S : Sys Ag Atom Vol A) : PLabel Ag Vol A → Option (OCls Ag Vol A)
  | .loc _ (.giveUp _ g) => some (.inr g)
  | .loc _ (.dropGiveUp _ g) => some (.inr g)
  | l => (l.cls S).map .inl

theorem PLabel.ocls_inl {l : PLabel Ag Vol A} {κ : Cls Ag Vol A} : l.ocls S = some (.inl κ) ↔ l.cls S = some κ := by
  cases l with
  | loc x l => cases l <;> simp [PLabel.ocls, PLabel.cls, Rule.cls]
  | _ => simp [PLabel.ocls, PLabel.cls]

/-- `x` takes the own act `l` by the transition from the configuration `n`. -/
def CRun.Own (r : CRun P) (n : ℕ) (x : Ag) (l : PLabel Ag Vol A) : Prop :=
  r.label n = some l ∧ ((∃ l', l = .loc x l' ∧ l'.vol x = none) ∨ ∃ q, l = .meet x q)

/-- `x` takes an own act of the class. -/
def CRun.Taken (r : CRun P) (n : ℕ) (x : Ag) (κ : OCls Ag Vol A) : Prop :=
  ∃ l, r.Own n x l ∧ l.ocls S = some κ

/-- "The agent goal reads an answer or a message." -/
def CRun.Reads (r : CRun P) (n : ℕ) (x : Ag) : Prop :=
  (r.state n x).pend = none ∧ (r.state (n + 1) x).pend ≠ none

/-- "The agent may take an act of the class." -/
def CRun.May (r : CRun P) (n : ℕ) (x : Ag) (κ : OCls Ag Vol A) : Prop :=
  ∃ l, OwnAct S (r.state n) x l ∧ l.ocls S = some κ

/-- The agent goal puts up an act of the class. -/
def CRun.IsUp (r : CRun P) (n : ℕ) (x : Ag) (κ : OCls Ag Vol A) : Prop :=
  ∃ l, r.PutUp n x l ∧ l.ocls S = some κ

/-- What the agent state has for the order of the own acts, over a run, and the answers on the input.
Difference: representation.  Decision 168. -/
structure Order (r : CRun P) where
  /-- "the count of the own acts taken" -/
  cnt : ℕ → Ag → ℕ
  /-- "the count at which each class of them that waits began to wait" -/
  began : ℕ → Ag → OCls Ag Vol A → Option ℕ
  /-- "the count at the last reading of an input" -/
  last : ℕ → Ag → ℕ
  /-- The answers of the person that are on the input and that the agent goal has not read. -/
  given : ℕ → Ag → Ans Ag Vol A → Prop

/-- There is an input on the stream, or the agent goal writes one: "If an own act is put up, and the
agent goal has read each own input that it wrote, then before it reads an input it writes an own
input". -/
def Order.Input {r : CRun P} (σ : Order r) (n : ℕ) (x : Ag) : Prop :=
  (∃ κ, r.IsUp n x κ) ∨ (∃ q m, (m, x) ∈ (r.state n q).out) ∨ ∃ a, σ.given n x a

/-- The run is correct, and the dispatch takes the own acts in the order of Section 8.
Difference: representation.  Decision 168. -/
structure Order.Rules {r : CRun P} (σ : Order r) : Prop where
  /-- The reduction of a dispatch clause is "enabled until taken". -/
  dispatched : ∀ n x, (r.state n x).pend ≠ none → ∃ m ≥ n, (r.state m x).pend = none
  cnt_zero : ∀ x, σ.cnt 0 x = 0
  last_zero : ∀ x, σ.last 0 x = 0
  began_zero : ∀ x κ, σ.began 0 x κ = none
  /-- The dispatch "counts it". -/
  cnt_own : ∀ n x l, r.Own n x l → σ.cnt (n + 1) x = σ.cnt n x + 1
  cnt_keep : ∀ n x, (∀ l, ¬ r.Own n x l) → σ.cnt (n + 1) x = σ.cnt n x
  last_reads : ∀ n x, r.Reads n x → σ.last (n + 1) x = σ.cnt n x
  last_keep : ∀ n x, ¬ r.Reads n x → σ.last (n + 1) x = σ.last n x
  /-- "A class begins to wait when an act of it is put up." -/
  up : ∀ n x κ, r.Step n x → r.IsUp n x κ → σ.began n x κ ≠ none
  began_new : ∀ n x κ b, σ.began (n + 1) x κ = some b → σ.began n x κ = some b ∧ ¬ r.Taken n x κ ∨
    b = σ.cnt (n + 1) x ∧ r.Step (n + 1) x ∧ r.IsUp (n + 1) x κ
  /-- "It waits until an act of it is taken, or until the agent may take no act of it." -/
  began_keep : ∀ n x κ b, σ.began n x κ = some b → σ.began (n + 1) x κ = some b ∨ r.Taken n x κ ∨
    r.Step (n + 1) x ∧ ¬ r.May (n + 1) x κ
  /-- "The dispatch takes, among the acts put up whose class began to wait no later than the last
  reading of an input, one of the class that has waited longest". -/
  takes : ∀ n x κ, r.Step n x → r.Taken n x κ → ∃ b ≤ σ.last n x, σ.began n x κ = some b ∧
    ∀ κ' b', r.IsUp n x κ' → σ.began n x κ' = some b' → b ≤ b'
  /-- "If there is none, the agent goal reads its next input." -/
  reads_none : ∀ n x, r.Reads n x → ∀ κ b, r.IsUp n x κ → σ.began n x κ = some b → σ.last n x < b
  /-- The reductions of the clauses are enabled until taken. -/
  moves : ∀ n x, r.Step n x → σ.Input n x → ∃ m ≥ n, (∃ l, r.Own m x l) ∨ r.Reads m x
  /-- "the merge is fair" -/
  merge_msg : ∀ x, (∀ k, ∃ m ≥ k, r.Reads m x) → ∀ n q m, (m, x) ∈ (r.state n q).out →
    ∃ k ≥ n, (m, x) ∉ (r.state k q).out
  merge_ans : ∀ x, (∀ k, ∃ m ≥ k, r.Reads m x) → ∀ n a, σ.given n x a →
    ∃ k ≥ n, (r.state k x).pend = some (.ans a)
  given_keep : ∀ n x a, σ.given n x a → σ.given (n + 1) x a ∨ (r.state (n + 1) x).pend = some (.ans a)

/-- The run is correct, and the own acts that are put up at a step are finitely many.  `Order.Rules.correct`
proves the second from the first, where 𝒢 has what W7 of the Calculus gives. -/
structure Order.Correct {r : CRun P} (σ : Order r) : Prop extends σ.Rules where
  /-- "its acts that are ready at the agent in an agent state are finitely many" -/
  finite : ∀ n x, r.Step n x → {κ | r.IsUp n x κ}.Finite

/-! ## Between two acts of an agent goal -/

theorem CStep.idle {c c' : CConf Ag Atom Vol A} {o : Option (PLabel Ag Vol A)} (h : CStep P c o c')
    {x : Ag} (hp : (c x).pend = none) (hp' : (c' x).pend = none)
    (ho : ∀ l, o = some l → ¬ ((∃ l', l = .loc x l' ∧ l'.vol x = none) ∨ ∃ q, l = .meet x q)) :
    (c' x).st = (c x).st ∧ (c' x).sent = (c x).sent ∧ (c' x).got = (c x).got ∧
      (c' x).refd = (c x).refd ∧ (c' x).found = (c x).found := by
  cases h with
  | quiet => simp
  | readMsg => simp
  | @own y l D N L h1 h2 h3 h4 h5 h6 =>
    by_cases hxy : x = y
    · subst hxy; exact (ho _ rfl (.inl ⟨l, rfl, h3⟩)).elim
    · simp [Function.update_apply, hxy]
  | @meet y q h1 h2 h3 h4 =>
    by_cases hxy : x = y
    · subst hxy; exact (ho _ rfl (.inr ⟨q, rfl⟩)).elim
    · simp [Function.update_apply, hxy]
  | _ =>
    simp only [Function.update_apply] at hp' ⊢
    split <;> simp_all

theorem CStep.own_pend {c c' : CConf Ag Atom Vol A} {l : PLabel Ag Vol A} (h : CStep P c (some l) c')
    {x : Ag} (ho : (∃ l', l = .loc x l' ∧ l'.vol x = none) ∨ ∃ q, l = .meet x q) :
    (c x).pend = none ∧ (c' x).pend = none := by
  generalize hs : some l = o at h
  cases h with
  | readAns =>
    rw [eq_comm, Option.map_eq_some_iff] at hs
    obtain ⟨_, _, rfl⟩ := hs
    rcases ho with ⟨_, h, -⟩ | ⟨_, h⟩ <;> cases h
  | @readMsg y q m =>
    cases m <;> simp at hs
    subst hs; rcases ho with ⟨_, h, -⟩ | ⟨_, h⟩ <;> cases h
  | loc h1 h2 =>
    cases hs
    rcases ho with ⟨_, h, hv⟩ | ⟨_, h⟩ <;> cases h
    have := P.may _ _ _ _ _ h2
    cases this <;> simp [Rule.vol] at hv
  | own h1 =>
    cases hs
    rcases ho with ⟨_, h, hv⟩ | ⟨_, h⟩ <;> cases h
    exact ⟨h1, by simp [AGoal.make]⟩
  | meet h1 =>
    cases hs
    rcases ho with ⟨_, h, hv⟩ | ⟨_, h⟩ <;> cases h
    exact ⟨h1, by simp [h1]⟩
  | _ => first | cases hs; done | (cases hs; rcases ho with ⟨_, h, -⟩ | ⟨_, h⟩ <;> cases h)

/-- A number does not become less infinitely often. -/
theorem no_descent (f : ℕ → ℕ) (N : ℕ) (h : ∀ m ≥ N, f (m + 1) ≤ f m)
    (h' : ∀ m ≥ N, ∃ k ≥ m, f (k + 1) < f k) : False := by
  have mono : ∀ m ≥ N, ∀ k ≥ m, f k ≤ f m := by
    intro m hm k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (h k (by omega)).trans ih
  have : ∀ v, ∀ m ≥ N, f m = v → False := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro m hm hv
      obtain ⟨k, hk, h1⟩ := h' m hm
      exact ih (f (k + 1)) (by have := mono m hm k hk; omega) (k + 1) (by omega) rfl
  exact this _ N le_rfl rfl

section
variable {r : CRun P} {σ : Order r}

theorem CRun.Own.cls {n : ℕ} {x : Ag} {l : PLabel Ag Vol A} (h : r.Own n x l) : ∃ κ, r.Taken n x κ := by
  rcases id h with ⟨-, ⟨l', rfl, -⟩ | ⟨q, rfl⟩⟩
  · cases l' <;> exact ⟨_, _, h, rfl⟩
  · exact ⟨_, _, h, rfl⟩

/-- An agent goal has a step after each configuration. -/
theorem Order.Correct.steps (C : σ.Correct) (n : ℕ) (x : Ag) : ∃ m ≥ n, r.Step m x := by
  by_cases hp : (r.state n x).pend = none
  · exact ⟨n, le_rfl, hp⟩
  · exact C.dispatched n x hp

/-- `x` takes an own act or reads. -/
def CRun.Acts (r : CRun P) (n : ℕ) (x : Ag) : Prop := (∃ l, r.Own n x l) ∨ r.Reads n x

/-- The first own act or reading after a step, with the agent state of the step. -/
theorem Order.Correct.first (C : σ.Correct) {n : ℕ} {x : Ag} (hs : r.Step n x) (hi : σ.Input n x) :
    ∃ m ≥ n, r.Step m x ∧ r.Acts m x ∧ (∀ κ, r.IsUp n x κ → r.IsUp m x κ) := by
  classical
  have hex : ∃ m ≥ n, r.Acts m x := C.moves n x hs hi
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have h3 : ∀ j, n ≤ j → j < Nat.find hex → ¬ r.Acts j x := fun j hj hj' h4 =>
    Nat.find_min hex hj' ⟨hj, h4⟩
  have h4 : ∀ j, n ≤ j → j ≤ Nat.find hex → r.Step j x ∧ (∀ κ, r.IsUp n x κ → r.IsUp j x κ) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨hs, fun _ h => h⟩
    | succ j hj ih =>
      intro hj'
      obtain ⟨h5, h7⟩ := ih (by omega)
      have h8 := h3 j hj (by omega)
      have hp : (r.state (j + 1) x).pend = none := by
        by_contra h9; exact h8 (.inr ⟨h5, h9⟩)
      obtain ⟨e1, e2, e3, e4, e5⟩ := (r.step j).idle h5 hp
        (fun l hl ho => h8 (.inl ⟨l, hl, ho⟩))
      refine ⟨hp, fun κ hκ => ?_⟩
      obtain ⟨l, ⟨h9, h11, h12⟩, h10⟩ := h7 κ hκ
      refine ⟨l, ⟨?_, ?_, ?_⟩, h10⟩
      · cases h9 with
        | loc a b c => exact .loc (e1 ▸ a) b (e1 ▸ c)
        | meet a b c => exact .meet (e2 ▸ a) (e3 ▸ b) (e1 ▸ c)
      · cases l with
        | loc y l =>
          simp only [Up] at h11 ⊢
          cases l <;> simp only [PutsUp, e1, e4, e5] at h11 ⊢ <;> exact h11
        | _ => trivial
      · -- it waits for nothing: Propose is ready since the same step
        rintro g rfl ⟨m, hs, b, h13, h14⟩
        have hle : m ≤ j := by
          by_contra hle
          have : m = j + 1 := by have := hs.le; omega
          subst this
          obtain ⟨k, h15, h16, -, h17⟩ := hs.new j (by omega) h5
          have : k = j := by omega
          subst this; exact h17 h9
        refine h12 g rfl ⟨m, ⟨hle, hs.step, fun k hk hk' => hs.can k hk (by omega), hs.new⟩, b, h13, e1 ▸ h14⟩
  exact ⟨_, h1, (h4 _ h1 le_rfl).1, h2, (h4 _ h1 le_rfl).2⟩

/-! ## The counts -/

theorem Order.Correct.cnt_le (C : σ.Correct) (n : ℕ) (x : Ag) : σ.cnt n x ≤ σ.cnt (n + 1) x := by
  by_cases h : ∃ l, r.Own n x l
  · obtain ⟨l, h⟩ := h; rw [C.cnt_own n x l h]; omega
  · push Not at h; rw [C.cnt_keep n x h]

theorem Order.Correct.cnt_mono (C : σ.Correct) (x : Ag) : Monotone fun n => σ.cnt n x :=
  monotone_nat_of_le_succ fun n => C.cnt_le n x

theorem Order.Correct.last_le (C : σ.Correct) (n : ℕ) (x : Ag) : σ.last n x ≤ σ.cnt n x := by
  induction n with
  | zero => rw [C.last_zero]; omega
  | succ n ih =>
    have := C.cnt_le n x
    by_cases h : r.Reads n x
    · rw [C.last_reads n x h]; exact this
    · rw [C.last_keep n x h]; omega

theorem Order.Correct.last_mono (C : σ.Correct) (x : Ag) : Monotone fun n => σ.last n x :=
  monotone_nat_of_le_succ fun n => by
    by_cases h : r.Reads n x
    · show σ.last n x ≤ σ.last (n + 1) x
      rw [C.last_reads n x h]; exact C.last_le n x
    · exact (C.last_keep n x h).ge

theorem Order.Correct.began_le (C : σ.Correct) (n : ℕ) {x : Ag} {κ : OCls Ag Vol A} {b : ℕ}
    (h : σ.began n x κ = some b) : b ≤ σ.cnt n x := by
  induction n with
  | zero => rw [C.began_zero] at h; cases h
  | succ n ih =>
    rcases C.began_new n x κ b h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (ih h1).trans (C.cnt_le n x)
    · exact h1.le

/-- "The classes that began to wait no later than that input are finitely many: each began to wait at
one of finitely many steps." -/
theorem Order.Correct.waiting_finite (C : σ.Correct) (n : ℕ) (x : Ag) :
    {κ | σ.began n x κ ≠ none}.Finite := by
  induction n with
  | zero => simp [C.began_zero]
  | succ n ih =>
    by_cases hs : r.Step (n + 1) x
    · refine (ih.union (C.finite (n + 1) x hs)).subset fun κ hκ => ?_
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hκ
      rcases C.began_new n x κ b hb with ⟨h1, -⟩ | ⟨-, -, h1⟩
      · exact .inl (by simp [h1])
      · exact .inr h1
    · refine ih.subset fun κ hκ => ?_
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hκ
      rcases C.began_new n x κ b hb with ⟨h1, -⟩ | ⟨-, h1, -⟩
      · simp [h1]
      · exact absurd h1 hs

/-- "Such a class, once taken, has waited less long": the classes that began to wait no later than a
count are taken finitely often after it. -/
theorem Order.Correct.taken_finite (C : σ.Correct) {x : Ag} {b M : ℕ} (hM : b < σ.cnt M x)
    (h : ∀ m ≥ M, ∃ k ≥ m, ∃ κ, ∃ c ≤ b, σ.began k x κ = some c ∧ r.Taken k x κ) : False := by
  have fin : ∀ n, {κ | ∃ c ≤ b, σ.began n x κ = some c}.Finite := fun n =>
    (C.waiting_finite n x).subset fun κ ⟨c, _, hc⟩ => by simp [hc]
  have sub : ∀ m ≥ M, ∀ κ, (∃ c ≤ b, σ.began (m + 1) x κ = some c) →
      (∃ c ≤ b, σ.began m x κ = some c) ∧ ¬ r.Taken m x κ := by
    rintro m hm κ ⟨c, hc, h1⟩
    rcases C.began_new m x κ c h1 with ⟨h2, h3⟩ | ⟨h2, -⟩
    · exact ⟨⟨c, hc, h2⟩, h3⟩
    · have : σ.cnt M x ≤ σ.cnt (m + 1) x := C.cnt_mono x (by omega)
      omega
  refine no_descent (fun n => (fin n).toFinset.card) M (fun m hm => ?_) fun m hm => ?_
  · refine Finset.card_le_card fun κ hκ => ?_
    rw [Set.Finite.mem_toFinset] at hκ ⊢
    exact (sub m hm κ hκ).1
  · obtain ⟨k, hk, κ, c, hc, h1, h2⟩ := h m hm
    refine ⟨k, hk, Finset.card_lt_card ⟨fun κ' hκ' => ?_, fun hs => ?_⟩⟩
    · rw [Set.Finite.mem_toFinset] at hκ' ⊢
      exact (sub k (by omega) κ' hκ').1
    · have := hs ((fin k).mem_toFinset.2 ⟨c, hc, h1⟩)
      rw [Set.Finite.mem_toFinset] at this
      exact (sub k (by omega) κ this).2 h2

/-! ## Lemma (Own Acts) -/

/-- "The agent goal takes own acts by finitely many reductions before it reads the next input, if the
stream has one." -/
theorem Order.Correct.reads_on (C : σ.Correct) {x : Ag}
    (h : ∀ n, ∃ m ≥ n, r.Step m x ∧ σ.Input m x) (k : ℕ) : ∃ m ≥ k, r.Reads m x := by
  by_contra hno
  push Not at hno
  have hl : ∀ m ≥ k, σ.last m x = σ.last k x := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [C.last_keep m x (hno m hm), ih]
  have own : ∀ m ≥ k, ∃ n ≥ m, r.Step n x ∧ ∃ κ, r.Taken n x κ := by
    intro m hm
    obtain ⟨n, hn, h1, h2⟩ := h m
    obtain ⟨n', hn', h3, h4, -⟩ := C.first h1 h2
    rcases h4 with ⟨l, h4⟩ | h4
    · exact ⟨n', by omega, h3, h4.cls⟩
    · exact absurd h4 (hno n' (by omega))
  obtain ⟨n₀, hn₀, -, κ₀, l₀, h0, -⟩ := own k le_rfl
  refine C.taken_finite (x := x) (b := σ.last k x) (M := n₀ + 1) ?_ fun m hm => ?_
  · have h1 := C.last_le n₀ x
    rw [hl n₀ hn₀] at h1
    rw [C.cnt_own n₀ x l₀ h0]; omega
  · obtain ⟨n, hn, h1, κ, h2⟩ := own m (by omega)
    obtain ⟨b, hb, h3, -⟩ := C.takes n x κ h1 h2
    exact ⟨n, hn, κ, b, hl n (by omega) ▸ hb, h3, h2⟩

/-- Lemma (Own Acts): "The agent goal reads every input."  A message.
Difference: none. -/
theorem Order.Correct.reads_msg (C : σ.Correct) {n : ℕ} {x : Ag} {m : NMsg Ag A} {y : Ag}
    (h : (m, y) ∈ (r.state n x).out) : ∃ k ≥ n, (m, y) ∉ (r.state k x).out := by
  by_contra hno
  push Not at hno
  obtain ⟨k, hk, h1⟩ := C.merge_msg y (C.reads_on fun n' => by
    obtain ⟨m', hm', h2⟩ := C.steps (max n n') y
    exact ⟨m', by omega, h2, .inr (.inl ⟨x, m, hno m' (by omega)⟩)⟩) n x m h
  exact h1 (hno k hk)

/-- Lemma (Own Acts): "The agent goal reads every input."  An answer.
Difference: none. -/
theorem Order.Correct.reads_ans (C : σ.Correct) {n : ℕ} {x : Ag} {a : Ans Ag Vol A}
    (h : σ.given n x a) : ∃ k ≥ n, (r.state k x).pend = some (.ans a) := by
  by_contra hno
  push Not at hno
  have hk : ∀ k ≥ n, σ.given k x a := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k hk ih =>
      rcases C.given_keep k x a ih with h1 | h1
      · exact h1
      · exact absurd h1 (hno (k + 1) (by omega))
  obtain ⟨k, hk', h1⟩ := C.merge_ans x (C.reads_on fun n' => by
    obtain ⟨m', hm', h2⟩ := C.steps (max n n') x
    exact ⟨m', by omega, h2, .inr (.inr ⟨a, hk m' (by omega)⟩)⟩) n a h
  exact hno k hk' h1

/-- Lemma (Own Acts): "Let `r` have a suffix at each step of which the agent may take an act of a given
class of own acts, and let the agent goal put up an act of the class at infinitely many steps.  Then it
takes an act of the class at infinitely many steps."
Difference: none. -/
theorem Order.Correct.own_acts (C : σ.Correct) (x : Ag) (κ : OCls Ag Vol A) (N : ℕ)
    (hm : ∀ n ≥ N, r.Step n x → r.May n x κ)
    (hu : ∀ m, ∃ n ≥ m, r.Step n x ∧ r.IsUp n x κ) : ∀ k, ∃ n ≥ k, r.Taken n x κ := by
  intro k
  by_contra hno
  push Not at hno
  obtain ⟨n₀, hn₀, h1, h2⟩ := hu (max N k)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (C.up n₀ x κ h1 h2)
  have wait : ∀ m ≥ n₀, σ.began m x κ = some b := by
    intro m hm'
    induction m, hm' using Nat.le_induction with
    | base => exact hb
    | succ m hm' ih =>
      rcases C.began_keep m x κ b ih with h | h | ⟨h, h'⟩
      · exact h
      · exact absurd h (hno m (by omega))
      · exact absurd (hm (m + 1) (by omega) h) h'
  obtain ⟨n₁, hn₁, h3⟩ := C.reads_on (x := x) (fun n => by
    obtain ⟨m, hm', h, h'⟩ := hu n
    exact ⟨m, hm', h, .inl ⟨κ, h'⟩⟩) n₀
  have hl : ∀ m ≥ n₁ + 1, b ≤ σ.last m x := by
    intro m hm'
    have h4 : σ.last (n₁ + 1) x ≤ σ.last m x := C.last_mono x hm'
    rw [C.last_reads n₁ x h3] at h4
    exact (C.began_le n₁ (wait n₁ hn₁)).trans h4
  have own : ∀ m ≥ n₁ + 1, ∃ n ≥ m, ∃ κ', ∃ c ≤ b, σ.began n x κ' = some c ∧ r.Taken n x κ' := by
    intro m hm'
    obtain ⟨n, hn, h4, h5⟩ := hu m
    obtain ⟨n', hn', h6, h7, h8⟩ := C.first h4 (.inl ⟨κ, h5⟩)
    rcases h7 with ⟨l, h7⟩ | h7
    · obtain ⟨κ', h9⟩ := h7.cls
      obtain ⟨c, -, h10, h11⟩ := C.takes n' x κ' h6 h9
      exact ⟨n', by omega, κ', c, h11 κ b (h8 κ h5) (wait n' (by omega)), h10, h9⟩
    · have := C.reads_none n' x h7 κ b (h8 κ h5) (wait n' (by omega))
      have := hl n' (by omega)
      omega
  obtain ⟨n₂, hn₂, κ₂, -, -, -, l₂, h4, -⟩ := own (n₁ + 1) le_rfl
  refine C.taken_finite (x := x) (b := b) (M := n₂ + 1) ?_ fun m hm' => own m (by omega)
  have h5 := C.last_le n₂ x
  have h6 := hl n₂ hn₂
  rw [C.cnt_own n₂ x l₂ h4]; omega

/-! ## What item 2 of Theorem (Compilation) uses -/

theorem Order.Correct.correct (C : σ.Correct) : r.Correct where
  steps := C.steps
  reads := fun _ _ _ _ h => C.reads_msg h
  own := by
    intro x κ N h1 h2
    obtain ⟨n, hn, l, h3, h4⟩ := C.own_acts x (.inl κ) N
      (fun n hn hp => (h1 n hn hp).imp fun l h => ⟨h.1, PLabel.ocls_inl.2 h.2⟩)
      (fun m => (h2 m).imp fun n h => ⟨h.1, h.2.1, h.2.2.imp fun l h => ⟨h.1, PLabel.ocls_inl.2 h.2⟩⟩) N
    exact ⟨n, hn, l, h3.1, PLabel.ocls_inl.1 h4⟩

/-- "each approval question of an attempt in `r` is answered or decided".  "The
Willing of that volition by its implication with the attempt is ready at the agent", when the question is
asked.
Difference: none.  Decision 165. -/
def Order.Answered (σ : Order r) : Prop :=
  ∀ n x e g D N, r.Step n x → S.Willer x → x ∈ S.guards g →
    .joined ∈ (r.state n x).st → .recd (.att e g) ∈ (r.state n x).st →
    .willing (S.vol g) ∉ (r.state n x).st → (e, g) ∉ (r.state n x).refd →
    Fires S x (r.state n x).st (.willing (S.vol g)) D N →
    r.Decided e ∨ ∃ m ≥ n, σ.given m x (.yes e g) ∨ σ.given m x (.no e g) ∨
      .recd (.att e g) ∉ (r.state m x).st ∨ .willing (S.vol g) ∈ (r.state m x).st

theorem Order.Correct.answered (C : σ.Correct) (h : σ.Answered) : r.Answered := by
  intro n x e g D N h1 h2 h3 h4 h5 h6 h7 h8
  rcases h n x e g D N h1 h2 h3 h4 h5 h6 h7 h8 with h | ⟨m, hm, h | h | h | h⟩
  · exact .inl h
  · obtain ⟨k, hk, h⟩ := C.reads_ans h; exact .inr ⟨k, by omega, .inl h⟩
  · obtain ⟨k, hk, h⟩ := C.reads_ans h; exact .inr ⟨k, by omega, .inr (.inl h)⟩
  · exact .inr ⟨m, hm, .inr (.inr (.inl h))⟩
  · exact .inr ⟨m, hm, .inr (.inr (.inr h))⟩

end

end Grassroots.IVMAT
