/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): item (b) of the proof of
Lemma (Termination).
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Arrive
import Grassroots.IVMAT.Ready

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

/-! ## In every state of a suffix -/

/-- `P` holds in every state of a suffix. -/
def Ev (P : ℕ → Prop) : Prop := ∃ N, ∀ n ≥ N, P n

theorem Ev.and {P Q : ℕ → Prop} (h : Ev P) (h' : Ev Q) : Ev fun n => P n ∧ Q n := by
  obtain ⟨N, h⟩ := h
  obtain ⟨N', h'⟩ := h'
  exact ⟨max N N', fun n hn => ⟨h n (le_trans (le_max_left _ _) hn),
    h' n (le_trans (le_max_right _ _) hn)⟩⟩

theorem Ev.mono {P Q : ℕ → Prop} (h : Ev P) (hq : ∀ n, P n → Q n) : Ev Q := by
  obtain ⟨N, h⟩ := h
  exact ⟨N, fun n hn => hq n (h n hn)⟩

theorem Ev.from {P : ℕ → Prop} (h : Ev P) (m : ℕ) : ∃ N ≥ m, ∀ n ≥ N, P n := by
  obtain ⟨N, h⟩ := h
  exact ⟨max N m, le_max_right _ _, fun n hn => h n (le_trans (le_max_left _ _) hn)⟩

theorem Ev.all {ι : Type} {s : Set ι} (hs : s.Finite) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ s, Ev (P i)) : Ev fun n => ∀ i ∈ s, P i n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ _ ih =>
    refine ((h a (by simp)).and (ih fun i hi => h i (by simp [hi]))).mono ?_
    rintro n ⟨h1, h2⟩ i (rfl | hi)
    · exact h1
    · exact h2 i hi

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag}

/-- What the lemmas of the runs assume: the contracts, the voters with their deliveries, and a run
that is correct with the agents of `T` stopped. -/
structure Live (S : Sys Ag Atom Vol A) (M : Names S) (Δ : Ag → Set Atom) (r : PRun S) (T : Set Ag) :
    Prop where
  wf : S.WF
  hΔ : S.HasDeliveries Δ
  /-- "the literals of `B_x` that Close has by W2 and W3" are of `B_x`. -/
  heads : ∀ g x s, S.cond g x s → S.condHead g x s
  correct : r.NearCorrect T

theorem PRun.inv (L : Live S M Δ r T) (n : ℕ) : Inv S (r.state n).conf (r.hist n) :=
  (r.facts L.wf n).1
theorem PRun.msgs (L : Live S M Δ r T) (n : ℕ) : Msgs S (r.state n).conf (r.hist n) :=
  (r.facts L.wf n).2
theorem PRun.jn (L : Live S M Δ r T) (n : ℕ) : AllJoined M (r.state n).conf := r.joined L.wf M n

/-- The attempt was decided, or was cancelled. -/
def PRun.Dec (r : PRun S) (n : ℕ) (e : Att Ag) : Prop := e ∈ (r.hist n).com ∨ e ∈ (r.hist n).abt

theorem PRun.Dec.mono {n m : ℕ} {e : Att Ag} (h : r.Dec n e) (hm : n ≤ m) : r.Dec m e :=
  h.imp (fun h => (r.hist_mono hm).2.1 h) fun h => (r.hist_mono hm).2.2 h

/-- "An attempt of `p` is open while `p` has an atom `sent` of it, and it ends when `p` decides it or cancels its request." -/
theorem PRun.dec_iff (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (hat : (e, g) ∈ (r.hist n).atts) :
    r.Dec n e ↔ ∀ y, .sent e y ∉ r.at n e.by_ := by
  constructor
  · intro h y hy
    exact h.elim ((r.inv L n).sent_ok _ _ _ hy).2.2.1 ((r.inv L n).sent_ok _ _ _ hy).2.2.2
  · intro h
    by_contra hn
    unfold PRun.Dec at hn
    push Not at hn
    obtain ⟨-, y, hy⟩ := (r.msgs L n).opened e g hat hn.1 hn.2
    exact h y hy

/-- The attempt was decided, and it is not in the record of `y`, not in its line, and not on its way to `y`. -/
def Gone (r : PRun S) (n : ℕ) (y : Ag) (e : Att Ag) : Prop :=
  r.Dec n e ∧ (∀ g, .recd (.att e g) ∉ r.at n y) ∧ (∀ g m, .line e g m ∉ r.at n y) ∧
    ∀ z g, .send (.att e g) y ∉ r.at n z

theorem Gone.stays (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {y : Ag} {e : Att Ag}
    (h : Gone r n y e) : Gone r m y e := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have I := r.inv L m
    have h0 := I.dec_atts e h1
    have hs : ∀ z y, .sent e y ∉ r.at m z := fun z y hh =>
      h1.elim (I.sent_ok _ _ _ hh).2.2.1 (I.sent_ok _ _ _ hh).2.2.2
    have new : ∀ x l D N, Fires S x (r.at m x) l D N → (∀ g', .recd (.att e g') ∉ N) ∧
        (∀ g' z, .send (.att e g') z ∉ N) ∧ ((∃ g' k, .line e g' k ∈ N) → ∃ g', .recd (.att e g') ∈ r.at m x) := by
      intro x l D N hf
      obtain ⟨g, h0⟩ := h0
      have h5 := fun a g' => I.atts_asked e g a g' h0
      have h6 := I.atts_pos e g h0
      obtain ⟨p, k, a⟩ := e
      cases hf <;> simp [toGuards, cancelHead, sendTo]
      case attempt | attemptNext | attemptOn => all_goals (split_ifs <;> simp <;> grind)
      case lineUp => grind
      all_goals (try split_ifs) <;> simp
    refine ⟨h1.mono (Nat.le_succ m), ?_, ?_, ?_⟩
    · intro g' hh
      rcases r.gained (h2 g') hh id with ⟨μ, z, _, e, h5⟩ | ⟨l, D, N, _, hf, h5⟩
      · simp only [PAtom.recd.injEq] at e; subst e; exact h4 z g' h5
      · exact (new _ _ _ _ hf).1 g' h5
    · intro g' k hh
      rcases r.gained (h3 g' k) hh id with ⟨μ, z, _, e, h5⟩ | ⟨l, D, N, _, hf, h5⟩
      · exact absurd e (by simp)
      · obtain ⟨g'', h6⟩ := (new _ _ _ _ hf).2.2 ⟨_, _, h5⟩
        exact h2 _ h6
    · intro z g' hh
      rcases r.gained (h4 z g') hh id with ⟨μ, z, _, e, h5⟩ | ⟨l, D, N, _, hf, h5⟩
      · exact absurd e (by simp)
      · exact (new _ _ _ _ hf).2.1 g' y h5

theorem cls_close {l : PLabel Ag Vol A} {y : Ag} {e : Att Ag}
    (h : l.cls S = some (.close y e)) : ∃ l', l = .loc y l' ∧
      ((∃ g, l' = .closeCommit e g) ∨ l' = .closeAbort e ∨ l' = .closeRetry e) := by
  cases l <;> simp [PLabel.cls] at h
  case loc x l =>
    cases l <;> simp only [Rule.cls] at h <;> (try split at h) <;> simp at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, rfl, by simp⟩

/-- The literals of the conditions that the head has by W2 and W3 hold at a voter that agreed to the attempt. -/
theorem PRun.head (L : Live S M Δ r T) {n : ℕ} {x : Ag} {e : Att Ag} {g : A} (h : Agreed (r.state n).conf x e g) :
    S.condHead g x (r.at n x).app := L.heads _ _ _ (agreed_ready L.wf L.hΔ r h)

/-- A participant that has the transaction of an attempt takes Close of it. -/
theorem commit_closed (L : Live S M Δ r T) {n : ℕ} {y : Ag} {e : Att Ag} {g : A}
    (hy : y ∉ T) (h : .recd (.commit e g) ∈ r.at n y) :
    ∃ m ≥ n, r.label m = some (.loc y (.closeCommit e g)) ∧ .recd (.commit e g) ∈ r.at m y := by
  obtain ⟨m, hm, hP, l, hl, hc, -⟩ := L.correct.leads (.close y e)
    (fun m => .recd (.commit e g) ∈ r.at m y) h
    (by
      intro m hm hP hno
      by_contra hn
      rcases r.lost hP hn with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, hf, hD⟩
      · exact absurd he (by simp)
      · refine hno _ hl ⟨?_, ?_⟩
        · cases hf <;> simp [clears] at hD <;> simp [PLabel.cls, Rule.cls, *]
          case clearVote _ h1 _ _ => subst hD; simp at h1
        · cases hf <;> simp [clears] at hD <;> intro g h <;> first | exact h | skip)
    (by
      intro m hm hP
      have I := r.inv L m
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := I.commit_rec _ _ _ hP
      have hj := ((r.jn L m) _ _ hP).1
      by_cases hv : y ∈ S.voters g
      · obtain ⟨b, hb⟩ := h5 hv
        obtain ⟨rfl, k, h6, -⟩ := I.busy_line _ _ _ _ hb
        exact r.enabled_loc (l := .closeCommit e g) hy hj (.closeVoter hv h4 hP h6 hb (r.head L ⟨_, hb⟩)) rfl rfl
      · exact r.enabled_loc (l := .closeCommit e g) hy hj (.closeRecipient h3 hv hP) rfl rfl)
  have I := r.inv L m
  obtain ⟨h1, h2, -⟩ := I.commit_rec _ _ _ hP
  obtain ⟨l', rfl, ⟨g', rfl⟩ | rfl | rfl⟩ := cls_close hc
  · refine ⟨m, hm, ?_, hP⟩
    obtain ⟨D, N, hf, -⟩ := r.at_loc hl
    have : .recd (.commit e g') ∈ r.at m y := by cases hf <;> assumption
    rw [I.atts_fun _ _ _ h1 (I.commit_rec _ _ _ this).1, hl]
  · obtain ⟨D, N, hf, -⟩ := r.at_loc hl
    cases hf with
    | closeAbort _ _ h3 => exact absurd (I.abort_rec _ _ h3) (I.dec_once _ h2)
  · obtain ⟨D, N, hf, -⟩ := r.at_loc hl
    cases hf with
    | closeRetry _ _ h3 => exact absurd (I.retry_rec _ _ h3) (I.dec_once _ h2)

/-- After Close of an attempt by `y` it is gone from `y`. -/
theorem gone_of_close (L : Live S M Δ r T) {n : ℕ} {y : Ag} {e : Att Ag} {l : Rule Ag Vol A} {g : A}
    (hl : r.label n = some (.loc y l)) (hc : l = .closeCommit e g ∨ l = .closeAbort e) (hd : r.Dec n e)
    (hat : (e, g) ∈ (r.hist n).atts) (hv : y ∈ S.voters g) (hs : ∀ z g, .send (.att e g) y ∉ r.at n z)
    (hr : l = .closeCommit e g → ∀ g, .recd (.att e g) ∉ r.at n y) :
    Gone r (n + 1) y e := by
  obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
  have I := r.inv L n
  have K := r.msgs L n
  refine ⟨hd.mono (Nat.le_succ n), ?_, ?_, ?_⟩
  · intro g' h
    rw [PRun.at, he, mem_upd] at h
    rcases hc with rfl | rfl
    · have := hr rfl g'
      cases hf <;> simp at h <;> grind
    · cases hf <;> simp at h
  · intro g' k h
    rw [PRun.at, he, mem_upd] at h
    rcases hc with rfl | rfl
    · cases hf with
      | closeVoter _ _ _ h1 =>
        simp at h
        have e1 := I.atts_fun _ _ _ (I.line_ok _ _ _ _ h.1).1 hat
        subst e1
        exact h.2 rfl ((K.line_once _ _ _ _ h1).1 _ _ h.1)
      | closeRecipient _ h1 => exact h1 hv
    · cases hf <;> simp at h
  · intro z g' h
    rw [PRun.at, he, mem_upd] at h
    have := hs z g'
    have := hs y g'
    rcases hc with rfl | rfl <;> cases hf <;> simp at h <;> grind

/-- "(b) If `e'` ends, it leaves the line of each agent that is not in `S`." -/
theorem decided_gone (L : Live S M Δ r T) {n : ℕ} {y : Ag} {e : Att Ag} {g : A}
    (hat : (e, g) ∈ (r.hist n).atts) (hd : r.Dec n e)
    (hv : y ∈ S.voters g) (hp : e.by_ ∉ T) (hy : y ∉ T) : ∃ m ≥ n, Gone r m y e := by
  by_contra hno
  push Not at hno
  have hat' : ∀ m ≥ n, (e, g) ∈ (r.hist m).atts := fun m hm => (r.hist_mono hm).1 hat
  have hns : ∀ m ≥ n, ∀ z y, .sent e y ∉ r.at m z := fun m hm z y hh =>
    (hd.mono hm).elim ((r.inv L m).sent_ok _ _ _ hh).2.2.1 ((r.inv L m).sent_ok _ _ _ hh).2.2.2
  have w : ∀ m ≥ n, .recd (.att e g) ∈ r.at m y ∨ (∃ k, .line e g k ∈ r.at m y) ∨
      .send (.att e g) y ∈ r.at m e.by_ := by
    intro m hm
    by_contra h
    push Not at h
    have I := r.inv L m
    refine hno m hm ⟨hd.mono hm, fun g' hh => ?_, fun g' k hh => ?_, fun z g' hh => ?_⟩
    · rw [I.atts_fun _ _ _ (I.att_rec _ _ _ hh).1 (hat' m hm)] at hh; exact h.1 hh
    · rw [I.atts_fun _ _ _ (I.line_ok _ _ _ _ hh).1 (hat' m hm)] at hh; exact h.2.1 _ hh
    · rw [I.atts_fun _ _ _ (I.att_send _ _ _ _ hh).1 (hat' m hm), ((r.msgs L m).send_once _ _ _ _ hh).1] at hh
      exact h.2.2 hh
  have hne : y ≠ e.by_ := by
    rintro rfl
    have I := r.inv L n
    rcases w n le_rfl with h | ⟨k, h⟩ | h
    · exact hns n le_rfl _ _ ((I.att_rec _ _ _ h).2.2 rfl)
    · exact hns n le_rfl _ _ ((I.line_ok _ _ _ _ h).2.2.1 rfl)
    · exact (I.att_send _ _ _ _ h).2.2 rfl
  -- the attempt reaches `y`
  obtain ⟨n₁, hn₁, w₁⟩ : ∃ n₁ ≥ n, ∀ m ≥ n₁, .recd (.att e g) ∈ r.at m y ∨ ∃ k, .line e g k ∈ r.at m y := by
    obtain ⟨n₁, hn₁, h1⟩ : ∃ n₁ ≥ n, .recd (.att e g) ∈ r.at n₁ y ∨ ∃ k, .line e g k ∈ r.at n₁ y := by
      rcases w n le_rfl with h | h | h
      · exact ⟨n, le_rfl, .inl h⟩
      · exact ⟨n, le_rfl, .inr h⟩
      · obtain ⟨m, hm, h⟩ := L.correct.arrives L.wf M h hp hy
        exact ⟨m, hm, .inl h⟩
    refine ⟨n₁, hn₁, fun m hm => ?_⟩
    induction m, hm using Nat.le_induction with
    | base => exact h1
    | succ m hm ih =>
      have K := r.msgs L m
      rcases w (m + 1) (by omega) with h | h | h
      · exact .inl h
      · exact .inr h
      · exfalso
        have h2 : .send (.att e g) y ∉ r.at m e.by_ := fun h => by
          obtain ⟨-, h3, h4, -⟩ := K.send_once _ _ _ _ h
          exact ih.elim (h3 g) fun ⟨k, h⟩ => h4 _ _ h
        rcases r.gained h2 h id with ⟨μ, z, _, e, h5⟩ | ⟨l, D, N, _, hf, h5⟩
        · exact absurd e (by simp)
        · have I := r.inv L m
          have h6 := fun a g' => I.atts_asked e g a g' (hat' m (by omega))
          have h7 := hns m (by omega)
          have h8 := I.atts_pos e g (hat' m (by omega))
          obtain ⟨p, k, a⟩ := e
          cases hf <;> simp [toGuards, cancelHead, sendTo] at h5 <;> (try split_ifs at h5) <;> simp at h5 <;> grind
  have gone_ns : ∀ m ≥ n₁, ∀ z g', .send (.att e g') y ∉ r.at m z := by
    intro m hm z g' h
    obtain ⟨-, h3, h4, -⟩ := (r.msgs L m).send_once _ _ _ _ h
    exact (w₁ m hm).elim (h3 g) fun ⟨k, h⟩ => h4 _ _ h
  have nv : ∀ m ≥ n₁, ∀ g', .voted e g' ∉ r.at m y := fun m hm g' h =>
    (w₁ m hm).elim (fun h1 => ((r.msgs L m).att_once _ _ _ h1).2 _ h) fun ⟨k, h1⟩ =>
      ((r.msgs L m).line_once _ _ _ _ h1).2 _ h
  rcases hd with hd | hd
  · have hcom := fun m hm => (r.hist_mono (n := m) hm).2.1 hd
    obtain ⟨n₂, hn₂, h⟩ : ∃ n₂ ≥ n₁, .recd (.commit e g) ∈ r.at n₂ y := by
      rcases (r.msgs L n₁).committed e g y (hat' _ hn₁) (hcom _ hn₁) hv hne with h | h | ⟨h, h', -⟩
      · exact ⟨_, le_rfl, h⟩
      · obtain ⟨m, hm, h⟩ := L.correct.arrives L.wf M h hp hy
        exact ⟨m, hm, h⟩
      · exact ((w₁ n₁ le_rfl).elim (h g) fun ⟨k, h1⟩ => h' _ _ h1).elim
    obtain ⟨m, hm, hl, h1⟩ := commit_closed L hy h
    obtain ⟨b, hb⟩ := ((r.inv L m).commit_rec _ _ _ h1).2.2.2.2.1 hv
    obtain ⟨-, k, h2, -⟩ := (r.inv L m).busy_line _ _ _ _ hb
    exact hno (m + 1) (by omega) (gone_of_close L hl (.inl rfl) (.inl (hcom m (by omega))) (hat' m (by omega)) hv
      (gone_ns m (by omega)) fun _ g' h3 => ((r.msgs L m).att_once _ _ _ h3).1 _ _ h2)
  · have habt := fun m hm => (r.hist_mono (n := m) hm).2.2 hd
    have w₂ : ∀ m ≥ n₁, .recd (.abort e) ∈ r.at m y ∨ .send (.abort e) y ∈ r.at m e.by_ := by
      intro m hm
      rcases (r.msgs L m).aborted e g y (habt m (by omega)) hne
        ((w₁ m hm).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl h))) with h | h | ⟨h, -⟩
      · exact .inl h
      · exact .inr h
      · exact absurd h (nv m hm g)
    obtain ⟨n₂, hn₂, h⟩ : ∃ n₂ ≥ n₁, .recd (.abort e) ∈ r.at n₂ y := by
      rcases w₂ n₁ le_rfl with h | h
      · exact ⟨_, le_rfl, h⟩
      · obtain ⟨m, hm, h⟩ := L.correct.arrives L.wf M h hp hy
        exact ⟨m, hm, h⟩
    have closed : ∀ m ≥ n₂, r.label m = some (.loc y (.closeAbort e)) → False := fun m hm hl =>
      hno (m + 1) (by omega) (gone_of_close L hl (.inr rfl) (.inr (habt m (by omega))) (hat' m (by omega)) hv
        (gone_ns m (by omega)) fun h => by cases h)
    obtain ⟨m, hm, hP, l, hl, hc, -⟩ := L.correct.leads (.close y e)
      (fun m => .recd (.abort e) ∈ r.at m y) h
      (by
        intro m hm hP hnc
        by_contra hn
        rcases r.lost hP hn with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, hf, hD⟩
        · exact absurd he (by simp)
        · refine closed m hm ?_
          rw [hl]
          cases hf <;> simp [clears] at hD <;> simp [*]
          case clearVote _ h1 _ _ => subst hD; simp at h1)
      (by
        intro m hm hP
        have hj := ((r.jn L m) _ _ hP).1
        refine r.enabled_loc (l := .closeAbort e) hy hj (.closeAbort hv hne hP ?_) rfl rfl
        exact (w₁ m (by omega)).elim .inl fun h => .inr (.inl h))
    obtain ⟨l', rfl, ⟨g', rfl⟩ | rfl | rfl⟩ := cls_close hc
    · obtain ⟨D, N, hf, -⟩ := r.at_loc hl
      have : .recd (.commit e g') ∈ r.at m y := by cases hf <;> assumption
      exact (r.inv L m).dec_once _ ((r.inv L m).commit_rec _ _ _ this).2.1 (habt m (by omega))
    · exact closed m hm hl
    · obtain ⟨D, N, hf, -⟩ := r.at_loc hl
      cases hf with
      | closeRetry _ _ _ h3 => exact nv m (by omega) _ h3

end Grassroots.IVMAT
