/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters):
Proposition (Liveness in a Run with Stopped Agents) and its corollary, of the states of the run of `M(𝒢)`.
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Requested
import Grassroots.IVMAT.Conditions

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag} {g : A} {N : ℕ}

/-- What the Calculus has of the acts, that the proof of Liveness needs.
Difference: representation.  Decision 124. -/
structure Acts (S : Sys Ag Atom Vol A) : Prop where
  /-- "if `g` has no guard, it changes a local state, by W5": the act changes the local state of a voter of it at which
  it is ready. -/
  changes : ∀ g, S.guards g = ∅ → ∃ x ∈ S.voters g, ∀ s, S.Reach s → S.cond g x (s.conf x) →
    S.produce s.conf g x ≠ s.conf x
  /-- "By W7 the implication of `g` has a proposer." -/
  guard_initiator : ∀ g, S.guards g ≠ ∅ → ∃ x ∈ S.guards g, x ∈ S.initiators g
  /-- R2: each participant of an act with no guard has undertaken a contract. -/
  undertaken : ∀ g x s, S.guards g = ∅ → x ∈ S.initiators g → S.cond g x s → s.Nonempty
  /-- "By W7 each value of `g` other than `p` is in the local state of `p`, is in `i` if `g` has a guard, or is computed
  from such values": these conditions are of `B_p`. -/
  init_cond : ∀ g x s, x ∈ S.initiators g → S.cond g x s → S.condInit g x s
  /-- An agent that an act creates is a participant of it. -/
  created_parts : ∀ g, S.created g ⊆ S.parts g

theorem Acts.proposer (wf : S.WF) (ha : Acts S) (g : A) : ∃ q, IsProposer S g q := by
  by_cases hg : S.guards g = ∅
  · exact ⟨_, .inr ⟨hg, rfl⟩⟩
  · obtain ⟨x, h, h'⟩ := ha.guard_initiator g hg
    exact ⟨x, .inl ⟨h, h'⟩⟩

/-- An attempt is made by Attempt of its proposer. -/
theorem atts_label {n : ℕ} {e : Att Ag} {g : A} (h : (e, g) ∈ (r.hist (n + 1)).atts) (h0 : (e, g) ∉ (r.hist n).atts) :
    r.label n = some (.loc e.by_ (.attempt e.num g)) ∧ .asked e.num e.try_ g ∈ r.at (n + 1) e.by_ := by
  cases hl : r.label n with
  | none => exact absurd (by simpa [PRun.hist, hl, Hist.after] using h) h0
  | some l =>
    cases l with
    | loc x l =>
      cases l with
      | attempt k g' =>
        simp only [PRun.hist, hl, Hist.after] at h
        rcases h with h | ⟨h1, h2, h3, h4⟩
        · exact absurd h h0
        · simp only at h1 h2 h3; subst h1 h2 h3; exact ⟨rfl, h4⟩
      | _ => exact absurd (by simpa [PRun.hist, hl, Hist.after, Hist.next] using h) h0
    | _ => exact absurd (by simpa [PRun.hist, hl, Hist.after] using h) h0

theorem atts_finite (wf : S.WF) (r : PRun S) (n : ℕ) : (r.hist n).atts.Finite := by
  induction n with
  | zero => exact Set.finite_empty
  | succ n ih =>
    refine finite_step ih ?_
    rintro ⟨e, g⟩ h ⟨e', g'⟩ h' h0 h0'
    obtain ⟨h1, h2⟩ := atts_label h h0
    obtain ⟨h3, h4⟩ := atts_label h' h0'
    rw [h1] at h3
    simp only [Option.some.injEq, PLabel.loc.injEq, Rule.attempt.injEq] at h3
    obtain ⟨h3, h5, rfl⟩ := h3
    rw [← h3, ← h5] at h4
    exact Prod.ext (Att.ext h3 h5 ((r.facts wf (n + 1)).1.asked_unique _ _ _ _ _ _ h2 h4).1) rfl

/-- A vote no on an attempt of `g` is removed: the abort arrives at the voter, and the voter takes Close of it. -/
theorem Undone.no_voted [Finite Ag] (L : Live S M Δ r T) (hr : r.CorrectOn T g) (U : Undone r T g N) {q : Ag}
    (hq : q ∈ S.voters g) (e : Att Ag) : Ev fun n => .voted e g ∉ r.at n q := by
  have hqT := U.free _ hq
  have back : ∀ n ≥ N, .voted e g ∉ r.at n q → ∀ m ≥ n, .voted e g ∉ r.at m q := by
    intro n hn h m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m hm ih =>
      intro h'
      rcases r.gained ih h' id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN⟩
      · exact absurd e' (by simp)
      · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
        case voteNo h1 _ _ _ =>
          obtain ⟨rfl, rfl⟩ := hN
          exact U.no_vote L (by omega) hl h1
  by_contra hno
  have hv : ∀ n ≥ N, .voted e g ∈ r.at n q := by
    intro n hn
    by_contra h
    exact hno ⟨n, back n hn h⟩
  have K := r.msgs L N
  have I := r.inv L N
  obtain ⟨hat, -, hqe⟩ := K.voted_ok _ _ _ (hv N le_rfl)
  have hpT := U.free _ (I.atts_voter _ _ hat)
  have hcom : ∀ n ≥ N, e ∉ (r.hist n).com := fun n hn => (r.reqs L.wf n).voted_com _ _ _ (hv n hn)
  have hab : e ∈ (r.hist N).abt := by
    by_contra h
    exact U.no_asked L hr le_rfl _ _ _ (K.opened _ _ hat (hcom N le_rfl) h).1
  obtain ⟨n, hn, h1⟩ : ∃ n ≥ N, .recd (.abort e) ∈ r.at n q ∨ .recd (.retry e) ∈ r.at n q := by
    rcases K.aborted e g q hab hqe (.inr (.inr (.inr (hv N le_rfl)))) with h | h | ⟨-, h | h⟩
    · exact ⟨N, le_rfl, .inl h⟩
    · obtain ⟨n, hn, h⟩ := L.correct.arrives L.wf M h hpT hqT; exact ⟨n, hn, .inl h⟩
    · exact ⟨N, le_rfl, .inr h⟩
    · obtain ⟨n, hn, h⟩ := L.correct.arrives L.wf M h hpT hqT; exact ⟨n, hn, .inr h⟩
  obtain ⟨m, hm, h2, l, hl, hc, -⟩ := hr.leads (.close q e)
    (fun n => .recd (.abort e) ∈ r.at n q ∨ .recd (.retry e) ∈ r.at n q) h1 (by
      intro m hm h2 hx
      rcases h2 with h2 | h2
      · by_contra h'
        obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc h2 (fun h => h' (.inl h)) (by simp)
        cases hf <;> simp [clears] at hD
        case closeAbort => subst hD; exact hx _ hl ⟨rfl, fun _ h => h⟩
        case clearVote h4 _ _ => subst hD; simp at h4
      · by_contra h'
        obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc h2 (fun h => h' (.inr h)) (by simp)
        cases hf <;> simp [clears] at hD
        case closeRetry => subst hD; exact hx _ hl ⟨rfl, fun _ h => h⟩
        case clearVote h4 _ _ => subst hD; simp at h4)
    (by
      intro m hm h2
      have h3 := hv m (by omega)
      rcases h2 with h2 | h2
      · exact r.enabled_loc hqT ((r.jn L m) _ _ h3).1 (.closeAbort hq hqe h2 (.inr (.inr h3))) rfl rfl
      · exact r.enabled_loc hqT ((r.jn L m) _ _ h3).1 (.closeRetry hq hqe h2 h3) rfl rfl)
  have h3 := hv m (by omega)
  have h4 := hv (m + 1) (by omega)
  obtain ⟨l', rfl, ⟨g', rfl⟩ | rfl | rfl⟩ := cls_close hc <;> obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
  · have h5 : .recd (.commit e g') ∈ r.at m q := by cases hf <;> assumption
    exact hcom m (by omega) ((r.inv L m).commit_rec _ _ _ h5).2.1
  · rw [PRun.at, he, mem_upd] at h4
    cases hf; simp at h4
  · rw [PRun.at, he, mem_upd] at h4
    cases hf with
    | closeRetry _ _ _ h5 =>
      have h6 := (r.inv L m).atts_fun _ _ _ ((r.msgs L m).voted_ok _ _ _ h5).1 ((r.msgs L m).voted_ok _ _ _ h3).1
      subst h6; simp at h4

/-- There is a request of `g` by `p` for `q`. -/
def ReqAt (r : PRun S) (g : A) (q p : Ag) (k n : ℕ) : Prop :=
  .send (.req p k g) q ∈ r.at n p ∨ .recd (.req p k g) ∈ r.at n q

/-- "Then `y` removes the request by Close, once it closed the attempts of the request". -/
theorem Undone.req_leaves [Finite Ag] (L : Live S M Δ r T) (hr : r.CorrectOn T g) (U : Undone r T g N) {q : Ag}
    (p : Ag) (k : ℕ) : Ev fun n => ¬ ReqAt r g q p k n := by
  have noask : ∀ n ≥ N, ∀ x, r.label n ≠ some (.loc x (.ask g)) := by
    intro n hn x hl
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    cases hf with
    | @ask _ k => exact U.no_asked L hr (n := n + 1) (by omega) x (k + 1) 0 (by rw [PRun.at, he, mem_upd]; simp)
  have nosend : ∀ n ≥ N, .send (.req p k g) q ∉ r.at n p → .send (.req p k g) q ∉ r.at (n + 1) p := by
    intro n hn h h'
    rcases r.gained h h' id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN⟩
    · exact absurd e' (by simp)
    · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
      case ask => obtain ⟨-, -, -, rfl⟩ := hN; exact noask n hn _ hl
  have back : ∀ n ≥ N, ¬ ReqAt r g q p k n → ∀ m ≥ n, ¬ ReqAt r g q p k m := by
    intro n hn h m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m hm ih =>
      rintro (h' | h')
      · exact nosend m (by omega) (fun h1 => ih (.inl h1)) h'
      · rcases r.gained (fun h1 => ih (.inr h1)) h' id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N', hl, hf, hN⟩
        · simp only [PAtom.recd.injEq] at e'; subst e'
          obtain rfl := ((r.reqs L.wf m).req_ok _ _ _ _ _ h1).1
          exact ih (.inl h1)
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
  by_contra hno
  have ha : ∀ n ≥ N, ReqAt r g q p k n := by
    intro n hn
    by_contra h
    exact hno ⟨n, back n hn h⟩
  obtain ⟨hqg, hqp, hp⟩ : q ∈ S.guards g ∧ q ≠ p ∧ IsProposer S g p := by
    rcases ha N le_rfl with h | h
    · obtain ⟨-, h1, h2, -, h3, -⟩ := (r.reqs L.wf N).req_ok _ _ _ _ _ h; exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := (r.reqs L.wf N).rec_ok _ _ _ _ h; exact ⟨h1, h2, h3⟩
  have hq := L.wf.guards_voters g hqg
  have hqT := U.free _ hq
  have hpT := U.free _ (hp.voter L.wf)
  obtain ⟨n₀, hn₀, h0⟩ : ∃ n₀ ≥ N, .recd (.req p k g) ∈ r.at n₀ q := by
    rcases ha N le_rfl with h | h
    · exact L.correct.arrives L.wf M h hpT hqT
    · exact ⟨N, le_rfl, h⟩
  have hrec : ∀ n ≥ n₀, .recd (.req p k g) ∈ r.at n q := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h0
    | succ n hn ih =>
      refine (ha (n + 1) (by omega)).resolve_left (nosend n (by omega) fun h => ?_)
      exact ((r.reqs L.wf n).req_ok _ _ _ _ _ h).2.2.2.1 ih
  obtain ⟨n₁, hn₁, h1⟩ : ∃ n₁ ≥ n₀, ∀ n ≥ n₁, ∀ a g', .voted ⟨p, k, a⟩ g' ∉ r.at n q := by
    obtain ⟨n₁, h1⟩ := Ev.all (s := (r.hist N).atts) (atts_finite L.wf r N) (P := fun z n => PAtom.voted z.1 g ∉ r.at n q)
      fun z _ => U.no_voted L hr hq z.1
    refine ⟨max n₀ n₁, le_max_left _ _, fun n hn a g' h => ?_⟩
    have hn2 : n₀ ≤ n := by omega
    have h2 := ((r.msgs L n).voted_ok _ _ _ h).1
    obtain rfl := (r.reqs L.wf n).act_one _ _ _ _ _ _ (.inr (hrec n hn2)) (.inr h2)
    have h3 : ((⟨p, k, a⟩ : Att Ag), g') ∈ (r.hist N).atts := by
      by_contra h3; exact U.no_attempt L h3 _ h2
    exact h1 n (by omega) _ h3 h
  have hcan : ∀ n ≥ n₁, .recd (.cancel p k g) ∉ r.at n q := by
    intro n hn h
    obtain ⟨m, hm, -, l, hl, hc, -⟩ := hr.leads (.closeCancel q p k) (fun n => .recd (.cancel p k g) ∈ r.at n q) h (by
        intro m hm h2 hx
        by_contra h'
        obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc h2 h' (by simp)
        cases hf <;> simp [clears] at hD
        case closeCancel => obtain ⟨rfl, rfl, rfl⟩ := hD; exact hx _ hl ⟨rfl, fun _ h => h⟩
        case clearVote h4 _ _ => subst hD; simp at h4)
      (by
        intro m hm h2
        exact r.enabled_loc hqT ((r.jn L m) _ _ h2).1
          (.closeCancel hq hqp h2 (h1 m (by omega)) fun _ => hrec m (by omega)) rfl rfl)
    have h3 := hrec (m + 1) (by omega)
    cases l <;> simp [PLabel.cls] at hc
    case loc x l =>
      cases l <;> simp [Rule.cls] at hc
      case voteYes => split at hc <;> simp at hc
      case closeCancel =>
        obtain ⟨rfl, rfl, rfl⟩ := hc
        obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
        rw [PRun.at, he, mem_upd] at h3
        cases hf; simp at h3
  have hcom : ∀ n ≥ n₁, ∀ a, .recd (.commit ⟨p, k, a⟩ g) ∉ r.at n q := by
    intro n hn a h
    obtain ⟨m, hm, hl, -⟩ := commit_closed L hqT h
    have h3 := hrec (m + 1) (by omega)
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    rw [PRun.at, he, mem_upd] at h3
    cases hf with
    | closeVoter => simp at h3
    | closeRecipient _ h4 => exact h4 hq
  rcases (r.reqs L.wf n₁).ended _ _ _ _ (.inr (hrec n₁ hn₁)) with ⟨a, h⟩ | h | h | ⟨-, a, h | h⟩
  · exact U.no_asked L hr (by omega) _ _ _ h
  · obtain ⟨m, hm, h⟩ := L.correct.arrives L.wf M h hpT hqT; exact hcan m hm h
  · exact hcan n₁ le_rfl h
  · obtain ⟨m, hm, h⟩ := L.correct.arrives L.wf M h hpT hqT; exact hcom m hm a h
  · exact hcom n₁ le_rfl a h

/-- There is no act that is ready at each of its voters from a state on, and that is neither given up nor taken.  This is
the last case of the proof: "No agent has a request of `g` in `r₃`." -/
theorem Undone.contra [Finite Ag] (L : Live S M Δ r T) (hr : r.CorrectOn T g) (ha : Acts S) (hg : S.firstTerm g)
    (U : Undone r T g N) : False := by
  obtain ⟨q, hq⟩ := ha.proposer L.wf g
  have hqv := hq.voter L.wf
  have hqT := U.free _ hqv
  have hfin : (Set.univ : Set Ag).Finite := Set.finite_univ
  obtain ⟨n₁, h1⟩ : Ev fun n => ∀ p ∈ (Set.univ : Set Ag), ∀ k, ¬ ReqAt r g q p k n := by
    refine Ev.all hfin fun p _ => ?_
    have hc : ∀ n ≥ N, ∀ k, ReqAt r g q p k n → Cnt (r.state n).conf p k := by
      rintro n hn k (h | h)
      · exact ((r.reqs L.wf n).req_ok _ _ _ _ _ h).2.2.2.2.2
      · exact ((r.reqs L.wf n).rec_ok _ _ _ _ h).2.2.2
    have noask : ∀ n ≥ N, ∀ x, r.label n ≠ some (.loc x (.ask g)) := by
      intro n hn x hl
      obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
      cases hf with
      | @ask _ k => exact U.no_asked L hr (n := n + 1) (by omega) x (k + 1) 0 (by rw [PRun.at, he, mem_upd]; simp)
    have back : ∀ k, ¬ ReqAt r g q p k N → ∀ m ≥ N, ¬ ReqAt r g q p k m := by
      intro k h m hm
      induction m, hm using Nat.le_induction with
      | base => exact h
      | succ m hm ih =>
        rintro (h' | h')
        · rcases r.gained (fun h1 => ih (.inl h1)) h' id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN⟩
          · exact absurd e' (by simp)
          · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
            case ask => obtain ⟨-, -, -, rfl⟩ := hN; exact noask m hm _ hl
        · rcases r.gained (fun h1 => ih (.inr h1)) h' id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N', hl, hf, hN⟩
          · simp only [PAtom.recd.injEq] at e'; subst e'
            obtain rfl := ((r.reqs L.wf m).req_ok _ _ _ _ _ h1).1
            exact ih (.inl h1)
          · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
    by_cases hk : ∃ k₀, .count k₀ ∈ r.at N p
    · obtain ⟨k₀, hk₀⟩ := hk
      obtain ⟨n₁, h1⟩ := Ev.all (Set.finite_le_nat k₀) (P := fun k n => ¬ ReqAt r g q p k n)
        fun k _ => U.req_leaves L hr p k
      refine ⟨max N n₁, fun n hn k h => ?_⟩
      by_cases h2 : ReqAt r g q p k N
      · exact h1 n (by omega) k ((hc N le_rfl k h2).le (r.inv L N) k₀ hk₀) h
      · exact back k h2 n (by omega) h
    · refine ⟨N, fun n hn k h => ?_⟩
      by_cases h2 : ReqAt r g q p k N
      · obtain ⟨k₀, hk₀, -⟩ := hc N le_rfl k h2
        exact hk ⟨k₀, hk₀⟩
      · exact back k h2 n hn h
  have hj : ∀ n ≥ N, .joined ∈ r.at n q := by
    intro n hn
    obtain ⟨h2, h3⟩ := U.ready n hn q hqv
    by_cases hgg : S.guards g = ∅
    · obtain ⟨a, h4⟩ := ha.undertaken g q _ hgg (by
        rcases hq with h | ⟨-, rfl⟩
        · exact h.2
        · exact L.wf.proposer g hgg) h2
      exact ((r.jn L n) _ _ h4).1
    · rcases hq with h | h
      · rcases h3 h.1 with h4 | ⟨e, g', h4⟩ <;> exact ((r.jn L n) _ _ h4).1
      · exact absurd h.1 hgg
  obtain ⟨m, hm, -, l, hl, hc, -⟩ := hr.leads (.ask q g) (fun _ => True) (n := max N n₁) trivial
    (fun _ _ _ _ => trivial) (by
      intro m hm _
      obtain ⟨k, hk⟩ : ∃ k, .count k ∈ r.at m q ∨ k = 0 ∧ ∀ k', .count k' ∉ r.at m q := by
        by_cases h : ∃ k, .count k ∈ r.at m q
        · obtain ⟨k, h⟩ := h; exact ⟨k, .inl h⟩
        · exact ⟨0, .inr ⟨rfl, fun k' h' => h ⟨k', h'⟩⟩⟩
      exact r.enabled_loc hqT (hj m (by omega)) (.ask hq hg hk (U.ready m (by omega) q hqv)
        (fun k a => U.no_asked L hr (by omega) q k a) (fun p k h => h1 m (by omega) p trivial k (.inr h))) rfl rfl)
    (by rintro g' h; simp [Cls.act] at h; subst h; exact U.free)
  cases l <;> simp [PLabel.cls] at hc
  case loc x l =>
    cases l <;> simp [Rule.cls] at hc
    case voteYes => split at hc <;> simp at hc
    case ask =>
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
      cases hf with
      | @ask _ k => exact U.no_asked L hr (n := m + 1) (by omega) x (k + 1) 0 (by rw [PRun.at, he, mem_upd]; simp)

/-- What the lemmas of Liveness assume of the contracts beyond `Live`: "Let the voters suffice." -/
structure Contracts (S : Sys Ag Atom Vol A) (Δ : Ag → Set Atom) : Prop where
  acts : Acts S
  lits : Nonempty (Lits S Δ)
  suffice : S.Suffice

/-- Proposition (Liveness in a Run with Stopped Agents): "The sequence `σ(r)` is a run of `𝒢` over
`P` that is correct for the acts that are free in `r`."  This is the second part, of the states of
`r`; `safety` is the first. -/
theorem live_freeIn [Finite Ag] (L : Live S M Δ r T) (hr : r.CorrectWith T) (C : Contracts S Δ) (hf : S.firstTerm g)
    (hg : FreeIn r T g) :
    ¬ Ev fun n => S.MayBeTaken (sigma S (r.state n)) g ∧
      ∀ x e, r.label n ≠ some (.loc x (.commit e g)) := by
  intro h
  obtain ⟨I⟩ := C.lits
  have hc : Ev fun n => ∀ q ∈ S.voters g, S.cond g q (r.at n q).app :=
    Ev.all (L.wf.voters_finite g) fun q hq =>
      cond_comes (fun e g₁ h1 h2 => hg.2 q hq g₁ h1 (holds_due L (hg.1 q hq) h2)) L I hq
        (h.mono fun n h => h.1.ready q (L.wf.voters_parts g hq))
  obtain ⟨n₁, h1⟩ := h.and hc
  obtain ⟨n₂, h2⟩ := hr.given g
  refine Undone.contra (N := max n₁ n₂) L (hr.on g) C.acts hf ⟨?_, ?_, ?_, hg.1, hg.not_holds L.wf⟩
  · intro n hn v hv
    obtain ⟨⟨h3, -⟩, h4⟩ := h1 n (by omega)
    exact ⟨h4 v hv, fun hvg => (h3.willed v hvg).1⟩
  · exact fun n hn => h2 n (by omega)
  · exact fun n hn => (h1 n (by omega)).1.2

/-- Corollary (Liveness): "For each correct run of `M(𝒢)` over `P`, the sequence that it induces is a correct run of `𝒢`
over `P`." -/
theorem live_correct [Finite Ag] (L : Live S M Δ r ∅) (hr : r.CorrectWith ∅) (C : Contracts S Δ) (hf : S.firstTerm g) :
    ¬ Ev fun n => S.MayBeTaken (sigma S (r.state n)) g ∧
      ∀ x e, r.label n ≠ some (.loc x (.commit e g)) :=
  live_freeIn L hr C hf ⟨fun _ _ h => h, fun _ _ g' _ => not_holds_empty g'⟩

end Grassroots.IVMAT
