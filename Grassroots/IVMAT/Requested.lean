/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the last step of the proof of
Proposition (Liveness in a Run with Stopped Agents), its two cases in which an agent has a request of the act.
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Undone

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag} {g : A} {N : ℕ}

theorem first_voter (wf : S.WF) {g : A} {p : Ag} (hp : p ∈ S.voters g) : ∃ y, FirstVoter S g y := by
  obtain ⟨y, hy, h⟩ := Set.exists_min_image (S.voters g) id (wf.voters_finite g) ⟨p, hp⟩
  exact ⟨y, hy, h⟩

/-- An atom of a request of `p`, other than the request, leaves the record of `p` only by a transition of the class of
the request, or by a giving up. -/
theorem Undone.stays [Finite Ag] (L : Live S M Δ r T) (U : Undone r T g N) {n : ℕ} (hn : N ≤ n) {p : Ag} {k a : ℕ}
    (h : .asked k a g ∈ r.at n p) (hs : ∀ m ≥ n, ∀ y, .sent ⟨p, k, a⟩ y ∉ r.at m p) {b : PAtom Ag Atom Vol A}
    (hb : ∃ y, b = .waits ⟨p, k, a⟩ y ∨ b = .recd (.ready ⟨p, k, a⟩ y)) (h0 : b ∈ r.at n p) :
    ∀ m ≥ n, b ∈ r.at m p := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h0
  | succ m hm ih =>
    by_contra h'
    have h1 := U.asked_stays L hn hm h
    have I := r.inv L m
    have hu : ∀ a' g', .asked k a' g' ∈ r.at m p → a' = a ∧ g' = g := fun a' g' h2 => I.asked_unique _ _ _ _ _ _ h2 h1
    obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc ih h' (by obtain ⟨y, rfl | rfl⟩ := hb <;> simp)
    have key := U.no_request L (le_trans hn hm) h1 (hs m hm) hl
    have hgu := U.given m (by omega) _ hl
    obtain ⟨y, rfl | rfl⟩ := hb <;> cases hf <;> simp [clears] at hD <;>
      simp only [PLabel.cls, Rule.cls, GivesUp, Option.some.injEq, Cls.request.injEq, true_and] at key hgu
    all_goals (clear ih h' he U h0 h hs I L; grind)

/-- "Then the liveness class of the request is enabled, by Attempt, since `p` is ready.  So a transition of the class is
taken." -/
theorem Undone.request [Finite Ag] (L : Live S M Δ r T) (hr : r.CorrectWith T) (U : Undone r T g N) {n : ℕ} (hn : N ≤ n)
    {p : Ag} {k a : ℕ} (h : .asked k a g ∈ r.at n p) (hs : ∀ m ≥ n, ∀ y, .sent ⟨p, k, a⟩ y ∉ r.at m p)
    (he : ∀ m ≥ n, ∃ D N', Fires S p (r.at m p) (.attempt k g) D N') : False := by
  obtain ⟨m, hm, -, l, hl, hc, -⟩ := hr.leads (.request p k g) (fun _ => True) (n := n) trivial
    (fun _ _ _ _ => trivial) (by
      intro m hm _
      obtain ⟨D, N', hf⟩ := he m hm
      have h1 := U.asked_stays L hn hm h
      exact r.enabled_loc (U.free _ ((r.inv L m).asked_voter _ _ _ _ h1)) ((r.jn L m) _ _ h1).1 hf rfl rfl)
    (by rintro g' h1; simp [Cls.act] at h1; subst h1; exact U.free)
  exact U.no_request L (le_trans hn hm) (U.asked_stays L hn hm h) (hs m hm) hl hc

/-- "Some agent has a request of `g` in `r₃`", and it has no attempt. -/
theorem Undone.no_first [Finite Ag] (L : Live S M Δ r T) (hr : r.CorrectWith T) (U : Undone r T g N) {n : ℕ}
    (hn : N ≤ n) {p : Ag} {k : ℕ} : .asked k 0 g ∉ r.at n p := by
  intro h
  have hA : ∀ m ≥ n, .asked k 0 g ∈ r.at m p := fun m hm => U.asked_stays L hn hm h
  have hpT : p ∉ T := U.free _ ((r.inv L n).asked_voter _ _ _ _ h)
  have hs : ∀ m ≥ n, ∀ y, .sent ⟨p, k, 0⟩ y ∉ r.at m p := by
    intro m hm y h1
    obtain ⟨-, ⟨g', -, h2, -⟩, -⟩ := (r.inv L m).sent_ok _ _ _ h1
    exact absurd ((r.inv L m).atts_pos _ _ h2) (by simp)
  have ans : ∀ y ∈ {y | y ∈ S.guards g ∧ y ≠ p}, Ev fun m => .recd (.ready ⟨p, k, 0⟩ y) ∈ r.at m p := by
    rintro y ⟨hy, hyp⟩
    have hyv := L.wf.guards_voters g hy
    have hyT := U.free _ hyv
    obtain ⟨m, hm, h1⟩ : ∃ m ≥ n, .recd (.req p k g) ∈ r.at m y := by
      rcases (r.reqs L.wf n).asked_req _ _ _ _ _ h hy hyp with h1 | ⟨-, h1, -⟩
      · exact ⟨n, le_rfl, h1⟩
      · exact L.correct.arrives L.wf M h1 hpT hyT
    have h2 : ∀ m' ≥ m, .recd (.req p k g) ∈ r.at m' y := by
      intro m' hm'
      induction m', hm' using Nat.le_induction with
      | base => exact h1
      | succ m' hm' ih =>
        by_contra h'
        have h3 := hA m' (by omega)
        have I := r.inv L m'
        have R := r.reqs L.wf m'
        obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc ih h' (by simp)
        cases hf <;> simp [clears] at hD
        case closeVoter e _ _ _ h4 _ _ _ =>
          obtain ⟨rfl, rfl⟩ := hD
          exact R.com_req _ _ _ (I.commit_rec _ _ _ h4).2.1 _ _ h3
        case closeCancel h4 _ _ =>
          obtain ⟨rfl, rfl⟩ := hD
          exact (R.cancel_ok _ _ _ _ (.inl h4)).1 _ _ h3
        case clearVote h4 _ _ => subst hD; simp at h4
    obtain ⟨m₁, hm₁, h3⟩ : ∃ m₁ ≥ m, .recd (.ready ⟨p, k, 0⟩ y) ∈ r.at m₁ y := by
      by_contra hno
      push Not at hno
      obtain ⟨m₁, hm₁, -, l, hl, hc, -⟩ := hr.leads (.consent y ⟨p, k, 0⟩ g) (fun _ => True) (n := m) trivial
        (fun _ _ _ _ => trivial) (by
          intro m₁ hm₁ _
          exact r.enabled_loc hyT ((r.jn L m₁) _ _ (h2 m₁ hm₁)).1
            (.consent hy hyp (h2 m₁ hm₁) (U.ready m₁ (by omega) y hyv) (hno m₁ hm₁)) rfl rfl)
        (by rintro g' h1; simp [Cls.act] at h1; subst h1; exact U.free)
      cases l <;> simp [PLabel.cls] at hc
      case loc x l =>
        cases l <;> simp [Rule.cls] at hc
        case voteYes => split at hc <;> simp at hc
        case consent =>
          obtain ⟨rfl, rfl, rfl⟩ := hc
          obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
          cases hf with
          | consent => exact hno (m₁ + 1) (by omega) (by rw [PRun.at, he, mem_upd]; simp)
          | consentAgain _ _ h4 =>
            exact absurd ((r.inv L m₁).atts_pos _ _ ((r.reqs L.wf m₁).again_ok _ _ _ h4).1) (by simp)
    obtain ⟨m₂, hm₂, h4⟩ : ∃ m₂ ≥ m₁, .recd (.ready ⟨p, k, 0⟩ y) ∈ r.at m₂ p := by
      rcases (r.reqs L.wf m₁).answered _ _ _ _ (hA m₁ (by omega)) hyp h3 with h4 | h4
      · exact L.correct.arrives L.wf M h4 hyT hpT
      · exact ⟨m₁, le_rfl, h4⟩
    exact ⟨m₂, U.stays L (by omega) (hA m₂ (by omega)) (fun m hm => hs m (by omega)) ⟨y, .inr rfl⟩ h4⟩
  have hfin : {y | y ∈ S.guards g ∧ y ≠ p}.Finite :=
    (L.wf.voters_finite g).subset fun y hy => L.wf.guards_voters g hy.1
  obtain ⟨m₀, h0⟩ := Ev.all hfin
    (P := fun y m => PAtom.recd (Msg.ready ⟨p, k, 0⟩ y) ∈ r.at m p) ans
  have hv := (r.inv L n).asked_voter _ _ _ _ h
  obtain ⟨y, hy⟩ := first_voter L.wf hv
  refine U.request L hr (n := max n m₀) (by omega) (hA _ (le_max_left _ _)) (fun m hm => hs m (by omega)) ?_
  intro m hm
  exact ⟨_, _, .attempt (hA m (by omega)) (U.ready m (by omega) p hv)
    (fun z hz hzp => h0 m (by omega) z ⟨hz, hzp⟩) hy⟩

/-- "Some request of `g` in `r₃`, by an agent `p`, has an attempt." -/
theorem Undone.no_later [Finite Ag] (L : Live S M Δ r T) (hr : r.CorrectWith T) (U : Undone r T g N) {n : ℕ}
    (hn : N ≤ n) {p : Ag} {k a : ℕ} (ha : a ≠ 0) : .asked k a g ∉ r.at n p := by
  intro h
  have hA : ∀ m ≥ n, .asked k a g ∈ r.at m p := fun m hm => U.asked_stays L hn hm h
  have hv := (r.inv L n).asked_voter _ _ _ _ h
  have hpT : p ∉ T := U.free _ hv
  have hat : ((⟨p, k, a⟩ : Att Ag), g) ∈ (r.hist n).atts := by
    have I := r.inv L n
    rcases (r.reqs L.wf n).open_or _ _ _ _ h ha with ⟨y, h1⟩ | ⟨z, h1⟩
    · obtain ⟨-, ⟨g', h2, h3, -⟩, -⟩ := I.sent_ok _ _ _ h1
      exact (I.asked_unique _ _ _ _ _ _ h2 h).2 ▸ h3
    · obtain ⟨g', h3⟩ := I.dec_atts _ (.inr (I.waits_ok _ _ _ h1).2.2)
      exact (I.atts_asked _ _ _ _ h3 h).2 ▸ h3
  obtain ⟨n₁, h1⟩ := (termination L hat U.holds).2 hpT
  obtain ⟨n', hn', hs⟩ : ∃ n' ≥ n, ∀ m ≥ n', ∀ y, .sent ⟨p, k, a⟩ y ∉ r.at m p :=
    ⟨max n n₁, le_max_left _ _, fun m hm => h1 m (le_trans (le_max_right _ _) hm)⟩
  obtain ⟨z, hz⟩ := ((r.reqs L.wf n').open_or _ _ _ _ (hA n' hn') ha).resolve_left fun ⟨y, hy⟩ => hs n' le_rfl y hy
  have hw := U.stays L (le_trans hn hn') (hA n' hn') hs ⟨z, .inl rfl⟩ hz
  have W := fun m (hm : m ≥ n') => (r.reqs L.wf m).waits_at _ _ _ _ _ (hw m hm) (hA m (le_trans hn' hm))
  have hzv := (W n' le_rfl).1
  have hzp := (W n' le_rfl).2.1
  have hzT := U.free _ hzv
  obtain ⟨m, hm, h2⟩ : ∃ m ≥ n', .recd (.ready ⟨p, k, a⟩ z) ∈ r.at m p := by
    by_contra hno
    push Not at hno
    have hns : ∀ m ≥ n', .send (.ready ⟨p, k, a⟩ z) p ∉ r.at m z := by
      intro m hm h2
      obtain ⟨m', hm', h3⟩ := L.correct.arrives L.wf M h2 hzT hpT
      exact hno m' (by omega) h3
    have W' := fun m (hm : m ≥ n') => (W m hm).2.2.2.2.imp_right fun h2 =>
      h2.resolve_right fun h3 => h3.elim (hns m hm) (hno m hm)
    obtain ⟨m, hm, h2⟩ : ∃ m ≥ n', .again ⟨p, k, a⟩ g ∈ r.at m z := by
      by_contra hna
      push Not at hna
      have W2 := fun m (hm : m ≥ n') => (W' m hm).resolve_right (hna m hm)
      obtain ⟨m, hm, h2⟩ : ∃ m ≥ n', .recd (.retry ⟨p, k, a⟩) ∈ r.at m z := by
        rcases (W2 n' le_rfl).2 with h2 | h2
        · exact L.correct.arrives L.wf M h2 hpT hzT
        · exact ⟨n', le_rfl, h2⟩
      obtain ⟨m', hm', h3, l, hl, hc, -⟩ := hr.leads (.close z ⟨p, k, a⟩)
        (fun m => .recd (.retry ⟨p, k, a⟩) ∈ r.at m z) h2 (by
          intro m' hm' h3 hx
          by_contra h'
          obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc h3 h' (by simp)
          cases hf <;> simp [clears] at hD
          case closeRetry => subst hD; exact hx _ hl ⟨rfl, fun _ h => h⟩
          case clearVote h4 _ _ => subst hD; simp at h4)
        (by
          intro m' hm' h3
          exact r.enabled_loc hzT ((r.jn L m') _ _ h3).1 (.closeRetry hzv hzp h3 (W2 m' (by omega)).1) rfl rfl)
      have I := r.inv L m'
      have hab := I.retry_rec _ _ h3
      obtain ⟨l', rfl, ⟨g', rfl⟩ | rfl | rfl⟩ := cls_close hc <;> obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
      · have h4 : .recd (.commit ⟨p, k, a⟩ g') ∈ r.at m' z := by cases hf <;> assumption
        exact I.dec_once _ (I.commit_rec _ _ _ h4).2.1 hab
      · cases hf with
        | closeAbort _ _ h4 => exact (W m' (by omega)).2.2.2.1 h4
      · cases hf with
        | closeRetry _ _ _ h4 =>
          have h5 := I.atts_fun _ _ _ ((r.msgs L m').voted_ok _ _ _ h4).1
            ((r.msgs L m').voted_ok _ _ _ (W2 m' (by omega)).1).1
          subst h5
          exact hna (m' + 1) (by omega) (by rw [PRun.at, he, mem_upd]; simp)
    obtain ⟨m', hm', h3, l, hl, hc, -⟩ := hr.leads (.consent z ⟨p, k, a⟩ g)
      (fun m => .again ⟨p, k, a⟩ g ∈ r.at m z) h2 (by
        intro m' hm' h3 hx
        by_contra h'
        obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc h3 h' (by simp)
        cases hf <;> simp [clears] at hD
        case consentAgain => obtain ⟨rfl, rfl⟩ := hD; exact hx _ hl ⟨rfl, fun _ h => h⟩
        case closeCancel h4 _ _ =>
          obtain ⟨rfl, rfl⟩ := hD
          exact ((r.reqs L.wf m').cancel_ok _ _ _ _ (.inl h4)).1 _ _ (hA m' (by omega)))
      (by
        intro m' hm' h3
        exact r.enabled_loc hzT ((r.jn L m') _ _ h3).1 (.consentAgain hzv hzp h3 (U.ready m' (by omega) z hzv)) rfl rfl)
      (by rintro g' h1; simp [Cls.act] at h1; subst h1; exact U.free)
    cases l <;> simp [PLabel.cls] at hc
    case loc x l =>
      cases l <;> simp [Rule.cls] at hc
      case voteYes => split at hc <;> simp at hc
      case consent =>
        obtain ⟨rfl, rfl, rfl⟩ := hc
        obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
        cases hf with
        | consent => exact ha rfl
        | consentAgain => exact hns (m' + 1) (by omega) (by rw [PRun.at, he, mem_upd]; simp)
  have h3 := U.stays L (by omega) (hA m (by omega)) (fun m' hm' => hs m' (by omega)) ⟨z, .inr rfl⟩ h2
  obtain ⟨y, hy⟩ := first_voter L.wf hv
  refine U.request L hr (n := m) (by omega) (hA m (by omega)) (fun m' hm' => hs m' (by omega)) ?_
  intro m' hm'
  exact ⟨_, _, .attemptNext (hA m' (by omega)) (U.ready m' (by omega) p hv) hzv (hw m' (by omega)) (h3 m' hm') hy⟩

/-- From the state `N` on no agent has a request of `g`. -/
theorem Undone.no_asked [Finite Ag] (L : Live S M Δ r T) (hr : r.CorrectWith T) (U : Undone r T g N) {n : ℕ}
    (hn : N ≤ n) (p : Ag) (k a : ℕ) : .asked k a g ∉ r.at n p := by
  by_cases ha : a = 0
  · subst ha; exact U.no_first L hr hn
  · exact U.no_later L hr hn ha

end Grassroots.IVMAT
