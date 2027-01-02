/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the steps of the proof of
Proposition (Liveness in a Run with Stopped Agents) after (e), for an act that is ready at each of its voters from a
state on, and is not taken.
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.RequestsRun
import Grassroots.IVMAT.Delivery

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag} {g : A} {N : ℕ}

/-- From the state `N` of `r` on, each voter of `g` is ready, `g` is not given up, and no transition commits it.  No
voter of `g` stopped. -/
structure Undone (r : PRun S) (T : Set Ag) (g : A) (N : ℕ) : Prop where
  ready : ∀ n ≥ N, ∀ v ∈ S.voters g, IsReady S g v (r.at n v)
  given : ∀ n ≥ N, ∀ l, r.label n = some l → ¬ GivesUp g l
  nocommit : ∀ n ≥ N, ∀ x e, r.label n ≠ some (.loc x (.commit e g))
  free : ∀ v ∈ S.voters g, v ∉ T
  holds : ¬ Holds r T g

/-- "Hence in `r₁` no agent votes no on an attempt of `g`". -/
theorem Undone.no_vote (L : Live S M Δ r T) (U : Undone r T g N) {n : ℕ} (hn : N ≤ n) {x : Ag} {e : Att Ag}
    (hl : r.label n = some (.loc x (.voteNo e))) {k : ℕ} (hk : .line e g k ∈ r.at n x) : False :=
by
  have I := r.inv L n
  have h2 := U.ready n hn x (I.line_ok _ _ _ _ hk).2.1
  have hs := r.step n _ hl
  simp only [PRun.at] at hk h2
  generalize r.state n = s at hk h2 hs I
  generalize r.state (n + 1) = s' at hs
  cases hs with
  | loc _ hf =>
    cases hf with
    | voteNo _ _ h3 h4 =>
      obtain rfl := I.atts_fun _ _ _ (I.line_ok _ _ _ _ hk).1 (I.line_ok _ _ _ _ h3).1
      exact h4 h2

/-- An attempt is decided by Decide or by Cancel. -/
theorem dec_new (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} (h : ¬ r.Dec n e) (h' : r.Dec (n + 1) e) :
    ∃ x l, r.label n = some (.loc x l) ∧ ((∃ g, l = .commit e g ∨ l = .abort e g) ∨
      x = e.by_ ∧ (∃ y, .sent e y ∈ r.at n x) ∧ ∃ g, l = .cancel e.num g ∨ l = .giveUp e.num g) := by
  cases hl : r.label n with
  | none => exact absurd (by simpa [PRun.Dec, PRun.hist, hl, Hist.after] using h') h
  | some l =>
    cases l with
    | loc x l =>
      refine ⟨x, l, rfl, ?_⟩
      cases l <;> simp [PRun.Dec, PRun.hist, hl, Hist.after, Hist.next] at h h' ⊢ <;> grind
    | _ => exact absurd (by simpa [PRun.Dec, PRun.hist, hl, Hist.after] using h') h

/-- (g) of the proof, with no part (f): an attempt of `g` that is made from the state `N` on gets no vote no, and so it
does not end, which Lemma (Termination) excludes.  So each attempt of `g` is made before. -/
theorem Undone.no_attempt [Finite Ag] (L : Live S M Δ r T) (U : Undone r T g N) {e : Att Ag}
    (h0 : (e, g) ∉ (r.hist N).atts) : ∀ m, (e, g) ∉ (r.hist m).atts := by
  intro m hm
  have hfun : ∀ n g', (e, g') ∈ (r.hist n).atts → g' = g := by
    intro n g' h
    exact (r.inv L (max n m)).atts_fun _ _ _ ((r.hist_mono (le_max_left n m)).1 h) ((r.hist_mono (le_max_right n m)).1 hm)
  have hno : ∀ n ≥ N, ∀ y, (∀ x, .recd (.no e y) ∉ r.at n x) ∧ ∀ x z, .send (.no e y) z ∉ r.at n x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro y
      constructor
      · intro x h
        obtain ⟨-, -, g', h1, -⟩ := (r.msgs L N).no_rec _ _ _ h
        exact h0 (hfun _ _ h1 ▸ h1)
      · intro x z h
        obtain ⟨-, -, g', h1, -⟩ := (r.msgs L N).no_send _ _ _ _ h
        exact h0 (hfun _ _ h1 ▸ h1)
    | succ n hn ih =>
      intro y
      constructor
      · intro x h
        rcases r.gained ((ih y).1 x) h id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N', hl, hf, hN⟩
        · simp only [PAtom.recd.injEq] at e'; subst e'
          exact (ih y).2 _ _ h1
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
      · intro x z h
        rcases r.gained ((ih y).2 x z) h id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N', hl, hf, hN⟩
        · exact absurd e' (by simp)
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
          case voteNo h1 _ _ _ =>
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hN
            have h2 := hfun _ _ ((r.inv L n).line_ok _ _ _ _ h1).1
            subst h2
            exact U.no_vote L hn hl h1
  have hdec : ∀ n ≥ N, ¬ r.Dec n e := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro h
      obtain ⟨g', h1⟩ := (r.inv L N).dec_atts _ h
      exact h0 (hfun _ _ h1 ▸ h1)
    | succ n hn ih =>
      intro h
      obtain ⟨x, l, hl, ⟨g', rfl | rfl⟩ | ⟨rfl, ⟨y, hy⟩, g', hc⟩⟩ := dec_new L ih h
      · obtain ⟨D, N', hf, -⟩ := r.at_loc hl
        have h1 : Agreed (r.state n).conf x e g' := by cases hf; exact ⟨_, by assumption⟩
        have h2 := hfun _ _ ((r.inv L n).agreed h1).1
        subst h2
        exact U.nocommit n hn _ _ hl
      · obtain ⟨D, N', hf, -⟩ := r.at_loc hl
        cases hf
        exact (hno n hn _).1 _ (by assumption)
      · have I := r.inv L n
        obtain ⟨-, ⟨g'', h1, h2, h3⟩, -⟩ := I.sent_ok _ _ _ hy
        obtain rfl := hfun _ _ h2
        have hr := U.ready n hn _ (I.asked_voter _ _ _ _ h1)
        obtain ⟨D, N', hf, -⟩ := r.at_loc hl
        rcases hc with rfl | rfl
        · cases hf with
          | cancel h4 h5 | cancelWaits h4 h5 | cancelAt h4 h5 =>
            rw [(I.asked_unique _ _ _ _ _ _ h4 h1).2] at h5; exact h5 hr
        · cases hf with
          | giveUp h4 =>
            rw [(I.asked_unique _ _ _ _ _ _ h4 h1).2] at hl
            exact U.given n hn _ hl rfl
  have E : Endless r (max m N) e g :=
    ⟨fun n hn => (r.hist_mono (le_trans (le_max_left _ _) hn)).1 hm, fun n hn => hdec n (le_trans (le_max_right _ _) hn)⟩
  have hv := (r.inv L m).atts_voter _ _ hm
  obtain ⟨n, hn⟩ := (termination L hm U.holds).2 (U.free _ hv)
  obtain ⟨y, hy⟩ := (E.opened L (le_max_left (max m N) n)).2
  exact hn _ (le_max_right _ _) y hy

/-- From the state `N` on no transition opens an attempt of `g`. -/
theorem Undone.no_open [Finite Ag] (L : Live S M Δ r T) (U : Undone r T g N) {n : ℕ} (hn : N ≤ n) {x : Ag} {k a : ℕ}
    (hl : r.label n = some (.loc x (.attempt k g))) (h : .asked k a g ∉ r.at n x) (h' : .asked k a g ∈ r.at (n + 1) x) :
    False := by
  have h1 : ((⟨x, k, a⟩ : Att Ag), g) ∈ (r.hist (n + 1)).atts := by
    simp only [PRun.hist, hl, Hist.after]
    exact .inr ⟨rfl, rfl, rfl, h'⟩
  have h2 : ((⟨x, k, a⟩ : Att Ag), g) ∈ (r.hist n).atts := by
    by_contra h3
    exact U.no_attempt L (fun h4 => h3 ((r.hist_mono hn).1 h4)) _ h1
  obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
  rw [PRun.at, he, mem_upd] at h'
  have I := r.inv L n
  cases hf with
  | attempt h3 =>
    have h4 := (I.atts_asked _ _ _ _ h2 h3).1
    simp [eq_sendTo] at h' h4; exact h (by grind)
  | attemptNext h3 =>
    have h4 := (I.atts_asked _ _ _ _ h2 h3).1
    simp [eq_sendTo] at h' h4; exact h (by grind)
  | attemptOn h3 => simp [eq_sendTo] at h'; exact h h'

/-- "In `r₂` no request of `g` ends". -/
theorem Undone.asked_stays [Finite Ag] (L : Live S M Δ r T) (U : Undone r T g N) {n m : ℕ} (hn : N ≤ n) (hm : n ≤ m)
    {p : Ag} {k a : ℕ} (h : .asked k a g ∈ r.at n p) : .asked k a g ∈ r.at m p := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    by_contra h'
    have hr := U.ready m (by omega) p ((r.inv L m).asked_voter _ _ _ _ ih)
    obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc ih h' (by simp)
    cases hf <;> simp [clears] at hD
    case cancel h1 _ _ => obtain ⟨-, -, rfl⟩ := hD; exact h1 hr
    case cancelWaits h1 _ _ _ _ => obtain ⟨-, -, rfl⟩ := hD; exact h1 hr
    case cancelAt h1 _ => obtain ⟨-, -, rfl⟩ := hD; exact h1 hr
    case giveUp => obtain ⟨-, -, rfl⟩ := hD; exact U.given m (by omega) _ hl rfl
    case attempt h1 _ _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := hD
      refine U.no_open L (by omega) hl (a := 1) (fun h2 => ?_) (by rw [PRun.at, he, mem_upd]; simp)
      exact absurd ((r.inv L m).asked_unique _ _ _ _ _ _ h1 h2).1 (by simp)
    case attemptNext k₁ a₁ _ _ h1 _ _ _ _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := hD
      refine U.no_open L (by omega) hl (a := a + 1) (fun h2 => ?_) (by rw [PRun.at, he, mem_upd]; simp)
      exact absurd ((r.inv L m).asked_unique _ _ _ _ _ _ h1 h2).1 (by simp)
    case commit => obtain ⟨-, -, rfl⟩ := hD; exact U.nocommit m (by omega) _ _ hl

/-- "So a transition of the class is taken.  It is by Attempt, and an attempt of `g` is then open." -/
theorem Undone.no_request [Finite Ag] (L : Live S M Δ r T) (U : Undone r T g N) {n : ℕ} (hn : N ≤ n) {p : Ag} {k a : ℕ}
    (h : .asked k a g ∈ r.at n p) (hs : ∀ y, .sent ⟨p, k, a⟩ y ∉ r.at n p) {l : PLabel Ag Vol A} (hl : r.label n = some l)
    (hc : l.cls S = some (.request p k g)) : False := by
  have I := r.inv L n
  have hr := U.ready n hn p (I.asked_voter _ _ _ _ h)
  have h' := U.asked_stays L hn (Nat.le_succ n) h
  have hu : ∀ {a' g'}, .asked k a' g' ∈ r.at n p → a' = a ∧ g' = g := fun h1 => I.asked_unique _ _ _ _ _ _ h1 h
  cases l <;> simp [PLabel.cls] at hc
  case loc x l =>
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    have hu' : ∀ {a'}, .asked k a' g ∈ r.at (n + 1) p → a' = a :=
      fun h1 => ((r.inv L (n + 1)).asked_unique _ _ _ _ _ _ h1 h').1
    cases hf <;> simp [Rule.cls] at hc
    case cancel h1 _ _ => obtain ⟨rfl, rfl, rfl⟩ := hc; exact h1 hr
    case cancelWaits h1 _ _ _ _ => obtain ⟨rfl, rfl, rfl⟩ := hc; exact h1 hr
    case cancelAt h1 _ => obtain ⟨rfl, rfl, rfl⟩ := hc; exact h1 hr
    case attempt h1 _ _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨rfl, -⟩ := hu h1
      exact absurd (hu' (a' := 1) (by rw [PRun.at, he, mem_upd]; simp)) (by simp)
    case attemptNext a₁ _ _ h1 _ _ _ _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨rfl, -⟩ := hu h1
      exact absurd (hu' (a' := a₁ + 1) (by rw [PRun.at, he, mem_upd]; simp)) (by simp)
    case attemptOn h1 _ _ h2 _ _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨rfl, -⟩ := hu h1
      exact hs _ h2
    case voteYes g₁ e m _ h1 _ _ _ =>
      split at hc <;> simp at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      rename_i h2
      have h3 := (I.line_ok _ _ _ _ h1).2.2.1 h2.symm
      obtain ⟨-, ⟨g', h4, -⟩, -⟩ := I.sent_ok _ _ _ h3
      obtain ⟨h5, -⟩ := hu h4
      subst h2; exact hs e.by_ (by rw [← h5]; exact h3)
    case commit h1 _ _ _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact U.nocommit n hn _ _ hl
    case abort h1 _ _ h2 _ =>
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨rfl, -⟩ := hu h1
      exact hs _ h2

end Grassroots.IVMAT
