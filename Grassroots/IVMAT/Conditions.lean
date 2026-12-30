/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): (e) of
the proof of Proposition (Liveness in a Run with Stopped Agents): "The act `g` becomes ready at each of its voters, in the local state of the voter, and stays so."
Source: EShapiro2/IVMAT, commit 259839e, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Delivery

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag} {X : Set A}

/-- "a vote tests" the deliveries "only for their presence".  The conditions `B_q` have finitely
many primitive atoms, each given here by the set of its instances.  Let `B_q` hold in a local state
`s ∪ D`, for deliveries `D`, and let each primitive atom of `B_q` that has an instance in `s ∪ D` have one in
`s`.  Then `B_q` holds in `s`.
Difference: representation.  Decision 123. -/
structure Tests (S : Sys Ag Atom Vol A) (Δ : Ag → Set Atom) where
  atoms : A → Ag → Set (Set Atom)
  finite : ∀ g q, (atoms g q).Finite
  tests : ∀ g q, q ∈ S.voters g → ∀ s D, D ⊆ Δ q → S.isLocal (s ∪ D) → S.cond g q (s ∪ D) →
    (∀ a ∈ atoms g q, (∃ d ∈ a, d ∈ s ∪ D) → ∃ d ∈ a, d ∈ s) → S.cond g q s

/-- What a transition does to the atoms of the contracts at an agent. -/
theorem app_step (L : Live S M Δ r T) (n : ℕ) (q : Ag) :
    (r.at (n + 1) q).app = (r.at n q).app ∨
    ∃ r₁ g, (r.at (n + 1) q).app = ((r.at n q).app \ S.del g q (r.at n q).app) ∪
        S.add g q (r.at n q).app ∧
      ((q ∈ S.voters g ∧ .busy r₁ ∈ r.at n q ∧ ∀ r₂, .busy r₂ ∉ r.at (n + 1) q) ∨
        (q ∉ S.voters g ∧ q ∈ S.parts g)) := by
  by_cases happ : (r.at (n + 1) q).app = (r.at n q).app
  · exact .inl happ
  right
  have hex : ∃ a, ¬ (PAtom.app a ∈ r.at (n + 1) q ↔ PAtom.app a ∈ r.at n q) := by
    by_contra hno
    push Not at hno
    exact happ (Set.ext hno)
  have hloc : ∃ l D N, r.label n = some (.loc q l) ∧ Fires S q (r.at n q) l D N ∧
      ∃ a, PAtom.app a ∈ D ∨ PAtom.app a ∈ N := by
    obtain ⟨a, ha⟩ := hex
    by_cases h1 : PAtom.app a ∈ r.at n q
    · have h2 : PAtom.app a ∉ r.at (n + 1) q := fun h2 => ha ⟨fun _ => h1, fun _ => h2⟩
      rcases r.lost h1 h2 with ⟨μ, y, -, e⟩ | ⟨l, D, N, hl, hf, hD⟩
      · exact absurd e (by simp)
      · exact ⟨l, D, N, hl, hf, a, .inl hD⟩
    · have h2 : PAtom.app a ∈ r.at (n + 1) q := by_contra fun h2 =>
        ha ⟨fun h => absurd h h2, fun h => absurd h h1⟩
      rcases r.gained h1 h2 id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      · exact ⟨l, D, N, hl, hf, a, .inr hN⟩
  obtain ⟨l, D₀, N₀, hl, hf₀, a, ha⟩ := hloc
  obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
  have I := r.inv L n
  have hrule : (∃ r₁ g, l = .commit r₁ g) ∨ ∃ r₁ g, l = .closeCommit r₁ g := by
    cases hf₀ <;> simp at ha <;> simp
  rcases hrule with ⟨r₁, g, rfl⟩ | ⟨r₁, g, rfl⟩
  · cases hf with
    | commit h1 h2 h3 =>
      refine ⟨r₁, g, ?_, .inl ⟨h1 ▸ I.atts_voter _ _ (I.rec_att _ _ _ h2).1, h3, fun r₂ h => ?_⟩⟩
      · ext b; simp only [PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp
      · rw [PRun.at, he, mem_upd] at h
        simp at h
        exact h.2 (I.busy_unique _ _ _ h.1 h3)
  · cases hf with
    | closeVoter h1 h2 h3 h4 h5 h6 =>
      refine ⟨r₁, g, ?_, .inl ⟨h1, h6, fun r₂ h => ?_⟩⟩
      · ext b; simp only [PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp
      · rw [PRun.at, he, mem_upd] at h
        simp at h
        exact h.2 (I.busy_unique _ _ _ h.1 h6)
    | closeRecipient h1 h2 h3 =>
      refine ⟨r₁, g, ?_, .inr ⟨h2, h1⟩⟩
      ext b; simp only [PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp

/-- "An act adds deliveries at its recipients and changes no delivery at its voters", so a delivery
stays. -/
theorem delivery_stays (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {q : Ag} {a : Atom} (ha : a ∈ Δ q)
    (h : a ∈ (r.at n q).app) : a ∈ (r.at m q).app := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rcases app_step L m q with e | ⟨r₁, g, e, ⟨hv, -⟩ | ⟨hv, hp⟩⟩
    · rw [e]; exact ih
    · rw [e]; exact .inl ⟨ih, fun hd => L.hΔ.voter_del g q hv _ a hd ha⟩
    · rw [e, L.hΔ.recipient_del g q _ hp hv]; exact .inl ⟨ih, id⟩

section
variable {q : Ag} (hdue : ∀ r₁ g, ¬ Ev fun n => Due (r.state n).conf q r₁ g)
include hdue

/-- A transaction that is due is taken in a later transition. -/
theorem due_then (L : Live S M Δ r T) {n : ℕ} {r₁ : Att Ag} {g : A}
    (h : Due (r.state n).conf q r₁ g) : ∃ m ≥ n, Due (r.state m).conf q r₁ g ∧
      r.label m = some (.loc q (.closeCommit r₁ g)) := by
  by_contra hno
  push Not at hno
  refine hdue r₁ g ⟨n, fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact by_contra fun h' => hno m hm ih (due_lost L ih h')

/-- A delivery that is in `c′_q` comes to be in the local state of `q`. -/
theorem delivery_comes (L : Live S M Δ r T) {n : ℕ} {a : Atom} (ha : a ∈ Δ q)
    (h : a ∈ sigmaConf S (r.state n).conf q) : ∃ m, a ∈ (r.at m q).app := by
  rcases h with ⟨h, -⟩ | ⟨r₁, g, h, h1⟩
  · exact ⟨n, h⟩
  · obtain ⟨m, hm, -, hl⟩ := due_then hdue L h
    refine ⟨m + 1, ?_⟩
    obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
    have hv : q ∉ S.voters g := fun hv => L.hΔ.voter_add g q hv _ a h1 ha
    have h1 : a ∈ S.add g q (r.at m q).app :=
      L.hΔ.recipient_same g q _ _ ((r.inv L n).due h).2.2.1 hv ▸ h1
    simp only [PRun.at, he, mem_app, mem_upd]
    cases hf <;> simp [h1]

/-- "So `r₀` has a state `u` in which … each transaction that is due at `q` is of an act that `q` is
a recipient of." -/
theorem no_voter_due (L : Live S M Δ r T) (N : ℕ) :
    ∃ u ≥ N, ∀ r₁ g, Due (r.state u).conf q r₁ g → q ∉ S.voters g := by
  by_contra hno
  push Not at hno
  obtain ⟨r₁, g, h1, h2⟩ := hno N le_rfl
  obtain ⟨m, hm, -, hl⟩ := due_then hdue L h1
  obtain ⟨r₂, g₂, h3, h4⟩ := hno (m + 1) (by omega)
  have hb := ((r.inv L (m + 1)).due h3).2.2.2.2 h4
  obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
  have I := r.inv L m
  cases hf with
  | closeVoter _ _ _ _ _ h6 =>
    simp only [he, mem_upd] at hb
    simp at hb
    exact hb.2 (I.busy_unique _ _ _ hb.1 h6)
  | closeRecipient _ h7 => exact h7 h2

/-- (e) of the proof, of one voter. -/
theorem cond_comes (L : Live S M Δ r T) (hs : S.Suffice) (t : Tests S Δ) {g : A} (hq : q ∈ S.voters g)
    (hr : Ev fun n => S.cond g q (sigmaConf S (r.state n).conf q)) :
    Ev fun n => S.cond g q (r.at n q).app := by
  -- the witnesses come to be in the local state
  have wit : Ev fun n => ∀ a ∈ t.atoms g q,
      (∃ d ∈ a, d ∈ Δ q ∧ ∃ m, d ∈ sigmaConf S (r.state m).conf q) → ∃ d ∈ a, d ∈ (r.at n q).app := by
    refine Ev.all (t.finite g q) fun a _ => ?_
    by_cases hex : ∃ d ∈ a, d ∈ Δ q ∧ ∃ m, d ∈ sigmaConf S (r.state m).conf q
    · obtain ⟨d, h1, h2, m, h3⟩ := hex
      obtain ⟨m', h4⟩ := delivery_comes hdue L h2 h3
      exact ⟨m', fun n hn _ => ⟨d, h1, delivery_stays L hn h2 h4⟩⟩
    · exact ⟨0, fun n _ h => absurd h hex⟩
  obtain ⟨N, h⟩ := wit.and hr
  have base : ∀ n ≥ N, (∀ r₁ g, Due (r.state n).conf q r₁ g → q ∉ S.voters g) →
      S.isLocal (r.at n q).app ∧ S.cond g q (r.at n q).app := by
    intro n hn hv
    obtain ⟨h1, h2⟩ := h n hn
    obtain ⟨D, hD, e⟩ := sigmaConf_free L.hΔ (r.inv L n) hv
    have hl : S.isLocal (sigmaConf S (r.state n).conf q) :=
      sigma_local L.wf L.hΔ hs (IsLocal := fun _ => S.isLocal)
        (fun s hs x => L.wf.local_reach s hs x) (r.reach n) q
    rw [e] at h2 hl
    refine ⟨L.wf.local_subset _ _ hl Set.subset_union_left, t.tests g q hq _ D hD hl h2 fun a ha => ?_⟩
    rintro ⟨d, h3, h4 | h4⟩
    · exact ⟨d, h3, h4⟩
    · exact h1 a ha ⟨d, h3, hD h4, n, by rw [e]; exact .inr h4⟩
  obtain ⟨u, hu, h0⟩ := no_voter_due hdue L N
  suffices H : ∀ n ≥ u, S.isLocal (r.at n q).app ∧ S.cond g q (r.at n q).app from
    ⟨u, fun n hn => (H n hn).2⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base u hu h0
  | succ n hn ih =>
    by_cases hv : ∀ r₁ g, Due (r.state (n + 1)).conf q r₁ g → q ∉ S.voters g
    · exact base _ (by omega) hv
    · push Not at hv
      obtain ⟨r₂, g₂, h3, h4⟩ := hv
      have hb := ((r.inv L (n + 1)).due h3).2.2.2.2 h4
      rcases app_step L n q with e | ⟨r₁, g₁, e, ⟨-, -, h5⟩ | ⟨h5, h6⟩⟩
      · rw [e]; exact ih
      · exact absurd hb (h5 _)
      · rw [e, L.hΔ.recipient_del g₁ q _ h6 h5, Set.sdiff_empty]
        have hD := L.hΔ.recipient_add g₁ q (r.at n q).app h6 h5
        have hl := L.hΔ.local_union ih.1 (L.wf.add_finite g₁ q _ (L.wf.local_finite _ ih.1)) hD
        exact ⟨hl, L.hΔ.keeps_union L.wf hq hl hD ih.2⟩

end

end Grassroots.IVMAT
