/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): item (b)
of the proof of Lemma (Termination): "An attempt that has its votes is decided, and then closed."
Source: EShapiro2/IVMAT, commit 48e5add, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Arrive

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag}

/-- What the lemmas of the runs assume: the contracts, the voters with their deliveries, and a run
that is correct with the agents of `T` stopped. -/
structure Live (S : Sys Ag Atom Vol A) (M : Names S) (Δ : Ag → Set Atom) (r : PRun S) (T : Set Ag) :
    Prop where
  wf : S.WF
  hΔ : S.HasDeliveries Δ
  heads : Heads S Δ
  correct : r.NearCorrect T

theorem PRun.inv (L : Live S M Δ r T) (n : ℕ) : Inv S (r.state n).conf (r.hist n) :=
  (r.facts L.wf n).1
theorem PRun.msgs (L : Live S M Δ r T) (n : ℕ) : Msgs S (r.state n).conf (r.hist n) :=
  (r.facts L.wf n).2
theorem PRun.jn (L : Live S M Δ r T) (n : ℕ) : AllJoined M (r.state n).conf := r.joined L.wf M n

/-- The attempt `r₁` was made; it is not in the record of `y`, and no agent has it to send to
`y`. -/
def Gone (r : PRun S) (n : ℕ) (y : Ag) (r₁ : Att Ag) : Prop :=
  (∃ g, (r₁, g) ∈ (r.hist n).atts) ∧ (∀ g, .recd (.att r₁ g) ∉ r.at n y) ∧
    ∀ z g, .send (.att r₁ g) y ∉ r.at n z

/-- "An attempt that left the record of an agent is not in it later". -/
theorem Gone.stays (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {y : Ag} {r₁ : Att Ag}
    (h : Gone r n y r₁) : Gone r m y r₁ := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨⟨g, h1⟩, h2, h3⟩ := ih
    have I := r.inv L m
    have new : ∀ x l D N, Fires S x (r.at m x) l D N → (∀ g', .recd (.att r₁ g') ∉ N) ∧
        ∀ g' z, .send (.att r₁ g') z ∉ N := by
      intro x l D N hf
      cases hf <;> simp
      case attempt g₀ k₀ a₀ hp _ _ _ _ =>
        have : r₁ ≠ ⟨x, k₀, a₀ + 1⟩ := by
          rintro rfl
          have := (I.atts_prop _ _ _ _ h1 hp).1
          simp only at this
          omega
        grind
    refine ⟨⟨g, (r.hist_mono (Nat.le_succ m)).1 h1⟩, ?_, ?_⟩
    · intro g' hh
      rcases r.gained (h2 g') hh id with ⟨μ, z, _, e, h5⟩ | ⟨l, D, N, _, hf, h5⟩
      · simp only [PAtom.recd.injEq] at e; subst e; exact h3 z g' h5
      · exact (new _ _ _ _ hf).1 g' h5
    · intro z g' hh
      rcases r.gained (h3 z g') hh id with ⟨μ, z, _, e, h5⟩ | ⟨l, D, N, _, hf, h5⟩
      · exact absurd e (by simp)
      · exact (new _ _ _ _ hf).2 g' y h5

/-- After its Close by `y` the attempt is gone from `y`. -/
theorem gone_of_close (L : Live S M Δ r T) {n : ℕ} {y : Ag} {r₁ : Att Ag} {l : Rule Ag Vol A}
    (hl : r.label n = some (.loc y l)) (hc : l.cls y = some (.close y r₁)) {g : A}
    (hat : (r₁, g) ∈ (r.hist n).atts) (hv : y ∈ S.voters g) :
    Gone r (n + 1) y r₁ := by
  obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
  have I := r.inv L n
  have K := r.msgs L n
  have e1 := fun g' h => I.atts_fun r₁ g' g h hat
  have key : (∀ g', .recd (.att r₁ g') ∈ r.at n y → .recd (.att r₁ g') ∈ D) ∧
      (∀ z g', .send (.att r₁ g') y ∉ r.at n z) ∧ (∀ g', .recd (.att r₁ g') ∉ N) ∧
      ∀ z g', .send (.att r₁ g') z ∉ N := by
    cases l <;> simp [Rule.cls] at hc
    case closeCommit r₂ g₂ =>
      subst hc
      cases hf with
      | closeVoter _ _ _ h1 =>
        have h2 := fun g' h => e1 g' (I.rec_att y r₂ g' h).1
        have h3 := h2 _ h1
        refine ⟨fun g' h => by simp [h2 g' h, h3], fun z g' h => ?_, by simp, by simp⟩
        have := (K.send_att _ _ _ _ h).2.1
        have h4 := e1 g' (I.send_att _ _ _ _ h).1
        subst h4; subst h3; exact this h1
      | closeRecipient h1 h2 h3 =>
        have := e1 _ (I.commit_rec _ _ _ h3).1
        subst this; exact absurd hv h2
    case closeAbort r₂ =>
      subst hc
      cases hf with
      | closeAbort _ _ _ h1 =>
        have h2 := fun g' h => e1 g' (I.rec_att y r₂ g' h).1
        have h3 := h2 _ h1
        refine ⟨fun g' h => by simp [h2 g' h, h3], fun z g' h => ?_, by simp, by simp⟩
        have := (K.send_att _ _ _ _ h).2.1
        have h4 := e1 g' (I.send_att _ _ _ _ h).1
        subst h4; subst h3; exact this h1
      | closeAbortFree _ _ _ h1 =>
        have h2 := fun g' h => e1 g' (I.rec_att y r₂ g' h).1
        have h3 := h2 _ h1
        refine ⟨fun g' h => by simp [h2 g' h, h3], fun z g' h => ?_, by simp, by simp⟩
        have := (K.send_att _ _ _ _ h).2.1
        have h4 := e1 g' (I.send_att _ _ _ _ h).1
        subst h4; subst h3; exact this h1
      | closeAbortVoted _ _ h1 =>
        exact ⟨fun g' h => absurd h (K.voted_att _ _ _ h1),
          fun z g' h => (K.send_att _ _ _ _ h).2.2 h1, by simp, by simp⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  refine ⟨⟨g, (r.hist_mono (Nat.le_succ n)).1 hat⟩, ?_, ?_⟩
  · intro g' h
    rw [PRun.at, he, mem_upd] at h
    have := k1 g'; have := k3 g'; grind
  · intro z g' h
    rw [PRun.at, he, mem_upd] at h
    have := k2 z g'; have := k4 y g'; grind

theorem cls_close {l : PLabel Ag Vol A} {y : Ag} {r₁ : Att Ag}
    (h : l.cls S = some (.close y r₁)) : ∃ l', l = .loc y l' ∧ l'.cls y = some (.close y r₁) := by
  cases l <;> simp [PLabel.cls] at h
  case loc x l => cases l <;> simp [Rule.cls] at h <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, rfl, rfl⟩

/-- A voter that has the transaction of an attempt closes it. -/
theorem commit_closed (L : Live S M Δ r T) {n : ℕ} {y : Ag} {r₁ : Att Ag} {g : A}
    (hy : y ∉ T) (hv : y ∈ S.parts g) (h : .recd (.commit r₁ g) ∈ r.at n y) :
    ∃ m ≥ n, ∃ g', r.label m = some (.loc y (.closeCommit r₁ g')) := by
  obtain ⟨m, hm, hP, l, hl, hc⟩ := L.correct.leads (.close y r₁)
    (fun m => .recd (.commit r₁ g) ∈ r.at m y) h
    (by
      intro m hm hP hno
      by_contra hn
      rcases r.lost hP hn with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, hf, hD⟩
      · exact absurd he (by simp)
      · refine hno _ hl ?_
        cases hf <;> simp at hD <;> simp [PLabel.cls, Rule.cls, *]
        case clear h1 _ _ => subst hD; simp at h1)
    (by
      intro m hm hP
      have I := r.inv L m
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := I.commit_rec _ _ _ hP
      by_cases hv : y ∈ S.voters g
      · have hb := h5 hv
        obtain ⟨g', h6, h7⟩ := I.busy_rec _ _ hb
        have e := I.atts_fun _ _ _ (I.rec_att _ _ _ h6).1 h1
        subst e
        exact r.enabled_loc (l := .closeCommit r₁ g') hy ((r.jn L m) _ _ hP).1
          (.closeVoter hv h4 hP h6 (h7 h4) hb (r.heads L.wf L.hΔ L.heads m _ _ _ hb h6)) rfl
      · exact r.enabled_loc (l := .closeCommit r₁ g) hy ((r.jn L m) _ _ hP).1
          (.closeRecipient h3 hv hP) rfl)
  obtain ⟨l', rfl, hc'⟩ := cls_close hc
  refine ⟨m, hm, ?_⟩
  cases l' <;> simp [Rule.cls] at hc'
  case closeCommit r₂ g' => subst hc'; exact ⟨g', hl⟩
  case closeAbort r₂ =>
    subst hc'
    obtain ⟨D, N, hf, -⟩ := r.at_loc hl
    have I := r.inv L m
    exfalso
    refine I.dec_once r₂ (I.commit_rec _ _ _ hP).2.1 ?_
    cases hf with
    | closeAbort _ _ h1 => exact I.abort_rec _ _ h1
    | closeAbortFree _ _ h1 => exact I.abort_rec _ _ h1
    | closeAbortVoted _ h1 => exact I.abort_rec _ _ h1

/-- A voter that has the abort of an attempt closes it, once it has the attempt or its vote. -/
theorem abort_closed (L : Live S M Δ r T) {n : ℕ} {y : Ag} {r₁ : Att Ag} {g : A}
    (hy : y ∉ T) (hv : y ∈ S.voters g) (hne : y ≠ r₁.by_) (hat : (r₁, g) ∈ (r.hist n).atts)
    (h : .recd (.abort r₁) ∈ r.at n y) (h' : .recd (.att r₁ g) ∈ r.at n y ∨ .voted r₁ ∈ r.at n y) :
    ∃ m ≥ n, Gone r m y r₁ := by
  obtain ⟨m, hm, hP, l, hl, hc⟩ := L.correct.leads (.close y r₁)
    (fun m => .recd (.abort r₁) ∈ r.at m y ∧
      (.recd (.att r₁ g) ∈ r.at m y ∨ .voted r₁ ∈ r.at m y)) ⟨h, h'⟩
    (by
      rintro m hm ⟨hP, hQ⟩ hno
      have I := r.inv L m
      constructor
      · by_contra hn
        rcases r.lost hP hn with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, hf, hD⟩
        · exact absurd he (by simp)
        · refine hno _ hl ?_
          cases hf <;> simp at hD <;> simp [PLabel.cls, Rule.cls, *]
          case clear h1 _ _ => subst hD; simp at h1
      · by_contra hn
        push Not at hn
        rcases hQ with hQ | hQ
        · rcases r.lost hQ hn.1 with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, -⟩
          · exact absurd he (by simp)
          · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
            have hn' := hn
            simp only [PRun.at, he, mem_upd] at hn'
            have hnc := hno _ hl
            cases hf <;> simp at hn' <;> simp [PLabel.cls, Rule.cls] at hnc <;> grind
        · rcases r.lost hQ hn.2 with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, hf, hD⟩
          · exact absurd he (by simp)
          · refine hno _ hl ?_
            cases hf <;> simp at hD <;> simp [PLabel.cls, Rule.cls, *])
    (by
      rintro m hm ⟨hP, hQ⟩
      have I := r.inv L m
      have hj := ((r.jn L m) _ _ hP).1
      rcases hQ with hQ | hQ
      · by_cases hb : .busy r₁ ∈ r.at m y
        · obtain ⟨g', h6, h7⟩ := I.busy_rec _ _ hb
          have e := I.atts_fun _ _ _ (I.rec_att _ _ _ h6).1 (I.rec_att _ _ _ hQ).1
          subst e
          exact r.enabled_loc (l := .closeAbort r₁) hy hj (.closeAbort hv hne hP h6 (h7 hne) hb) rfl
        · exact r.enabled_loc (l := .closeAbort r₁) hy hj (.closeAbortFree hv hne hP hQ hb) rfl
      · exact r.enabled_loc (l := .closeAbort r₁) hy hj (.closeAbortVoted hne hP hQ) rfl)
  obtain ⟨l', rfl, hc'⟩ := cls_close hc
  exact ⟨m + 1, by omega, gone_of_close L hl hc' ((r.hist_mono hm).1 hat) hv⟩

/-- "So an attempt that is decided leaves the record of each agent that is not in `S`". -/
theorem decided_gone (L : Live S M Δ r T) {n : ℕ} {y : Ag} {r₁ : Att Ag} {g : A}
    (hat : (r₁, g) ∈ (r.hist n).atts) (hd : r₁ ∈ (r.hist n).com ∨ r₁ ∈ (r.hist n).abt)
    (hv : y ∈ S.voters g) (hp : r₁.by_ ∉ T) (hy : y ∉ T) : ∃ m ≥ n, Gone r m y r₁ := by
  have I := r.inv L n
  have K := r.msgs L n
  by_cases hne : y = r₁.by_
  · -- the proposer has removed it
    refine ⟨n, le_rfl, ⟨g, hat⟩, fun g' h => ?_, fun z g' h => ?_⟩
    · have := (I.rec_att _ _ _ h).2.2 hne
      exact hd.elim this.1 this.2
    · exact (I.send_att _ _ _ _ h).2.2 hne
  have gone_of : (.recd (.att r₁ g) ∉ r.at n y ∧ .send (.att r₁ g) y ∉ r.at n r₁.by_) →
      Gone r n y r₁ := by
    rintro ⟨h1, h2⟩
    refine ⟨⟨g, hat⟩, fun g' h => ?_, fun z g' h => ?_⟩
    · have e := I.atts_fun _ _ _ (I.rec_att _ _ _ h).1 hat
      subst e; exact h1 h
    · have e := I.atts_fun _ _ _ (I.send_att _ _ _ _ h).1 hat
      subst e
      rw [(K.send_att _ _ _ _ h).1] at h; exact h2 h
  rcases hd with hd | hd
  · have closed : ∀ m ≥ n, .recd (.commit r₁ g) ∈ r.at m y → ∃ m ≥ n, Gone r m y r₁ := by
      intro m hm h
      obtain ⟨m', hm', g', hl⟩ := commit_closed L hy (L.wf.voters_parts _ hv) h
      exact ⟨m' + 1, by omega, gone_of_close L hl rfl ((r.hist_mono (by omega)).1 hat) hv⟩
    rcases K.committed _ _ _ hat hd hv hne with h | h | h
    · exact closed n le_rfl h
    · obtain ⟨m, hm, h⟩ := L.correct.arrives L.wf M h hp hy
      exact closed m hm h
    · exact ⟨n, le_rfl, gone_of h⟩
  · have closed : ∀ m ≥ n, .recd (.abort r₁) ∈ r.at m y → ∃ m ≥ n, Gone r m y r₁ := by
      intro m hm h
      have hat' := (r.hist_mono hm).1 hat
      have I' := r.inv L m
      have K' := r.msgs L m
      by_cases h1 : .recd (.att r₁ g) ∈ r.at m y ∨ .voted r₁ ∈ r.at m y
      · obtain ⟨m', hm', h2⟩ := abort_closed L hy hv hne hat' h h1
        exact ⟨m', by omega, h2⟩
      push Not at h1
      by_cases h2 : .send (.att r₁ g) y ∈ r.at m r₁.by_
      · obtain ⟨m', hm', h3⟩ := L.correct.arrives L.wf M h2 hp hy
        rcases r.stays_or_lost h m' hm' with h4 | ⟨j, h4, h5, h6, h7⟩
        · obtain ⟨m'', hm'', h8⟩ := abort_closed L hy hv hne ((r.hist_mono hm').1 hat') h4 (.inl h3)
          exact ⟨m'', by omega, h8⟩
        · rcases r.lost h6 h7 with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, hf, hD⟩
          · exact absurd he (by simp)
          · refine ⟨j + 1, by omega, gone_of_close L hl ?_ ((r.hist_mono h4).1 hat') hv⟩
            cases hf <;> simp at hD <;> simp [Rule.cls, *]
            case clear h1 _ _ => subst hD; simp at h1
      · refine ⟨m, hm, ⟨g, hat'⟩, fun g' h => ?_, fun z g' h => ?_⟩
        · have e := I'.atts_fun _ _ _ (I'.rec_att _ _ _ h).1 hat'
          subst e; exact h1.1 h
        · have e := I'.atts_fun _ _ _ (I'.send_att _ _ _ _ h).1 hat'
          subst e
          rw [(K'.send_att _ _ _ _ h).1] at h; exact h2 h
    rcases K.aborted _ _ _ hat hd hv hne with h | h | h
    · exact closed n le_rfl h
    · obtain ⟨m, hm, h⟩ := L.correct.arrives L.wf M h hp hy
      exact closed m hm h
    · exact ⟨n, le_rfl, gone_of h⟩

/-- The votes on an attempt that its proposer decides by. -/
def HasVotes (r : PRun S) (n : ℕ) (r₁ : Att Ag) (g : A) : Prop :=
  (∀ y ∈ S.voters g, y ≠ r₁.by_ → .recd (.yes r₁ g y) ∈ r.at n r₁.by_) ∨
  (∃ y, .recd (.no r₁ g y) ∈ r.at n r₁.by_) ∨ (∃ y, .recd (.unwilling r₁ y) ∈ r.at n r₁.by_) ∨
  ∃ y, .recd (.wound r₁ y) ∈ r.at n r₁.by_

/-- "Let the record of `p` have also the vote yes on `e` of each other voter, or a vote no, a vote
unwilling or a wound on `e`. … So the liveness class of Decide of `e` is enabled until Decide of
`e` is taken, and it is taken." -/
theorem decided (L : Live S M Δ r T) {n : ℕ} {r₁ : Att Ag} {g : A}
    (hat : (r₁, g) ∈ (r.hist n).atts) (hp : r₁.by_ ∉ T) (h : HasVotes r n r₁ g) :
    ∃ m ≥ n, r₁ ∈ (r.hist m).com ∨ r₁ ∈ (r.hist m).abt := by
  by_contra hno
  push Not at hno
  have und : ∀ m ≥ n, .recd (.att r₁ g) ∈ r.at m r₁.by_ ∧ .busy r₁ ∈ r.at m r₁.by_ ∧
      .prop r₁.num r₁.try_ g ∈ r.at m r₁.by_ := fun m hm =>
    (r.msgs L m).undecided _ _ ((r.hist_mono hm).1 hat) (hno m hm).1 (hno m hm).2
  obtain ⟨m, hm, hP, l, hl, hc⟩ := L.correct.leads (.decide r₁.by_ r₁)
    (fun m => HasVotes r m r₁ g) h
    (by
      intro m hm hP hnc
      have keep : ∀ μ, ((∃ y, μ = .yes r₁ g y) ∨ (∃ y, μ = .no r₁ g y) ∨ (∃ y, μ = .unwilling r₁ y) ∨
          ∃ y, μ = .wound r₁ y) → .recd μ ∈ r.at m r₁.by_ → .recd μ ∈ r.at (m + 1) r₁.by_ := by
        intro μ hμ h1
        by_contra hn
        rcases r.lost h1 hn with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, hf, hD⟩
        · exact absurd he (by simp)
        · have hnc' := hnc _ hl
          have := (und m hm).1
          cases hf <;> simp at hD <;> simp [PLabel.cls, Rule.cls] at hnc' <;> grind
      rcases hP with h1 | ⟨y, h1⟩ | ⟨y, h1⟩ | ⟨y, h1⟩
      · exact .inl fun y hy hne => keep _ (.inl ⟨y, rfl⟩) (h1 y hy hne)
      · exact .inr (.inl ⟨y, keep _ (.inr (.inl ⟨y, rfl⟩)) h1⟩)
      · exact .inr (.inr (.inl ⟨y, keep _ (.inr (.inr (.inl ⟨y, rfl⟩))) h1⟩))
      · exact .inr (.inr (.inr ⟨y, keep _ (.inr (.inr (.inr ⟨y, rfl⟩))) h1⟩)))
    (by
      intro m hm hP
      obtain ⟨h1, h2, h3⟩ := und m hm
      have hj := ((r.jn L m) _ _ h1).1
      by_cases hn : ∃ y, .recd (.no r₁ g y) ∈ r.at m r₁.by_
      · obtain ⟨y, hn⟩ := hn
        exact r.enabled_loc (l := .abort r₁ g) hp hj (.abortNo rfl h1 h2 h3 hn) rfl
      by_cases hu : ∃ y, .recd (.unwilling r₁ y) ∈ r.at m r₁.by_
      · obtain ⟨y, hu⟩ := hu
        exact r.enabled_loc (l := .abort r₁ g) hp hj (.abortUnwilling rfl h1 h2 h3 hu) rfl
      by_cases hy : ∀ y ∈ S.voters g, y ≠ r₁.by_ → .recd (.yes r₁ g y) ∈ r.at m r₁.by_
      · by_cases hw : r₁.by_ ∈ S.guards g ∧ .willing (S.vol g) ∉ r.at m r₁.by_
        · exact r.enabled_loc (l := .abort r₁ g) hp hj
            (.abortWithdrawal rfl hw.1 h1 h2 h3 hw.2) rfl
        · exact r.enabled_loc (l := .commit r₁ g) hp hj (.commit rfl h1 h2 h3
            (fun hg => by_contra fun h => hw ⟨hg, h⟩) hy
            (r.heads L.wf L.hΔ L.heads m _ _ _ h2 h1)) rfl
      · rcases hP with h4 | h4 | h4 | ⟨y, h4⟩
        · exact absurd h4 hy
        · exact absurd h4 hn
        · exact absurd h4 hu
        · push Not at hy hn hu
          obtain ⟨z, h5, h6, h7⟩ := hy
          exact r.enabled_loc (l := .abort r₁ g) hp hj
            (.abortWound rfl h1 h2 h4 h5 h6 h7 hn hu) rfl)
  have h1 := hno (m + 1) (by omega)
  simp only [PRun.hist, hl] at h1
  cases l <;> simp [PLabel.cls] at hc
  case loc x l =>
    cases l <;> simp [Rule.cls] at hc <;> obtain ⟨rfl, rfl⟩ := hc <;> simp [Hist.after] at h1

end Grassroots.IVMAT
