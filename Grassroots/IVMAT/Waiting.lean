/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): item (c) of the proof of
Lemma (Termination).
Source: EShapiro2/IVMAT, commit faf0462, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Decided

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag}

/-- The attempt has no end: it was made, and it is open in each later state. -/
structure Endless (r : PRun S) (n : ℕ) (e : Att Ag) (g : A) : Prop where
  atts : ∀ m ≥ n, (e, g) ∈ (r.hist m).atts
  dec : ∀ m ≥ n, ¬ r.Dec m e

/-- A transition by which an agent clears an attempt decides it, or cancels it. -/
theorem PRun.dec_clears {m : ℕ} {x : Ag} {l : Rule Ag Vol A} {e : Att Ag} (hl : r.label m = some (.loc x l))
    (hs : ∃ y, .sent e y ∈ r.at m e.by_) (hx : e.by_ = x)
    (hc : (∃ g, l = .commit e g ∨ l = .abort e g) ∨ ∃ g, l = .cancel e.num g ∨ l = .giveUp e.num g) : r.Dec (m + 1) e := by
  subst hx
  rcases hc with ⟨g, rfl | rfl⟩ | ⟨g, rfl | rfl⟩ <;> simp [PRun.Dec, PRun.hist, hl, Hist.after, Hist.next]
  · exact .inr (.inr hs)
  · exact .inr (.inr hs)

theorem Endless.mono {n m : ℕ} {e : Att Ag} {g : A} (h : Endless r n e g) (hm : n ≤ m) : Endless r m e g :=
  ⟨fun k hk => h.atts k (by omega), fun k hk => h.dec k (by omega)⟩

theorem Endless.opened (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (h : Endless r n e g) {m : ℕ} (hm : n ≤ m) :
    .asked e.num e.try_ g ∈ r.at m e.by_ ∧ ∃ y, .sent e y ∈ r.at m e.by_ := by
  have h1 := h.dec m hm
  unfold PRun.Dec at h1
  push Not at h1
  exact (r.msgs L m).opened e g (h.atts m hm) h1.1 h1.2

theorem Endless.sent_stays (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (h : Endless r n e g) {y : Ag} {m m' : ℕ}
    (hm : n ≤ m) (hm' : m ≤ m') (hs : .sent e y ∈ r.at m e.by_) : .sent e y ∈ r.at m' e.by_ := by
  induction m', hm' using Nat.le_induction with
  | base => exact hs
  | succ m' hm' ih =>
    by_contra hn
    rcases r.lost ih hn with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, hf, hD⟩
    · exact absurd he (by simp)
    · refine h.dec (m' + 1) (by omega) ?_
      have h1 := (h.opened L (m := m') (by omega)).2
      cases hf <;> simp [clears] at hD <;>
        (have h2 := congrArg Att.num hD; simp only at h2; refine r.dec_clears hl h1 rfl ?_; first | (simp [← hD]; done) | (simp [← h2]; done))

/-- The proposer sent the attempt to some voters, and to no next voter. -/
theorem Endless.isAt (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (h : Endless r n e g) {m : ℕ} (hm : n ≤ m) :
    ∃ y, IsAt S g (r.at m e.by_) e y := by
  obtain ⟨h1, y, hy⟩ := h.opened L hm
  have I := r.inv L m
  have hv : ∀ z, .sent e z ∈ r.at m e.by_ → z ∈ S.voters g := by
    intro z hz
    obtain ⟨-, ⟨g', -, h3, h4⟩, -⟩ := I.sent_ok _ _ _ hz
    rw [← I.atts_fun _ _ _ h3 (h.atts m hm)]; exact h4
  have hf : ({z | .sent e z ∈ r.at m e.by_} : Set Ag).Finite := (L.wf.voters_finite g).subset hv
  obtain ⟨u, hu, hmax⟩ := Set.exists_max_image _ id hf ⟨y, hy⟩
  exact ⟨u, hv u hu, hu, fun z hz hs => absurd (hmax z hs) (not_le.2 hz.2.1)⟩

/-- "Let `x'` be the last voter to which `p'` sends `e'`." -/
theorem Endless.last (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (h : Endless r n e g) :
    ∃ y ∈ S.voters g, ∃ N ≥ n, ∀ m ≥ N, .sent e y ∈ r.at m e.by_ ∧ ∀ z, .sent e z ∈ r.at m e.by_ → z ≤ y := by
  have hf : ({z | z ∈ S.voters g ∧ ∃ m ≥ n, .sent e z ∈ r.at m e.by_} : Set Ag).Finite :=
    (L.wf.voters_finite g).subset fun _ h => h.1
  obtain ⟨y₀, h0⟩ := h.isAt L le_rfl
  obtain ⟨y, ⟨hy, N, hN, hs⟩, hmax⟩ := Set.exists_max_image _ id hf ⟨y₀, h0.1, n, le_rfl, h0.2.1⟩
  refine ⟨y, hy, N, hN, fun m hm => ⟨h.sent_stays L hN hm hs, fun z hz => hmax z ⟨?_, m, by omega, hz⟩⟩⟩
  obtain ⟨-, ⟨g', -, h3, h4⟩, -⟩ := (r.inv L m).sent_ok _ _ _ hz
  rw [← (r.inv L m).atts_fun _ _ _ h3 (h.atts m (by omega))]; exact h4

/-- A transition of the liveness class of the request of an attempt that does not end is the vote of the proposer on the
attempt, or sends the attempt to the next voter. -/
theorem Endless.request (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (h : Endless r n e g) {m : ℕ} (hm : n ≤ m)
    {l : PLabel Ag Vol A} (hl : r.label m = some l) (hc : l.cls S = some (.request e.by_ e.num g)) :
    (∃ b, .busy e g b ∈ r.at (m + 1) e.by_) ∧ (∃ k, .line e g k ∈ r.at m e.by_) ∧
        .busy e g (bindOf S g e.by_ e) ∉ r.at m e.by_ ∨
      ∃ y z, NextVoter S g y z ∧ .recd (.yes e y) ∈ r.at m e.by_ ∧ .sent e z ∉ r.at m e.by_ ∧
        .sent e z ∈ r.at (m + 1) e.by_ := by
  obtain ⟨h1, h2⟩ := h.opened L hm
  have I := r.inv L m
  have hnd := h.dec m hm
  have hnd' := h.dec (m + 1) (by omega)
  have same : ∀ a g', .asked e.num a g' ∈ r.at m e.by_ → e.try_ = a := fun a g' h3 => (I.asked_unique _ _ _ _ _ _ h1 h3).1
  obtain ⟨p, k, a⟩ := e
  simp only at *
  cases l <;> simp [PLabel.cls] at hc
  case loc x l =>
    cases l <;> simp only [Rule.cls] at hc <;> (try split at hc) <;> simp at hc
    case voteYes.isTrue e' g' hx =>
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
      left
      cases hf with
      | voteYes h3 h4 h5 h6 h7 =>
        have h8 := (I.line_ok _ _ _ _ h4).2.2.1 hx.symm
        have h9 := I.key _ _ _ _ _ _ h1 (.inl h8) rfl
        rw [h9] at h4 h6
        refine ⟨⟨bindOf S g' x ⟨x, e'.num, a⟩, ?_⟩, ⟨_, h4⟩, h6⟩
        rw [PRun.at, he, mem_upd]
        refine .inl ⟨rfl, .inr (.inl ?_)⟩
        rw [h9]
    all_goals
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
    case cancel => exact (hnd' (by simp [PRun.Dec, PRun.hist, hl, Hist.after, Hist.next]; exact .inr (.inr h2))).elim
    case commit =>
      cases hf with
      | commit h3 =>
        obtain rfl := same _ _ h3
        exact (hnd' (by simp [PRun.Dec, PRun.hist, hl, Hist.after, Hist.next])).elim
    case abort =>
      cases hf with
      | abort h3 =>
        obtain rfl := same _ _ h3
        exact (hnd' (by simp [PRun.Dec, PRun.hist, hl, Hist.after, Hist.next])).elim
    case attempt =>
      have h5 := I.atts_pos _ _ (h.atts m hm)
      cases hf with
      | attempt h3 => exact absurd (same _ _ h3) (by simp only at h5; omega)
      | attemptNext h3 _ _ h4 =>
        obtain rfl := same _ _ h3
        exact (hnd (.inr (I.waits_ok _ _ _ h4).2.2)).elim
      | @attemptOn _ _ _ y z h3 _ _ _ h6 h7 h8 =>
        obtain rfl := same _ _ h3
        refine .inr ⟨y, z, h7, h6, h8, ?_⟩
        rw [PRun.at, he, mem_upd]
        exact .inl ⟨rfl, .inr (.inl rfl)⟩

/-- A proposer that is not ready may cancel the request of an attempt that does not end. -/
theorem Endless.cancel (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (h : Endless r n e g) {m : ℕ} (hm : n ≤ m)
    (hp : e.by_ ∉ T) (hr : ¬ IsReady S g e.by_ (r.at m e.by_)) :
    EnabledApart S T (.request e.by_ e.num g) (r.state m) := by
  obtain ⟨h1, h2⟩ := h.opened L hm
  obtain ⟨y, hy⟩ := h.isAt L hm
  exact r.enabled_loc (l := .cancel e.num g) hp ((r.jn L m) _ _ h1).1 (.cancelAt h1 hr hy) rfl rfl

/-- "The voter `x'` of its proof is not in `S`, by item 2 of Definition (Correct with Stopped Agents)."  The voter is the
last to which the proposer sends the attempt. -/
theorem Endless.last_apart (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (h : Endless r n e g) (hp : e.by_ ∉ T)
    {y : Ag} {N : ℕ} (hN : n ≤ N) (hs : ∀ m ≥ N, .sent e y ∈ r.at m e.by_ ∧ ∀ z, .sent e z ∈ r.at m e.by_ → z ≤ y) :
    y ∉ T := by
  intro hT
  obtain ⟨m, hm, h3⟩ := L.correct.ends e hp N y hT (hs N le_rfl).1 (by
    intro m z hz
    rcases le_total N m with h1 | h1
    · exact (hs m h1).2 z hz
    obtain ⟨-, ⟨g', -, h2, -⟩, -⟩ := (r.inv L m).sent_ok _ _ _ hz
    obtain rfl := (r.inv L N).atts_fun _ _ _ ((r.hist_mono h1).1 h2) (h.atts N hN)
    have E : Endless r m e g' := by
      refine ⟨fun k hk => (r.hist_mono hk).1 h2, fun k hk hd => ?_⟩
      rcases le_total n k with h4 | h4
      · exact h.dec k h4 hd
      · exact h.dec n le_rfl (hd.mono h4)
    exact (hs N le_rfl).2 z (E.sent_stays L le_rfl h1 hz))
  exact h3 y (hs m hm).1

/-- "(c) Let `e'` not end.  Then `e'` is in line at a voter that does not vote on it, in every state of a suffix of `r`."  The voter is the last
to which the proposer sends the attempt. -/
theorem Endless.waits (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (h : Endless r n e g) (hp : e.by_ ∉ T) :
    ∃ y ∈ S.voters g, y ∉ T ∧ ∃ N ≥ n, ∀ m ≥ N, (∃ k, .line e g k ∈ r.at m y) ∧ (∀ b, .busy e g b ∉ r.at m y) ∧
      ∀ z, .sent e z ∈ r.at m e.by_ → z ≤ y := by
  obtain ⟨y, hy, N, hN, hs⟩ := h.last L
  have hyT := h.last_apart L hp hN hs
  by_contra hno
  have V : ∀ m ≥ N, .send (.att e g) y ∈ r.at m e.by_ ∨ .recd (.att e g) ∈ r.at m y ∨
      ((∃ k, .line e g k ∈ r.at m y) ∧ ∀ b, .busy e g b ∉ r.at m y) ∨
      (.recd (.yes e y) ∈ r.at m e.by_ ∨ .send (.yes e y) e.by_ ∈ r.at m y) ∨
      .recd (.no e y) ∈ r.at m e.by_ ∨ .send (.no e y) e.by_ ∈ r.at m y := fun m hm =>
    (r.msgs L m).votes _ _ _ _ (hs m hm).1 (h.atts m (by omega))
  -- `x'` votes
  obtain ⟨m₁, hm₁, v₁⟩ : ∃ m ≥ N, (.recd (.yes e y) ∈ r.at m e.by_ ∨ .send (.yes e y) e.by_ ∈ r.at m y) ∨
      .recd (.no e y) ∈ r.at m e.by_ ∨ .send (.no e y) e.by_ ∈ r.at m y := by
    by_contra hnv
    push Not at hnv
    obtain ⟨m₁, hm₁, h1⟩ : ∃ m ≥ N, .recd (.att e g) ∈ r.at m y ∨ ∃ k, .line e g k ∈ r.at m y := by
      rcases V N le_rfl with h1 | h1 | ⟨h1, -⟩ | h1 | h1
      · obtain ⟨m, hm, h1⟩ := L.correct.arrives L.wf M h1 hp hyT
        exact ⟨m, hm, .inl h1⟩
      · exact ⟨N, le_rfl, .inl h1⟩
      · exact ⟨N, le_rfl, .inr h1⟩
      · exact absurd h1 (by have := hnv N le_rfl; tauto)
      · exact absurd h1 (by have := hnv N le_rfl; tauto)
    obtain ⟨m₂, hm₂, k, h2⟩ : ∃ m ≥ m₁, ∃ k, .line e g k ∈ r.at m y := by
      rcases h1 with h1 | h1
      swap
      · exact ⟨m₁, le_rfl, h1⟩
      by_contra hnl
      push Not at hnl
      obtain ⟨m, hm, hP, l, hl, hc⟩ := L.correct.leads (.lineUp y e) (fun m => .recd (.att e g) ∈ r.at m y) h1
        (by
          intro m hm hP hnc
          by_contra hn
          have h2 := fun k => hnl (m + 1) (by omega) k
          rcases V (m + 1) (by omega) with h1 | h1 | ⟨⟨k, h1⟩, -⟩ | h1 | h1
          · by_cases h3 : .send (.att e g) y ∈ r.at m e.by_
            · exact ((r.msgs L m).send_once _ _ _ _ h3).2.1 _ hP
            · rcases r.gained h3 h1 id with ⟨μ, z, _, e, h5⟩ | ⟨l, D, N', hl, hf, h5⟩
              · exact absurd e (by simp)
              · rcases r.lost hP hn with ⟨μ', y', hl', he⟩ | ⟨l', D', N'', hl', hf', hD⟩
                · exact absurd he (by simp)
                · rw [hl] at hl'
                  simp only [Option.some.injEq, PLabel.loc.injEq] at hl'
                  obtain ⟨h6, rfl⟩ := hl'
                  exact ((r.inv L (m + 1)).att_send _ _ _ _ h1).2.2 h6.symm
          · exact hn h1
          · exact h2 k h1
          · exact absurd h1 (by have := hnv (m + 1) (by omega); tauto)
          · exact absurd h1 (by have := hnv (m + 1) (by omega); tauto))
        (by
          intro m hm hP
          have hj := ((r.jn L m) _ _ hP).1
          by_cases ht : ∃ t, .tick t ∈ r.at m y
          · obtain ⟨t, ht⟩ := ht
            exact r.enabled_loc (l := .lineUp e) hyT hj (.lineUp hy hP (.inl ht)) rfl rfl
          · push Not at ht
            exact r.enabled_loc (l := .lineUp e) hyT hj (.lineUp hy hP (.inr ⟨rfl, ht⟩)) rfl rfl)
      cases l <;> simp [PLabel.cls] at hc
      case loc x l =>
        cases l <;> simp only [Rule.cls] at hc <;> (try split at hc) <;> simp at hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
        cases hf with
        | @lineUp g' _ t h3 h4 =>
          obtain rfl := (r.inv L m).atts_fun _ _ _ ((r.inv L m).att_rec _ _ _ h4).1 (h.atts m (by omega))
          refine hnl (m + 1) (by omega) t ?_
          rw [PRun.at, he, mem_upd]
          exact .inl ⟨rfl, .inr (.inl rfl)⟩
    have hl : ∀ m ≥ m₂, .line e g k ∈ r.at m y := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact h2
      | succ m hm ih =>
        by_contra hn
        have I := r.inv L m
        have hnd := h.dec m (by omega)
        have hnd' := h.dec (m + 1) (by omega)
        have hnv' := hnv (m + 1) (by omega)
        have hsn := (h.opened L (m := m) (by omega)).2
        unfold PRun.Dec at hnd
        push Not at hnd
        rcases r.lost ih hn with ⟨μ', y', hl, he⟩ | ⟨l, D, N', hl, hf, hD⟩
        · exact absurd he (by simp)
        obtain ⟨D', N'', hf', he, -⟩ := r.at_loc hl
        cases hf <;> simp [clears] at hD
        case voteNo h3 h4 _ _ _ =>
          refine hnv'.2.2 ?_
          rw [PRun.at, he, mem_upd]
          refine .inl ⟨rfl, .inr ?_⟩
          cases hf' with
          | voteNo => rw [hD.1]; simp
        case closeVoter h3 _ _ _ => exact hnd.1 (by rw [hD.1]; exact (I.commit_rec _ _ _ h3).2.1)
        case closeAbort h3 _ => exact hnd.2 (by rw [hD]; exact I.abort_rec _ _ h3)
        all_goals
          have h2 := congrArg Att.num hD
          have h3 := congrArg Att.by_ hD
          simp only at h2 h3
          exact hnd' (r.dec_clears hl hsn h3 (by first | (simp [← hD]; done) | (simp [← h2]; done)))
    refine hno ⟨y, hy, hyT, m₂, by omega, fun m hm => ⟨⟨k, hl m hm⟩, ?_, (hs m (by omega)).2⟩⟩
    have hnv' := hnv m (by omega)
    rcases V m (by omega) with h1 | h1 | ⟨-, h1⟩ | h1 | h1
    · exact absurd (hl m hm) (((r.msgs L m).send_once _ _ _ _ h1).2.2.1 _ _)
    · exact absurd (hl m hm) (((r.msgs L m).att_once _ _ _ h1).1 _ _)
    · exact h1
    · exact absurd h1 (by tauto)
    · exact absurd h1 (by tauto)
  -- "The vote reaches `p'`, by (a)."
  obtain ⟨m₂, hm₂, v₂⟩ : ∃ m ≥ m₁, .recd (.yes e y) ∈ r.at m e.by_ ∨ .recd (.no e y) ∈ r.at m e.by_ := by
    rcases v₁ with (h1 | h1) | h1 | h1
    · exact ⟨m₁, le_rfl, .inl h1⟩
    · obtain ⟨m, hm, h1⟩ := L.correct.arrives L.wf M h1 hyT hp
      exact ⟨m, hm, .inl h1⟩
    · exact ⟨m₁, le_rfl, .inr h1⟩
    · obtain ⟨m, hm, h1⟩ := L.correct.arrives L.wf M h1 hyT hp
      exact ⟨m, hm, .inr h1⟩
  -- "From then on the liveness class of the request of `e'` is enabled".
  have yes_busy : ∀ m ≥ m₂, ∀ z, .recd (.yes e z) ∈ r.at m e.by_ → Agreed (r.state m).conf z e g := by
    intro m hm z hz
    obtain ⟨-, g', h1, -, h2⟩ := (r.inv L m).yes_rec _ _ _ hz
    obtain rfl := (r.inv L m).atts_fun _ _ _ h1 (h.atts m (by omega))
    have := h.dec m (by omega)
    unfold PRun.Dec at this
    tauto
  have before : ∀ m ≥ m₂, .recd (.yes e y) ∈ r.at m e.by_ ∨ .recd (.no e y) ∈ r.at m e.by_ →
      ∀ z ∈ S.voters g, z ≤ y → (z = e.by_ ∨ z < y ∨ .recd (.yes e y) ∈ r.at m e.by_) → .recd (.yes e z) ∈ r.at m e.by_ := by
    intro m hm hP z hz hzy hc
    rcases hzy.eq_or_lt with rfl | hlt
    · rcases hP with hP | hP
      · exact hP
      · rcases hc with hc | hc | hc
        · exact absurd hc ((r.msgs L m).no_rec _ _ _ hP).2.1
        · exact absurd hc (lt_irrefl _)
        · exact hc
    · exact ((r.msgs L m).sent_before _ _ _ _ _ (hs m (by omega)).1 (h.atts m (by omega)) hz hlt).2
  obtain ⟨m, hm, hP, l, hl, hc⟩ := L.correct.leads (.request e.by_ e.num g)
    (fun m => .recd (.yes e y) ∈ r.at m e.by_ ∨ .recd (.no e y) ∈ r.at m e.by_) v₂
    (by
      intro m hm hP _
      have hnd' := h.dec (m + 1) (by omega)
      have h1 := (hs m (by omega)).1
      have hsn := (h.opened L (m := m) (by omega)).2
      have keep : ∀ μ, (μ = .yes e y ∨ μ = .no e y) → .recd μ ∈ r.at m e.by_ → .recd μ ∈ r.at (m + 1) e.by_ := by
        intro μ hμ h2
        by_contra hn
        rcases r.lost h2 hn with ⟨μ', y', hl, he⟩ | ⟨l, D, N', hl, hf, hD⟩
        · exact absurd he (by simp)
        rcases hμ with rfl | rfl <;> cases hf <;> simp [clears] at hD <;> first
          | (have h2 := congrArg Att.num hD; simp only at h2
             exact hnd' (r.dec_clears hl hsn rfl (by first | (simp [← hD]; done) | (simp [← h2]; done))))
          | grind
      exact hP.imp (keep _ (.inl rfl)) (keep _ (.inr rfl)))
    (by
      intro m hm hP
      obtain ⟨h1, h2⟩ := h.opened L (m := m) (by omega)
      have hj := ((r.jn L m) _ _ h1).1
      have I := r.inv L m
      obtain ⟨hs1, hs2⟩ := hs m (by omega)
      by_cases hr : IsReady S g e.by_ (r.at m e.by_)
      swap
      · exact h.cancel L (by omega) hp hr
      by_cases hn : .recd (.no e y) ∈ r.at m e.by_
      · exact r.enabled_loc (l := .abort e g) hp hj
          (.abort h1 hy ((r.msgs L m).no_rec _ _ _ hn).2.1 hs1 hn) rfl rfl
      have hyes := hP.resolve_right hn
      by_cases hz : ∃ z ∈ S.voters g, y < z
      · obtain ⟨z₀, h3, h4⟩ := hz
        obtain ⟨z, ⟨h5, h6⟩, h7⟩ := Set.exists_min_image {z | z ∈ S.voters g ∧ y < z} id
          ((L.wf.voters_finite g).subset fun _ h => h.1) ⟨z₀, h3, h4⟩
        exact r.enabled_loc (l := .attempt e.num g) hp hj
          (.attemptOn h1 hr hy hs1 hyes ⟨h5, h6, fun u h8 h9 => h7 u ⟨h8, h9⟩⟩
            fun h8 => absurd (hs2 _ h8) (not_le.2 h6)) rfl rfl
      · push Not at hz
        have all : ∀ z ∈ S.voters g, .recd (.yes e z) ∈ r.at m e.by_ := fun z h3 =>
          before m hm hP z h3 (hz z h3) (.inr (.inr hyes))
        have hbusy := yes_busy m hm _ (all _ (I.asked_voter _ _ _ _ h1))
        obtain ⟨b, hb⟩ := hbusy
        have hb' := (I.busy_line _ _ _ _ hb).1
        refine r.enabled_loc (l := .commit e g) hp hj (.commit h1 (fun hg => ?_) (hb' ▸ hb) all (r.head L ⟨b, hb⟩)) rfl rfl
        refine (hr.2 hg).resolve_right ?_
        rintro ⟨e', g', h3⟩
        obtain ⟨h4, h5, h6⟩ := I.bound h3
        have h7 : e' ≠ e := by rintro rfl; exact h5 rfl
        exact I.busy_apart L.wf ⟨_, h3⟩ ⟨_, hb⟩ h7 (L.wf.conflict_vol _ _ _ (L.wf.guards_voters _ h4) h6))
  rcases h.request L (m := m) (by omega) hl hc with ⟨-, ⟨k, h1⟩, h2⟩ | ⟨y', z, h1, -, h3, h4⟩
  · have I := r.inv L m
    obtain ⟨-, h3, h4, -⟩ := I.line_ok _ _ _ _ h1
    have h5 := (hs m (by omega)).2 _ (h4 rfl)
    obtain ⟨b, h6⟩ := yes_busy m hm _ (before m hm hP _ h3 h5 (.inl rfl))
    exact h2 ((I.busy_line _ _ _ _ h6).1 ▸ h6)
  · have h5 := (hs (m + 1) (by omega)).2 _ h4
    rcases h5.eq_or_lt with rfl | h5
    · exact h3 (hs m (by omega)).1
    · exact h3 ((r.msgs L m).sent_before _ _ _ _ _ (hs m (by omega)).1 (h.atts m (by omega)) h1.1 h5).1

end Grassroots.IVMAT
