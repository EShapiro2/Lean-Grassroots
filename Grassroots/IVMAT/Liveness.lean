/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters):
Proposition (Liveness in a Run with Stopped Agents) and its two corollaries.
Source: EShapiro2/IVMAT, commit f1a2b1f, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Unwilling

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag} {X : Set A}

/-! ## Finitely many attempts and refusals -/

theorem finite_step {α : Type} {s s' : Set α} (hs : s.Finite)
    (h : ∀ a ∈ s', ∀ b ∈ s', a ∉ s → b ∉ s → a = b) : s'.Finite := by
  by_cases hex : ∃ a ∈ s', a ∉ s
  · obtain ⟨a, h1, h2⟩ := hex
    refine (hs.insert a).subset fun b hb => ?_
    by_cases h3 : b ∈ s
    · exact .inr h3
    · exact .inl (h b hb a h1 h3 h2)
  · push Not at hex
    exact hs.subset hex

theorem atts_label (L : Live S M Δ r T) {n : ℕ} {r₁ : Att Ag} {g : A}
    (h : (r₁, g) ∈ (r.hist (n + 1)).atts) (h0 : (r₁, g) ∉ (r.hist n).atts) :
    r.label n = some (.loc r₁.by_ (.attempt r₁.num)) := by
  have I := r.inv L n
  cases hl : r.label n with
  | none => simp only [PRun.hist, hl, Hist.after] at h; exact absurd h h0
  | some l =>
    cases l with
    | loc x l =>
      cases l with
      | attempt k =>
        simp only [PRun.hist, hl, Hist.after] at h
        rcases h with h | ⟨h1, h2⟩
        · exact absurd h h0
        · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
          rw [he, mem_upd] at h2
          cases hf with
          | attempt hp _ _ hfr _ =>
            rcases h2 with ⟨-, ⟨h2, -⟩ | h2⟩ | ⟨h2, -⟩
            · exact absurd (I.rec_att _ _ _ h2).1 h0
            · simp at h2; obtain ⟨rfl, rfl⟩ := h2; rfl
            · exact absurd rfl h2
      | _ => simp only [PRun.hist, hl, Hist.after] at h; exact absurd h h0
    | _ => simp only [PRun.hist, hl, Hist.after] at h; exact absurd h h0

theorem atts_finite (L : Live S M Δ r T) (n : ℕ) : (r.hist n).atts.Finite := by
  induction n with
  | zero => exact Set.finite_empty
  | succ n ih =>
    refine finite_step ih ?_
    rintro ⟨r₁, g⟩ h ⟨r₂, g'⟩ h' h0 h0'
    have e := (atts_label L h h0).symm.trans (atts_label L h' h0')
    simp only [Option.some.injEq, PLabel.loc.injEq, Rule.attempt.injEq] at e
    obtain ⟨a, h1, h2, -⟩ := (r.atts_new L h).resolve_left h0
    obtain ⟨a', h1', h2', -⟩ := (r.atts_new L h').resolve_left h0'
    rw [← e.1, ← e.2] at h2'
    obtain ⟨rfl, rfl⟩ := (r.inv L n).prop_unique _ _ _ _ _ _ h2 h2'
    exact Prod.ext (Att.ext e.1 e.2 (h1.trans h1'.symm)) rfl

theorem refused_finite (L : Live S M Δ r T) (g : A) (p : Ag) (n : ℕ) :
    ({z | .refused g z.1 z.2 ∈ r.at n p} : Set (Att Ag × Ag)).Finite := by
  induction n with
  | zero => simp [PRun.at, r.init, PState.initial]
  | succ n ih =>
    refine finite_step ih ?_
    rintro ⟨r₁, y⟩ h ⟨r₂, y'⟩ h' h0 h0'
    simp only [Set.mem_ofPred_eq] at h h' h0 h0'
    rcases r.gained h0 h id with ⟨μ, w, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
    · exact absurd e (by simp)
    · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
      rw [PRun.at, he, mem_upd] at h h'
      cases hf <;> simp [PRun.at] at h h' h0 h0' <;> grind

/-! ## The votes, the refusals and the proposals of an act that stays ready -/

/-- A message that an agent that did not stop has to send leaves it. -/
theorem send_leaves (L : Live S M Δ r T) {n : ℕ} {x y : Ag} {μ : Msg Ag A} (hx : x ∉ T) (hy : y ∉ T) :
    ∃ m ≥ n, .send μ y ∉ r.at m x := by
  by_contra hno
  push Not at hno
  obtain ⟨m, hm, -, l, hl, hc⟩ := L.correct.leads (.comm x μ y) (fun _ => True) (n := n) trivial
    (fun _ _ _ _ => trivial) (by
      intro m hm _
      have hP := hno m hm
      have hne : x ≠ y := by rintro rfl; exact r.send_ne L.wf m _ _ hP
      have J := r.jn L m _ _ hP
      refine ⟨.communicate x μ y, _, rfl, PStep.communicate (c := (r.state m).conf)
        (w := (r.state m).wills) hne J.1 (J.2 y (.inr rfl)) hP, ?_⟩
      rintro z (rfl | rfl)
      · exact hx
      · exact hy)
  cases l <;> simp [PLabel.cls] at hc
  case communicate =>
    obtain ⟨rfl, rfl, rfl⟩ := hc
    have h := hno (m + 1) (by omega)
    have hs := r.step m _ hl
    simp only [PRun.at] at h
    generalize r.state m = s at *
    generalize r.state (m + 1) = s' at *
    cases hs with
    | communicate hxy => rw [mem_comm hxy] at h; grind
  case loc x' l => cases l <;> simp [Rule.cls] at hc

/-- (f) of the proof, of one vote: a vote no or unwilling that is not cast again leaves the
records. -/
theorem vote_leaves (L : Live S M Δ r T) {r₁ : Att Ag} {g : A} {y : Ag} {μ : Msg Ag A} {N : ℕ}
    (hat : (r₁, g) ∈ (r.hist N).atts) (hT : ∀ v ∈ S.voters g, v ∉ T)
    (hμ : μ = .no r₁ g y ∨ μ = .unwilling r₁ y)
    (hno : ∀ n ≥ N, r.label n ≠ some (.loc y (.voteNo r₁)) ∧
      r.label n ≠ some (.loc y (.voteUnwilling r₁))) :
    Ev fun n => ∀ x, (∀ z, .send μ z ∉ r.at n x) ∧ (x = r₁.by_ → .recd μ ∉ r.at n x) := by
  have hp : r₁.by_ ∉ T := hT _ ((r.inv L N).atts_voter _ _ hat)
  have from_ : ∀ n x z, .send μ z ∈ r.at n x → x = y ∧ z = r₁.by_ := by
    intro n x z h
    rcases hμ with rfl | rfl
    · exact (r.refs L n).no_from _ _ _ _ _ h
    · exact (r.refs L n).un_from _ _ _ _ h
  have voter : ∀ n ≥ N, .send μ r₁.by_ ∈ r.at n y → y ∉ T := by
    intro n hn h
    rcases hμ with rfl | rfl
    · exact hT _ ((r.msgs L n).no_send _ _ _ _ _ h).2.1
    · obtain ⟨g', h1, h2, -⟩ := (r.msgs L n).unwilling_send _ _ _ _ h
      have e := (r.inv L n).atts_fun _ _ _ h1 ((r.hist_mono hn).1 hat)
      subst e
      exact hT _ (L.wf.guards_voters _ h2)
  have nosend : ∀ n ≥ N, ∀ x z, .send μ z ∉ r.at n x → .send μ z ∉ r.at (n + 1) x := by
    intro n hn x z h h'
    rcases r.gained h h' id with ⟨μ', w, -, e, -⟩ | ⟨l, D, N', hl, hf, hN⟩
    · exact absurd e (by simp)
    · have h1 := (hno n hn).1
      have h2 := (hno n hn).2
      rw [hl] at h1 h2
      rcases hμ with rfl | rfl <;> cases hf <;> simp at hN h1 h2 <;> grind
  -- no agent has it to send
  obtain ⟨N₁, hN₁, h1⟩ : ∃ N₁ ≥ N, ∀ n ≥ N₁, ∀ x z, .send μ z ∉ r.at n x := by
    have start : ∃ N₁ ≥ N, .send μ r₁.by_ ∉ r.at N₁ y := by
      by_cases h : .send μ r₁.by_ ∈ r.at N y
      · exact send_leaves L (voter N le_rfl h) hp
      · exact ⟨N, le_rfl, h⟩
    obtain ⟨N₁, hN₁, h⟩ := start
    refine ⟨N₁, hN₁, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base =>
      intro x z hh
      obtain ⟨rfl, rfl⟩ := from_ _ _ _ hh
      exact h hh
    | succ n hn ih => exact fun x z => nosend n (by omega) x z (ih x z)
  -- the record of the proposer
  have norec : ∀ n ≥ N₁, .recd μ ∉ r.at n r₁.by_ → .recd μ ∉ r.at (n + 1) r₁.by_ := by
    intro n hn h h'
    rcases r.gained h h' id with ⟨μ', w, -, e, h2⟩ | ⟨l, D, N', hl, hf, hN⟩
    · simp only [PAtom.recd.injEq] at e; subst e; exact h1 n hn _ _ h2
    · have h3 := (hno n (by omega)).1
      have h4 := (hno n (by omega)).2
      rcases hμ with rfl | rfl <;> cases hf <;> simp at hN
      case voteNo => obtain ⟨rfl, -, e⟩ := hN; exact absurd rfl (‹r₁.by_ ≠ r₁.by_›)
  have start : ∃ N₂ ≥ N₁, .recd μ ∉ r.at N₂ r₁.by_ := by
    by_contra hh
    push Not at hh
    obtain ⟨n, hd⟩ : ∃ n, r₁ ∈ (r.hist n).com ∨ r₁ ∈ (r.hist n).abt := by
      have hv : HasVotes r N₁ r₁ g := by
        have := hh N₁ le_rfl
        rcases hμ with rfl | rfl
        · exact .inr (.inl ⟨y, this⟩)
        · exact .inr (.inr (.inl ⟨y, this⟩))
      obtain ⟨n, -, h⟩ := decided L ((r.hist_mono hN₁).1 hat) hp hv
      exact ⟨n, h⟩
    have gone : ∀ m ≥ n, ∀ g', .recd (.att r₁ g') ∉ r.at m r₁.by_ := by
      intro m hm g' h
      have := ((r.inv L m).rec_att _ _ _ h).2.2 rfl
      exact hd.elim (fun h => this.1 ((r.hist_mono hm).2.1 h)) fun h => this.2 ((r.hist_mono hm).2.2 h)
    obtain ⟨m, hm, -, l, hl, hc⟩ := L.correct.leads (.clear r₁.by_ μ) (fun _ => True)
      (n := max n N₁) trivial (fun _ _ _ _ => trivial) (by
        intro m hm _
        have h2 := hh m (le_trans (le_max_right _ _) hm)
        refine r.enabled_loc (l := .clear μ) hp ((r.jn L m) _ _ h2).1
          (.clear (r := r₁) rfl ?_ h2 (gone m (le_trans (le_max_left _ _) hm))) rfl
        rcases hμ with rfl | rfl
        · exact .inl ⟨g, y, .inr rfl⟩
        · exact .inr ⟨y, .inl rfl⟩)
    cases l <;> simp [PLabel.cls] at hc
    case loc x l =>
      cases l <;> simp [Rule.cls] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
      have h3 := hh (m + 1) (by have := le_max_right n N₁; omega)
      rw [PRun.at, he, mem_upd] at h3
      cases hf
      simp at h3
  obtain ⟨N₂, hN₂, h2⟩ := start
  refine ⟨N₂, fun n hn x => ⟨h1 n (by omega) x, ?_⟩⟩
  rintro rfl
  induction n, hn using Nat.le_induction with
  | base => exact h2
  | succ n hn ih => exact norec n (by omega) ih

/-- A transition by Retract of a proposer removes the refusal of the attempt. -/
theorem retract_removes (L : Live S M Δ r T) {n : ℕ} {r₁ : Att Ag} {g : A} {y : Ag}
    (hl : r.label n = some (.loc r₁.by_ (.retract r₁))) (h : .refused g r₁ y ∈ r.at n r₁.by_) :
    .refused g r₁ y ∉ r.at (n + 1) r₁.by_ := by
  obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
  have R := r.refs L n
  intro h'
  rw [PRun.at, he, mem_upd] at h'
  cases hf with
  | retract _ h1 => exact h1 rfl
  | retracted _ _ h2 =>
    obtain ⟨rfl, rfl⟩ := R.refused_unique _ _ _ _ _ _ h h2
    simp at h'
  | retractOwn _ h2 =>
    obtain ⟨rfl, rfl⟩ := R.refused_unique _ _ _ _ _ _ h h2
    simp at h'
  | retractDecline _ h2 => exact R.refused_declined _ _ _ _ _ _ h h2

/-- (h) of the proof, of one refusal: it is removed, if the conditions of the act hold at its
voters. -/
theorem refusal_leaves (L : Live S M Δ r T) {r₁ : Att Ag} {g : A} {y : Ag} {N : ℕ}
    (hT : ∀ v ∈ S.voters g, v ∉ T) (hp : r₁.by_ ∈ S.voters g)
    (hc : ∀ n ≥ N, ∀ q ∈ S.voters g, S.cond g q (r.at n q).app) :
    ∃ n ≥ N, .refused g r₁ y ∉ r.at n r₁.by_ := by
  by_contra hh
  push Not at hh
  have fin : ∀ n ≥ N, (∀ m ≥ n, y = r₁.by_ ∨ .recd (.retract r₁ y) ∈ r.at m r₁.by_) → False := by
    intro n hn h
    obtain ⟨m, hm, -, l, hl, hc'⟩ := L.correct.leads (.retract r₁.by_ r₁) (fun _ => True)
      (n := n) trivial (fun _ _ _ _ => trivial) (by
        intro m hm _
        have h2 := hh m (by omega)
        have hj := ((r.jn L m) _ _ h2).1
        rcases h m hm with e | h3
        · rw [e] at h2
          exact r.enabled_loc (l := .retract r₁) (hT _ hp) hj
            (.retractOwn rfl h2 (hc m (by omega) _ hp)) rfl
        · exact r.enabled_loc (l := .retract r₁) (hT _ hp) hj (.retracted rfl h3 h2) rfl)
    cases l <;> simp [PLabel.cls] at hc'
    case loc x l =>
      cases l <;> simp [Rule.cls] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      exact retract_removes L hl (hh m (by omega)) (hh (m + 1) (by omega))
  by_cases hy : y = r₁.by_
  · exact fin N le_rfl fun _ _ => .inl hy
  have hyv : y ∈ S.voters g := ((r.refs L N).refused _ _ _ _ (hh N le_rfl)).2.2.2.1
  have hyT := hT _ hyv
  have hat : ∀ n ≥ N, (r₁, g) ∈ (r.hist n).atts := fun n hn =>
    ((r.refs L n).refused _ _ _ _ (hh n hn)).2.2.2.2 hy
  -- a retraction that has arrived stays
  have stay : ∀ n ≥ N, .recd (.retract r₁ y) ∈ r.at n r₁.by_ → False := by
    intro n hn h
    refine fin n hn fun m hm => .inr ?_
    rcases r.stays_or_lost h m hm with h | ⟨j, h1, h2, h3, h4⟩
    · exact h
    · exfalso
      rcases r.lost h3 h4 with ⟨μ', w, -, e⟩ | ⟨l, D, N', hl, hf, hD⟩
      · exact absurd e (by simp)
      · cases hf <;> simp at hD
        case retracted h5 h6 h7 =>
          obtain ⟨rfl, rfl⟩ := hD
          exact retract_removes L hl (hh j (by omega)) (hh (j + 1) (by omega))
        case clear h5 h6 _ _ => subst hD; simp at h6
  have sent : ∀ n ≥ N, .send (.retract r₁ y) r₁.by_ ∈ r.at n y → False := by
    intro n hn h
    obtain ⟨m, hm, h1⟩ := L.correct.arrives L.wf M h hyT (hT _ hp)
    exact stay m (by omega) h1
  have kept : ∀ n ≥ N, .recd (.no r₁ g y) ∈ r.at n y := by
    intro n hn
    rcases (r.refs L n).kept_refused _ _ _ (hh n hn) hy with h | h | h
    · exact h
    · exact (sent n hn h).elim
    · exact (stay n hn h).elim
  obtain ⟨m, hm, -, l, hl, hc'⟩ := L.correct.leads (.retract y r₁) (fun _ => True)
    (n := N) trivial (fun _ _ _ _ => trivial) (by
      intro m hm _
      exact r.enabled_loc (l := .retract r₁) hyT ((r.jn L m) _ _ (kept m hm)).1
        (.retract hyv hy (kept m hm) (hc m hm _ hyv)) rfl)
  cases l <;> simp [PLabel.cls] at hc'
  case loc x l =>
    cases l <;> simp [Rule.cls] at hc'
    obtain ⟨rfl, rfl⟩ := hc'
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    cases hf with
    | retract h1 h2 h3 =>
      refine sent (m + 1) (by omega) ?_
      rw [PRun.at, he, mem_upd]; simp
    | retracted h1 => exact hy h1.symm
    | retractOwn h1 => exact hy h1.symm
    | retractDecline h1 => exact hy h1.symm

/-- What the lemmas of Liveness assume of the contracts beyond `Live`: "Let the voters suffice." -/
structure Contracts (S : Sys Ag Atom Vol A) (Δ : Ag → Set Atom) : Prop where
  acts : Acts S
  tests : Nonempty (Tests S Δ)
  suffice : S.Suffice

/-- After a transition that takes an act with the volition of `g`, "`g` may not be taken". -/
theorem taken_not (L : Live S M Δ r T) (C : Contracts S Δ) {n : ℕ} {x : Ag} {r₁ : Att Ag} {g g₁ : A}
    (hl : r.label n = some (.loc x (.commit r₁ g₁))) (hv : S.vol g₁ = S.vol g) :
    ¬ S.MayBeTaken (sigma S (r.state (n + 1))) g := by
  rintro ⟨h1, h2⟩
  have hs := (safety L.wf L.hΔ C.suffice (r.reach n) (r.step n _ hl)).2.2 _ _ _ rfl
  generalize sigma S (r.state n) = s at hs
  generalize sigma S (r.state (n + 1)) = s' at *
  cases hs with
  | act =>
    by_cases hg : S.guards g = ∅
    · obtain ⟨y, hy, h3⟩ := C.acts.consumes g hg
      refine h3 (s.conf y) ?_
      have := h1 y hy
      rw [← L.wf.vol_add _ _ hv, ← L.wf.vol_del _ _ hv]
      exact this
    · obtain ⟨q, hq⟩ := Set.ne_empty_iff_nonempty.1 hg
      exact (h2 q hq).2 hv.symm

/-- Proposition (Liveness in a Run with Stopped Agents), for each set `X` of acts that is as
`Holding` has it and has each act with a transaction that is due without end: an act that is not of
`X`, with no voter that stopped, does not stay without being taken where it may be taken. -/
theorem live_of [Finite Ag] (L : Live S M Δ r T) (C : Contracts S Δ) (hX : Holding r T X)
    (hdue : ∀ q ∉ T, ∀ r₁ g, Ev (fun n => Due (r.state n).conf q r₁ g) → g ∈ X) {g : A} (hg : g ∉ X)
    (hT : ∀ v ∈ S.voters g, v ∉ T) :
    ¬ Ev fun n => S.MayBeTaken (sigma S (r.state n)) g ∧
      ∀ x r₁, r.label n ≠ some (.loc x (.commit r₁ g)) := by
  rintro ⟨N₀, h0⟩
  obtain ⟨t⟩ := C.tests
  have may := fun n hn => (h0 n hn).1
  -- (v)
  have hd : ∀ q ∈ S.voters g, ∀ r₁ g₁, ¬ Ev fun n => Due (r.state n).conf q r₁ g₁ := by
    intro q hq r₁ g₁ h
    obtain ⟨N, h1⟩ := id h
    exact hg (hX.part _ _ q (hdue q (hT q hq) _ _ h) ((r.inv L N).due (h1 N le_rfl)).2.2.1 hq)
  -- (e)
  have he : Ev fun n => ∀ q ∈ S.voters g, S.cond g q (r.at n q).app :=
    Ev.all (Set.toFinite _) fun q hq => cond_comes (hd q hq) L t hq
      ⟨N₀, fun n hn => (may n hn).ready q (L.wf.voters_parts _ hq)⟩
  -- a guard that is free is willing
  have hw : ∀ n ≥ N₀, ∀ q ∈ S.guards g, Free (r.at n q) → .willing (S.vol g) ∈ r.at n q := by
    intro n hn q hq hf
    exact ((may n hn).willed q hq).1.resolve_right fun ⟨e, _, h, _⟩ => hf e h
  obtain ⟨N₁, hN₁, he⟩ := he.from N₀
  -- no vote no or unwilling is cast on an attempt of `g`
  have novote : ∀ r₁, (∃ m, (r₁, g) ∈ (r.hist m).atts) → ∀ n ≥ N₁, ∀ y,
      r.label n ≠ some (.loc y (.voteNo r₁)) ∧ r.label n ≠ some (.loc y (.voteUnwilling r₁)) := by
    rintro r₁ ⟨m, hm⟩ n hn y
    have same : ∀ g', .recd (.att r₁ g') ∈ r.at n y → g' = g := fun g' h =>
      (r.inv L (max m n)).atts_fun _ _ _
        ((r.hist_mono (le_max_right _ _)).1 ((r.inv L n).rec_att _ _ _ h).1)
        ((r.hist_mono (le_max_left _ _)).1 hm)
    constructor <;> intro hl <;> obtain ⟨D, N, hf, -⟩ := r.at_loc hl
    · cases hf with
      | voteNo h1 _ h2 _ h3 => have e := same _ h2; subst e; exact h3 (he n hn y h1)
    · cases hf with
      | voteUnwilling h1 _ h2 h3 h4 =>
        have e := same _ h2; subst e; exact h3 (hw n (by omega) y h1 h4)
  -- (f)
  have hf : Ev fun n => ∀ r₁, (r₁, g) ∈ (r.hist n).atts → ∀ y,
      .recd (.no r₁ g y) ∉ r.at n r₁.by_ ∧ .recd (.unwilling r₁ y) ∉ r.at n r₁.by_ := by
    have old : Ev fun n => ∀ z ∈ (r.hist N₁).atts, z.2 = g → ∀ y ∈ (Set.univ : Set Ag),
        .recd (.no z.1 g y) ∉ r.at n z.1.by_ ∧ .recd (.unwilling z.1 y) ∉ r.at n z.1.by_ := by
      refine Ev.all (atts_finite L N₁) fun z hz => ?_
      by_cases hzg : z.2 = g
      · refine (Ev.all (Set.toFinite _) (P := fun y n => .recd (.no z.1 g y) ∉ r.at n z.1.by_ ∧
          .recd (.unwilling z.1 y) ∉ r.at n z.1.by_) fun y _ => ?_).mono fun n h _ => h
        obtain ⟨r₁, g'⟩ := z
        simp only at hzg
        subst hzg
        have nv := fun n hn => novote r₁ ⟨N₁, hz⟩ n hn y
        refine ((vote_leaves L hz hT (.inl rfl) nv).and
          (vote_leaves L hz hT (.inr rfl) nv)).mono fun n h => ?_
        exact ⟨(h.1 _).2 rfl, (h.2 _).2 rfl⟩
      · exact ⟨0, fun _ _ h => absurd h hzg⟩
    -- an attempt that is made later has no such vote
    have new : ∀ r₁, (∃ m, (r₁, g) ∈ (r.hist m).atts) → (r₁, g) ∉ (r.hist N₁).atts → ∀ n ≥ N₁, ∀ y x,
        (∀ z, .send (.no r₁ g y) z ∉ r.at n x ∧ .send (.unwilling r₁ y) z ∉ r.at n x) ∧
        .recd (.no r₁ g y) ∉ r.at n x ∧ .recd (.unwilling r₁ y) ∉ r.at n x := by
      intro r₁ hm h1 n hn y
      have same : ∀ g', (r₁, g') ∉ (r.hist N₁).atts := by
        intro g' h
        obtain ⟨m, hm⟩ := hm
        have e := (r.inv L (max m N₁)).atts_fun _ _ _ ((r.hist_mono (le_max_right _ _)).1 h)
          ((r.hist_mono (le_max_left _ _)).1 hm)
        subst e; exact h1 h
      induction n, hn using Nat.le_induction with
      | base =>
        intro x
        have K := r.msgs L N₁
        refine ⟨fun z => ⟨fun h => same _ (K.no_send _ _ _ _ _ h).1, fun h => ?_⟩,
          fun h => same _ (K.no_rec _ _ _ _ h).1, fun h => ?_⟩
        · obtain ⟨g', h, -⟩ := K.unwilling_send _ _ _ _ h; exact same _ h
        · obtain ⟨g', h, -⟩ := K.unwilling_rec _ _ _ h; exact same _ h
      | succ n hn ih =>
        intro x
        have nv := novote r₁ hm n hn
        refine ⟨fun z => ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
        · rcases r.gained ((ih x).1 z).1 h id with ⟨μ, w, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
          · exact absurd e (by simp)
          · have := nv x; rw [hl] at this; cases hf <;> simp at hN this
            exact this hN.1.1.symm
        · rcases r.gained ((ih x).1 z).2 h id with ⟨μ, w, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
          · exact absurd e (by simp)
          · have := nv x; rw [hl] at this; cases hf <;> simp at hN this
            exact this hN.1.1.symm
        · rcases r.gained (ih x).2.1 h id with ⟨μ, w, -, e, h2⟩ | ⟨l, D, N, hl, hf, hN⟩
          · simp only [PAtom.recd.injEq] at e; subst e; exact ((ih w).1 _).1 h2
          · have := nv x; rw [hl] at this; cases hf <;> simp at hN this
            exact this hN.1.symm
        · rcases r.gained (ih x).2.2 h id with ⟨μ, w, -, e, h2⟩ | ⟨l, D, N, hl, hf, hN⟩
          · simp only [PAtom.recd.injEq] at e; subst e; exact ((ih w).1 _).2 h2
          · cases hf <;> simp at hN
    obtain ⟨N, hN, old⟩ := old.from N₁
    refine ⟨N, fun n hn r₁ hat y => ?_⟩
    by_cases h1 : (r₁, g) ∈ (r.hist N₁).atts
    · exact old n hn _ h1 rfl y trivial
    · exact (new r₁ ⟨n, hat⟩ h1 n (by omega) y _).2
  obtain ⟨N₂, hN₂, hf⟩ := hf.from N₁
  -- no refusal and no decline of `g` is added
  have noref : ∀ n ≥ N₂, ∀ p r₁ y, .refused g r₁ y ∉ r.at n p → .refused g r₁ y ∉ r.at (n + 1) p := by
    intro n hn p r₁ y h h'
    rcases r.gained h h' id with ⟨μ, w, -, e, -⟩ | ⟨l, D, N, hl, hf', hN⟩
    · exact absurd e (by simp)
    · cases hf' <;> simp at hN
      case abortNo h1 h2 _ _ h3 =>
        obtain ⟨rfl, rfl, rfl⟩ := hN
        subst h1
        exact (hf n hn _ ((r.inv L n).rec_att _ _ _ h2).1 _).1 h3
      case dropNo h1 _ h2 _ _ =>
        obtain ⟨rfl, -, -⟩ := hN
        exact h2 (he n (by omega) p ((r.inv L n).prop_voter _ _ _ _ h1))
  have nodec : ∀ n ≥ N₂, ∀ p r₁ y, .declined g r₁ y ∉ r.at n p → .declined g r₁ y ∉ r.at (n + 1) p := by
    intro n hn p r₁ y h h'
    rcases r.gained h h' id with ⟨μ, w, -, e, -⟩ | ⟨l, D, N, hl, hf', hN⟩
    · exact absurd e (by simp)
    · cases hf' <;> simp at hN
      case abortUnwilling h1 h2 _ _ h3 =>
        obtain ⟨rfl, rfl, rfl⟩ := hN
        subst h1
        exact (hf n hn _ ((r.inv L n).rec_att _ _ _ h2).1 _).2 h3
  -- (h)
  have hh : Ev fun n => ∀ p ∈ (Set.univ : Set Ag), ∀ z : Att Ag × Ag, .refused g z.1 z.2 ∉ r.at n p := by
    refine Ev.all (Set.toFinite _) fun p _ => ?_
    have old : Ev fun n => ∀ z ∈ {z : Att Ag × Ag | .refused g z.1 z.2 ∈ r.at N₂ p},
        .refused g z.1 z.2 ∉ r.at n p := by
      refine Ev.all (refused_finite L g p N₂) fun z hz => ?_
      obtain ⟨r₁, y⟩ := z
      have hp := ((r.refs L N₂).refused _ _ _ _ hz).1
      simp only at hp
      subst hp
      have hv : r₁.by_ ∈ S.voters g := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := (r.refs L N₂).refused _ _ _ _ hz
        by_cases hy : y = r₁.by_
        · exact hy ▸ h4
        · exact (r.inv L N₂).atts_voter _ _ (h5 hy)
      obtain ⟨n, hn, h1⟩ := refusal_leaves L (y := y) hT hv (N := N₂) fun n hn => he n (by omega)
      refine ⟨n, fun m hm => ?_⟩
      induction m, hm using Nat.le_induction with
      | base => exact h1
      | succ m hm ih => exact noref m (by omega) _ _ _ ih
    refine old.from N₂ |>.elim fun N hN => ⟨N, fun n hn z => ?_⟩
    by_cases hz : .refused g z.1 z.2 ∈ r.at N₂ p
    · exact hN.2 n hn z hz
    · have := hN.1
      have hn' : n ≥ N₂ := by omega
      clear hn
      induction n, hn' using Nat.le_induction with
      | base => exact hz
      | succ m hm ih => exact noref m (by omega) _ _ _ ih
  obtain ⟨N₃, hN₃, hh⟩ := hh.from N₂
  -- no agent has a proposal of `g`
  have noprop : ∀ n ≥ N₃, ∀ p k a, .prop k a g ∉ r.at n p := by
    intro n hn p k a h
    have hact : ActOf r p k g := ⟨n, a, h⟩
    have hv := hact.voter L
    obtain ⟨m, hm, a, h1, h2⟩ : ∃ m ≥ n, ∃ a, .prop k a g ∈ r.at m p ∧
        ∀ a, .prop k a g ∉ r.at (m + 1) p := by
      by_contra hno
      push Not at hno
      obtain ⟨N, hN⟩ := ends L hX hact hg (hT _ hv)
      have : ∀ m ≥ n, ∃ a, .prop k a g ∈ r.at m p := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact ⟨a, h⟩
        | succ m hm ih => obtain ⟨a, ha⟩ := ih; exact hno m hm a ha
      obtain ⟨a, ha⟩ := this (max N n) (le_max_right _ _)
      exact hN _ (le_max_left _ _) _ _ ha
    rcases r.lost h1 (h2 a) with ⟨μ, w, -, e⟩ | ⟨l, D, N, hl, -, -⟩
    · exact absurd e (by simp)
    obtain ⟨D, N, hf', he', -⟩ := r.at_loc hl
    have I := r.inv L m
    have hD : .prop k a g ∈ D := by
      have := h2 a
      rw [PRun.at, he', mem_upd] at this
      by_contra h
      exact this (.inl ⟨rfl, .inl ⟨h1, h⟩⟩)
    have hb : ∀ b, b ∉ D → b ∈ r.at m p → b ∈ r.at (m + 1) p := by
      intro b h3 h4; rw [PRun.at, he', mem_upd]; exact .inl ⟨rfl, .inl ⟨h4, h3⟩⟩
    cases hf' <;> simp at hD
    case attempt =>
      obtain ⟨rfl, rfl, rfl⟩ := hD
      exact h2 (a + 1) (by rw [PRun.at, he', mem_upd]; simp)
    case commit h3 h4 h5 h6 h7 h8 h9 =>
      obtain ⟨-, -, rfl⟩ := hD
      exact (h0 m (by omega)).2 _ _ hl
    case abortNo h3 h4 _ _ h5 =>
      obtain ⟨-, -, rfl⟩ := hD
      subst h3
      exact (hf m (by omega) _ (I.rec_att _ _ _ h4).1 _).1 h5
    case abortUnwilling h3 h4 _ _ h5 =>
      obtain ⟨-, -, rfl⟩ := hD
      subst h3
      exact (hf m (by omega) _ (I.rec_att _ _ _ h4).1 _).2 h5
    case abortWithdrawal h3 h4 h5 h6 h7 h8 =>
      obtain ⟨-, -, rfl⟩ := hD
      have hfree : Free (r.at (m + 1) p) := by
        intro e h
        rw [PRun.at, he', mem_upd] at h
        simp at h
        exact h.2 (I.busy_unique _ _ _ h.1 h6)
      have := hw (m + 1) (by omega) p h4 hfree
      rw [PRun.at, he', mem_upd] at this
      simp at this
      exact h8 this
    case dropUnwilling h3 h4 h5 h6 =>
      obtain ⟨-, -, rfl⟩ := hD
      exact h5 (hw m (by omega) p h4 h6)
    case dropNo h3 h4 h5 h6 h7 =>
      obtain ⟨-, -, rfl⟩ := hD
      exact h5 (he m (by omega) p hv)
  -- an agent proposes `g`
  obtain ⟨m, hm, hmay, hdec, hj⟩ : ∃ m, IsProposer S g m ∧ MayPropose r N₃ m g ∧
      (∀ n ≥ N₃, ∀ e y, .declined g e y ∉ r.at n m) ∧ .joined ∈ r.at N₃ m := by
    by_cases hg' : S.guards g = ∅
    · obtain ⟨m, hm⟩ := C.acts.initiator g hg'
      have hv : m ∈ S.voters g := by rw [L.wf.unguarded g hg']; exact L.wf.initiators_parts g hm
      refine ⟨m, .inr ⟨hg', hm⟩, .inl hm, fun n hn e y h => ?_, ?_⟩
      · -- a decline is of a guard
        obtain ⟨t, h1, h2⟩ := unwilling_vote r n m e y (.inr (.inr ⟨g, h⟩))
        obtain ⟨D, N, hf', -⟩ := r.at_loc h2
        cases hf' with
        | voteUnwilling h3 _ h4 =>
          have e := (r.inv L n).atts_fun _ _ _
            ((r.hist_mono h1.le).1 ((r.inv L t).rec_att _ _ _ h4).1)
            ((r.refs L n).declined _ _ _ _ h).2.2
          subst e
          rw [hg'] at h3; exact h3
      · obtain ⟨a, ha⟩ := C.acts.undertaken g m _ hg' hm (he N₃ (by omega) m hv)
        exact ((r.jn L N₃) m _ ha).1
    · obtain ⟨m, hm, h1, h2⟩ := votes_unwilling L C.acts hg' (u := N₃)
        fun x hx => (may N₃ (by omega)).willed x hx
      refine ⟨m, .inl hm, h1, fun n hn e y => ?_, ?_⟩
      · induction n, hn using Nat.le_induction with
        | base => exact h2 e y
        | succ n hn ih => exact nodec n (by omega) _ _ _ ih
      · rcases ((may N₃ (by omega)).willed m hm).1 with h | ⟨e, _, h, _⟩
        · exact ((r.jn L N₃) m _ h).1
        · exact ((r.jn L N₃) m _ h).1
  have hv : m ∈ S.voters g := hm.voter L.wf
  refine L.correct.fair ⟨.propose m g, N₃, fun n hn => ?_, fun n hn l hl hc => ?_⟩
  · have hcount : ∃ k, .count k ∈ r.at n m ∨ k = 0 ∧ ∀ k', .count k' ∉ r.at n m := by
      by_cases h : ∃ k, .count k ∈ r.at n m
      · obtain ⟨k, h⟩ := h; exact ⟨k, .inl h⟩
      · push Not at h; exact ⟨0, .inr ⟨rfl, h⟩⟩
    obtain ⟨k, hcount⟩ := hcount
    refine r.enabled_loc (l := .propose g) (hT m hv) (joined_stays r hn hj)
      (.propose hm hcount (fun hmg => ?_) ?_ (noprop n hn m) (fun e y => hh n hn m trivial (e, y))
        (hdec n hn)) rfl
    · rcases ((may n (by omega)).willed m hmg).1 with h | ⟨e, g', h1, h2, h3, h4⟩
      · exact .inl h
      · exact .inr ⟨e, g', h1, h2, h3, h4⟩
    · by_cases hi : m ∈ S.initiators g
      · exact .inl ⟨hi, C.acts.init_cond g m _ hi (he n (by omega) m hv)⟩
      · obtain ⟨e, h⟩ := hmay.resolve_left hi
        exact .inr ⟨hi, e, heard_stays r hn h⟩
  · cases l <;> simp [PLabel.cls] at hc
    case loc x l =>
      cases l <;> simp [Rule.cls] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨D, N, hf', he', -⟩ := r.at_loc hl
      cases hf' with
      | @propose _ k => exact noprop (n + 1) (by omega) x (k + 1) 0 (by rw [PRun.at, he', mem_upd]; simp)

/-- Proposition (Liveness in a Run with Stopped Agents): "The sequence `σ(r)` is a run of `𝒢` over
`P` that is correct for the acts that are free in `r`."  This is the second part, of the states of
`r`; `safety` is the first. -/
theorem live_freeIn [Finite Ag] (L : Live S M Δ r T) (C : Contracts S Δ) {g : A} (hg : FreeIn r T g) :
    ¬ Ev fun n => S.MayBeTaken (sigma S (r.state n)) g ∧
      ∀ x r₁, r.label n ≠ some (.loc x (.commit r₁ g)) :=
  live_of L C (holding_holds (r := r)) (fun _ hq _ _ h => .due hq h) hg.2 hg.1

/-- Corollary (Liveness with Stopped Agents): "The sequence `σ(r)` is correct for the acts that are
free of `S`." -/
theorem live_freeOf [Finite Ag] (L : Live S M Δ r T) (C : Contracts S Δ) {g : A} (hg : FreeOf S T g) :
    ¬ Ev fun n => S.MayBeTaken (sigma S (r.state n)) g ∧
      ∀ x r₁, r.label n ≠ some (.loc x (.commit r₁ g)) :=
  live_freeIn L C (hg.freeIn L)

/-- Corollary (Liveness): "For each correct run of `𝒢^P` over `P`, the sequence that it induces is a
correct run of `𝒢` over `P`." -/
theorem live_correct [Finite Ag] (L : Live S M Δ r ∅) (C : Contracts S Δ) (g : A) :
    ¬ Ev fun n => S.MayBeTaken (sigma S (r.state n)) g ∧
      ∀ x r₁, r.label n ≠ some (.loc x (.commit r₁ g)) := by
  have none : ∀ v, ¬ MayHold S (∅ : Set Ag) v := by
    intro v h
    induction h with
    | stop h => exact h
    | part _ _ _ ih => exact ih
  exact live_freeOf L C fun v _ => none v

end Grassroots.IVMAT
