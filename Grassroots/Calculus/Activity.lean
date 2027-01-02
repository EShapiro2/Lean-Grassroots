/-
Grassroots Contracts Calculus, Section 1 (the definition of a grassroots contract), Section 5,
Definition (Activity), and Theorem (Grassroots) with its proof of Appendix A.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 06c348d1,
main.tex, sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Interleaving
import Grassroots.Calculus.Meeting

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)}
  {P P' : Set Ag}

/-! ## Definition (Activity) -/

/-- The act of a transition by Act. -/
def Label.act? : Label TS Ag → Option (Act TS Ag)
  | .act a => some a
  | _ => none

/-- "The acts that a run takes, in their order, are its speech acts."
Difference: representation.  Decision 19. -/
noncomputable def Run.speechActs (r : Run W 𝒢 P) : ℕ → Option (Act TS Ag) :=
  subseq Label.act? r.label

/-- The acts of the projection on `G`: "the acts of `G` and of its supercontracts, and the acts with a
predicate of `G` in their heads.  It also has the acts that create an agent, and the acts by which an agent
undertakes the terms of a contract of `𝒢`".
Difference: reading.  Decision 21. -/
def InProjection (W : World TS Ag) (𝒢 : Set (Contract TS)) (G : Contract TS) (a : Act TS Ag) :
    Prop :=
  (a.contract = G ∨ G.IsSuper 𝒢 a.contract) ∨ (∃ l ∈ a.head W (sig 𝒢), G.HasPred 𝒢 l.atom.pred) ∨
    (a.created W).Nonempty ∨ ∃ p, ∃ K ∈ 𝒢, a.Undertakes W (sig 𝒢) p K.text

open Classical in
/-- The act, if the projection on `G` has it. -/
noncomputable def projSel (W : World TS Ag) (𝒢 : Set (Contract TS)) (G : Contract TS)
    (a : Act TS Ag) : Option (Act TS Ag) :=
  if InProjection W 𝒢 G a then some a else none

/-- "Let `G ∈ 𝒢`, and let `s` be a sequence of acts."  "The projection on `G` of `s` is its subsequence of
the acts of `G` and of its supercontracts, and the acts with a predicate of `G` in their heads."  The other
acts of it are in `InProjection`.
Difference: representation.  Decision 19. -/
noncomputable def projection (W : World TS Ag) (𝒢 : Set (Contract TS)) (G : Contract TS)
    (s : ℕ → Option (Act TS Ag)) : ℕ → Option (Act TS Ag) :=
  subseq (projSel W 𝒢 G) s

/-- "The projection on `G` of the speech acts of a correct run of `𝒢` over `P ⊂ Π` is an activity
under `G` over `P`."
Difference: widening.  Decision 15. -/
def IsActivity (W : World TS Ag) (𝒢 : Set (Contract TS)) (G : Contract TS) (P : Set Ag)
    (s : ℕ → Option (Act TS Ag)) : Prop :=
  ∃ r : Run W 𝒢 P, r.Correct ∧ s = projection W 𝒢 G r.speechActs

/-- "Its participants are the participants of its acts of `G`."
Difference: none. -/
def Participant (W : World TS Ag) (G : Contract TS) (s : ℕ → Option (Act TS Ag)) (p : Ag) : Prop :=
  ∃ k a, s k = some a ∧ a.contract = G ∧ p ∈ a.participants W

/-- "Two agents interact in it if it has an act of `G` or of a supercontract of `G` with both as participants and
with a set of guards that has each of them that is a person."  `b` is the ground instance with these guards.
Difference: reading.  Decisions 21, 232. -/
def Interact (W : World TS Ag) (𝒢 : Set (Contract TS)) (G : Contract TS)
    (s : ℕ → Option (Act TS Ag)) (p q : Ag) : Prop :=
  ∃ k a b, s k = some a ∧ (a.contract = G ∨ G.IsSuper 𝒢 a.contract) ∧
    p ∈ a.participants W ∧ q ∈ a.participants W ∧ a.Same W (sig 𝒢) b ∧ b.IsAct W 𝒢 ∧
    (W.person p → p ∈ b.guards W) ∧ (W.person q → q ∈ b.guards W)

open Classical in
/-- The subsequence of the speech acts of a run of `𝒢` over `P` that have an agent `p` as a participant: the
activity of `p` in the run, which the paper does not have since 161f9718.  Decision 19. -/
noncomputable def Run.activityOf (r : Run W 𝒢 P) (p : Ag) : ℕ → Option (Act TS Ag) :=
  subseq (fun a => if p ∈ a.participants W then some a else none) r.speechActs

/-! ## Grassroots contracts (Section 1) -/

set_option linter.dupNamespace false in
/-- "A contract is grassroots if: It has an activity for any finite set of two or more persons.
An interleaving of two activities under the contract whose sets of potential participants are
disjoint is an activity under the contract.  If the two activities are finite with participating
persons `p` of one and `q` of the other, an interleaving of them is a prefix of an activity in
which `p` and `q` interact."  The activity for a set of persons is over the set, and each of them
is a participant of it.
Difference: reading.  Decisions 22, 23, 24. -/
structure Contract.Grassroots (W : World TS Ag) (𝒢 : Set (Contract TS)) (G : Contract TS) :
    Prop where
  has : ∀ P : Set Ag, P.Finite → (∃ p ∈ P, ∃ q ∈ P, p ≠ q) → (∀ p ∈ P, W.person p) →
    ∃ s, IsActivity W 𝒢 G P s ∧ ∀ p ∈ P, Participant W G s p
  interleave : ∀ P P' : Set Ag, (∀ p, p ∈ P → p ∉ P') → ∀ s s', IsActivity W 𝒢 G P s →
    IsActivity W 𝒢 G P' s' → ∀ J : SeqInterleaving s s', IsActivity W 𝒢 G (P ∪ P') J.seq
  meet : ∀ P P' : Set Ag, (∀ p, p ∈ P → p ∉ P') → ∀ s s', IsActivity W 𝒢 G P s →
    IsActivity W 𝒢 G P' s' → SeqFinite s → SeqFinite s' → ∀ p q, Participant W G s p →
    Participant W G s' q → W.person p → W.person q → ∀ J : SeqInterleaving s s',
    ∃ u, IsActivity W 𝒢 G (P ∪ P') u ∧ SeqPrefix J.seq u ∧ Interact W 𝒢 G u p q

/-! ## The projection of the transitions of a run -/

/-- The act of a transition, if the projection on `G` has it. -/
noncomputable def actSel (W : World TS Ag) (𝒢 : Set (Contract TS)) (G : Contract TS)
    (l : Label TS Ag) : Option (Act TS Ag) :=
  (Label.act? l).bind (projSel W 𝒢 G)

theorem actSel_eq_some {G : Contract TS} {l : Label TS Ag} {a : Act TS Ag}
    (h : actSel W 𝒢 G l = some a) : l = .act a ∧ InProjection W 𝒢 G a := by
  cases l with
  | will p i => simp [actSel, Label.act?] at h
  | unwill p i => simp [actSel, Label.act?] at h
  | act b =>
    simp only [actSel, Label.act?, Option.bind_some, projSel] at h
    split_ifs at h with hb
    cases h
    exact ⟨rfl, hb⟩

theorem actSel_act {G : Contract TS} {a : Act TS Ag} (h : InProjection W 𝒢 G a) :
    actSel W 𝒢 G (.act a) = some a := by
  simp [actSel, Label.act?, projSel, h]

theorem projection_speechActs (G : Contract TS) (r : Run W 𝒢 P) :
    projection W 𝒢 G r.speechActs = subseq (actSel W 𝒢 G) r.label :=
  subseq_subseq _ _ _

theorem Run.closed (r : Run W 𝒢 P) : Closed r.label := fun n h => (r.stop n h).2

/-- An activity has the acts of `G` and of its supercontracts that its run takes. -/
theorem projection_takes {G : Contract TS} (r : Run W 𝒢 P) {n : ℕ} {a : Act TS Ag}
    (h : r.Takes n a) (ha : a.contract = G ∨ G.IsSuper 𝒢 a.contract) :
    projection W 𝒢 G r.speechActs (cnt (actSel W 𝒢 G) r.label n) = some a := by
  rw [projection_speechActs]
  exact subseq_cnt h (actSel_act (Or.inl ha))

/-! ## Runs -/

/-- The run with no transition. -/
def Run.empty (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) : Run W 𝒢 P where
  state _ := State.initial
  label _ := none
  init := rfl
  step := by intro n l h; cases h
  stop := fun _ _ => ⟨rfl, rfl⟩

/-- The first `M` transitions of a run. -/
def Run.truncate (r : Run W 𝒢 P) (M : ℕ) : Run W 𝒢 P where
  state m := r.state (min m M)
  label m := if m < M then r.label m else none
  init := by simp [r.init]
  step := by
    intro n l h
    by_cases hn : n < M
    · simp only [hn, ite_true] at h
      show Step W 𝒢 P (r.state (min n M)) l (r.state (min (n + 1) M))
      rw [Nat.min_eq_left (Nat.le_of_lt hn), Nat.min_eq_left hn]
      exact r.step n l h
    · simp [hn] at h
  stop := by
    intro n h
    show r.state (min (n + 1) M) = r.state (min n M) ∧
      (if n + 1 < M then r.label (n + 1) else none) = none
    by_cases hn : n < M
    · simp only [hn, ite_true] at h
      obtain ⟨h1, h2⟩ := r.stop n h
      rw [Nat.min_eq_left (Nat.le_of_lt hn), Nat.min_eq_left hn]
      refine ⟨h1, ?_⟩
      split_ifs
      · exact h2
      · rfl
    · have h1 : min n M = M := Nat.min_eq_right (by omega)
      have h2 : min (n + 1) M = M := Nat.min_eq_right (by omega)
      have h3 : ¬ (n + 1 < M) := by omega
      rw [h1, h2]
      simp [h3]

section
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- In a run whose acts are implied undertakings, an agent that has undertaken `G` was a participant
of an act of `G` that the run took. -/
theorem Run.undertaken_act (r : Run W 𝒢 P) {G : Contract TS} (hG : G ∈ 𝒢)
    (hr : ∀ m a, r.Takes m a → IsUndertaking 𝒢 a) {p : Ag} (n : ℕ)
    (hu : Undertaken (r.state n).conf p G.text) :
    ∃ m, m < n ∧ ∃ a, r.Takes m a ∧ a.contract = G ∧ p ∈ a.participants W := by
  induction n with
  | zero =>
    rw [r.init] at hu
    exact absurd hu (by simp [Undertaken, State.initial])
  | succ n ih =>
    by_cases hun : Undertaken (r.state n).conf p G.text
    · obtain ⟨m, hm, h⟩ := ih hun
      exact ⟨m, by omega, h⟩
    · cases hl : r.label n with
      | none =>
        rw [(r.stop n hl).1] at hu
        exact absurd hu hun
      | some l =>
        have hstep := r.step n l hl
        cases l with
        | will q i => exact absurd (by rw [Undertaken, hstep.conf_eq (by simp)] at hu; exact hu) hun
        | unwill q i =>
          exact absurd (by rw [Undertaken, hstep.conf_eq (by simp)] at hu; exact hu) hun
        | act a =>
          obtain ⟨K, hK, q, rfl⟩ := hr n a hl
          refine ⟨n, by omega, _, hl, ?_⟩
          rw [hstep.mayBeTaken.2, Undertaken, undertakeAct_head hS] at hu
          rcases (produce_undertake hS).1 hu with h | ⟨rfl, h⟩
          · exact absurd h hun
          · refine ⟨hS.s1 K hK G hG ?_, by rw [undertakeAct_participants]; rfl⟩
            simp only [undertakeAtom, textTm, Atom.mk.injEq, List.cons.injEq, Tm.const.injEq,
              Const.text.injEq, and_true, true_and] at h
            exact h.symm

/-! ## Theorem (Grassroots) -/

/-- "Every set `P ⊂ Π` of persons has an activity under `G` in which each agent of `P` is a
participant.  By Lemma (Extension) a correct run extends the following run.  Each agent of `P`
undertakes `G` and its supercontracts, the supercontracts first."  `P` is finite. -/
theorem exists_activity {G : Contract TS} (hG : G ∈ 𝒢) (hfin : P.Finite)
    (hpers : ∀ p ∈ P, W.person p) :
    ∃ s, IsActivity W 𝒢 G P s ∧ ∀ p ∈ P, Participant W G s p := by
  classical
  have key : ∀ F : Finset Ag, (∀ p ∈ F, p ∈ P) →
      ∃ s', ReachBy (IsUndertaking 𝒢) W 𝒢 P State.initial s' ∧ ∀ p ∈ F, Undertaken s'.conf p G.text := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨State.initial, Relation.ReflTransGen.refl, by simp⟩
    | insert a F ha ih =>
      intro hsub
      obtain ⟨s1, hr1, hu1⟩ := ih (fun p hp => hsub p (Finset.mem_insert_of_mem hp))
      have haP := hsub a (Finset.mem_insert_self a F)
      obtain ⟨s2, hr2, hg, hu2, -⟩ := reach_undertake_all hS haP (hpers a haP) _ G hG rfl s1
      refine ⟨s2, hr1.trans hr2, ?_⟩
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hu2
      · exact hg.undertaken (hu1 p hp)
  obtain ⟨s', hreach, hu⟩ := key hfin.toFinset (fun p hp => hfin.mem_toFinset.1 hp)
  obtain ⟨r1, L, -, hend, hL, hst, -, -, htk⟩ :=
    (Run.empty W 𝒢 P).exists_reachBy (L := 0) rfl (fun m hm => absurd hm (Nat.not_lt_zero m)) hreach
  obtain ⟨r2, ⟨n, hn, hlab, hstate⟩, hcorr⟩ := extension hS r1 ⟨L, hend⟩
  have hLn : L ≤ n := by
    by_contra hlt
    exact hL n (by omega) hn
  refine ⟨_, ⟨r2, hcorr, rfl⟩, ?_⟩
  intro p hp
  have hund : Undertaken (r1.state n).conf p G.text := by
    rw [(r1.after_stop hend n hLn).1, hst]
    exact hu p (hfin.mem_toFinset.2 hp)
  obtain ⟨m, hm, a, hta, ha, hpa⟩ :=
    r1.undertaken_act hS hG (fun m a h => htk m (Nat.zero_le m) a h) n hund
  exact ⟨_, a, projection_takes r2 ((hlab m hm).symm.trans hta) (Or.inl ha), ha, hpa⟩

variable (hdisj : ∀ p, p ∈ P → p ∉ P')
include hdisj

/-- "Take an interleaving of the two runs whose speech acts have the interleaving of the two
activities as their projection on `G`.  By Proposition (Interleaving) it is a correct run of `𝒢` over `P ∪
P'`." -/
theorem exists_run_of_interleaving {G : Contract TS} {r : Run W 𝒢 P} {r' : Run W 𝒢 P'}
    (hr : r.Correct) (hr' : r'.Correct) {s s' : ℕ → Option (Act TS Ag)}
    (hs : s = projection W 𝒢 G r.speechActs) (hs' : s' = projection W 𝒢 G r'.speechActs)
    (J : SeqInterleaving s s') :
    ∃ I : Interleaving r r', (I.run hS hdisj).Correct ∧
      subseq (actSel W 𝒢 G) (I.run hS hdisj).label = J.seq := by
  obtain ⟨I, hI⟩ := exists_interleaving_of_subseq (actSel W 𝒢 G) r.closed r'.closed
    (hs.trans (projection_speechActs G r)) (hs'.trans (projection_speechActs G r')) J
  refine ⟨I, grassroots_item1 hS hdisj I hr hr', ?_⟩
  show subseq (actSel W 𝒢 G) (Interleaving.label I) = J.seq
  rw [Interleaving.label_eq_seq]
  exact hI

/-- "By Proposition (Interleaving), an interleaving of an activity under `G` over `P` and an
activity under `G` over `P'` is an activity under `G` over `P ∪ P'`." -/
theorem activity_interleaving {G : Contract TS} {s s' : ℕ → Option (Act TS Ag)}
    (hs : IsActivity W 𝒢 G P s) (hs' : IsActivity W 𝒢 G P' s') (J : SeqInterleaving s s') :
    IsActivity W 𝒢 G (P ∪ P') J.seq := by
  obtain ⟨r, hr, hs⟩ := hs
  obtain ⟨r', hr', hs'⟩ := hs'
  obtain ⟨I, hc, hI⟩ := exists_run_of_interleaving hS hdisj hr hr' hs hs' J
  exact ⟨I.run hS hdisj, hc, by rw [projection_speechActs]; exact hI.symm⟩

omit hS hdisj in
theorem Participant.mem {G : Contract TS} {r : Run W 𝒢 P} {s : ℕ → Option (Act TS Ag)}
    (hs : s = projection W 𝒢 G r.speechActs) {p : Ag} (hp : Participant W G s p) : p ∈ P := by
  obtain ⟨k, a, hk, -, hpa⟩ := hp
  rw [hs, projection_speechActs] at hk
  obtain ⟨m, b, hb, hsel, -⟩ := subseq_eq_some.1 hk
  obtain ⟨rfl, -⟩ := actSel_eq_some hsel
  exact (r.mayBeTaken hb).parts hpa

/-- "Let the two activities be finite, and let `p` be a participant of one and `q` of the other,
each a person. …  So the interleaving of the two activities is a prefix of an activity under `G`
in which `p` and `q` interact." -/
theorem activity_meet {G : Contract TS} (hG : G ∈ 𝒢) (hsg : G.SyntacticallyGrassroots 𝒢)
    {s s' : ℕ → Option (Act TS Ag)} (hs : IsActivity W 𝒢 G P s) (hs' : IsActivity W 𝒢 G P' s')
    (hfin : SeqFinite s) (hfin' : SeqFinite s') {p q : Ag} (hp : Participant W G s p)
    (hq : Participant W G s' q) (pp : W.person p) (pq : W.person q) (J : SeqInterleaving s s') :
    ∃ u, IsActivity W 𝒢 G (P ∪ P') u ∧ SeqPrefix J.seq u ∧ Interact W 𝒢 G u p q := by
  obtain ⟨r, hr, hs⟩ := hs
  obtain ⟨r', hr', hs'⟩ := hs'
  have hpP : p ∈ P := hp.mem hs
  have hqP' : q ∈ P' := hq.mem hs'
  obtain ⟨I, -, hJ⟩ := exists_run_of_interleaving hS hdisj hr hr' hs hs' J
  generalize hR : I.run hS hdisj = R at hJ
  -- the prefix of the interleaving of the runs that has the acts of the two activities
  obtain ⟨M, hM⟩ := exists_bound_of_subseq_finite (sel := actSel W 𝒢 G) (l := R.label)
    (by rw [hJ]; exact J.seq_finite hfin hfin')
  have hpq : p ≠ q := by
    rintro rfl
    exact hdisj p hpP hqP'
  have hfin0 : (R.truncate M).Finite := ⟨M, by simp [Run.truncate]⟩
  -- by item 2 it is a prefix of a correct run in which `p` and `q` meet
  obtain ⟨r2, ⟨n, hn, hlab, -⟩, hcorr, na, a, htake, hg, hmem, hsup, -, -⟩ :=
    grassroots_item2 hS (R.truncate M) hfin0 (Or.inl hpP) (Or.inr hqP') pp pq hpq hG hsg
  have hsup' : a.contract = G ∨ G.IsSuper 𝒢 a.contract := hsup.imp id (fun h => ⟨hmem, h⟩)
  refine ⟨projection W 𝒢 G r2.speechActs, ⟨r2, hcorr, rfl⟩, ?_, ?_⟩
  · have hagree : ∀ m, m < min n M → R.label m = r2.label m := by
      intro m hm
      have h1 := hlab m (by omega)
      have h2 : m < M := by omega
      simp only [Run.truncate, h2, ite_true] at h1
      exact h1
    have hnokept : ∀ m, min n M ≤ m → ¬ Kept (actSel W 𝒢 G) R.label m := by
      intro m hm
      by_cases hmM : M ≤ m
      · exact hM m hmM
      · have h2 : n < M := by omega
        simp only [Run.truncate, h2, ite_true] at hn
        rintro ⟨b, hb, -⟩
        rw [R.closed.of_le hn (by omega)] at hb
        cases hb
    refine ⟨cnt (actSel W 𝒢 G) R.label (min n M), ?_, ?_⟩
    · intro k hk
      rw [← hJ]
      by_contra hne
      obtain ⟨m, hkm, hc⟩ := exists_kept_of_subseq_ne_none hne
      have hm : m < min n M := by
        by_contra hge
        exact hnokept m (by omega) hkm
      have h1 := cnt_mono (sel := actSel W 𝒢 G) (l := R.label) (show m + 1 ≤ min n M by omega)
      rw [cnt_succ_of_kept hkm] at h1
      omega
    · intro k hk
      rw [← hJ, projection_speechActs]
      exact subseq_eq_of_agree hagree k hk
  · have hform := (r2.mayBeTaken htake).isAct.impIn.form hS (r2.mayBeTaken htake).isAct.mem
    have hgp : p ∈ a.guards W := by rw [hg]; exact Or.inl rfl
    have hgq : q ∈ a.guards W := by rw [hg]; exact Or.inr rfl
    exact ⟨_, a, a, projection_takes r2 htake hsup', hsup', Act.guards_subset hform hgp,
      Act.guards_subset hform hgq, .refl _ _, (r2.mayBeTaken htake).isAct, fun _ => hgp, fun _ => hgq⟩

omit hdisj in
/-- Theorem (Grassroots).  "Each syntactically grassroots contract of `𝒢` is
grassroots."
Difference: widening, reading.  Decisions 15, 22, 23, 24.
Implies: `hS` is that `𝒢` is a well-formed set of contracts, as Definition (Operational semantics)
has it.  `G.Grassroots W 𝒢` is the definition of a grassroots contract of Section 1, as decisions
22 to 24 read it. -/
theorem grassroots_contracts {G : Contract TS} (hG : G ∈ 𝒢)
    (hsg : G.SyntacticallyGrassroots 𝒢) : G.Grassroots W 𝒢 where
  has := fun _ hfin _ hpers => exists_activity hS hG hfin hpers
  interleave := fun _ _ hdisj _ _ hs hs' J => activity_interleaving hS hdisj hs hs' J
  meet := fun _ _ hdisj _ _ hs hs' hfin hfin' _ _ hp hq pp pq J =>
    activity_meet hS hdisj hG hsg hs hs' hfin hfin' hp hq pp pq J

end

end Grassroots.Calculus
