/-
Grassroots Contracts Calculus, Section 5, Proposition (Runs and activities), with its proof of
Appendix A.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5,
sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Activity
import Grassroots.Calculus.Persons

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-! ## The part of a configuration at a contract -/

/-- "The part of a configuration at `G` has, for each agent `p`, the atoms of `c_p` of the
predicates of `G`, and its atoms of `undertake`."  The two configurations have the same part at
`G`. -/
def PartEq (𝒢 : Set (Contract TS)) (G : Contract TS) (c c' : Config Ag) : Prop :=
  ∀ p (A : GAtom Ag), G.HasPred 𝒢 A.pred ∨ A.pred = Pred.undertake → (A ∈ c p ↔ A ∈ c' p)

theorem PartEq.refl (G : Contract TS) (c : Config Ag) : PartEq 𝒢 G c c := fun _ _ _ => Iff.rfl

theorem PartEq.symm {G : Contract TS} {c c' : Config Ag} (h : PartEq 𝒢 G c c') :
    PartEq 𝒢 G c' c := fun p A hA => (h p A hA).symm

theorem PartEq.trans {G : Contract TS} {c c' c'' : Config Ag} (h : PartEq 𝒢 G c c')
    (h' : PartEq 𝒢 G c' c'') : PartEq 𝒢 G c c'' := fun p A hA => (h p A hA).trans (h' p A hA)

/-- An act changes the two parts alike. -/
theorem PartEq.produce {G : Contract TS} {c c' : Config Ag} (h : PartEq 𝒢 G c c')
    (hd : List (GLit Ag)) : PartEq 𝒢 G (produce c hd) (produce c' hd) := by
  intro p A hA
  simp only [Calculus.produce, Set.mem_ofPred_eq, h p A hA]

theorem PartEq.undertaken {G : Contract TS} {c c' : Config Ag} (h : PartEq 𝒢 G c c') {p : Ag}
    {T : String} (hu : Undertaken c p T) : Undertaken c' p T :=
  (h p (undertakeAtom T) (Or.inr rfl)).1 hu

/-- No local state has an atom of `person`. -/
def NoPerson (c : Config Ag) : Prop := ∀ p, ∀ A ∈ c p, A.pred ≠ Pred.person

/-- Whether an atom is true at `p` depends on the atoms of its predicate in `c_p`. -/
theorem TrueAt.congr {S : Sig} {c c' : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (h : ∀ A : GAtom Ag, A.pred = s.pred → (A ∈ c p ↔ A ∈ c' p)) (ht : TrueAt W S c p s) :
    TrueAt W S c' p s := by
  rcases ht with ⟨hp, a, ha, hinst⟩ | hc
  · refine Or.inl ⟨hp, a, ?_, hinst⟩
    rcases ha with h1 | h1 | h1
    · exact Or.inl ((h a hinst.1.symm).1 h1)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · exact Or.inr hc

/-! ## The heads and the bodies of the acts of a contract -/

section
variable (hS : Setting W 𝒢)
include hS

/-- A head literal of `undertake` of an act is `p:undertake(T)`, with `T` the canonical text of a
contract of `𝒢`: by W1 and C4, and since "the canonical texts of the contracts of `𝒢` are the
values of the type contract". -/
theorem Act.head_undertake {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag} (hl : l ∈ a.head W)
    (hp : l.atom.pred = Pred.undertake) :
    l.neg = false ∧ ∃ K ∈ 𝒢, l.atom = undertakeAtom K.text := by
  obtain ⟨h, hh, rfl⟩ := Act.mem_head.1 hl
  have hund : ∀ x T, T ∈ a.contract.text :: a.contract.supers → h = Contract.undLit x T →
      (a.headLit W h).neg = false ∧ ∃ K ∈ 𝒢, (a.headLit W h).atom = undertakeAtom K.text := by
    rintro x T hT rfl
    refine ⟨rfl, ?_⟩
    rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨_, ha.mem, by simp [Act.headLit, Contract.undLit, undertakeAtom, textTm]⟩
    · obtain ⟨K, hK, rfl, -⟩ := hS.wf.s2 _ ha.mem T hT
      exact ⟨K, hK, by simp [Act.headLit, Contract.undLit, undertakeAtom, textTm]⟩
  rcases ha.impIn with himp | ⟨n, hn, himp⟩
  · rw [himp] at hh
    simp only [Contract.impliedUndertaking, List.mem_singleton] at hh
    exact hund _ _ List.mem_cons_self hh
  · rw [himp] at hh
    rcases Contract.mem_withUndertakings_head.1 hh with hin | ⟨x, -, -, T, hT, rfl⟩
    · have hpred : h.atom.pred = Pred.undertake := hp
      have hneg : h.neg = false := by
        by_contra hne
        have : h.neg = true := by simpa using hne
        exact ((hS.wf.wf _ ha.mem).imps n hn).w1.2.2 h hin this (by rw [hpred]; exact Or.inl rfl)
      refine ⟨hneg, ?_⟩
      obtain ⟨⟨t, hargs, ht⟩, -⟩ := ((hS.wf.wf _ ha.mem).c4 n hn h hin hneg).2 hpred
      rcases ht with ⟨K, hK, rfl⟩ | ⟨v, rfl, hv⟩
      · refine ⟨K, hK, ?_⟩
        simp [Act.headLit, hargs, hpred, undertakeAtom, textTm]
      · have hty := ha.wellTyped v
        rw [himp] at hty
        obtain ⟨K, hK, hval⟩ := (hS.contract_values _ hv _).1 hty
        refine ⟨K, hK, ?_⟩
        simp [Act.headLit, hargs, hpred, undertakeAtom, hval]
    · exact hund x T hT rfl

/-- A head literal of `undertake` of an act, as the act's undertaking. -/
theorem Act.undertakes_of_head {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag}
    (hl : l ∈ a.head W) (hp : l.atom.pred = Pred.undertake) {b : Act TS Ag}
    (hb : l ∈ b.head W) : ∃ K ∈ 𝒢, b.Undertakes W l.agent K.text := by
  obtain ⟨hneg, K, hK, hat⟩ := Act.head_undertake hS ha hl hp
  refine ⟨K, hK, ?_⟩
  have : l = ⟨false, l.agent, undertakeAtom K.text⟩ := by
    cases l
    simp only at hneg hat
    subst hneg hat
    rfl
  rw [Act.Undertakes, ← this]
  exact hb

/-- By C1, a head literal of an act of `G` has a predicate of `G`, or `undertake`. -/
theorem Act.head_pred {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag} (hl : l ∈ a.head W) :
    a.contract.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake := by
  obtain ⟨h, hh, rfl⟩ := Act.mem_head.1 hl
  rcases ha.impIn.head_cases hh with ⟨n, hn, -, hin⟩ | ⟨x, T, rfl⟩
  · exact ((hS.wf.wf _ ha.mem).c1.1 n hn).1 h hin
  · exact Or.inr rfl

/-- By C1, a body literal of an act of `G` has a predicate of `G`, `undertake` or `person`. -/
theorem Act.body_pred {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : PLit Ag} (hl : l ∈ a.body W) :
    a.contract.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake ∨
      l.atom.pred = Pred.person := by
  obtain ⟨b, hb, rfl⟩ := Act.mem_body.1 hl
  rcases ha.impIn with himp | ⟨n, hn, himp⟩
  · rw [himp] at hb
    simp only [Contract.impliedUndertaking, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨T, -, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · rw [himp] at hb
    rcases ((hS.wf.wf _ ha.mem).c1.1 n hn).2 b hb with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- "An act that is not in the projection on `G` does not change the part of a configuration at
`G`.  It changes atoms of the predicates of its head, none a predicate of `G` or `undertake`." -/
theorem PartEq.of_not_inProjection {G : Contract TS} {a : Act TS Ag} (ha : a.IsAct W 𝒢)
    (hn : ¬ InProjection W 𝒢 G a) (c : Config Ag) :
    PartEq 𝒢 G c (Calculus.produce c (a.head W)) := by
  have key : ∀ (l : GLit Ag), l ∈ a.head W →
      ¬ (G.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake) := by
    intro l hl hA
    apply hn
    rcases hA with hA | hA
    · exact Or.inr (Or.inl ⟨l, hl, hA⟩)
    · obtain ⟨hneg, K, hK, hat⟩ := Act.head_undertake hS ha hl hA
      refine Or.inr (Or.inr (Or.inr ⟨l.agent, K, hK, ?_⟩))
      have : l = ⟨false, l.agent, undertakeAtom K.text⟩ := by
        cases l
        simp only at hneg hat
        subst hneg hat
        rfl
      rw [Act.Undertakes, ← this]
      exact hl
  intro p A hA
  simp only [Calculus.produce, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact Or.inl ⟨h, fun hl => key _ hl hA⟩
  · rintro (⟨h, -⟩ | hl)
    · exact h
    · exact absurd hA (key _ hl)

/-- "Whether R1, R2 and R4 hold of an act of `G` in a configuration depends on the part of the
configuration at `G` only."  The act is ready in a configuration with the same part at its
contract, if each agent that it creates has the empty local state there. -/
theorem Ready.of_partEq {a : Act TS Ag} (ha : a.IsAct W 𝒢) {c c' : Config Ag}
    (hpe : PartEq 𝒢 a.contract c c') (hc : NoPerson c) (hc' : NoPerson c')
    (hr : Ready W 𝒢 c a) (h3 : ∀ p ∈ a.created W, c' p = ∅) : Ready W 𝒢 c' a := by
  have hbody : ∀ l ∈ a.body W, ∀ A : GAtom Ag, A.pred = l.atom.pred →
      (A ∈ c l.agent ↔ A ∈ c' l.agent) := by
    intro l hl A hA
    rcases Act.body_pred hS ha hl with h | h | h
    · exact hpe _ A (Or.inl (hA ▸ h))
    · exact hpe _ A (Or.inr (hA.trans h))
    · exact ⟨fun h1 => absurd (hA.trans h) (hc _ A h1), fun h1 => absurd (hA.trans h) (hc' _ A h1)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    refine ⟨fun hneg => TrueAt.congr (hbody l hl) ((hr.body l hl).1 hneg), fun hneg ht => ?_⟩
    exact (hr.body l hl).2 hneg (TrueAt.congr (fun A hA => (hbody l hl A hA).symm) ht)
  · intro l hl
    have hiff := hpe l.agent l.atom (Act.head_pred hS ha hl)
    obtain ⟨h1, h2⟩ := hr.changes l hl
    exact ⟨fun hneg hm => h1 hneg (hiff.2 hm), fun hneg => hiff.1 (h2 hneg)⟩
  · intro p hp
    exact (hr.r2 p hp).imp hpe.undertaken id
  · intro p hp
    exact ⟨(hr.r3 p hp).1, h3 p hp⟩
  · intro p T hu K hK hT
    obtain ⟨h1, h2⟩ := hr.r4 p T hu K hK hT
    refine ⟨fun T' hT' => (h1 T' hT').imp hpe.undertaken id, fun hg hcr => ?_⟩
    exact ⟨(h2 hg hcr).1, hpe.undertaken (h2 hg hcr).2⟩

/-- Between two acts of the projection on `G`, a run does not change the part at `G`. -/
theorem Run.partEq_of_cnt_eq (r : Run W 𝒢 P) (G : Contract TS) {n n' : ℕ} (hle : n ≤ n')
    (h : cnt (actSel W 𝒢 G) r.label n = cnt (actSel W 𝒢 G) r.label n') :
    PartEq 𝒢 G (r.state n).conf (r.state n').conf := by
  induction n', hle using Nat.le_induction with
  | base => exact PartEq.refl _ _
  | succ m hm ih =>
    have h1 := cnt_mono (sel := actSel W 𝒢 G) (l := r.label) hm
    have h2 := cnt_le_succ (sel := actSel W 𝒢 G) (l := r.label) m
    have hnk : ¬ Kept (actSel W 𝒢 G) r.label m := by
      intro hk
      rw [cnt_succ_of_kept hk] at h
      omega
    refine (ih (by omega)).trans ?_
    cases hl : r.label m with
    | none => rw [(r.stop m hl).1]; exact PartEq.refl _ _
    | some l =>
      have hstep := r.step m l hl
      cases l with
      | will p i =>
        rw [show (r.state (m + 1)).conf = (r.state m).conf from
          funext fun q => hstep.conf_eq (fun a h => by cases h)]
        exact PartEq.refl _ _
      | unwill p i =>
        rw [show (r.state (m + 1)).conf = (r.state m).conf from
          funext fun q => hstep.conf_eq (fun a h => by cases h)]
        exact PartEq.refl _ _
      | act a =>
        obtain ⟨hmt, hst⟩ := hstep.mayBeTaken
        rw [hst]
        apply PartEq.of_not_inProjection hS hmt.isAct
        intro hin
        exact hnk ⟨_, hl, by rw [actSel_act hin]; simp⟩

theorem Run.partEq_of_cnt_eq' (r : Run W 𝒢 P) (G : Contract TS) {n n' : ℕ}
    (h : cnt (actSel W 𝒢 G) r.label n = cnt (actSel W 𝒢 G) r.label n') :
    PartEq 𝒢 G (r.state n).conf (r.state n').conf := by
  rcases Nat.le_total n n' with hle | hle
  · exact r.partEq_of_cnt_eq hS G hle h
  · exact (r.partEq_of_cnt_eq hS G hle h.symm).symm

omit hS in
/-- No local state of a run has an atom of `person`, by C4. -/
theorem Run.noPerson (hW : ContractSet.WellFormed 𝒢) (r : Run W 𝒢 P) (n : ℕ) :
    NoPerson (r.state n).conf := by
  refine r.induction (Inv := fun s => NoPerson s.conf) (fun p A hA => absurd hA (by simp [State.initial])) ?_ n
  intro n l hl ih
  have hstep := r.step n l hl
  cases l with
  | will p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih
  | unwill p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih
  | act a =>
    obtain ⟨hmt, hst⟩ := hstep.mayBeTaken
    rw [hst]
    intro p A hA
    rcases hA with ⟨h1, -⟩ | h1
    · exact ih p A h1
    · exact Act.head_not_person hW hmt.isAct h1 rfl

end

/-! ## The configurations of the sequence -/

/-- The configuration after the first `k` acts of the sequence `s`. -/
noncomputable def confSeq (W : World TS Ag) (s : ℕ → Option (Act TS Ag)) : ℕ → Config Ag
  | 0 => fun _ => ∅
  | k + 1 => match s k with
    | some a => produce (confSeq W s k) (a.head W)
    | none => confSeq W s k

theorem confSeq_some {s : ℕ → Option (Act TS Ag)} {k : ℕ} {a : Act TS Ag} (h : s k = some a) :
    confSeq W s (k + 1) = produce (confSeq W s k) (a.head W) := by
  simp [confSeq, h]

theorem confSeq_none {s : ℕ → Option (Act TS Ag)} {k : ℕ} (h : s k = none) :
    confSeq W s (k + 1) = confSeq W s k := by
  simp [confSeq, h]

section
variable (hS : Setting W 𝒢) {s : ℕ → Option (Act TS Ag)}
  (hacts : ∀ k a, s k = some a → a.IsAct W 𝒢)
include hS hacts

theorem confSeq_noPerson (k : ℕ) : NoPerson (confSeq W s k) := by
  induction k with
  | zero => intro p A hA; exact absurd hA (by simp [confSeq])
  | succ k ih =>
    cases hk : s k with
    | none => rw [confSeq_none hk]; exact ih
    | some a =>
      rw [confSeq_some hk]
      intro p A hA
      rcases hA with ⟨h1, -⟩ | h1
      · exact ih p A h1
      · exact Act.head_not_person hS.wf (hacts k a hk) h1 rfl

/-- "`undertake` is persistent." -/
theorem confSeq_undertaken {k k' : ℕ} (hle : k ≤ k') {p : Ag} {T : String}
    (hu : Undertaken (confSeq W s k) p T) : Undertaken (confSeq W s k') p T := by
  induction k', hle using Nat.le_induction with
  | base => exact hu
  | succ m _ ih =>
    cases hk : s m with
    | none => rw [confSeq_none hk]; exact ih
    | some a =>
      rw [confSeq_some hk]
      refine Or.inl ⟨ih, fun hl => ?_⟩
      have := (Act.head_undertake hS (hacts m a hk) hl rfl).1
      cases this

variable {G : Contract TS} (r : Run W 𝒢 P)
  (hproj : projection W 𝒢 G s = projection W 𝒢 G r.speechActs)
include hproj

omit hacts in
/-- The run takes the next act of the sequence, if the projection on `G` has it, in a
configuration with the same part at `G`. -/
theorem exists_takes_of_part {k : ℕ} {x : Act TS Ag} (hk : s k = some x)
    (hin : InProjection W 𝒢 G x)
    (ih : ∃ n, cnt (actSel W 𝒢 G) r.label n = cnt (projSel W 𝒢 G) s k ∧
      PartEq 𝒢 G (confSeq W s k) (r.state n).conf) :
    ∃ n, r.Takes n x ∧ cnt (actSel W 𝒢 G) r.label n = cnt (projSel W 𝒢 G) s k ∧
      PartEq 𝒢 G (confSeq W s k) (r.state n).conf := by
  obtain ⟨n, hn, hpe⟩ := ih
  have hsel : projSel W 𝒢 G x = some x := by simp [projSel, hin]
  have h1 : projection W 𝒢 G s (cnt (projSel W 𝒢 G) s k) = some x := subseq_cnt hk hsel
  rw [hproj, projection_speechActs] at h1
  obtain ⟨n', b, hb, hbsel, hc⟩ := subseq_eq_some.1 h1
  obtain ⟨rfl, -⟩ := actSel_eq_some hbsel
  exact ⟨n', hb, hc, hpe.trans (r.partEq_of_cnt_eq' hS G (hn.trans hc.symm))⟩

/-- "For each `G`, the part at `G` of the configuration of `r` is then the part at `G` of the
configuration of `r_G` after the same number of acts of the projection on `G`." -/
theorem part_inv (k : ℕ) :
    ∃ n, cnt (actSel W 𝒢 G) r.label n = cnt (projSel W 𝒢 G) s k ∧
      PartEq 𝒢 G (confSeq W s k) (r.state n).conf := by
  induction k with
  | zero => exact ⟨0, rfl, by rw [r.init]; exact PartEq.refl _ _⟩
  | succ k ih =>
    cases hk : s k with
    | none =>
      have hnk : ¬ Kept (projSel W 𝒢 G) s k := by
        rintro ⟨b, hb, -⟩
        rw [hk] at hb
        cases hb
      rw [confSeq_none hk, cnt_succ_of_not_kept hnk]
      exact ih
    | some x =>
      rw [confSeq_some hk]
      by_cases hin : InProjection W 𝒢 G x
      · obtain ⟨n, htk, hc, hpe⟩ := exists_takes_of_part hS r hproj hk hin ih
        have hkept : Kept (projSel W 𝒢 G) s k := ⟨x, hk, by simp [projSel, hin]⟩
        have hkept' : Kept (actSel W 𝒢 G) r.label n := ⟨_, htk, by rw [actSel_act hin]; simp⟩
        refine ⟨n + 1, by rw [cnt_succ_of_kept hkept, cnt_succ_of_kept hkept', hc], ?_⟩
        rw [(r.step n _ htk).mayBeTaken.2]
        exact hpe.produce _
      · obtain ⟨n, hn, hpe⟩ := ih
        have hnk : ¬ Kept (projSel W 𝒢 G) s k := by
          rintro ⟨b, hb, hsel⟩
          rw [hk] at hb
          cases hb
          exact hsel (by simp [projSel, hin])
        refine ⟨n, by rw [cnt_succ_of_not_kept hnk]; exact hn, ?_⟩
        exact (PartEq.of_not_inProjection hS (hacts k x hk) hin _).symm.trans hpe

end

/-! ## The acts of the sequence are ready -/

section
variable (hS : Setting W 𝒢) {s : ℕ → Option (Act TS Ag)}
  (hacts : ∀ k a, s k = some a → a.IsAct W 𝒢)
  (hall : ∀ G ∈ 𝒢, IsActivity W 𝒢 G P (projection W 𝒢 G s))
include hS hacts hall

/-- "Let `x` be the next act of `s`, of a contract `G`.  It is in the projection of `s` on `G`,
so `r_G` takes it, in a configuration with the same part at `G` …  So R1, R2 and R4 hold of `x`
in the last configuration `c` of `r`. …  So R3 holds of `x` in `c`."  Each guard of `x` is a
person with a Will of its volition in `r_G`, so the volition is over `P`. -/
theorem ready_confSeq {k : ℕ} {x : Act TS Ag} (hk : s k = some x)
    (h3 : ∀ p, (confSeq W s k p).Nonempty → ∃ T, Undertaken (confSeq W s k) p T) :
    Ready W 𝒢 (confSeq W s k) x ∧ ∀ q ∈ x.guards W, W.person q ∧ (x.volition W).Over P := by
  have hx := hacts k x hk
  obtain ⟨r, -, hproj⟩ := hall _ hx.mem
  obtain ⟨n, htk, -, hpe⟩ := exists_takes_of_part hS r hproj hk (Or.inl (Or.inl rfl))
    (part_inv hS hacts r hproj k)
  have hmt := r.mayBeTaken htk
  refine ⟨Ready.of_partEq hS hx hpe.symm (r.noPerson hS.wf n) (confSeq_noPerson hS hacts k)
    hmt.ready ?_, ?_⟩
  · intro p hp
    by_contra hne
    obtain ⟨T, hT⟩ := h3 p (Set.ne_empty_iff_nonempty.1 hne)
    have := hpe.undertaken hT
    rw [Undertaken, (hmt.ready.r3 p hp).2] at this
    exact this
  · intro q hq
    have := (r.isOver hS.wf n).wills _ (hmt.willed q hq)
    exact ⟨this.2.1, this.2.2.2.1⟩

/-- An agent with an atom in its local state has undertaken a contract. -/
theorem confSeq_undertakes (k : ℕ) :
    ∀ p, (confSeq W s k p).Nonempty → ∃ T, Undertaken (confSeq W s k) p T := by
  induction k with
  | zero => rintro p ⟨A, hA⟩; exact absurd hA (by simp [confSeq])
  | succ k ih =>
    cases hk : s k with
    | none => rw [confSeq_none hk]; exact ih
    | some x =>
      have hr := (ready_confSeq hS hacts hall hk ih).1
      rintro p ⟨A, hA⟩
      by_cases hne : (confSeq W s k p).Nonempty
      · obtain ⟨T, hT⟩ := ih p hne
        exact ⟨T, confSeq_undertaken hS hacts (Nat.le_succ k) hT⟩
      · rw [confSeq_some hk] at hA ⊢
        rcases hA with ⟨h1, -⟩ | h1
        · exact absurd ⟨A, h1⟩ hne
        · have hp : p ∈ x.participants W := Act.head_agent_mem h1
          rcases hr.r2 p hp with hu | hu
          · exact absurd ⟨_, hu⟩ hne
          · exact ⟨_, Or.inr hu⟩

end

/-! ## The run of the sequence

"We define a run `r` of `𝒢` over `P` whose speech acts are `s`."  Before each act of `s` each
guard of the act wills its volition.  "After each act of `r` every `W_p` is empty." -/

section Machine
variable (W : World TS Ag) (s : ℕ → Option (Act TS Ag))

open Classical in
/-- The guards of act `k` of the sequence, each once. -/
noncomputable def gList (k : ℕ) : List Ag :=
  match s k with
  | some a => (a.imp.guards.map fun x => W.agentOf (a.val x)).dedup
  | none => []

/-- The volition of act `k` of the sequence. -/
def gVol (k : ℕ) : Volition Ag :=
  match s k with
  | some a => a.volition W
  | none => ⟨∅, ∅⟩

/-- Before transition `n` the run has taken `k` acts, and `j` guards of the next act have willed
its volition. -/
noncomputable def mach : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => match s (mach n).1 with
    | none => mach n
    | some _ => if (mach n).2 < (gList W s (mach n).1).length then ((mach n).1, (mach n).2 + 1)
        else ((mach n).1 + 1, 0)

/-- The wills of the first `j` guards of act `k`. -/
def willsAt (k j : ℕ) : Set (Ag × Volition Ag) :=
  {x | ∃ m, m < j ∧ (gList W s k)[m]? = some x.1 ∧ x.2 = gVol W s k}

/-- The states of the run. -/
noncomputable def mState (n : ℕ) : State Ag :=
  ⟨confSeq W s (mach W s n).1, willsAt W s (mach W s n).1 (mach W s n).2⟩

/-- The transitions of the run. -/
noncomputable def mLabel (n : ℕ) : Option (Label TS Ag) :=
  match s (mach W s n).1 with
  | none => none
  | some a => match (gList W s (mach W s n).1)[(mach W s n).2]? with
    | some q => some (.will q (a.volition W))
    | none => some (.act a)

variable {W s}

theorem gList_none {k : ℕ} (h : s k = none) : gList W s k = [] := by simp [gList, h]

open Classical in
theorem mem_gList {k : ℕ} {a : Act TS Ag} (h : s k = some a) {q : Ag} :
    q ∈ gList W s k ↔ q ∈ a.guards W := by
  simp [gList, h, Act.guards]

open Classical in
theorem gList_nodup (k : ℕ) : (gList W s k).Nodup := by
  cases h : s k with
  | none => simp [gList, h]
  | some a => simp only [gList, h]; exact List.nodup_dedup _

theorem gVol_some {k : ℕ} {a : Act TS Ag} (h : s k = some a) : gVol W s k = a.volition W := by
  simp [gVol, h]

theorem willsAt_zero (k : ℕ) : willsAt W s k 0 = ∅ := by
  ext x
  simp [willsAt]

theorem willsAt_succ {k j : ℕ} {a : Act TS Ag} {q : Ag} (hk : s k = some a)
    (hq : (gList W s k)[j]? = some q) :
    willsAt W s k (j + 1) = insert (q, a.volition W) (willsAt W s k j) := by
  ext ⟨p, i⟩
  rw [Set.mem_insert_iff]
  constructor
  · rintro ⟨m, hm, hmq, hv⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · exact Or.inr ⟨m, h, hmq, hv⟩
    · left
      have h1 : q = p := Option.some.inj (hq.symm.trans hmq)
      have h2 : i = a.volition W := hv.trans (gVol_some hk)
      rw [h1, h2]
  · rintro (h | ⟨m, hm, hmq, hv⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨j, Nat.lt_succ_self j, hq, (gVol_some hk).symm⟩
    · exact ⟨m, Nat.lt_succ_of_lt hm, hmq, hv⟩

theorem mach_none {n k j : ℕ} (hm : mach W s n = (k, j)) (hk : s k = none) :
    mach W s (n + 1) = (k, j) := by
  simp [mach, hm, hk]

theorem mach_will {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j)) (hk : s k = some a)
    (hj : j < (gList W s k).length) : mach W s (n + 1) = (k, j + 1) := by
  simp [mach, hm, hk, hj]

theorem mach_act {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j)) (hk : s k = some a)
    (hj : ¬ j < (gList W s k).length) : mach W s (n + 1) = (k + 1, 0) := by
  simp [mach, hm, hk, hj]

theorem mLabel_none {n k j : ℕ} (hm : mach W s n = (k, j)) (hk : s k = none) :
    mLabel W s n = none := by
  simp [mLabel, hm, hk]

theorem mLabel_will {n k j : ℕ} {a : Act TS Ag} {q : Ag} (hm : mach W s n = (k, j))
    (hk : s k = some a) (hq : (gList W s k)[j]? = some q) :
    mLabel W s n = some (.will q (a.volition W)) := by
  simp [mLabel, hm, hk, hq]

theorem mLabel_act {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j))
    (hk : s k = some a) (hq : (gList W s k)[j]? = none) : mLabel W s n = some (.act a) := by
  simp [mLabel, hm, hk, hq]

theorem mState_eq {n k j : ℕ} (hm : mach W s n = (k, j)) :
    mState W s n = ⟨confSeq W s k, willsAt W s k j⟩ := by
  simp [mState, hm]

variable (W s)

theorem mach_le (n : ℕ) : (mach W s n).2 ≤ (gList W s (mach W s n).1).length := by
  induction n with
  | zero => simp [mach]
  | succ n ih =>
    rcases hm : mach W s n with ⟨k, j⟩
    rw [hm] at ih
    cases hk : s k with
    | none => rw [mach_none hm hk]; exact ih
    | some a =>
      by_cases hj : j < (gList W s k).length
      · rw [mach_will hm hk hj]; exact hj
      · rw [mach_act hm hk hj]; exact Nat.zero_le _

theorem mach_fst_le_succ (n : ℕ) : (mach W s n).1 ≤ (mach W s (n + 1)).1 := by
  rcases hm : mach W s n with ⟨k, j⟩
  cases hk : s k with
  | none => rw [mach_none hm hk]
  | some a =>
    by_cases hj : j < (gList W s k).length
    · rw [mach_will hm hk hj]
    · rw [mach_act hm hk hj]; exact Nat.le_succ k

theorem mach_fst_mono {n n' : ℕ} (h : n ≤ n') : (mach W s n).1 ≤ (mach W s n').1 := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (mach_fst_le_succ W s m)

variable {W s}

theorem mach_add {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j)) (hk : s k = some a)
    (d : ℕ) (hd : j + d ≤ (gList W s k).length) : mach W s (n + d) = (k, j + d) := by
  induction d with
  | zero => exact hm
  | succ d ih =>
    have e := ih (by omega)
    rw [← Nat.add_assoc, mach_will e hk (by omega)]
    rfl

/-- The run takes each act of the sequence. -/
theorem exists_act (hcl : Closed s) {k : ℕ} {a : Act TS Ag} (hk : s k = some a) :
    ∃ n, mLabel W s n = some (.act a) ∧ mach W s n = (k, (gList W s k).length) ∧
      mach W s (n + 1) = (k + 1, 0) := by
  have walk : ∀ k n a, mach W s n = (k, 0) → s k = some a →
      ∃ n', mLabel W s n' = some (.act a) ∧ mach W s n' = (k, (gList W s k).length) ∧
        mach W s (n' + 1) = (k + 1, 0) := by
    intro k n a hm hk
    have e := mach_add hm hk (gList W s k).length (by omega)
    rw [Nat.zero_add] at e
    exact ⟨_, mLabel_act e hk (List.getElem?_eq_none (le_refl _)), e,
      mach_act e hk (lt_irrefl _)⟩
  have start : ∀ k, (∀ i, i < k → s i ≠ none) → ∃ n, mach W s n = (k, 0) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, by simp [mach]⟩
    | succ k ih =>
      intro h
      obtain ⟨n, hn⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (h k (Nat.lt_succ_self k))
      obtain ⟨n', -, -, h'⟩ := walk k n b hn hb
      exact ⟨n' + 1, h'⟩
  obtain ⟨n, hn⟩ := start k (fun i hi hnone => by
    rw [hcl.of_le hnone (Nat.le_of_lt hi)] at hk
    cases hk)
  exact walk k n a hn hk

variable (W s)

/-- From each place on, the run has a state in which every `W_p` is empty. -/
theorem exists_zero (n0 : ℕ) : ∃ n, n0 ≤ n ∧ (mach W s n).2 = 0 := by
  rcases hm : mach W s n0 with ⟨k, j⟩
  have hle : j ≤ (gList W s k).length := by
    have := mach_le W s n0
    rw [hm] at this
    exact this
  cases hk : s k with
  | none =>
    rw [gList_none hk] at hle
    exact ⟨n0, le_rfl, by rw [hm]; exact Nat.le_zero.1 hle⟩
  | some a =>
    have e := mach_add hm hk ((gList W s k).length - j) (by omega)
    have h1 := mach_act e hk (by omega)
    exact ⟨n0 + ((gList W s k).length - j) + 1, by omega, by rw [h1]⟩

theorem cnt_mLabel (n : ℕ) : cnt Label.act? (mLabel W s) n = (mach W s n).1 := by
  induction n with
  | zero => simp [cnt, mach]
  | succ n ih =>
    rcases hm : mach W s n with ⟨k, j⟩
    rw [hm] at ih
    cases hk : s k with
    | none =>
      have hnk : ¬ Kept Label.act? (mLabel W s) n := by
        rintro ⟨b, hb, -⟩
        rw [mLabel_none hm hk] at hb
        cases hb
      rw [cnt_succ_of_not_kept hnk, mach_none hm hk, ih]
    | some a =>
      cases hq : (gList W s k)[j]? with
      | some q =>
        have hnk : ¬ Kept Label.act? (mLabel W s) n := by
          rintro ⟨b, hb, hsel⟩
          rw [mLabel_will hm hk hq] at hb
          cases hb
          exact hsel rfl
        rw [cnt_succ_of_not_kept hnk, mach_will hm hk (List.getElem?_eq_some_iff.1 hq).1, ih]
      | none =>
        have hkept : Kept Label.act? (mLabel W s) n :=
          ⟨_, mLabel_act hm hk hq, by simp [Label.act?]⟩
        rw [cnt_succ_of_kept hkept, mach_act hm hk (by
          have := List.getElem?_eq_none_iff.1 hq; omega), ih]

variable {W s}

/-- "A run `r` of `𝒢` over `P` whose speech acts are `s`." -/
theorem subseq_mLabel (hcl : Closed s) : subseq Label.act? (mLabel W s) = s := by
  funext k
  cases hk : s k with
  | some a =>
    obtain ⟨n, hl, hm, -⟩ := exists_act hcl hk
    have := subseq_cnt (sel := Label.act?) hl (x := a) rfl
    rw [cnt_mLabel, hm] at this
    exact this
  | none =>
    by_contra hne
    obtain ⟨m, ⟨b, hb, -⟩, hc⟩ := exists_kept_of_subseq_ne_none hne
    rw [cnt_mLabel] at hc
    rcases hm : mach W s m with ⟨k', j⟩
    rw [hm] at hc
    simp only at hc
    subst hc
    rw [mLabel_none hm hk] at hb
    cases hb

/-- A transition that takes an act takes the next act of the sequence. -/
theorem mLabel_eq_act {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j))
    (h : mLabel W s n = some (.act a)) : s k = some a ∧ mach W s (n + 1) = (k + 1, 0) := by
  cases hk : s k with
  | none => rw [mLabel_none hm hk] at h; cases h
  | some b =>
    cases hq : (gList W s k)[j]? with
    | some q => rw [mLabel_will hm hk hq] at h; cases h
    | none =>
      rw [mLabel_act hm hk hq] at h
      cases h
      exact ⟨rfl, mach_act hm hk (by have := List.getElem?_eq_none_iff.1 hq; omega)⟩

variable (hW : ContractSet.WellFormed 𝒢)
  (hgood : ∀ k a, s k = some a → a.IsAct W 𝒢 ∧ a.participants W ⊆ P ∧
    Ready W 𝒢 (confSeq W s k) a ∧ ∀ q ∈ a.guards W, W.person q ∧ (a.volition W).Over P)
include hW hgood

/-- "So `x` is ready in `c` …  So its volition is over `P`, and it may be taken after a Will of
its volition for each of its guards.  Taking it empties every `W_p`." -/
theorem mStep (n : ℕ) (l : Label TS Ag) (hl : mLabel W s n = some l) :
    Step W 𝒢 P (mState W s n) l (mState W s (n + 1)) := by
  rcases hm : mach W s n with ⟨k, j⟩
  cases hk : s k with
  | none => rw [mLabel_none hm hk] at hl; cases hl
  | some a =>
    obtain ⟨hact, hparts, hready, hg⟩ := hgood k a hk
    cases hq : (gList W s k)[j]? with
    | some q =>
      rw [mLabel_will hm hk hq] at hl
      cases hl
      obtain ⟨hj, hjq⟩ := List.getElem?_eq_some_iff.1 hq
      have hqm : q ∈ a.guards W := (mem_gList hk).1 (List.mem_of_getElem? hq)
      rw [mState_eq hm, mState_eq (mach_will hm hk hj), willsAt_succ hk hq]
      refine Step.will ⟨a, hact, rfl⟩ (hg q hqm).2
        (Act.guards_subset (hact.impIn.form hW hact.mem) hqm) (hg q hqm).1 ?_
      rintro ⟨m, hm', hmq, -⟩
      obtain ⟨hm1, hmq'⟩ := List.getElem?_eq_some_iff.1 hmq
      have := ((gList_nodup (W := W) (s := s) k).getElem_inj_iff (hi := hm1) (hj := hj)).1
        (hmq'.trans hjq.symm)
      omega
    | none =>
      have hj : ¬ j < (gList W s k).length := by
        have := List.getElem?_eq_none_iff.1 hq; omega
      rw [mLabel_act hm hk hq] at hl
      cases hl
      have hw : willsAt W s (k + 1) 0 = {x ∈ willsAt W s k j | x.2 ≠ a.volition W} := by
        rw [willsAt_zero]
        ext x
        constructor
        · intro h; cases h
        · rintro ⟨⟨m, -, -, hv⟩, hne⟩
          exact hne (hv.trans (gVol_some hk))
      rw [mState_eq hm, mState_eq (mach_act hm hk hj), confSeq_some hk, hw]
      refine Step.act (s := ⟨confSeq W s k, willsAt W s k j⟩) ⟨hact, hparts, hready, ?_⟩
      intro q hq'
      obtain ⟨m, hm'⟩ := List.mem_iff_getElem?.1 ((mem_gList hk).2 hq')
      exact ⟨m, by have := (List.getElem?_eq_some_iff.1 hm').1; omega, hm', (gVol_some hk).symm⟩

/-- The run of the sequence. -/
noncomputable def mRun : Run W 𝒢 P where
  state := mState W s
  label := mLabel W s
  init := by
    rw [mState_eq (k := 0) (j := 0) (by simp [mach]), willsAt_zero]
    rfl
  step := mStep hW hgood
  stop := by
    intro n hl
    rcases hm : mach W s n with ⟨k, j⟩
    have hk : s k = none := by
      cases hk : s k with
      | none => rfl
      | some a =>
        cases hq : (gList W s k)[j]? with
        | some q => rw [mLabel_will hm hk hq] at hl; cases hl
        | none => rw [mLabel_act hm hk hq] at hl; cases hl
    have h1 := mach_none hm hk
    exact ⟨by rw [mState_eq hm, mState_eq h1], mLabel_none h1 hk⟩

end Machine

/-! ## The run is correct -/

section
variable (hS : Setting W 𝒢) {s : ℕ → Option (Act TS Ag)} (hcl : Closed s)
  (hacts : ∀ k a, s k = some a → a.IsAct W 𝒢)
  (hall : ∀ G ∈ 𝒢, IsActivity W 𝒢 G P (projection W 𝒢 G s))
  (H : ∀ a b : Act TS Ag, a.IsAct W 𝒢 → b.IsAct W 𝒢 → a.volition W = b.volition W →
    a.imp.guards = [] → b.imp.guards = [] → (⟨a.contract, b.imp, b.val⟩ : Act TS Ag).IsAct W 𝒢)
include hS hcl hacts hall H

/-- "We show that `r` is correct." -/
theorem correct_of_mState (r : Run W 𝒢 P) (hst : ∀ n, r.state n = mState W s n)
    (hlab : r.label = mLabel W s) : r.Correct := by
  rintro ⟨i, n0, hen, hno⟩
  obtain ⟨n1, hn1, hz1⟩ := exists_zero W s n0
  -- "In a state of the suffix in which every `W_p` is empty, an act with volition `i` that may
  -- be taken has no guard."
  have hguard : ∀ n, (mach W s n).2 = 0 → ∀ a : Act TS Ag, MayBeTaken W 𝒢 P (r.state n) a →
      a.imp.guards = [] := by
    intro n hz a hmt
    by_contra hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have hw := hmt.willed _ ⟨x, hx, rfl⟩
    rw [hst n] at hw
    obtain ⟨m, hm, -⟩ := hw
    rw [hz] at hm
    exact Nat.not_lt_zero m hm
  obtain ⟨a0, hv0, hmt0⟩ := hen n1 hn1
  subst hv0
  have hg0 := hguard n1 hz1 a0 hmt0
  have hGm : a0.contract ∈ 𝒢 := hmt0.isAct.mem
  -- "So it may be taken wherever it is ready, and its participants have undertaken its
  -- contract."
  have hU0 : ∀ p ∈ a0.participants W,
      Undertaken (confSeq W s (mach W s n1).1) p a0.contract.text := by
    intro p hp
    have hr := hmt0.ready
    rw [hst n1] at hr
    rcases hr.r2 p hp with hu | hu
    · exact hu
    · refine ((hr.r4 p _ hu _ hGm rfl).2 ?_ ?_).2
      · rintro ⟨x, hx, -⟩
        rw [hg0] at hx
        cases hx
      · rintro ⟨x, hc, -⟩
        exact hc.1 hg0
  -- "In each such state an act of `G` with volition `i` and no guard is ready."
  have hZ : ∀ n, n1 ≤ n → (mach W s n).2 = 0 → ∃ b : Act TS Ag,
      b.volition W = a0.volition W ∧ b.contract = a0.contract ∧ b.IsAct W 𝒢 ∧ b.imp.guards = [] ∧
        b.participants W ⊆ P ∧ Ready W 𝒢 (confSeq W s (mach W s n).1) b := by
    intro n hn hz
    obtain ⟨a, hv, hmt⟩ := hen n (hn1.trans hn)
    have hg := hguard n hz a hmt
    have hr := hmt.ready
    rw [hst n] at hr
    have hU : ∀ p ∈ a.participants W,
        Undertaken (confSeq W s (mach W s n).1) p a0.contract.text := by
      intro p hp
      have hpp : a.participants W = a0.participants W := congrArg Volition.parts hv
      rw [hpp] at hp
      exact confSeq_undertaken hS hacts (mach_fst_mono W s hn) (hU0 p hp)
    refine ⟨⟨a0.contract, a.imp, a.val⟩, hv, rfl, H a0 a hmt0.isAct hmt.isAct hv.symm hg0 hg, hg,
      hmt.parts, ?_⟩
    refine ⟨hr.body, hr.changes, fun p hp => Or.inl (hU p hp), ?_, ?_⟩
    · rintro p ⟨x, hc, -⟩
      exact absurd hg hc.1
    · intro p T hu K hK hT
      have hpm : p ∈ Act.participants W ⟨a0.contract, a.imp, a.val⟩ := Act.head_agent_mem hu
      exact ⟨(hr.r4 p T hu K hK hT).1, fun hgd hcr =>
        ⟨((hr.r4 p T hu K hK hT).2 hgd hcr).1, hU p hpm⟩⟩
  -- "The part at `G` of each configuration of a suffix of `r_G` is the part at `G` of such a
  -- state of `r`."
  obtain ⟨rG, hcorr, hproj⟩ := hall _ hGm
  obtain ⟨nG, hnG, -⟩ := part_inv hS hacts rG hproj (mach W s n1).1
  apply hcorr
  refine ⟨a0.volition W, nG, fun n hn => ?_, fun n hn a' htk hv' => ?_⟩
  · have hmono := cnt_mono (sel := actSel W 𝒢 a0.contract) (l := rG.label) hn
    obtain ⟨n', hn', hz', hc'⟩ : ∃ n', n1 ≤ n' ∧ (mach W s n').2 = 0 ∧
        cnt (projSel W 𝒢 a0.contract) s (mach W s n').1 =
          cnt (actSel W 𝒢 a0.contract) rG.label n := by
      rcases Nat.eq_or_lt_of_le hmono with he | hlt
      · exact ⟨n1, le_rfl, hz1, hnG.symm.trans he⟩
      · obtain ⟨n'', -, hk'', hc''⟩ := exists_kept_of_lt_cnt (sel := actSel W 𝒢 a0.contract)
          (l := rG.label) (n := n) (k := cnt (actSel W 𝒢 a0.contract) rG.label n - 1) (by omega)
        have h1 := hk''.subseq_ne_none
        rw [hc'', ← projection_speechActs, ← hproj] at h1
        obtain ⟨j, hkj, hcj⟩ := exists_kept_of_subseq_ne_none h1
        obtain ⟨x, hx, -⟩ := id hkj
        obtain ⟨n3, -, -, hn3⟩ := exists_act (W := W) hcl hx
        refine ⟨n3 + 1, ?_, by rw [hn3], ?_⟩
        · by_contra hlt'
          have h2 := mach_fst_mono W s (show n3 + 1 ≤ n1 by omega)
          rw [hn3] at h2
          have h3 := cnt_mono (sel := projSel W 𝒢 a0.contract) (l := s) h2
          rw [cnt_succ_of_kept hkj] at h3
          omega
        · rw [hn3]
          show cnt (projSel W 𝒢 a0.contract) s (j + 1) = _
          rw [cnt_succ_of_kept hkj, hcj]
          omega
    obtain ⟨b, hvb, hbG, hbact, hbg, hbP, hbr⟩ := hZ n' hn' hz'
    obtain ⟨n2, hn2, hpe2⟩ := part_inv hS hacts rG hproj (mach W s n').1
    have hpe : PartEq 𝒢 b.contract (confSeq W s (mach W s n').1) (rG.state n).conf := by
      rw [hbG]
      exact hpe2.trans (rG.partEq_of_cnt_eq' hS _ (hn2.trans hc'))
    refine ⟨b, hvb, hbact, hbP, ?_, ?_⟩
    · refine Ready.of_partEq hS hbact hpe (confSeq_noPerson hS hacts _) (rG.noPerson hS.wf n)
        hbr ?_
      rintro p ⟨x, hc, -⟩
      exact absurd hbg hc.1
    · rintro q ⟨x, hx, -⟩
      rw [hbg] at hx
      cases hx
  -- "An act with volition `i` has the head of an act of `G`, which has a predicate of `G`, so
  -- it is in the projection on `G`.  The run `r` takes none in its suffix, so `r_G` takes none
  -- in its suffix."
  · have hform := hmt0.isAct.impIn.form hS.wf hmt0.isAct.mem
    obtain ⟨h0, hh0⟩ := List.exists_mem_of_ne_nil _ hform.1
    have hl0 : a0.headLit W h0 ∈ a0.head W := Act.mem_head.2 ⟨h0, hh0, rfl⟩
    have hl0' : a0.headLit W h0 ∈ a'.head W := by
      have := congrArg Volition.head hv'
      exact (Set.ext_iff.1 this _).2 hl0
    have hin : InProjection W 𝒢 a0.contract a' := by
      rcases Act.head_pred hS hmt0.isAct hl0 with h | h
      · exact Or.inr (Or.inl ⟨_, hl0', h⟩)
      · obtain ⟨K, hK, hu⟩ := Act.undertakes_of_head hS hmt0.isAct hl0 h hl0'
        exact Or.inr (Or.inr (Or.inr ⟨_, K, hK, hu⟩))
    have h1 : subseq (actSel W 𝒢 a0.contract) rG.label
        (cnt (actSel W 𝒢 a0.contract) rG.label n) = some a' := subseq_cnt htk (actSel_act hin)
    rw [← projection_speechActs, ← hproj] at h1
    obtain ⟨j, b', hj, hsel, hcj⟩ := subseq_eq_some.1 h1
    have hba : b' = a' := by
      unfold projSel at hsel
      split_ifs at hsel
      exact Option.some.inj hsel
    subst hba
    obtain ⟨n3, hl3, -, hm3⟩ := exists_act (W := W) hcl hj
    have hge : n1 ≤ n3 := by
      by_contra hlt
      have h2 := mach_fst_mono W s (show n3 + 1 ≤ n1 by omega)
      rw [hm3] at h2
      have h3 := cnt_mono (sel := projSel W 𝒢 a0.contract) (l := s) h2
      rw [cnt_succ_of_kept ⟨_, hj, by rw [hsel]; simp⟩, hcj] at h3
      have h4 := cnt_mono (sel := actSel W 𝒢 a0.contract) (l := rG.label) hn
      omega
    exact hno n3 (hn1.trans hge) b' (by rw [Run.Takes, hlab]; exact hl3) hv'

end

/-! ## Proposition (Runs and activities) -/

/-- Proposition (Runs and activities).  "Let `s` be a sequence of acts of contracts of `𝒢` with
participants in `P`.  If two contracts of `𝒢` each have an act that has a volition `i` and no
guard, let the ground instances of such acts of the one be those of the other."  "The sequence
`s` is the sequence of the speech acts of a correct run of `𝒢` over `P` if and only if its
projection on each contract of `𝒢` is an activity under that contract over `P`."
Difference: widening, narrowing, reading.  Decisions 15, 53.
Implies: By decision 53, `Closed s` is that `s` has no element after its end, `hacts` that each
act of `s` is an act of a contract of `𝒢` with its participants in `P`, and `H` the condition on
the acts with no guard.  `r.speechActs = s` is that `s` is the sequence of the speech acts of the
run `r`.  `IsActivity W 𝒢 G P (projection W 𝒢 G s)` is that the projection of `s` on `G` is an
activity under `G` over `P`.  The Lean statement assumes `Setting W 𝒢`: the canonical texts of the
contracts of `𝒢` are the values of the type contract. -/
theorem runs_and_activities (hS : Setting W 𝒢) {s : ℕ → Option (Act TS Ag)} (hcl : Closed s)
    (hacts : ∀ k a, s k = some a → a.IsAct W 𝒢 ∧ a.participants W ⊆ P)
    (H : ∀ a b : Act TS Ag, a.IsAct W 𝒢 → b.IsAct W 𝒢 → a.volition W = b.volition W →
      a.imp.guards = [] → b.imp.guards = [] → (⟨a.contract, b.imp, b.val⟩ : Act TS Ag).IsAct W 𝒢) :
    (∃ r : Run W 𝒢 P, r.Correct ∧ r.speechActs = s) ↔
      ∀ G ∈ 𝒢, IsActivity W 𝒢 G P (projection W 𝒢 G s) := by
  constructor
  · rintro ⟨r, hc, rfl⟩ G -
    exact ⟨r, hc, rfl⟩
  · intro hall
    have hacts' : ∀ k a, s k = some a → a.IsAct W 𝒢 := fun k a h => (hacts k a h).1
    have hgood : ∀ k a, s k = some a → a.IsAct W 𝒢 ∧ a.participants W ⊆ P ∧
        Ready W 𝒢 (confSeq W s k) a ∧ ∀ q ∈ a.guards W, W.person q ∧ (a.volition W).Over P := by
      intro k a hk
      obtain ⟨h1, h2⟩ := ready_confSeq hS hacts' hall hk (confSeq_undertakes hS hacts' hall k)
      exact ⟨(hacts k a hk).1, (hacts k a hk).2, h1, h2⟩
    exact ⟨mRun hS.wf hgood, correct_of_mState hS hcl hacts' hall H _ (fun _ => rfl) rfl,
      subseq_mLabel hcl⟩

end Grassroots.Calculus
