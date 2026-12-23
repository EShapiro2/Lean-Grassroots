/-
Grassroots Contracts Calculus, Section 5 and Appendix A: Lemma (Records), Lemma (A guard on each
side), and item 3 of Theorem (Grassroots).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5,
sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Observations

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ x ∈ l1, ∃ y ∈ l2, R x y
  | _, _, List.Forall₂.nil, x, hx => by simp at hx
  | _, _, List.Forall₂.cons h hs, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hr⟩ := forall₂_mem_left hs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

section
variable (hS : ContractSet.WellFormed 𝒢)
include hS

theorem sig_primitive_not_computable {φ : Pred} (hp : (sig 𝒢).primitive φ) :
    ¬ (sig 𝒢).computable φ := by
  rintro ⟨G, hG, d, hd, rfl, hc⟩
  rcases hp with h | h | ⟨K, hK, d', hd', hpred, hc'⟩
  · rw [((hS.wf G hG).c2.1 d hd h).1] at hc; cases hc
  · rcases ((hS.wf G hG).decls.1 d hd).2 with h' | ⟨n, h'⟩ <;> rw [h] at h' <;> cases h'
  · rcases ((hS.wf G hG).decls.1 d hd).2 with h | ⟨n, h⟩
    · rw [((hS.wf G hG).c2.1 d hd h).1] at hc; cases hc
    · rcases ((hS.wf K hK).decls.1 d' hd').2 with h' | ⟨n', h'⟩
      · rw [hpred, h] at h'; cases h'
      · rw [hpred, h] at h'
        have ht : G.text = K.text := by injection h'
        have := hS.s1 G hG K hK ht
        subst this
        have := (hS.wf G hG).decls.2 d' hd' d hd hpred
        subst this
        rw [hc] at hc'; cases hc'

/-- An implication of a contract of `𝒢` in `𝒢` has Agent provenance (W8). -/
theorem Contract.ImpIn.w8 {G : Contract TS} {C : Imp TS} (hG : G ∈ 𝒢) (h : G.ImpIn C) :
    C.W8 (sig 𝒢) := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · intro l hl _ t ht v hv _
    simp only [impliedUndertaking, List.mem_singleton] at hl
    subst hl
    simp only [undLit, undertakeAtom, List.mem_singleton] at ht
    subst ht
    simp [textTm] at hv
  · intro l hl hneg t ht v hv hinc
    rcases mem_withUndertakings_head.1 hl with h1 | ⟨x, -, -, T, -, rfl⟩
    · rcases ((hS.wf G hG).imps n hn).w8 l h1 hneg t ht v hv hinc with h2 | h2
      · exact Or.inl (by rw [withUndertakings_agents]; exact h2)
      · exact Or.inr h2
    · simp only [undLit, undertakeAtom, List.mem_singleton] at ht
      subst ht
      simp [textTm] at hv

omit hS in
theorem Contract.withUndertakings_connected' {G : Contract TS} {C : Imp TS} (S : Sig) :
    (G.withUndertakings C).Connected S = C.Connected S := by
  have : (fun u v => (G.withUndertakings C).Edge S u v ∨ (G.withUndertakings C).Edge S v u) =
      (fun u v => C.Edge S u v ∨ C.Edge S v u) := by
    funext u v
    simp only [Imp.Edge, withUndertakings_agents]
    rfl
  simp only [Imp.Connected, this]

/-- An implication of a contract of `𝒢` in `𝒢` has Volition (W9). -/
theorem Contract.ImpIn.w9 {G : Contract TS} {C : Imp TS} (hG : G ∈ 𝒢) (h : G.ImpIn C) :
    C.W9 (sig 𝒢) := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · left
    intro u hu v hv
    rw [impliedUndertaking_agents hu, impliedUndertaking_agents hv]
    exact Relation.ReflTransGen.refl
  · rcases ((hS.wf G hG).imps n hn).w9 with h | h
    · left
      intro u hu v hv
      rw [withUndertakings_connected' (sig 𝒢)]
      rw [withUndertakings_agents] at hu hv
      exact h u hu v hv
    · right
      intro u hu
      rw [withUndertakings_agents] at hu
      obtain ⟨w, hw, hw'⟩ := h u hu
      refine ⟨w, by rw [withUndertakings_connected' (sig 𝒢)]; exact hw, ?_⟩
      rcases hw' with hw' | hw'
      · exact Or.inl hw'
      · exact Or.inr (withUndertakings_creates.2 hw')

/-- A term of a primitive atom that is true at `p` in `c` has only agents that the local state
of `p` records, and `p`. -/
theorem TrueAt.records {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (hprim : (sig 𝒢).primitive s.pred) (h : TrueAt W (sig 𝒢) c p s) {t : Tm (Option Ag)}
    (ht : t ∈ s.args) {q : Ag} (hq : t.Occurs (some q)) : Records (c p) q ∨ q = p := by
  rcases h with ⟨-, A, hA, -, hfa⟩ | ⟨hc, -⟩
  · obtain ⟨tA, htA, hinst⟩ := forall₂_mem_left hfa t ht
    have hocc := hinst.occurs hq
    rcases hA with h1 | ⟨-, hargs⟩ | ⟨-, -, hargs⟩
    · exact Or.inl ⟨A, h1, tA, htA, hocc⟩
    · rw [hargs, List.mem_singleton] at htA
      subst htA
      exact Or.inr (Tm.occurs_leaf.1 hocc)
    · rw [hargs] at htA
      simp at htA
  · exact absurd hc (sig_primitive_not_computable hS hprim)

/-- "An atom that its head adds has only agents of `P`, by Agent provenance" (Appendix A). -/
theorem Act.head_agents {a : Act TS Ag} (ha : a.IsAct W 𝒢) {c : Config Ag}
    (hb : Holds W (sig 𝒢) c (a.body W)) {U : Set Ag} (hU : a.participants W ⊆ U)
    (inv : ∀ p ∈ U, ∀ q, Records (c p) q → q ∈ U) :
    ∀ l ∈ a.head W, l.neg = false → ∀ t ∈ l.atom.args, ∀ q, t.Occurs q → q ∈ U := by
  intro l hl hneg t ht q hq
  obtain ⟨l0, hl0, rfl⟩ := Act.mem_head.1 hl
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
  obtain ⟨v, hv, hqv⟩ := Tm.occurs_bind.1 hq
  have hform := Contract.ImpIn.form hS ha.mem ha.impIn
  by_cases hinc : TS.includesAgent (a.imp.ty v)
  · rcases (Contract.ImpIn.w8 hS ha.mem ha.impIn) l0 hl0 hneg t0 ht0 v hv hinc with
      hag | ⟨u, lb, ⟨hlb, hlbneg, hlbag, hlbprim⟩, t', ht', hvt'⟩
    · rw [Act.val_agent hform ha.wellTyped hag] at hqv
      have := Tm.occurs_leaf.1 hqv
      subst this
      exact hU ⟨v, hag, rfl⟩
    · have hmem : a.bodyLit W lb ∈ a.body W := Act.mem_body.2 ⟨lb, hlb, rfl⟩
      have htrue := (hb _ hmem).1 hlbneg
      have hpu : W.agentOf (a.val lb.agent) ∈ U := hU ⟨lb.agent, Or.inr ⟨lb, hlb, rfl⟩, rfl⟩
      have hocc : (Tm.bind (bodyVal a.val) t').Occurs (some q) :=
        Tm.occurs_bind.2 ⟨some v, hvt', Tm.occurs_map_of_occurs hqv⟩
      rcases TrueAt.records hS (s := (a.bodyLit W lb).atom) hlbprim htrue (List.mem_map_of_mem ht') hocc with hr | rfl
      · exact inv _ hpu q hr
      · exact hpu
  · exact absurd hqv (W.no_agent _ hinc _ (ha.wellTyped v) q)

/-- The step of Lemma (Records). -/
theorem Act.records_produce {a : Act TS Ag} (ha : a.IsAct W 𝒢) {c : Config Ag}
    (hb : Holds W (sig 𝒢) c (a.body W)) {U : Set Ag} (hU : a.participants W ⊆ U)
    (inv : ∀ p ∈ U, ∀ q, Records (c p) q → q ∈ U) :
    ∀ p ∈ U, ∀ q, Records (produce c (a.head W) p) q → q ∈ U := by
  rintro p hp q ⟨A, hA, t, ht, hq⟩
  rcases hA with ⟨h1, -⟩ | h2
  · exact inv p hp q ⟨A, h1, t, ht, hq⟩
  · exact Act.head_agents hS ha hb hU inv _ h2 rfl t ht q hq

/-- Lemma (Records).  "Let `r` be a finite run of `𝒢` over `V`, and `U ⊆ V` such that each act
taken in `r` has all its participants in `U` or none.  Each local state of an agent of `U` at the
end of `r` records only agents of `U`."  Here of the first `n` transitions of a run.
Difference: widening.  Decisions 15, 17.
Implies: By decision 17 the Lean statement is of the first `n` transitions of a run.  For a finite
run `r` of the paper let `n` be the number of its transitions: `r.state n` is the state at the end
of `r`, and `hU` is the condition on the acts taken in `r`.  `Records s q` is that the local state
`s` records the agent `q`.  The Lean statement does not assume `U ⊆ V`. -/
theorem records {V : Set Ag} (r : Run W 𝒢 V) (U : Set Ag) (n : ℕ)
    (hU : ∀ m, m < n → ∀ a, r.Takes m a →
      a.participants W ⊆ U ∨ ∀ p ∈ a.participants W, p ∉ U) :
    ∀ p ∈ U, ∀ q, Records ((r.state n).conf p) q → q ∈ U := by
  induction n with
  | zero =>
    rintro p - q ⟨A, hA, -⟩
    rw [r.init] at hA
    exact absurd hA (by simp [State.initial])
  | succ n ih =>
    have ih' := ih (fun m hm => hU m (Nat.lt_succ_of_lt hm))
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih'
    | some l =>
      have hstep := r.step n l hl
      cases l with
      | will p i => intro p hp; rw [hstep.conf_eq (by simp)]; exact ih' p hp
      | unwill p i => intro p hp; rw [hstep.conf_eq (by simp)]; exact ih' p hp
      | act a =>
        obtain ⟨hm, he⟩ := hstep.mayBeTaken
        rw [he]
        rcases hU n (Nat.lt_succ_self n) a hl with h1 | h2
        · exact Act.records_produce hS hm.isAct hm.ready.body h1 ih'
        · intro p hp
          show ∀ q, Records (produce (r.state n).conf (a.head W) p) q → q ∈ U
          rw [produce_of_not_participant (fun hpp => h2 p hpp hp)]
          exact ih' p hp

/-! ## Lemma (A guard on each side) -/

omit hS in
theorem Imp.not_edge_of_creates {C : Imp TS} {S : Sig} {w : Var} (hw : C.Creates w) (u : Var) :
    ¬ C.Edge S u w ∧ ¬ C.Edge S w u := by
  constructor
  · rintro ⟨-, -, -, l, ⟨hl, -, -, -⟩, t, ht, ho⟩
    exact hw.2.2.2 ⟨l, hl, Or.inr ⟨t, ht, ho⟩⟩
  · rintro ⟨-, -, -, l, ⟨hl, -, hag, -⟩, -⟩
    exact hw.2.2.2 ⟨l, hl, Or.inl hag⟩

omit hS in
/-- An agent that `C` creates "is the one agent of its component, since it occurs in no body
atom". -/
theorem Imp.eq_of_connected_creates {C : Imp TS} {S : Sig} {u w : Var} (hw : C.Creates w)
    (h : C.Connected S u w) : u = w := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, -, hb⟩
  · rfl
  · rcases hb with hb | hb
    · exact absurd hb (Imp.not_edge_of_creates hw b).1
    · exact absurd hb (Imp.not_edge_of_creates hw b).2

/-- Lemma (A guard on each side).  "Let `P` and `P'` be disjoint, and `c` a configuration over
`P ∪ P'`.  Let each local state of an agent of `P` in `c` record only agents of `P`, and each
local state of an agent of `P'` only agents of `P'`.  An act of a contract of `𝒢` with a
participant in `P` and a participant in `P'` whose body holds in `c` has, in each of `P` and
`P'`, a guard or only participants that it creates."
Difference: widening, reading.  Decision 109.
Implies: `hdisj` is that `P` and `P'` are disjoint, `hP` and `hP'` the conditions on the local
states of `c`, `a.IsAct W 𝒢` that `a` is an act of a contract of `𝒢`, and `Holds W (sig 𝒢) c
(a.body W)` that its body holds in `c`.  An agent of `P` that the act creates is `p ∈ a.created
W`.  By decision 109 the participants of the act are in `P ∪ P'`. -/
theorem sides {P' : Set Ag} (hdisj : ∀ p, p ∈ P → p ∉ P') {c : Config Ag}
    (hP : ∀ p ∈ P, ∀ q, Records (c p) q → q ∈ P) (hP' : ∀ p ∈ P', ∀ q, Records (c p) q → q ∈ P')
    {a : Act TS Ag} (ha : a.IsAct W 𝒢) (hparts : a.participants W ⊆ P ∪ P')
    (hb : Holds W (sig 𝒢) c (a.body W))
    (hin : ∃ p ∈ a.participants W, p ∈ P) (hin' : ∃ p ∈ a.participants W, p ∈ P') :
    ((∃ q ∈ a.guards W, q ∈ P) ∨ ∀ p ∈ a.participants W, p ∈ P → p ∈ a.created W) ∧
    ((∃ q ∈ a.guards W, q ∈ P') ∨ ∀ p ∈ a.participants W, p ∈ P' → p ∈ a.created W) := by
  have hform := Contract.ImpIn.form hS ha.mem ha.impIn
  -- the two agents of an edge are both in `P` or both in `P'`
  have hedge : ∀ u v, a.imp.Edge (sig 𝒢) u v →
      (W.agentOf (a.val u) ∈ P ↔ W.agentOf (a.val v) ∈ P) := by
    rintro u v ⟨hu, hv, hne, lb, ⟨hlb, hlbneg, hlbag, hlbprim⟩, t', ht', hvt'⟩
    subst hlbag
    have hmem : a.bodyLit W lb ∈ a.body W := Act.mem_body.2 ⟨lb, hlb, rfl⟩
    have htrue := (hb _ hmem).1 hlbneg
    have hocc : (Tm.bind (bodyVal a.val) t').Occurs (some (W.agentOf (a.val v))) := by
      refine Tm.occurs_bind.2 ⟨some v, hvt', Tm.occurs_map_of_occurs ?_⟩
      rw [Act.val_agent hform ha.wellTyped hv]
      simp
    rcases TrueAt.records hS (s := (a.bodyLit W lb).atom) hlbprim htrue (List.mem_map_of_mem ht') hocc with hr | he
    · have hr' : Records (c (W.agentOf (a.val lb.agent))) (W.agentOf (a.val v)) := hr
      constructor
      · intro h1; exact hP _ h1 _ hr'
      · intro h1
        rcases hparts ⟨lb.agent, hu, rfl⟩ with h2 | h2
        · exact h2
        · exact absurd h1 (fun h3 => hdisj _ h3 (hP' _ h2 _ hr'))
    · exact absurd (Act.agent_inj hform ha.wellTyped ha.proper hv hu he).symm hne
  have hconn : ∀ u v, a.imp.Connected (sig 𝒢) u v →
      (W.agentOf (a.val u) ∈ P ↔ W.agentOf (a.val v) ∈ P) := by
    intro u v h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      rcases hbc with hbc | hbc
      · exact ih.trans (hedge _ _ hbc)
      · exact ih.trans (hedge _ _ hbc).symm
  obtain ⟨p, ⟨x, hx, rfl⟩, hpP⟩ := hin
  obtain ⟨p', ⟨x', hx', rfl⟩, hpP'⟩ := hin'
  rcases Contract.ImpIn.w9 hS ha.mem ha.impIn with hall | hcomp
  · exact absurd ((hconn x x' (hall x hx x' hx')).1 hpP) (fun h => hdisj _ h hpP')
  · have key : ∀ (Q : Set Ag), (∀ u v, a.imp.Connected (sig 𝒢) u v →
        (W.agentOf (a.val u) ∈ Q ↔ W.agentOf (a.val v) ∈ Q)) →
        (∃ q ∈ a.guards W, q ∈ Q) ∨ ∀ p ∈ a.participants W, p ∈ Q → p ∈ a.created W := by
      intro Q hQ
      by_contra hcon
      push Not at hcon
      obtain ⟨hng, p, ⟨y, hy, rfl⟩, hpQ, hnc⟩ := hcon
      obtain ⟨w, hw, hw'⟩ := hcomp y hy
      rcases hw' with hw' | hw'
      · exact hng _ ⟨w, hw', rfl⟩ ((hQ y w hw).1 hpQ)
      · have := Imp.eq_of_connected_creates hw' hw
        subst this
        exact hnc ⟨y, hw', rfl⟩
    refine ⟨key P hconn, key P' ?_⟩
    intro u v h
    have hu : u ∈ a.imp.agents ∨ u = v := by
      rcases Relation.ReflTransGen.cases_head h with rfl | ⟨b, hb, -⟩
      · exact Or.inr rfl
      · rcases hb with hb | hb
        · exact Or.inl hb.1
        · exact Or.inl hb.2.1
    have hv : v ∈ a.imp.agents ∨ u = v := by
      rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, -, hb⟩
      · exact Or.inr rfl
      · rcases hb with hb | hb
        · exact Or.inl hb.2.1
        · exact Or.inl hb.1
    rcases hu with hu | rfl
    · rcases hv with hv | rfl
      · have h1 := hconn u v h
        have hu' := hparts ⟨u, hu, rfl⟩
        have hv' := hparts ⟨v, hv, rfl⟩
        constructor
        · intro h2
          rcases hv' with h3 | h3
          · exact absurd h2 (hdisj _ (h1.2 h3))
          · exact h3
        · intro h2
          rcases hu' with h3 | h3
          · exact absurd h2 (hdisj _ (h1.1 h3))
          · exact h3
      · exact Iff.rfl
    · exact Iff.rfl

/-- Theorem (Grassroots), item 3.  "The first act with a participant in `P` and a participant in
`P'` that a run of `𝒢` over `P ∪ P'` takes has a guard in `P` and a guard in `P'`, or creates
each of its participants in one of them."  `P` and `P'` are disjoint.
Difference: widening.  Decision 15.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `r.Takes n a` with `hin`,
`hin'` and `hfirst` is that `a` is the first act with a participant in `P` and a participant in
`P'` that the run takes.  The second and the third case are that the act creates each of its
participants in `P`, or each of its participants in `P'`. -/
theorem grassroots_item3 {P' : Set Ag} (hdisj : ∀ p, p ∈ P → p ∉ P') (r : Run W 𝒢 (P ∪ P'))
    {n : ℕ} {a : Act TS Ag} (h : r.Takes n a)
    (hin : ∃ p ∈ a.participants W, p ∈ P) (hin' : ∃ p ∈ a.participants W, p ∈ P')
    (hfirst : ∀ m, m < n → ∀ b, r.Takes m b →
      ¬ ((∃ p ∈ b.participants W, p ∈ P) ∧ (∃ p ∈ b.participants W, p ∈ P'))) :
    ((∃ q ∈ a.guards W, q ∈ P) ∧ (∃ q ∈ a.guards W, q ∈ P')) ∨
    (∀ p ∈ a.participants W, p ∈ P → p ∈ a.created W) ∨
    (∀ p ∈ a.participants W, p ∈ P' → p ∈ a.created W) := by
  have hm := r.mayBeTaken h
  have hside : ∀ m, m < n → ∀ b, r.Takes m b →
      (b.participants W ⊆ P ∨ ∀ p ∈ b.participants W, p ∉ P) ∧
      (b.participants W ⊆ P' ∨ ∀ p ∈ b.participants W, p ∉ P') := by
    intro m hm b hb
    have hbp := (r.mayBeTaken hb).parts
    have hnot := hfirst m hm b hb
    by_cases h1 : ∃ p ∈ b.participants W, p ∈ P
    · have h2 : ∀ p ∈ b.participants W, p ∉ P' := fun p hp hp' => hnot ⟨h1, p, hp, hp'⟩
      exact ⟨Or.inl (fun p hp => (hbp hp).resolve_right (h2 p hp)), Or.inr h2⟩
    · push Not at h1
      exact ⟨Or.inr h1, Or.inl (fun p hp => (hbp hp).resolve_left (h1 p hp))⟩
  have hP := records hS r P n (fun m hm b hb => (hside m hm b hb).1)
  have hP' := records hS r P' n (fun m hm b hb => (hside m hm b hb).2)
  rcases sides hS hdisj hP hP' hm.isAct hm.parts hm.ready.body hin hin' with ⟨h1 | h1, h2 | h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inl h1)

end

end Grassroots.Calculus
