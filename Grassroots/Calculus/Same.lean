/-
Grassroots Contracts Calculus, Section 3.2: two representations of one ground instance (decision 137) have the
same head, body, participants, guards and volition, and may be taken in the same states.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit b0fd3ecf, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Truth

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem Imp.rep_congr {C : Imp TS} {f g : Var → Tm Ag} (h : ∀ x ∈ C.vars, f x = g x) :
    C.rep f = C.rep g := by
  classical
  funext v
  by_cases hv : v ∈ C.vars ∧ TS.overAgents (C.ty v)
  · simp only [Imp.rep, hv, and_self, ite_true]
    congr 1
    funext u
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← h u h1, ← h v hv.1]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h u h1, h v hv.1]; exact h3⟩
  · rw [Imp.rep_of_not hv, Imp.rep_of_not hv]

theorem Imp.merge_congr {C : Imp TS} {S : Sig TS} {f g : Var → Tm Ag}
    (h : ∀ x ∈ C.vars, f x = g x) : C.merge S f = C.merge S g := by
  simp only [Imp.merge, Imp.rep_congr h]

namespace Act
variable {a b : Act TS Ag}

theorem agree_refl (a : Act TS Ag) : a.Agree a := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Agree.symm (h : a.Agree b) : b.Agree a :=
  ⟨h.1.symm, h.2.1.symm, fun x hx => (h.2.2 x (by rw [h.2.1]; exact hx)).symm⟩

theorem Agree.trans {c : Act TS Ag} (h : a.Agree b) (h' : b.Agree c) : a.Agree c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1,
    fun x hx => (h.2.2 x hx).trans (h'.2.2 x (by rw [← h.2.1]; exact hx))⟩

theorem Agree.bodyLit (h : a.Agree b) {l : BLit} (hl : l ∈ a.imp.head ∨ l ∈ a.imp.body) :
    a.bodyLit W l = b.bodyLit W l := by
  have hag : l.agent ∈ a.imp.vars := Imp.agents_subset_vars
    (hl.imp (fun h => ⟨l, h, rfl⟩) (fun h => ⟨l, h, rfl⟩))
  simp only [Act.bodyLit, h.2.2 _ hag]
  congr 2
  refine List.map_congr_left (fun t ht => Tm.bind_congr (fun o ho => ?_))
  cases o with
  | none => rfl
  | some v => simp only [bodyVal, h.2.2 v (occurs_vars hl ht ho)]

theorem Agree.head (h : a.Agree b) (S : Sig TS) : a.head W S = b.head W S := by
  simp only [Act.head, ← h.2.1]
  rw [List.map_congr_left (fun l hl => h.bodyLit (W := W) (Or.inl hl))]

theorem Agree.body (h : a.Agree b) : a.body W = b.body W := by
  simp only [Act.body, ← h.2.1]
  exact List.map_congr_left (fun l hl => h.bodyLit (W := W) (Or.inr hl))

theorem Agree.participants (h : a.Agree b) : a.participants W = b.participants W := by
  ext p
  simp only [Act.participants, ← h.2.1, Set.mem_ofPred_eq]
  refine exists_congr (fun x => and_congr_right (fun hx => ?_))
  rw [h.2.2 x (Imp.agents_subset_vars hx)]

theorem Agree.guards (h : a.Agree b) : a.guards W = b.guards W := by
  ext p
  simp only [Act.guards, ← h.2.1, Set.mem_ofPred_eq]
  refine exists_congr (fun x => and_congr_right (fun hx => ?_))
  rw [h.2.2 x (Or.inr hx)]

theorem Agree.created (h : a.Agree b) : a.created W = b.created W := by
  ext p
  simp only [Act.created, ← h.2.1, Set.mem_ofPred_eq]
  refine exists_congr (fun x => and_congr_right (fun hx => ?_))
  rw [h.2.2 x (Imp.agents_subset_vars hx.2.1)]

theorem Agree.volition (h : a.Agree b) (S : Sig TS) : a.volition W S = b.volition W S := by
  simp only [Act.volition, h.head, h.participants, h.2.1]

theorem merge_agents_vars {C : Imp TS} {S : Sig TS} {val : Var → Tm Ag} (hf : C.Form) {x : Var}
    (hx : x ∈ (C.merge S val).agents) : x ∈ C.vars := by
  obtain ⟨y, hy, rfl⟩ := Imp.merge_agents hx
  exact (Imp.rep_spec (Imp.agents_subset_vars hy) (hf.3 _ hy)).1

theorem Agree.isAct (hS : ContractSet.WellFormed 𝒢) (h : a.Agree b) (ha : a.IsAct W 𝒢) :
    b.IsAct W 𝒢 := by
  have hf := ha.impIn.form hS ha.mem
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  obtain ⟨G, C, g⟩ := b
  obtain ⟨e1, e2, e3⟩ := h
  simp only at e1 e2 e3
  subst e1 e2
  rw [Imp.merge_congr e3] at h5 h6
  refine ⟨h1, h2, fun x hx => ?_, fun x hx y hy ox oy hne he => ?_, h5, fun t => ?_⟩
  · show W.hasType (g x) _
    rw [← e3 x hx]; exact h3 x hx
  · refine h4 x hx y hy ox oy hne ?_
    rw [e3 x hx, e3 y hy]; exact he
  · refine Iff.trans (exists_congr fun x => and_congr_right fun hx => ?_)
      ((h6 t).trans (exists_congr fun x => and_congr_right fun hx => ?_))
    · rw [e3 x (merge_agents_vars hf hx.2.1)]
    · rw [e3 x (Imp.agents_subset_vars hx.2.1)]

theorem Agree.mayBeTaken (hS : ContractSet.WellFormed 𝒢) (h : a.Agree b) {s : State TS Ag}
    (ha : MayBeTaken W 𝒢 P s a) : MayBeTaken W 𝒢 P s b := by
  obtain ⟨h1, h2, ⟨r1, r2, r3, r4⟩, h4⟩ := ha
  simp only [Act.Undertakes, h.head, h.body, h.participants, h.guards, h.created, h.1,
    h.volition] at h2 r1 r2 r3 r4 h4
  exact ⟨h.isAct hS h1, h2, ⟨r1, r2, r3, r4⟩, h4⟩

/-- One ground instance is one act. -/
theorem Agree.same (h : a.Agree b) (S : Sig TS) : a.Same W S b where
  contract := h.1
  imp := congrArg Imp.parts h.2.1
  head l := by rw [h.head]
  body l := by rw [h.body]
  guards := h.guards
  participants := h.participants
  created := h.created

theorem Same.refl (a : Act TS Ag) (S : Sig TS) : a.Same W S a := (agree_refl a).same S

theorem Same.symm {S : Sig TS} (h : a.Same W S b) : b.Same W S a :=
  ⟨h.contract.symm, h.imp.symm, fun l => (h.head l).symm, fun l => (h.body l).symm, h.guards.symm,
    h.participants.symm, h.created.symm⟩

theorem Same.trans {S : Sig TS} {c : Act TS Ag} (h : a.Same W S b) (h' : b.Same W S c) :
    a.Same W S c :=
  ⟨h.contract.trans h'.contract, h.imp.trans h'.imp, fun l => (h.head l).trans (h'.head l),
    fun l => (h.body l).trans (h'.body l), h.guards.trans h'.guards,
    h.participants.trans h'.participants, h.created.trans h'.created⟩

theorem Same.volition {S : Sig TS} (h : a.Same W S b) : a.volition W S = b.volition W S := by
  simp only [Act.volition, h.participants, h.head, h.imp]

/-- One act produces one configuration. -/
theorem Same.produce {S : Sig TS} (h : a.Same W S b) (c : Config Ag) :
    Calculus.produce S c (a.head W S) = Calculus.produce S c (b.head W S) := by
  funext p
  simp only [Calculus.produce, Calculus.add, Calculus.remove, h.head]

/-- The conditions of an act are of the act, and of no ground instance of it. -/
theorem Same.mayBeTaken (h : a.Same W (sig 𝒢) b) (hb : b.IsAct W 𝒢) {s : State TS Ag}
    (ha : MayBeTaken W 𝒢 P s a) : MayBeTaken W 𝒢 P s b := by
  obtain ⟨h1, h2, ⟨r1, r2, r3, r4⟩, h4⟩ := ha
  simp only [Act.Undertakes, h.head, h.participants, h.guards, h.created, h.contract,
    h.volition] at h2 r2 r3 r4 h4
  exact ⟨hb, h2, ⟨fun l hl => r1 l ((h.body l).2 hl), r2, r3, r4⟩, h4⟩

end Act

end Grassroots.Calculus
