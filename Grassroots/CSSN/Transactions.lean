/-
Child-Safe Social Networking: the transactions that the paper writes out, Children befriend and Child unfriend of
Section 4.3 and Allow, Disallow and Of age of Section 4.7, are those that the acts of the contracts carry out.
Source: EShapiro2/SGLP, commit 0aea50c, sections/atomic-transactions.tex, sections/artefact-txn-child-befriend.tex,
sections/artefact-txn-child-unfriend.tex and sections/browsing.tex.
-/
import Grassroots.CSSN.Contracts

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {Ag : Type} {W : World TS Ag} {F : FContract} {P : Set Ag}

/-- The components of the local state of an agent that the transactions use: `c_p`, `η_p`, `κ_p`, `γ_p`, `χ_p`, `θ_p`,
`μ_p`, `λ_p` and `σ_p`, and each other atom.  A group is the pair of its name and its leader. -/
@[ext] structure Comp (Ag : Type) where
  friends : Set Ag
  knows : Set Ag
  kids : Set Ag
  guardians : Set Ag
  child : Prop
  retired : Prop
  groups : Set (Tm Ag × Ag)
  members : Set (Ag × Tm Ag)
  sites : Set (Tm Ag)
  rest : Set (String × List (Tm Ag))

/-- The components of the local state of `p` in the configuration `c`. -/
def comp (F : FContract) (c : Config Ag) (p : Ag) : Comp Ag where
  friends := {q | Rel F c "friend" p q}
  knows := {q | Knows F c p q}
  kids := {q | Rel F c "guardian" p q}
  guardians := {q | Rel F c "has_guardian" p q}
  child := Is F c "child" p
  retired := Is F c "retired" p
  groups := {g | Has F c p "member" [g.1, Tm.leaf g.2]}
  members := {m | Has F c p "listed" [Tm.leaf m.1, m.2]}
  sites := {d | Has F c p "site" [d]}
  rest := {a | a.1 ∉ ["friend", "knows", "guardian", "has_guardian", "child", "retired", "member", "listed", "site",
    "undertake"] ∧ Has F c p a.1 a.2}

/-- A volition-guarded transaction, on the components: when it is enabled, what it changes, and its guards. -/
structure VGT (Ag : Type) where
  pre : (Ag → Comp Ag) → Prop
  post : (Ag → Comp Ag) → Ag → Comp Ag
  guards : Set Ag

open Classical in
/-- **Children befriend**`(r, s, p, q)`. -/
noncomputable def childrenBefriend (r s p q : Ag) : VGT Ag where
  pre l := (l r).child ∧ ¬ (l r).retired ∧ r ∈ (l p).kids ∧ p ∈ (l r).guardians ∧ (l s).child ∧ ¬ (l s).retired ∧
    q ∈ (l s).guardians ∧ s ∈ (l r).knows ∧ r ∈ (l s).knows ∧ s ∈ (l p).knows ∧ q ∈ (l p).friends ∧ p ∈ (l q).friends
  post l x := if x = r then { l r with friends := (l r).friends ∪ {s} }
    else if x = s then { l s with friends := (l s).friends ∪ {r} } else l x
  guards := {r, s, p, q}

open Classical in
/-- **Child unfriend**`(r, q, p)`. -/
noncomputable def childUnfriend (r q p : Ag) : VGT Ag where
  pre l := q ∈ (l p).knows ∧ p ∈ (l r).guardians ∧ r ∈ (l p).kids ∧ q ∉ (l r).guardians ∧ r ∉ (l q).kids ∧
    q ∉ (l r).kids ∧ q ∈ (l r).friends ∧ r ∈ (l q).friends
  post l x := if x = r then { l r with
        friends := (l r).friends \ {q}, groups := (l r).groups \ {g | g.2 = q}, members := (l r).members \ {m | m.1 = q} }
    else if x = q then { l q with
        friends := (l q).friends \ {r}, groups := (l q).groups \ {g | g.2 = r}, members := (l q).members \ {m | m.1 = r} }
    else l x
  guards := {p}

open Classical in
/-- **Allow**`(r, p, d)`. -/
noncomputable def allow (r p : Ag) (d : Tm Ag) : VGT Ag where
  pre l := (l r).child ∧ ¬ (l r).retired ∧ p ∈ (l r).guardians ∧ r ∈ (l p).kids ∧ d ∉ (l r).sites
  post l x := if x = r then { l r with sites := (l r).sites ∪ {d} } else l x
  guards := {r, p}

open Classical in
/-- **Disallow**`(r, p, d)`. -/
noncomputable def disallow (r p : Ag) (d : Tm Ag) : VGT Ag where
  pre l := p ∈ (l r).guardians ∧ r ∈ (l p).kids ∧ d ∈ (l r).sites
  post l x := if x = r then { l r with sites := (l r).sites \ {d} } else l x
  guards := {p}

open Classical in
/-- **Of age**`(r, p)` of Child Browsing, "which is Of age of Children with one more effect: `σ'_r := ∅`". -/
noncomputable def ofAge (r p : Ag) : VGT Ag where
  pre l := r ∈ (l p).kids ∧ p ∈ (l r).guardians ∧ ¬ (l r).retired
  post l x := if x = r then { l r with retired := True, guardians := (l r).guardians \ {p}, sites := ∅ }
    else if x = p then { l p with kids := (l p).kids \ {r} } else l x
  guards := {p}

/-- What an act of the implication `C` requires, changes and has as guards is `T`, for the agents `f` and the terms
`val` that are the values of its variables. -/
def Carries (W : World TS Ag) (F : FContract) (C : FImp) (T : (Var → Ag) → (Var → Tm Ag) → VGT Ag) : Prop :=
  ∀ c c' val f Q, Fire W F c c' C val f Q →
    (T f val).pre (comp F c) ∧ comp F c' = (T f val).post (comp F c) ∧ Q = (T f val).guards

/-- A literal of the body holds. -/
local macro "holds" h:ident hp:ident ag:ident hk:ident : tactic => `(tactic| first
  | exact ($h).is_body (by decide) (($hp) _ (by decide)).1 (($hp) _ (by decide)).2 (by decide)
  | exact ($h).not_is_body (by decide) (($hp) _ (by decide)).1 (by decide)
  | exact ($h).rel_body (by decide) (($ag) _ (by decide)) (($hp) _ (by decide)).1 (($hp) _ (by decide)).2 (by decide)
  | exact ($h).knows_body (by decide) (($ag) _ (by decide)) ($hk))

section
variable (hV : Vocab F)
include hV

theorem not_refl_friend : ¬ FImp.FRefl F "friend" := (hV.prim _ (by decide)).2

/-- The acts of Children befriend are the transactions of the paper. -/
theorem childrenBefriend_carries :
    Carries W F children31 fun f _ => childrenBefriend (f "Wendy") (f "Will") (f "Alice") (f "Bob") := by
  intro c c' val f Q h
  have hp := fun s hs => (hV.prim s hs)
  have hk := hV.knows.1
  have ag : ∀ x ∈ ["Wendy", "Will", "Alice", "Bob"], children31.AgentVar x := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 12 holds h hp ag hk
  · have hne : f "Wendy" ≠ f "Will" := h.ne _ (by decide) _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have e1 := h.val_eq "Wendy" (by decide) (by decide)
    have e2 := h.val_eq "Will" (by decide) (by decide)
    have hr := not_refl_friend hV
    have key : ∀ p s ts, s ≠ "undertake" → (Has F c' p s ts ↔ Has F c p s ts ∨
        (s = "friend" ∧ ((p = f "Wendy" ∧ ts = [Tm.leaf (f "Will")]) ∨ (p = f "Will" ∧ ts = [Tm.leaf (f "Wendy")])))) := by
      intro p s ts hs
      rw [h.after _ _ _ hs]
      simp [children31, at_, Match, List.forall₂_cons_left_iff, MatchArg, e1, e2]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro (⟨rfl, rfl, h1, -⟩ | ⟨rfl, rfl, h1, -⟩) <;> simp [h1]
      · rintro ⟨rfl, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ <;> simp [h1, hr]
    funext p
    simp only [childrenBefriend]
    split_ifs with h1 h2
    · subst h1
      ext x <;> simp +contextual [comp, Rel, Is, Knows, key, hne, or_comm]
    · subst h2
      ext x <;> simp +contextual [comp, Rel, Is, Knows, key, h1, or_comm]
    · ext x <;> simp +contextual [comp, Rel, Is, Knows, key, h1, h2]
  · ext q
    rw [h.guards]
    simp [children31, childrenBefriend, eq_comm]
    tauto

/-- The acts of Child unfriend are the transactions of the paper. -/
theorem childUnfriend_carries :
    Carries W F children29 fun f _ => childUnfriend (f "Wendy") (f "Bob") (f "Alice") := by
  intro c c' val f Q h
  have hp := fun s hs => (hV.prim s hs)
  have hk := hV.knows.1
  have ag : ∀ x ∈ ["Wendy", "Alice", "Bob"], children29.AgentVar x := by decide
  have e1 := h.val_eq "Wendy" (by decide) (by decide)
  have e2 := h.val_eq "Bob" (by decide) (by decide)
  have hno : ∀ {s x y}, no x s [.var y] ∈ children29.body → children29.AgentVar y → FImp.FPrim F s → s ≠ "person" →
      ¬ Rel F c s (f x) (f y) := fun hb hy hpr hs => h.neg _ hb rfl hpr hs _ ((h.match_var hy).2 rfl)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 3 holds h hp ag hk
  · exact hno (by decide) (ag _ (by decide)) (hp _ (by decide)).1 (by decide)
  · exact hno (by decide) (ag _ (by decide)) (hp _ (by decide)).1 (by decide)
  · exact hno (by decide) (ag _ (by decide)) (hp _ (by decide)).1 (by decide)
  iterate 2 holds h hp ag hk
  · have hne : f "Wendy" ≠ f "Bob" := h.ne _ (by decide) _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have key : ∀ p s ts, s ≠ "undertake" → (Has F c' p s ts ↔ Has F c p s ts ∧
        (p = f "Wendy" → (s = "friend" → ts ≠ [Tm.leaf (f "Bob")]) ∧
          (s = "member" → ∀ g, ts ≠ [g, Tm.leaf (f "Bob")]) ∧ (s = "listed" → ∀ g, ts ≠ [Tm.leaf (f "Bob"), g])) ∧
        (p = f "Bob" → (s = "friend" → ts ≠ [Tm.leaf (f "Wendy")]) ∧
          (s = "member" → ∀ g, ts ≠ [g, Tm.leaf (f "Wendy")]) ∧ (s = "listed" → ∀ g, ts ≠ [Tm.leaf (f "Wendy"), g]))) := by
      intro p s ts hs
      rw [h.after _ _ _ hs]
      simp [children29, no, Match, List.forall₂_cons_left_iff, MatchArg, e1, e2]
      intro _
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨fun e => ⟨fun e' => h1 e'.symm e.symm, fun e' => h3 e'.symm e.symm, fun e' => h5 e'.symm e.symm⟩,
          fun e => ⟨fun e' => h2 e'.symm e.symm, fun e' => h4 e'.symm e.symm, fun e' => h6 e'.symm e.symm⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun e e' => (h1 e'.symm).1 e.symm, fun e e' => (h2 e'.symm).1 e.symm, fun e e' => (h1 e'.symm).2.1 e.symm,
          fun e e' => (h2 e'.symm).2.1 e.symm, fun e e' => (h1 e'.symm).2.2 e.symm, fun e e' => (h2 e'.symm).2.2 e.symm⟩
    funext p
    simp only [childUnfriend]
    split_ifs with h1 h2
    · subst h1
      ext x <;> simp +contextual [comp, Rel, Is, Knows, key, hne]
    · subst h2
      ext x <;> simp +contextual [comp, Rel, Is, Knows, key, h1]
    · ext x <;> simp +contextual [comp, Rel, Is, Knows, key, h1, h2]
  · ext q
    rw [h.guards]
    simp [children29, childUnfriend, eq_comm]

end

/-! ## The transactions of Child Browsing -/

/-- The acts of Allow are the transactions of the paper. -/
theorem allow_carries : Carries W browsing browsing58 fun f val => allow (f "Wendy") (f "Alice") (val "Site") := by
  intro c c' val f Q h
  have hp := fun s hs => (browsing_safe.vocab.prim s hs)
  have hk := browsing_safe.vocab.knows.1
  have ag : ∀ x ∈ ["Wendy", "Alice"], browsing58.AgentVar x := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 4 holds h hp ag hk
  · exact h.neg (no "Wendy" "site" [.var "Site"]) (by decide) rfl site_prim.1 (by decide) _
      (by simp [no, Match, List.forall₂_cons_left_iff, MatchArg])
  · have hr := site_prim.2
    have key : ∀ p s ts, s ≠ "undertake" → (Has browsing c' p s ts ↔ Has browsing c p s ts ∨
        (s = "site" ∧ p = f "Wendy" ∧ ts = [val "Site"])) := by
      intro p s ts hs
      rw [h.after _ _ _ hs]
      simp [browsing58, at_, Match, List.forall₂_cons_left_iff, MatchArg]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨rfl, rfl, h1, -⟩; simp [h1]
      · rintro ⟨rfl, rfl, h1⟩; simp [h1, hr]
    funext p
    simp only [allow]
    split_ifs with h1
    · subst h1
      ext x <;> simp +contextual [comp, Rel, Is, Knows, key, or_comm]
    · ext x <;> simp +contextual [comp, Rel, Is, Knows, key, h1]
  · ext q
    rw [h.guards]
    simp [browsing58, allow, eq_comm]

/-- The acts of Disallow are the transactions of the paper. -/
theorem disallow_carries : Carries W browsing browsing59 fun f val => disallow (f "Wendy") (f "Alice") (val "Site") := by
  intro c c' val f Q h
  have hp := fun s hs => (browsing_safe.vocab.prim s hs)
  have hk := browsing_safe.vocab.knows.1
  have ag : ∀ x ∈ ["Wendy", "Alice"], browsing59.AgentVar x := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 2 holds h hp ag hk
  · obtain ⟨ts, h1, h2 | ⟨h2, -⟩⟩ := h.pos (at_ "Wendy" "site" [.var "Site"]) (by decide) rfl site_prim.1 (by decide)
    · simp [at_, Match, List.forall₂_cons_left_iff, MatchArg] at h1
      subst h1; exact h2
    · exact absurd h2 site_prim.2
  · have key : ∀ p s ts, s ≠ "undertake" → (Has browsing c' p s ts ↔ Has browsing c p s ts ∧
        (s = "site" → p = f "Wendy" → ts ≠ [val "Site"])) := by
      intro p s ts hs
      rw [h.after _ _ _ hs]
      simp [browsing59, no, Match, List.forall₂_cons_left_iff, MatchArg]
      exact fun _ => ⟨fun h1 e e' => h1 e.symm e'.symm, fun h1 e e' => h1 e.symm e'.symm⟩
    funext p
    simp only [disallow]
    split_ifs with h1
    · subst h1
      ext x <;> simp +contextual [comp, Rel, Is, Knows, key]
    · ext x <;> simp +contextual [comp, Rel, Is, Knows, key, h1]
  · ext q
    rw [h.guards]
    simp [browsing59, disallow, eq_comm]

/-- The acts of Of age of Child Browsing are the transactions of the paper. -/
theorem ofAge_carries : Carries W browsing browsing17 fun f _ => ofAge (f "Wendy") (f "Alice") := by
  intro c c' val f Q h
  have hp := fun s hs => (browsing_safe.vocab.prim s hs)
  have hk := browsing_safe.vocab.knows.1
  have ag : ∀ x ∈ ["Wendy", "Alice"], browsing17.AgentVar x := by decide
  have e1 := h.val_eq "Wendy" (by decide) (by decide)
  have e2 := h.val_eq "Alice" (by decide) (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 3 holds h hp ag hk
  · have hne : f "Wendy" ≠ f "Alice" := h.ne _ (by decide) _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have hr := (hp "retired" (by decide)).2
    have key : ∀ p s ts, s ≠ "undertake" → (Has browsing c' p s ts ↔ (Has browsing c p s ts ∧
        (s = "has_guardian" → p = f "Wendy" → ts ≠ [Tm.leaf (f "Alice")]) ∧
        (s = "guardian" → p = f "Alice" → ts ≠ [Tm.leaf (f "Wendy")]) ∧
        (s = "site" → p = f "Wendy" → ∀ d, ts ≠ [d])) ∨ (s = "retired" ∧ p = f "Wendy" ∧ ts = [])) := by
      intro p s ts hs
      rw [h.after _ _ _ hs]
      simp [browsing17, at_, no, Match, List.forall₂_cons_left_iff, MatchArg, e1, e2, eq_comm (a := p),
        eq_comm (a := s)]
      exact or_congr Iff.rfl (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h1 => h1.1, fun h1 =>
        ⟨h1, fun _ => by simp [h1]⟩⟩)
    funext p
    simp only [ofAge]
    split_ifs with h1 h2
    · subst h1
      ext x <;> simp +contextual [comp, Rel, Is, Knows, key, hne]
    · subst h2
      ext x <;> simp +contextual [comp, Rel, Is, Knows, key, h1]
    · ext x <;> simp +contextual [comp, Rel, Is, Knows, key, h1, h2]
  · ext q
    rw [h.guards]
    simp [browsing17, ofAge, eq_comm]

/-! ## Each transaction can be taken when its conditions hold -/

/-- The act of `C` with the agents `f` and the term `m` can be taken, and it carries out `T`. -/
theorem can_carry (hF : F.Ok) {C : FImp} (hC : F.HasImp C) (hn : ∀ x ∈ C.agents, ¬ C.Creates x)
    (hu : ∀ l ∈ C.head, l.pred ≠ "undertake") (hany : ∀ l ∈ C.body, FArg.any ∉ l.args)
    {T : (Var → Ag) → (Var → Tm Ag) → VGT Ag} (hT : Carries W F C T) (hty : ∀ x ∈ C.agents, C.ty x = .agent)
    {f : Var → Ag} {m : Tm Ag} (r : Run W F.set P) (n : ℕ)
    (hf : ∀ x ∈ C.vars, ∀ y ∈ C.vars, C.ty x = .agent → C.ty y = .agent → x ≠ y → f x ≠ f y)
    (hm : ∀ x ∈ C.vars, C.ty x ≠ .agent → W.hasType m (C.ty x))
    (hb : ∀ l ∈ C.body, LTrue F (r.state n).conf (C.valOf f m) f l)
    (hp : ∀ x ∈ C.agents, ∃ s ts, s ≠ "undertake" ∧ Has F (r.state n).conf (f x) s ts) :
    Can W F P (r.state n).conf {q | ∃ x ∈ C.guards, f x = q} fun c' =>
      comp F c' = (T (fun x => W.agentOf (C.valOf f m x)) (C.valOf f m)).post (comp F (r.state n).conf) := by
  refine can_of hF hC hn hu hany (isAct_of hF hC hn hf hm) r n (fun x hx => ?_) hb hp fun c' h => (hT _ _ _ _ _ h).2.1
  simp [FImp.valOf, hty x hx]

section
variable (hS : Safe F) (r : Run W F.set P) (n : ℕ)
include hS

/-- Children befriend can be taken when its conditions hold, of two children `r` and `s`. -/
theorem childrenBefriend_can (hC : F.HasImp children31) {x s p q : Ag} (hxs : x ≠ s)
    (h : (childrenBefriend x s p q).pre (comp F (r.state n).conf)) :
    Can W F P (r.state n).conf (childrenBefriend x s p q).guards fun c' =>
      comp F c' = (childrenBefriend x s p q).post (comp F (r.state n).conf) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hp := fun s hs => (hS.vocab.prim s hs)
  have pp := hI.person _ _ h3
  have pq := hI.person _ _ (hI.has _ _ h7)
  have nx := (hI.child _ h1).1
  have ns := (hI.child _ h5).1
  have wx := (hI.child _ h1).2
  have ws := (hI.child _ h5).2
  have hpq := (hI.irrefl _ _ h11).1
  have hpx : p ≠ x := by rintro rfl; exact nx pp
  have hps : p ≠ s := by rintro rfl; exact ns pp
  have hqx : q ≠ x := by rintro rfl; exact nx pq
  have hqs : q ≠ s := by rintro rfl; exact ns pq
  have h8 : Rel F (r.state n).conf "knows" x s := h8.resolve_left hxs
  have h9 : Rel F (r.state n).conf "knows" s x := h9.resolve_left hxs.symm
  have h10 : Rel F (r.state n).conf "knows" p s := h10.resolve_left hps
  let f : Var → Ag := fun v => if v = "Wendy" then x else if v = "Will" then s else if v = "Alice" then p else q
  have hv : ∀ v ∈ children31.vars, v = "Wendy" ∨ v = "Will" ∨ v = "Alice" ∨ v = "Bob" := by decide
  have hR := can_carry hS.ok hC (by decide) (by decide) (by decide) (childrenBefriend_carries hS.vocab) (by decide)
    (f := f) (m := Tm.leaf p) r n
    (by
      intro u hu v hv' _ _ huv
      rcases hv u hu with rfl | rfl | rfl | rfl <;> rcases hv v hv' with rfl | rfl | rfl | rfl <;>
        simp_all [f, Ne.symm, eq_comm])
    (fun v hv h => absurd (by revert v; decide) h)
    (by
      intro l hl
      simp only [children31, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, f, FImp.ty, children31, hp, hS.vocab.knows.1] <;>
        first | exact Or.inl ‹_› | assumption)
    (by
      intro v hv
      have : v = "Wendy" ∨ v = "Will" ∨ v = "Alice" ∨ v = "Bob" := by revert v; decide
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨"child", _, by decide, h1⟩
      · exact ⟨"child", _, by decide, h5⟩
      · exact ⟨"guardian", _, by decide, h3⟩
      · exact ⟨"friend", _, by decide, h12⟩)
  have hQ : {q' | ∃ x ∈ children31.guards, f x = q'} = (childrenBefriend x s p q).guards := by
    ext y; simp [children31, childrenBefriend, f, eq_comm]; tauto
  rw [← hQ]
  simpa [FImp.valOf, FImp.ty, children31, f] using hR

omit hS in
/-- No agent is a guardian of itself, if each implication that adds a guardian has it apart from the ward. -/
theorem guardian_ne (hF : F.Ok) (hV : Vocab F) (hG : ∀ C ∈ F.imps, ∀ l ∈ C.head, l.pred = "guardian" → l.neg = false →
    l.One fun y => C.Apart l.agent y) {p q : Ag} : Rel F (r.state n).conf "guardian" p q → p ≠ q := by
  have hp := hV.prim "guardian" (by decide)
  revert p q
  refine run_induction hF r (fun c => ∀ {p q}, Rel F c "guardian" p q → p ≠ q) (fun h => absurd h (by simp [Rel, Has])) ?_ n
  intro c c' C val f Q hC h ih p q h1
  rcases (h.rel_after (by decide) hp.2).1 h1 with ⟨h2, -⟩ | ⟨l, hl, hn, hs, rfl, hm⟩
  · exact ih h2
  · obtain ⟨y, h3, h4⟩ := FLit.one_iff.1 (hG C hC l hl hs hn)
    rw [h3] at hm
    exact (h.match_var h4.2.1).1 hm ▸ h.apart h4

/-- Child unfriend can be taken when its conditions hold. -/
theorem childUnfriend_can (hC : F.HasImp children29) (hG : ∀ C ∈ F.imps, ∀ l ∈ C.head, l.pred = "guardian" →
    l.neg = false → l.One fun y => C.Apart l.agent y) {x q p : Ag}
    (h : (childUnfriend x q p).pre (comp F (r.state n).conf)) :
    Can W F P (r.state n).conf (childUnfriend x q p).guards fun c' =>
      comp F c' = (childUnfriend x q p).post (comp F (r.state n).conf) := by
  obtain ⟨h1, h2, h3, h4, h5, h8, h6, h7⟩ := h
  have hI := inv hS.ok hS.vocab hS.keeps r n
  have hp := fun s hs => (hS.vocab.prim s hs)
  have hxq := (hI.irrefl _ _ h6).1
  have hpq : p ≠ q := by rintro rfl; exact h4 h2
  have hpx : p ≠ x := guardian_ne r n hS.ok hS.vocab hG h3
  have h1 : Rel F (r.state n).conf "knows" p q := h1.resolve_left hpq
  have hR := can_carry hS.ok hC (by decide) (by decide) (by decide) (childUnfriend_carries hS.vocab) (by decide)
    (f := three "Alice" "Wendy" p x q) (m := Tm.leaf p) r n
    (three_ne (z := "Bob") (by decide) (by decide) (by decide) (by decide) hpx hpq hxq)
    (fun v hv h => absurd (by revert v; decide) h)
    (by
      intro l hl
      simp only [children29, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, three, FImp.ty, children29, hp, hS.vocab.knows.1] <;>
        first | exact Or.inl ‹_› | assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" ∨ v = "Bob" := by revert v; decide
      rcases this with rfl | rfl | rfl
      · exact ⟨"guardian", _, by decide, h3⟩
      · exact ⟨"friend", _, by decide, h6⟩
      · exact ⟨"friend", _, by decide, h7⟩)
  have hQ : {q' | ∃ v ∈ children29.guards, three "Alice" "Wendy" p x q v = q'} = (childUnfriend x q p).guards := by
    ext y; simp [children29, childUnfriend, three, eq_comm]
  rw [← hQ]
  simpa [FImp.valOf, FImp.ty, children29, three] using hR

end

/-- An implication that adds a guardian has it apart from the ward. -/
theorem children_apart : ∀ C ∈ children.imps, ∀ l ∈ C.head, l.pred = "guardian" → l.neg = false →
    l.One fun y => C.Apart l.agent y := by decide +kernel
theorem browsing_apart : ∀ C ∈ browsing.imps, ∀ l ∈ C.head, l.pred = "guardian" → l.neg = false →
    l.One fun y => C.Apart l.agent y := by decide +kernel

section
variable (r : Run W browsing.set P) (n : ℕ)

theorem two_ne {C : FImp} {x y : Ag} (hxy : x ≠ y) (hv : ∀ v ∈ C.vars, C.ty v = .agent → v = "Alice" ∨ v = "Wendy") :
    ∀ u ∈ C.vars, ∀ v ∈ C.vars, C.ty u = .agent → C.ty v = .agent → u ≠ v →
      three "Alice" "Wendy" x y y u ≠ three "Alice" "Wendy" x y y v := by
  intro u hu v hv' tu tv huv
  rcases hv u hu tu with rfl | rfl <;> rcases hv v hv' tv with rfl | rfl <;> simp_all [three, Ne.symm, eq_comm]

/-- Allow can be taken when its conditions hold, of a name `d` of a site. -/
theorem allow_can {x p : Ag} {d : Tm Ag} (hd : W.hasType d ExTy.data)
    (h : (allow x p d).pre (comp browsing (r.state n).conf)) :
    Can W browsing P (r.state n).conf (allow x p d).guards fun c' =>
      comp browsing c' = (allow x p d).post (comp browsing (r.state n).conf) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hp := fun s hs => (browsing_safe.vocab.prim s hs)
  have hty : ∀ v ∈ browsing58.vars, browsing58.ty v ≠ .agent → browsing58.ty v = .data := by decide
  have hR := can_carry browsing_safe.ok (C := browsing58) (by decide +kernel) (by decide) (by decide) (by decide)
    allow_carries (by decide) (f := three "Alice" "Wendy" p x x) (m := d) r n
    (two_ne (guardian_ne r n browsing_safe.ok browsing_safe.vocab browsing_apart h4) (by decide))
    (fun v hv h => by rw [hty v hv h]; exact hd)
    (by
      intro l hl
      simp only [browsing58, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, three, FImp.ty, browsing58, hp, site_prim] <;> assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" := by revert v; decide
      rcases this with rfl | rfl
      · exact ⟨"guardian", _, by decide, h4⟩
      · exact ⟨"child", _, by decide, h1⟩)
  have hQ : {q' | ∃ v ∈ browsing58.guards, three "Alice" "Wendy" p x x v = q'} = (allow x p d).guards := by
    ext y; simp [browsing58, allow, three, eq_comm]
  rw [← hQ]
  simpa [FImp.valOf, FImp.ty, browsing58, three] using hR

/-- Disallow can be taken when its conditions hold. -/
theorem disallow_can {x p : Ag} {d : Tm Ag} (h : (disallow x p d).pre (comp browsing (r.state n).conf)) :
    Can W browsing P (r.state n).conf (disallow x p d).guards fun c' =>
      comp browsing c' = (disallow x p d).post (comp browsing (r.state n).conf) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp := fun s hs => (browsing_safe.vocab.prim s hs)
  have hty : ∀ v ∈ browsing59.vars, browsing59.ty v ≠ .agent → browsing59.ty v = .data := by decide
  have hR := can_carry browsing_safe.ok (C := browsing59) (by decide +kernel) (by decide) (by decide) (by decide)
    disallow_carries (by decide) (f := three "Alice" "Wendy" p x x) (m := d) r n
    (two_ne (guardian_ne r n browsing_safe.ok browsing_safe.vocab browsing_apart h2) (by decide))
    (fun v hv h => by rw [hty v hv h]; exact site_typed r n h3)
    (by
      intro l hl
      simp only [browsing59, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;>
        simp [LTrue, at_, FArg.val, FImp.valOf, three, FImp.ty, browsing59, hp, site_prim] <;> assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" := by revert v; decide
      rcases this with rfl | rfl
      · exact ⟨"guardian", _, by decide, h2⟩
      · exact ⟨"site", _, by decide, h3⟩)
  have hQ : {q' | ∃ v ∈ browsing59.guards, three "Alice" "Wendy" p x x v = q'} = (disallow x p d).guards := by
    ext y; simp [browsing59, disallow, three, eq_comm]
  rw [← hQ]
  simpa [FImp.valOf, FImp.ty, browsing59, three] using hR

/-- Of age can be taken when its conditions hold. -/
theorem ofAge_can {x p : Ag} (h : (ofAge x p).pre (comp browsing (r.state n).conf)) :
    Can W browsing P (r.state n).conf (ofAge x p).guards fun c' =>
      comp browsing c' = (ofAge x p).post (comp browsing (r.state n).conf) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp := fun s hs => (browsing_safe.vocab.prim s hs)
  have hR := can_carry browsing_safe.ok (C := browsing17) (by decide +kernel) (by decide) (by decide) (by decide)
    ofAge_carries (by decide) (f := three "Alice" "Wendy" p x x) (m := Tm.leaf p) r n
    (two_ne (guardian_ne r n browsing_safe.ok browsing_safe.vocab browsing_apart h1) (by decide))
    (fun v hv h => absurd (by revert v; decide) h)
    (by
      intro l hl
      simp only [browsing17, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;>
        simp [LTrue, at_, no, FArg.val, FImp.valOf, three, FImp.ty, browsing17, hp] <;> assumption)
    (by
      intro v hv
      have : v = "Alice" ∨ v = "Wendy" := by revert v; decide
      rcases this with rfl | rfl
      · exact ⟨"guardian", _, by decide, h1⟩
      · exact ⟨"has_guardian", _, by decide, h2⟩)
  have hQ : {q' | ∃ v ∈ browsing17.guards, three "Alice" "Wendy" p x x v = q'} = (ofAge x p).guards := by
    ext y; simp [browsing17, ofAge, three, eq_comm]
  rw [← hQ]
  simpa [FImp.valOf, FImp.ty, browsing17, three] using hR

end

end Grassroots.CSSN
