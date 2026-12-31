/-
The grassroots contracts calculus, Definition (Syntax), W5: what the condition gives.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 8fec415b, sections/01b-contract-object.tex.
An act with no guard that is ready changes the configuration.  The paper does not state it.
-/
import Grassroots.Calculus.Observations

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)}

theorem const_int_inj {α : Type} {n m : ℤ} (h : (Tm.const (.int n) : Tm α) = Tm.const (.int m)) :
    n = m := by
  injection h with h; injection h

theorem forall₂_instance_up (ts : List (Tm Ag)) :
    List.Forall₂ Tm.IsInstance (ts.map (Tm.map some)) ts :=
  List.forall₂_map_left_iff.2 (List.forall₂_same.2 (fun t _ => Tm.isInstance_map_some t))

theorem forall₂_append_right {α β : Type} {R : α → β → Prop} {xs : List α} {x : α} {l : List β}
    (h : List.Forall₂ R (xs ++ [x]) l) : ∃ ys y, l = ys ++ [y] ∧ List.Forall₂ R xs ys ∧ R x y := by
  induction xs generalizing l with
  | nil =>
    cases h with
    | cons h1 h2 => cases h2; exact ⟨[], _, rfl, .nil, h1⟩
  | cons a xs ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨ys, y, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: ys, y, rfl, .cons h1 h3, h4⟩

/-- The atoms that a head literal removes are ground, or it removes each atom of its arguments before
the last. -/
def Lit.Clear (S : Sig TS) (l : GLit Ag) : Prop :=
  S.counted l.atom.pred → ∀ ts n, l.atom.args = ts ++ [Tm.const (.int n)] →
    ∃ us : List (Tm Ag), ts = us.map (Tm.map some)

section
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- A literal of `C′` that is `x:φ(x)` with its values is `x:φ(x)`. -/
theorem Act.merged_self {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : HLit}
    (hl : l ∈ (a.merged (sig 𝒢)).head) (hr : (sig 𝒢).reflexive l.atom.pred)
    (h3 : (a.bodyLit W l).atom.args = [Tm.leaf (some (W.agentOf (a.val l.agent)))]) :
    l.atom.args = [Tm.leaf (some l.agent)] := by
  have hform := ha.impIn.form hS ha.mem
  obtain ⟨g, hg1, rfl, -⟩ := Imp.mem_merge_head.1 hl
  have hv := Act.val_agent hform ha.wellTyped (Or.inl ⟨g, hg1, rfl⟩ : g.agent ∈ a.imp.agents)
  obtain ⟨u, hu, hov⟩ := ((ha.impIn.wf hS ha.mem).typed g (Or.inl hg1)).2 hr
  rw [Act.bodyLit_ren] at h3
  have h4 : Tm.bind (bodyVal a.val) u = Tm.leaf (some (W.agentOf (a.val g.agent))) := by
    have : (a.bodyLit W g).atom.args = [Tm.bind (bodyVal a.val) u] := by simp [Act.bodyLit, hu]
    rw [this] at h3
    simpa [Lit.ren, Imp.val_rep] using (List.cons.inj h3).1
  rcases u with ((_ | w) | k | ⟨f, us⟩)
  · simp [bodyVal] at h4
  · have h5 : a.val w = a.val g.agent := by
      rw [hv]
      apply Tm.map_some_injective
      simpa [bodyVal, Tm.map] using h4
    have hw : w ∈ a.imp.vars := Act.occurs_vars (Or.inl hg1) (t := Tm.leaf (some w))
      (by simp [hu]) (by simp)
    have h6 : a.imp.rep a.val w = a.imp.rep a.val g.agent :=
      Imp.rep_eq hw (hov w rfl) (Act.agents_subset_vars (Or.inl ⟨g, hg1, rfl⟩))
        (hform.3 _ (Or.inl ⟨g, hg1, rfl⟩)) h5
    simp [Lit.ren, hu, Tm.map, h6]
  · simp at h4
  · simp at h4

/-- The proof, from the two cases of W5 for `C′`, with three facts of the literal of the second. -/
theorem Act.changes_aux {c : Config Ag} (hc : ∀ p, IsLocalState (sig 𝒢) (c p))
    {a : Act TS Ag} (ha : a.IsAct W 𝒢) {x : Ag}
    (hr : ∀ l ∈ a.body W, l.agent = x → (l.neg = false → TrueAt W (sig 𝒢) c x l.atom) ∧
      (l.neg = true → ¬ TrueAt W (sig 𝒢) c x l.atom))
    (hw : (∃ l ∈ (a.merged (sig 𝒢)).head, (a.bodyLit W l).agent = x ∧ l.neg = false ∧ ∃ b ∈ (a.merged (sig 𝒢)).body,
        b.neg = true ∧ b.agent = l.agent ∧ Imp.InstanceOf l.atom b.atom) ∨
      (∃ l ∈ (a.merged (sig 𝒢)).head, (a.bodyLit W l).agent = x ∧ l.neg = true ∧
        ({ l with neg := false } : BLit) ∈ (a.merged (sig 𝒢)).body ∧
        (∀ l' ∈ (a.merged (sig 𝒢)).head, l'.neg = false → l'.agent = l.agent →
          ¬ Imp.CommonInstance l.atom l'.atom) ∧
        ((sig 𝒢).reflexive (a.bodyLit W l).atom.pred →
          ¬ List.Forall₂ Tm.IsInstance (a.bodyLit W l).atom.args [Tm.leaf (a.bodyLit W l).agent]) ∧
        (a.bodyLit W l).atom.pred ≠ Pred.person ∧ (a.bodyLit W l).Clear (sig 𝒢))) :
    produce (sig 𝒢) c (a.head W (sig 𝒢)) x ≠ c x := by
  have hform := ha.impIn.form hS ha.mem
  -- the last argument of a counted literal of the head is positive
  have hpos : ∀ l ∈ a.head W (sig 𝒢), ∀ (D : GAtom Ag) n m, CountsAt (sig 𝒢) l.atom D n m →
      0 < n := by
    intro l h1 D n m hcn
    obtain ⟨i1, i2, i3, i4⟩ := countsAt_iff.1 hcn
    obtain ⟨l0, hl0, rfl, -⟩ := Act.mem_head.1 h1
    obtain ⟨ts, u, e, h3⟩ := Act.lit_counted hS ha (Or.inl hl0) i1
    have := (append_singleton_inj (e.symm.trans i3)).2
    subst this
    rcases h3 with h3 | ⟨k, hk, h3⟩
    · cases h3
    · cases h3; exact hk
  -- a literal of `C′` at an agent
  have hmem : ∀ l ∈ (a.merged (sig 𝒢)).head, a.bodyLit W l ∈ a.head W (sig 𝒢) := by
    intro l hl
    obtain ⟨g, hg1, he, hns⟩ := Imp.mem_merge_head.1 hl
    refine Act.mem_head.2 ⟨g, hg1, by rw [← he, Act.bodyLit_ren], ?_⟩
    exact fun ⟨h1, h2, h3⟩ => hns ⟨h1, h2, Act.merged_self hS ha hl h2 h3⟩
  intro heq
  have heq' : ∀ {A : GAtom Ag}, A ∈ c x → A ∈ produce (sig 𝒢) c (a.head W (sig 𝒢)) x := by
    intro A h; rw [heq]; exact h
  have huniq : ∀ p, ∀ D ∈ c p, ∀ E ∈ c p, ∀ ts (n m : ℤ), (sig 𝒢).counted D.pred →
      D.pred = E.pred → D.args = ts ++ [Tm.const (.int n)] → E.args = ts ++ [Tm.const (.int m)] →
      n = m := fun p D hD E hE ts n m hk hp h1 h2 =>
    const_int_inj ((hc p).functional D hD E hE (Or.inr hk) hp _ _ _ h1 h2)
  rcases hw with
    ⟨l, hl, rfl, hneg, b, hb, hbn, hba, hin⟩ | ⟨l, hl, rfl, hneg, hb, hno, hrefl, hper, hcl⟩
  · -- the head adds an atom that is not true before
    obtain ⟨A, hA⟩ := Act.head_ground hS ha (hmem l hl) hneg
    set p := W.agentOf (a.val l.agent) with hp
    have hprim : (sig 𝒢).primitive b.atom.pred := by
      rw [hin.1]; exact Act.head_primitive hS ha (hmem l hl)
    have hAin : List.Forall₂ Tm.IsInstance (a.bodyLit W b).atom.args A.args := by
      obtain ⟨-, u, h1, h2⟩ := hin
      have h3 : A.args = u.map (Tm.bind a.val) := by
        have : (a.bodyLit W l).atom.args = A.args.map (Tm.map some) := by rw [hA]; rfl
        simp only [Act.bodyLit, h1, List.map_map] at this
        apply (List.map_injective_iff.2 Tm.map_some_injective)
        rw [← this, List.map_map]
        exact List.map_congr_left (fun t _ => bind_bodyVal_map_some a.val t)
      rw [h3]
      simp only [Act.bodyLit, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact h2.imp (fun _ _ h => h.value a.val)
    have hApred : A.pred = l.atom.pred := (congrArg Atom.pred hA).symm
    have hfalse := (hr _ (Act.mem_body_merged.2 ⟨b, hb, rfl⟩) (by simp [Act.bodyLit, hba])).2 hbn
    have hag : (a.bodyLit W b).agent = p := by simp [Act.bodyLit, hba, hp]
    apply hfalse
    by_cases hk : (sig 𝒢).counted A.pred
    · obtain ⟨g, hg1, hg2, -⟩ := Act.mem_head.1 (hmem l hl)
      have hgk : (sig 𝒢).counted g.atom.pred := by
        have : (a.bodyLit W g).atom.pred = A.pred := by rw [hg2, hA]; rfl
        exact this ▸ hk
      obtain ⟨ts', u, h1, h2⟩ := Act.lit_counted hS ha (Or.inl hg1) hgk
      rw [hg2, hA] at h1
      have h0 : List.Forall₂ Tm.IsInstance (A.up).args A.args := forall₂_instance_up A.args
      rw [h1] at h0
      obtain ⟨ts, y, h3, h4, h5⟩ := forall₂_append_right h0
      have hts : ts' ++ [u] = ts.map (Tm.map some) ++ [Tm.map some y] := by
        rw [← h1]; simp only [Atom.up, h3]; simp
      obtain ⟨rfl, rfl⟩ := append_singleton_inj hts
      obtain ⟨n, hn, hy⟩ : ∃ n : ℤ, 0 < n ∧ y = Tm.const (.int n) := by
        rcases h2 with h2 | ⟨n, hn, h2⟩
        · obtain ⟨_, -, h⟩ := Tm.map_eq_leaf.1 h2; cases h
        · exact ⟨n, hn, Tm.map_some_injective (by rw [h2]; simp [Tm.map])⟩
      subst hy
      have h1 : (A.up).args = ts.map (Tm.map some) ++ [Tm.const (.int n)] := by
        rw [h1]; simp [Tm.map]
      have hcount : ∀ (B : GAtom Ag) m, B.pred = A.pred → B.args = ts ++ [Tm.const (.int m)] →
          CountsAt (sig 𝒢) (a.bodyLit W l).atom B n m := fun B m h6 h7 =>
        ⟨by rw [hA]; exact hk, by rw [hA]; exact h6, ts, by rw [hA]; exact h1, h7⟩
      -- the atom after the act
      obtain ⟨B, k, hB, hBp, hBa, hnk⟩ : ∃ (B : GAtom Ag) (k : ℤ), B ∈ c p ∧ B.pred = A.pred ∧
          B.args = ts ++ [Tm.const (.int k)] ∧ n ≤ k := by
        by_cases hex : ∃ B ∈ remove (sig 𝒢) (a.head W (sig 𝒢)) p (c p), ∃ m,
            CountsAt (sig 𝒢) (a.bodyLit W l).atom B n m
        · obtain ⟨B, hB, m, hcn⟩ := hex
          have hBp : B.pred = A.pred := by rw [hcn.2.1, hA]; rfl
          obtain ⟨m', hm', h6⟩ := (Act.remove_counted hS ha (hc p) hB (hBp ▸ hk)).1
          obtain ⟨-, -, i3, i4⟩ := countsAt_iff.1 hcn
          have := const_int_inj (append_singleton_inj (h6.symm.trans i4)).2
          subst this
          have hd : B.args.dropLast = ts := by
            rw [hA] at i3
            exact List.map_injective_iff.2 Tm.map_some_injective
              (append_singleton_inj (i3.symm.trans h1)).1
          refine ⟨B.setLast (m' + n), m' + n, ?_, hBp, by simp [Atom.setLast, hd], by omega⟩
          change _ ∈ c (a.bodyLit W l).agent
          rw [← heq]
          exact Or.inr (Or.inr ⟨_, hmem l hl, hneg, rfl, B, hB, n, m', hcn, rfl⟩)
        · refine ⟨A, n, ?_, rfl, h3, le_refl n⟩
          change _ ∈ c (a.bodyLit W l).agent
          rw [← heq]
          refine Or.inr (Or.inl ⟨_, hmem l hl, hneg, rfl, hA, fun _ B hB n' m hcn => hex ⟨B, hB, m, ?_⟩⟩)
          obtain ⟨i1, i2, i3, i4⟩ := countsAt_iff.1 hcn
          rw [hA] at i3
          have hd : B.args.dropLast = ts := List.map_injective_iff.2 Tm.map_some_injective
              (append_singleton_inj (i3.symm.trans h1)).1
          exact hcount B m (by rw [i2, hA]; rfl) (hd ▸ i4)
      obtain ⟨xs, z, hz⟩ : ∃ xs z, (a.bodyLit W b).atom.args = xs ++ [z] := by
        rcases List.eq_nil_or_concat (a.bodyLit W b).atom.args with h | ⟨xs, z, h⟩
        · rw [h, h3] at hAin; have := hAin.length_eq; simp at this
        · exact ⟨xs, z, by simpa using h⟩
      rw [hz, h3] at hAin
      obtain ⟨ys, y, h6, h7, h8⟩ := forall₂_append_right hAin
      obtain ⟨rfl, rfl⟩ := append_singleton_inj h6
      have hbp : (a.bodyLit W b).atom.pred = B.pred := hin.1.trans (hApred.symm.trans hBp.symm)
      have hbk : (sig 𝒢).counted (a.bodyLit W b).atom.pred := by rw [hbp, hBp]; exact hk
      refine (trueAt_primitive hS (s := (a.bodyLit W b).atom) hprim).2 ?_
      obtain ⟨g', hg1', hg2'⟩ := Act.mem_body.1 (Act.mem_body_merged.2 ⟨b, hb, rfl⟩)
      obtain ⟨ts', u, j1, j2⟩ := Act.lit_counted hS ha (Or.inr hg1') (by
        rw [← hg2'] at hbk; exact hbk)
      rw [hg2', hz] at j1
      obtain ⟨rfl, rfl⟩ := append_singleton_inj j1
      rcases j2 with rfl | ⟨n', -, rfl⟩
      · exact Or.inl ⟨B, Or.inl hB, hbp, by
          rw [hz, hBa]; exact forall₂_append h7 (Tm.isInstance_anon _)⟩
      · have : n = n' := const_int_inj (Tm.IsInstance.eq_of_some (t := Tm.const (.int n'))
          (by simpa [Tm.map] using h8))
        subst this
        exact Or.inr ⟨hbk, B, Or.inl hB, hbp, xs, ts, n, k, hz, hBa, h7, hnk⟩
    · refine trueAt_of_mem hprim (A := A) ?_ ⟨hin.1.trans hApred.symm, hAin⟩
      change _ ∈ c (a.bodyLit W l).agent
      rw [← heq]
      have h1 := hmem l hl
      refine Or.inr (Or.inl ⟨_, h1, hneg, rfl, hA, fun h => absurd h hk⟩)
  · -- the head removes an atom, and adds none with a common instance
    set L := a.bodyLit W l with hL
    have hLm : L ∈ a.head W (sig 𝒢) := hmem l hl
    have hLn : L.neg = true := hneg
    have hprim := Act.head_primitive hS ha hLm
    have hcom : ∀ l' ∈ a.head W (sig 𝒢), l'.neg = false → l'.agent = L.agent →
        l'.atom.pred = L.atom.pred → ∀ X : List (Tm Ag), List.Forall₂ Tm.IsInstance L.atom.args X →
        List.Forall₂ Tm.IsInstance l'.atom.args X → False := by
      intro l' hl' hn' hag' hp' X h1 h2
      obtain ⟨m, hm, rfl⟩ := Act.mem_head_merged hform ha.wellTyped hl'
      have hx : m.agent = l.agent := Act.agent_inj hform ha.wellTyped (Or.inl ⟨m, hm, rfl⟩)
        (Or.inl ⟨l, hl, rfl⟩) hag'
      exact hno m hm hn' hx (commonInstance_of_ground a.val hp'.symm h1 h2)
    have htrue := (trueAt_primitive hS hprim).1
      ((hr _ (Act.mem_body_merged.2 ⟨_, hb, rfl⟩) rfl).1 rfl)
    have hloc : ∀ A ∈ model W (sig 𝒢) c L.agent, L.atom.pred = A.pred →
        (List.Forall₂ Tm.IsInstance L.atom.args A.args ∨ (sig 𝒢).counted L.atom.pred) →
        A ∈ c L.agent := by
      rintro A (h1 | ⟨h1, h2⟩ | ⟨-, h1, -⟩) hp hi
      · exact h1
      · rcases hi with hi | hi
        · exact absurd (h2 ▸ hi) (hrefl (hp ▸ h1))
        · exact absurd (hp ▸ h1) (sig_counted_not_reflexive hS hi)
      · exact absurd (hp.trans h1) hper
    by_cases hk : (sig 𝒢).counted L.atom.pred
    · obtain ⟨g, hg1, hg2, -⟩ := Act.mem_head.1 hLm
      obtain ⟨ts, u, h1, h2⟩ := Act.lit_counted hS ha (Or.inl hg1) (by rw [← hg2] at hk; exact hk)
      rw [hg2] at h1
      -- the atom that is removed, or of which some is removed
      obtain ⟨A, us, m, hA, hAp, hAa, hrm, hco⟩ : ∃ (A : GAtom Ag) (us : List (Tm Ag)) (m : ℤ),
          A ∈ c L.agent ∧ L.atom.pred = A.pred ∧ A.args = us ++ [Tm.const (.int m)] ∧
          (Atom.IsInstance L.atom A ∨ ∃ n, CountsAt (sig 𝒢) L.atom A n m) ∧
          (List.Forall₂ Tm.IsInstance ts us) := by
        rcases htrue with ⟨A, hA, hp, hi⟩ | ⟨-, A, hA, hp, ts', us, n, m, j1, j2, j3, -⟩
        · have hA' := hloc A hA hp (Or.inl hi)
          obtain ⟨us, m, -, h3⟩ := (hc _).counted A hA' (hp ▸ hk)
          refine ⟨A, us, m, hA', hp, h3, Or.inl ⟨hp, hi⟩, ?_⟩
          rw [show L.atom.args = ts ++ [u] from h1, h3] at hi
          obtain ⟨ys, y, h4, h5, -⟩ := forall₂_append_right hi
          rwa [(append_singleton_inj h4).1]
        · have hA' := hloc A hA hp (Or.inr hk)
          obtain ⟨vs, hvs⟩ := hcl hk ts' n j1
          have : vs = us := by
            subst hvs
            rw [List.forall₂_map_left_iff] at j3
            have : List.Forall₂ (· = ·) vs us := j3.imp (fun _ _ h => h.eq_of_some.symm)
            exact List.forall₂_eq_eq_eq ▸ this
          subst this
          refine ⟨A, vs, m, hA', hp, j2, Or.inr ⟨n, hk, hp.symm, vs, by rw [j1, hvs], j2⟩, ?_⟩
          have : L.atom.args = ts' ++ [Tm.const (.int n)] := j1
          rw [(append_singleton_inj (h1.symm.trans this)).1]; exact j3
      have hAk : (sig 𝒢).counted A.pred := hAp ▸ hk
      -- an atom with the arguments of `A` before the last, of which a literal counts, is `A`
      have hkey : ∀ D ∈ c L.agent, ∀ (s : Atom (Tm (Option Ag))) n k, CountsAt (sig 𝒢) s D n k →
          D.pred = A.pred → D.args.dropLast = us → k = m := by
        intro D hD s n k hcn hp hd
        exact huniq _ D hD A hA us k m (hp ▸ hAk) hp (hd ▸ (countsAt_iff.1 hcn).2.2.2) hAa
      have hinst : ∀ n : ℤ, (∀ k, u = Tm.const (.int k) → k = n) →
          List.Forall₂ Tm.IsInstance L.atom.args (us ++ [Tm.const (.int n)]) := by
        intro n h
        rw [h1]
        refine forall₂_append hco ?_
        rcases h2 with rfl | ⟨k, -, rfl⟩
        · exact Tm.isInstance_anon _
        · rw [h k rfl]
          simpa [Tm.map] using Tm.isInstance_map_some (Tm.const (.int n) : Tm Ag)
      have hcnt : ∀ k : ℤ, u = Tm.const (.int k) → L.atom.args = us.map (Tm.map some) ++ [u] := by
        rintro k rfl
        obtain ⟨vs, rfl⟩ := hcl hk ts k h1
        rw [List.forall₂_map_left_iff] at hco
        have : List.Forall₂ (· = ·) vs us := hco.imp (fun _ _ h => h.eq_of_some.symm)
        rw [show vs = us from List.forall₂_eq_eq_eq ▸ this] at h1
        exact h1
      rcases heq' hA with ⟨h3, h4⟩ | ⟨l', g1, g2, g3, g4, g5⟩ | ⟨l', g1, g2, g3, B, hB, n', m', hcn, he⟩
      · rcases h3 with ⟨-, h3⟩ | ⟨l', g1, g2, g3, D, hD, n', m', hcn, hlt, he⟩
        · have := h3 L hLm hLn rfl
          rcases hrm with h | ⟨n, h⟩
          · exact this.1 h
          · exact this.2 _ _ h
        · have hd : D.args.dropLast = us := by
            have := congrArg Atom.args he
            rw [hAa] at this; exact (append_singleton_inj this).1.symm
          have e1 := hkey D hD _ _ _ hcn (by rw [he]; rfl) hd
          have e2 : m = m' - n' := by
            have := congrArg Atom.args he
            rw [hAa] at this; exact const_int_inj (append_singleton_inj this).2
          have := hpos l' g1 D n' m' hcn
          omega
      · have hp' : l'.atom.pred = L.atom.pred := by rw [g4, hAp]; rfl
        rcases h2 with rfl | ⟨n, hn, rfl⟩
        · refine hcom l' g1 g2 g3 hp' _ (hinst m (fun k h => by cases h)) ?_
          rw [g4, ← hAa]; exact forall₂_instance_up A.args
        · have hLc : CountsAt (sig 𝒢) L.atom A n m := ⟨hk, hAp.symm, us, hcnt n rfl, hAa⟩
          have hle : n ≤ m := by
            rcases htrue with ⟨B, hB, hp, hi⟩ | ⟨-, B, hB, hp, ts', us', n1, m1, j1, j2, j3, j4⟩
            · have hB' := hloc B hB hp (Or.inl hi)
              have hi' := hi
              rw [show L.atom.args = us.map (Tm.map some) ++ [Tm.const (.int n)] from hcnt n rfl] at hi'
              have : B.args = us ++ [Tm.const (.int n)] := by
                have h7 : List.Forall₂ Tm.IsInstance
                    ((us ++ [Tm.const (.int n)]).map (Tm.map some)) B.args := by
                  simpa [Tm.map] using hi'
                rw [List.forall₂_map_left_iff] at h7
                exact (List.forall₂_eq_eq_eq ▸ h7.imp (fun _ _ h => h.eq_of_some.symm) : _ = _).symm
              exact le_of_eq (huniq _ B hB' A hA us n m (hp ▸ hk) (hp.symm.trans hAp) this hAa)
            · have hB' := hloc B hB hp (Or.inr hk)
              have h7 := append_singleton_inj ((hcnt n rfl).symm.trans j1)
              have h8 := const_int_inj h7.2
              rw [← h7.1, List.forall₂_map_left_iff] at j3
              have h9 : us = us' :=
                List.forall₂_eq_eq_eq ▸ j3.imp (fun _ _ h => h.eq_of_some.symm)
              have := huniq _ B hB' A hA us m1 m (hp ▸ hk) (hp.symm.trans hAp) (h9 ▸ j2) hAa
              omega
          rcases hle.eq_or_lt with rfl | hlt
          · refine hcom l' g1 g2 g3 hp' _ (hinst n (fun k h => const_int_inj h.symm)) ?_
            rw [g4, ← hAa]; exact forall₂_instance_up A.args
          · refine g5 hAk (A.setLast (m - n)) (Or.inr ⟨L, hLm, hLn, rfl, A, hA, n, m, hLc, hlt, rfl⟩)
              m (m - n) ?_
            refine ⟨by rw [g4]; exact hAk, by rw [g4]; rfl, us, ?_, by simp [Atom.setLast, hAa]⟩
            rw [g4]; simp [Atom.up, hAa, Tm.map]
      · have hd : B.args.dropLast = us := by
          have := congrArg Atom.args he
          rw [hAa] at this; exact (append_singleton_inj this).1.symm
        have hBp : B.pred = A.pred := by rw [he]; rfl
        have e2 : m = m' + n' := by
          have := congrArg Atom.args he
          rw [hAa] at this; exact const_int_inj (append_singleton_inj this).2
        have hn' := hpos l' g1 B n' m' hcn
        have hla : l'.atom.args = us.map (Tm.map some) ++ [Tm.const (.int n')] := by
          rw [← hd]; exact (countsAt_iff.1 hcn).2.2.1
        have hli : List.Forall₂ Tm.IsInstance l'.atom.args (us ++ [Tm.const (.int n')]) := by
          rw [hla]
          exact forall₂_append (forall₂_instance_up us)
            (by simpa [Tm.map] using Tm.isInstance_map_some (Tm.const (.int n') : Tm Ag))
        have hp' : l'.atom.pred = L.atom.pred := hcn.2.1.symm.trans (hBp.trans hAp.symm)
        refine hcom l' g1 g2 g3 hp' _ (hinst n' (fun k hu => ?_)) hli
        rcases hB with ⟨hB, -⟩ | ⟨l2, f1, f2, f3, D, hD, n2, m2, hcn2, hlt, he2⟩
        · have := hkey B hB _ _ _ hcn hBp hd
          omega
        · have hd2 : D.args.dropLast = us := by
            rw [← hd, he2]; simp [Atom.setLast]
          have hDp : D.pred = A.pred := by rw [← hBp, he2]; rfl
          have e3 := hkey D hD _ _ _ hcn2 hDp hd2
          have e4 : m' = m2 - n2 := by
            have := (countsAt_iff.1 hcn).2.2.2
            rw [hd, he2] at this
            exact (const_int_inj (append_singleton_inj this).2).symm
          have h7 : l2.atom.args = us.map (Tm.map some) ++ [Tm.const (.int n2)] := by
            rw [← hd2]; exact (countsAt_iff.1 hcn2).2.2.1
          have := Act.counted_unique hS ha hLm f1 (hLn.trans f2.symm) f3.symm
            (hAp.trans (hDp.symm.trans hcn2.2.1)) hk (hcnt k hu) h7
          subst this
          have e5 := (append_singleton_inj ((hcnt k hu).symm.trans h7)).2
          rw [hu] at e5
          have := const_int_inj e5
          omega
    · rcases htrue with ⟨A, hA, hp, hi⟩ | ⟨h, -⟩
      · have hA' := hloc A hA hp (Or.inl hi)
        rcases (mem_produce_iff (S := sig 𝒢) (fun _ _ _ _ => hp ▸ hk)).1 (heq' hA') with ⟨-, h⟩ | h
        · exact h L hLm hLn rfl ⟨hp, hi⟩
        · exact hcom _ h rfl rfl hp.symm _ hi (forall₂_instance_up A.args)
      · exact hk h

omit hS in
/-- `C′` of an act with no guard has no guard. -/
theorem Act.merged_guards_nil {a : Act TS Ag} (hg : a.guards W = ∅) :
    (a.merged (sig 𝒢)).guards = [] := by
  by_contra hne
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨y, hy, -⟩ := Imp.mem_merge_guards.1 hx
  have : W.agentOf (a.val y) ∈ a.guards W := ⟨y, hy, rfl⟩
  rw [hg] at this
  exact this

variable (W 𝒢) in
/-- An agent as in W5: the implication of the act, with one variable in place of each set of variables over
agents with one value, has at `x` one of the two of W5: an atom in the head whose absence the body requires, or an
atom in the body that the head removes and does not add. -/
def Act.W5At (a : Act TS Ag) (x : Ag) : Prop :=
  (∃ l ∈ (a.merged (sig 𝒢)).head, (a.bodyLit W l).agent = x ∧ l.neg = false ∧
    ∃ b ∈ (a.merged (sig 𝒢)).body, b.neg = true ∧ b.agent = l.agent ∧ Imp.InstanceOf l.atom b.atom) ∨
  (∃ l ∈ (a.merged (sig 𝒢)).head, (a.bodyLit W l).agent = x ∧ l.neg = true ∧
    ({ l with neg := false } : BLit) ∈ (a.merged (sig 𝒢)).body ∧
    (∀ l' ∈ (a.merged (sig 𝒢)).head, l'.neg = false → l'.agent = l.agent → ¬ Imp.CommonInstance l.atom l'.atom) ∧
    ((sig 𝒢).reflexive l.atom.pred ∨ (sig 𝒢).counted l.atom.pred → ∀ t ∈ l.atom.args, ¬ t.Occurs none))

omit hS in
/-- By W5 an act with no guard has such an agent. -/
theorem Act.IsAct.w5At {a : Act TS Ag} (ha : a.IsAct W 𝒢) (hg : a.guards W = ∅) : ∃ x, a.W5At W 𝒢 x := by
  rcases (ha.wf.w5 (Act.merged_guards_nil hg)).2 with ⟨l, hl, h⟩ | ⟨l, hl, h⟩
  · exact ⟨_, .inl ⟨l, hl, rfl, h⟩⟩
  · exact ⟨_, .inr ⟨l, hl, rfl, h⟩⟩

omit hS in
theorem Act.W5At.participant {a : Act TS Ag} {x : Ag} (h : a.W5At W 𝒢 x) : x ∈ a.participants W := by
  rcases h with ⟨l, hl, rfl, -⟩ | ⟨l, hl, rfl, -⟩ <;>
  · obtain ⟨y, hy, he⟩ := Imp.merge_agents (C := a.imp) (val := a.val) (S := sig 𝒢) (Or.inl ⟨l, hl, rfl⟩)
    exact ⟨y, hy, by simp only [Act.bodyLit, ← he]; rw [Imp.val_rep (C := a.imp) (val := a.val)]⟩

/-- By W5 and C4 an act changes the local state of an agent as in W5, where the body holds at this agent. -/
theorem Act.W5At.changes {c : Config Ag} (hc : ∀ p, IsLocalState (sig 𝒢) (c p))
    {a : Act TS Ag} (ha : a.IsAct W 𝒢) {x : Ag} (h : a.W5At W 𝒢 x)
    (hr : ∀ l ∈ a.body W, l.agent = x → (l.neg = false → TrueAt W (sig 𝒢) c x l.atom) ∧
      (l.neg = true → ¬ TrueAt W (sig 𝒢) c x l.atom)) :
    produce (sig 𝒢) c (a.head W (sig 𝒢)) x ≠ c x := by
  refine Act.changes_aux hS hc ha hr (h.imp id ?_)
  rintro ⟨l, hl, hx, hn, hb, hno, hanon⟩
  refine ⟨l, hl, hx, hn, hb, hno, fun hrf hi => ?_, ?_, fun hk ts n he => ?_⟩
  · obtain ⟨A, hA⟩ := bodyLit_ground (W := W) (a := a) (hanon (Or.inl hrf))
    refine ha.wf.w1.2.1 l hl hrf (Act.merged_self hS ha hl hrf ?_)
    have h1 : Atom.IsInstance A.up ⟨A.pred, [Tm.leaf (a.bodyLit W l).agent]⟩ :=
      ⟨rfl, by rw [hA] at hi; exact hi⟩
    rw [hA, ← h1.eq_of_up]
    simp [Atom.up, Tm.map, Act.bodyLit]
  · obtain ⟨g, hg1, rfl, -⟩ := Imp.mem_merge_head.1 hl
    rcases ha.impIn.head_cases hg1 with ⟨n, hn, -, hin⟩ | ⟨x, T, rfl⟩
    · exact ((hS.wf _ ha.mem).c4 n hn g hin).1
    · simp [Act.bodyLit, Lit.ren, Contract.undLit, undertakeAtom]
  · obtain ⟨A, hA⟩ := bodyLit_ground (W := W) (a := a) (hanon (Or.inr hk))
    rw [hA] at he
    refine ⟨A.args.dropLast, ?_⟩
    have := congrArg List.dropLast he
    simpa [Atom.up, List.map_dropLast] using this.symm

end

end Grassroots.Calculus
