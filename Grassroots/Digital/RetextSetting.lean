/-
A set of contracts with other canonical texts is as in Definition (Set of contracts) of the
Calculus, if the set is.  So the contracts Digital `G`, for
`G ∈ 𝒢`, are a set of contracts as `𝒢` is.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit db67f26a, main.tex; and
EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 06c348d1, sections/01b-contract-object.tex.
-/
import Grassroots.Digital.RetextSemantics

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

/-! ## Contracts -/

namespace Contract
variable (e ν : String ≃ String) {𝒢 : Set (Contract TS)} {G : Contract TS}

theorem declares_retext {φ : Pred} : (G.retext e ν).Declares (φ.retext e) ↔ G.Declares φ := by
  constructor
  · rintro ⟨d', hd', hp⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact ⟨d, hd, (Pred.retext_eq_iff e).1 hp⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d.retext e, List.mem_map_of_mem hd, rfl⟩

theorem IsSuper.retext {K : Contract TS} (h : G.IsSuper 𝒢 K) :
    (G.retext e ν).IsSuper (Contract.retext e ν '' 𝒢) (K.retext e ν) :=
  ⟨⟨K, h.1, rfl⟩, List.mem_map_of_mem h.2⟩

theorem HasPred.retext {φ : Pred} (h : G.HasPred 𝒢 φ) :
    (G.retext e ν).HasPred (Contract.retext e ν '' 𝒢) (φ.retext e) := by
  rcases h with h | ⟨K, hK, hd⟩
  · exact Or.inl ((declares_retext e ν).2 h)
  · exact Or.inr ⟨K.retext e ν, hK.retext e ν, (declares_retext e ν).2 hd⟩

theorem WellFormed.retext (h : G.WellFormed 𝒢) :
    (G.retext e ν).WellFormed (Contract.retext e ν '' 𝒢) where
  imps := by
    intro n' hn'
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
    exact (h.imps n hn).retext (sig_retext e ν 𝒢)
  decls := by
    obtain ⟨h1, h2⟩ := h.decls
    refine ⟨?_, ?_⟩
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      obtain ⟨h3, h4, h5, h6⟩ := h1 d hd
      refine ⟨?_, ?_, h5, ?_⟩
      · intro hc
        obtain ⟨h7, h8, h9, h10⟩ := h3 hc
        exact ⟨h7, h8, h9, by simp [Decl.retext, h10]⟩
      · intro hc
        exact h4 (fun h0 => hc (by simp [Decl.retext, h0]))
      · rcases h6 with hp | ⟨name, hp⟩
        · left
          show d.pred.retext e = _
          rw [hp]
          rfl
        · right
          refine ⟨name, ?_⟩
          show d.pred.retext e = _
          rw [hp]
          rfl
    · intro d1' hd1' d2' hd2' hp
      obtain ⟨d1, hd1, rfl⟩ := List.mem_map.1 hd1'
      obtain ⟨d2, hd2, rfl⟩ := List.mem_map.1 hd2'
      rw [h2 d1 hd1 d2 hd2 ((Pred.retext_eq_iff e).1 hp)]
  clauses := by
    intro d' hd' cl' hcl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    obtain ⟨cl, hc, rfl⟩ := Option.map_eq_some_iff.1 hcl
    exact (h.clauses d hd cl hc).retext (sig_retext e ν 𝒢)
  c1 := by
    obtain ⟨h1, h0, h2⟩ := h.c1
    refine ⟨?_, ?_, ?_⟩
    · intro n' hn'
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      refine ⟨?_, ?_⟩
      · intro l' hl'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
        exact ((h1 n hn).1 l hl).imp (HasPred.retext e ν)
          (fun hu => (Pred.retext_undertake_iff e).2 hu)
      · intro l' hl'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
        exact ((h1 n hn).2 l hl).imp (HasPred.retext e ν)
          (fun hu => (Pred.retext_undertake_iff e).2 hu)
    · intro d' hd' cl' hcl s' hs'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      obtain ⟨cl, hc, rfl⟩ := Option.map_eq_some_iff.1 hcl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
      exact (h0 d hd cl hc s hs).imp (HasPred.retext e ν)
        (fun hu => (Pred.retext_undertake_iff e).2 hu)
    · intro n' hn'
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      rcases h2 n hn with h3 | ⟨K, hK, m, hm, σ, ρ, hρ, haug, hh⟩
      · left
        intro l' hl'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
        exact (h3 l hl).imp (declares_retext e ν).2 (fun hu => (Pred.retext_undertake_iff e).2 hu)
      · right
        refine ⟨K.retext e ν, hK.retext e ν, m.retext e ν, List.mem_map_of_mem hm,
          fun v => Tm.retext e (σ v), ρ, hρ.retext e, ?_, ?_⟩
        · show (n.imp.retext e).Augments ((m.imp.retext e).inst _ ρ n.imp.ty)
          rw [Imp.inst_retext]
          exact haug.retext e
        · intro l' hl'
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
          rcases hh l hl with h4 | h4 | h4
          · exact Or.inl ((declares_retext e ν).2 h4)
          · exact Or.inr (Or.inl ((Pred.retext_undertake_iff e).2 h4))
          · refine Or.inr (Or.inr ?_)
            show Lit.retext e l ∈ ((m.imp.retext e).inst _ ρ n.imp.ty).head
            rw [Imp.inst_retext]
            exact List.mem_map_of_mem h4
  c2 := by
    obtain ⟨h1, h2⟩ := h.c2
    refine ⟨?_, ?_⟩
    · intro d' hd' hp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      obtain ⟨h3, h4, h5, h6, h7⟩ := h1 d hd ((Pred.retext_person_iff e).1 hp)
      exact ⟨h3, h4, h5, h6, by simp [Decl.retext, h7]⟩
    · have hd : (G.retext e ν).Declares Pred.person ↔ G.Declares Pred.person :=
        declares_retext e ν (φ := Pred.person)
      have hs : (G.retext e ν).supers = [] ↔ G.supers = [] := List.map_eq_nil_iff
      rw [hd, ne_eq, hs]
      exact h2
  c3 := by
    obtain ⟨h1, h2, h4, h3, h5, h6⟩ := h.c3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n' hn'
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      exact ⟨(h1 n hn).1.retext e, (h1 n hn).2⟩
    · intro n' hn' hint
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      have back : ∀ C : Imp TS, (C.retext e).Introductory → C.Introductory := by
        intro C h
        have := Imp.Introductory.retext e.symm h
        rwa [Imp.retext_cancel (e_cancel e)] at this
      exact (h2 n hn (hint.imp (back _) (back _))).retext e
    · intro n' hn' m' hm' hs
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hm'
      exact (h4 n hn m hm ⟨ν.injective hs.1, hs.2⟩).retext e
    · intro d' hd' hp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      have hp0 : d.pred ≠ Pred.person := fun hp0 => hp ((Pred.retext_person_iff e).2 hp0)
      obtain ⟨K, hKt, name, hdec, T, hT⟩ := h3 d hd hp0
      refine ⟨K.retext e ν, ?_, name, ?_, e T, ?_⟩
      · show e K.text = e d.origin
        rw [hKt]
      · exact (declares_retext e ν (φ := Pred.decl K.text name)).2 hdec
      · show d.pred.retext e = _
        rw [hT]
        rfl
    · intro T T' name hT hT'
      have back : ∀ T, (G.retext e ν).HasPred (Contract.retext e ν '' 𝒢) (Pred.decl T name) →
          G.HasPred 𝒢 (Pred.decl (e.symm T) name) := by
        intro T h
        have := h.retext e.symm ν.symm
        rwa [Contract.retext_cancel (e_cancel e) (e_cancel ν),
          Contract.image_retext_cancel (e_cancel e) (e_cancel ν)] at this
      exact e.symm.injective (h5 _ _ name (back T hT) (back T' hT'))
    · intro n' hn' m' hm' h
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hm'
      have back : ∀ C : Imp TS, ((C.retext e).retext e.symm).parts = C.parts := fun C => by
        rw [Imp.retext_cancel (e_cancel e)]
      have h : (n.imp.retext e).parts = (m.imp.retext e).parts := h
      have h := h6 n hn m hm (by
        rw [← back n.imp, ← back m.imp, Imp.retext_parts, h, ← Imp.retext_parts])
      exact ⟨congrArg ν h.1, h.2⟩
  c4 := by
    intro n' hn' l' hl'
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨h1, h2⟩ := h.c4 n hn l hl
    refine ⟨fun hp => h1 ((Pred.retext_person_iff e).1 hp), fun hneg hu => ?_⟩
    obtain ⟨⟨t, hargs, ht⟩, hg1, hg2⟩ := h2 hneg ((Pred.retext_undertake_iff e).1 hu)
    refine ⟨⟨t.retext e, ?_, ?_⟩, hg1, hg2⟩
    · show l.atom.args.map (Tm.retext e) = _
      rw [hargs]
      rfl
    · rcases ht with ⟨K, hK, rfl⟩ | ⟨v, rfl, hv⟩
      · exact Or.inl ⟨K.retext e ν, ⟨K, hK, rfl⟩, by simp [textTm, Contract.retext, Const.retext]⟩
      · exact Or.inr ⟨v, by simp, hv⟩

end Contract

theorem ContractSet.WellFormed.retext (e ν : String ≃ String) {𝒢 : Set (Contract TS)}
    (h : ContractSet.WellFormed 𝒢) : ContractSet.WellFormed (Contract.retext e ν '' 𝒢) where
  wf := by
    rintro _ ⟨G, hG, rfl⟩
    exact (h.wf G hG).retext e ν
  s1 := by
    rintro _ ⟨G, hG, rfl⟩ _ ⟨K, hK, rfl⟩ ht
    rw [h.s1 G hG K hK (e.injective ht)]
  s2 := by
    rintro _ ⟨G, hG, rfl⟩ T' hT'
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
    obtain ⟨K, hK, hKt, hsup⟩ := h.s2 G hG T hT
    refine ⟨K.retext e ν, ⟨K, hK, rfl⟩, ?_, ?_⟩
    · show e K.text = e T
      rw [hKt]
    · intro T'' hT''
      obtain ⟨T2, hT2, rfl⟩ := List.mem_map.1 hT''
      exact List.mem_map_of_mem (hsup T2 hT2)
  irrefl := by
    rintro _ ⟨G, hG, rfl⟩ hmem
    obtain ⟨T, hT, heq⟩ := List.mem_map.1 hmem
    exact h.irrefl G hG (e.injective heq ▸ hT)

/-! ## The setting -/

theorem Setting.retext (e ν : String ≃ String) {W : World TS Ag} {𝒢 : Set (Contract TS)}
    (h : Setting (W.pull e) 𝒢) : Setting W (Contract.retext e ν '' 𝒢) where
  wf := h.wf.retext e ν
  contract_values := by
    intro τ hτ t
    have key : W.hasType ((t.retext e.symm).retext e) τ ↔
        ∃ G ∈ 𝒢, t.retext e.symm = textTm G.text := h.contract_values τ hτ (t.retext e.symm)
    rw [Tm.retext_cancel (e_cancel' e)] at key
    rw [key]
    constructor
    · rintro ⟨G, hG, hGt⟩
      refine ⟨G.retext e ν, ⟨G, hG, rfl⟩, ?_⟩
      have := congrArg (Tm.retext e) hGt
      rw [Tm.retext_cancel (e_cancel' e)] at this
      rw [this]
      simp [textTm, Contract.retext, Const.retext]
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩
      exact ⟨G, hG, by simp [textTm, Contract.retext, Const.retext]⟩
  comp_local := by
    rintro _ ⟨G, hG, rfl⟩ p a' s1 s2 ⟨d', hd', hp, hc⟩ hs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    obtain ⟨a, rfl⟩ := Atom.retext_surjective e a'
    have him : ∀ s : LocalState Ag, Atom.retext e '' (Atom.retext e.symm '' s) = s := by
      intro s
      rw [Set.image_image]
      simp only [Atom.retext_cancel (e_cancel' e), Set.image_id']
    have hmem : ∀ (s : LocalState Ag) (b : GAtom Ag), b ∈ Atom.retext e.symm '' s ↔
        b.retext e ∈ s := by
      intro s b
      rw [← Atom.retext_mem_image e, him]
    have := h.comp_local G hG p a (Atom.retext e.symm '' s1) (Atom.retext e.symm '' s2)
      ⟨d, hd, (Pred.retext_eq_iff e).1 hp, hc⟩ (fun b hb => by
        rw [hmem, hmem]
        exact hs _ (hb.retext e ν))
    simpa only [World.pull, him] using this
  comp_functional := by
    intro p s a b hc hf hpred ha hb ts v w hargs hbargs
    obtain ⟨a0, rfl⟩ := Atom.retext_surjective e a
    obtain ⟨b0, rfl⟩ := Atom.retext_surjective e b
    have hS := sig_retext e ν 𝒢
    have him : Atom.retext e '' (Atom.retext e.symm '' s) = s := by
      rw [Set.image_image]
      simp only [Atom.retext_cancel (e_cancel' e), Set.image_id']
    have := h.comp_functional p (Atom.retext e.symm '' s) a0 b0 ((hS.computable _).1 hc)
      ((hS.functional _).1 hf) ((Pred.retext_eq_iff e).1 hpred)
      (by simpa only [World.pull, him] using ha) (by simpa only [World.pull, him] using hb) _ _ _
      (args_retext_split (e_cancel e) hargs) (args_retext_split (e_cancel e) hbargs)
    exact Tm.retext_injective (e_cancel' e) this

/-- The contracts with `e⁻¹(T)` for each canonical text `T` of `𝒢`, in the world `W.pull e`. -/
theorem Setting.pull (e ν : String ≃ String) {W : World TS Ag} {𝒢 : Set (Contract TS)}
    (h : Setting W 𝒢) : Setting (W.pull e) (Contract.retext e.symm ν.symm '' 𝒢) := by
  have h' : Setting ((W.pull e).pull e.symm) 𝒢 := by
    rw [World.pull_pull]
    exact h
  exact Setting.retext e.symm ν.symm h'

end Grassroots.Calculus
