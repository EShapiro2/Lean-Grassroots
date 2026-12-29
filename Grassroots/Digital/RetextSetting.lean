/-
A set of contracts with other canonical texts is as in Definition (Syntax) and Definition
(Operational semantics) of the Calculus, if the set is.  So the contracts Digital `G`, for
`G ∈ 𝒢`, are a set of contracts as `𝒢` is.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex; and
EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5, sections/01b-contract-object.tex.
-/
import Grassroots.Digital.RetextSemantics

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

theorem Tm.map_retext_eq_singleton_leaf {α : Type} {f : String → String} {ts : List (Tm α)}
    {a : α} (h : ts.map (Tm.retext f) = [Tm.leaf a]) : ts = [Tm.leaf a] := by
  match ts, h with
  | [t], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    rw [Tm.retext_eq_leaf.1 h]
  | [], h => simp at h
  | _ :: _ :: _, h => simp at h

/-! ## Implications -/

namespace Imp
variable {e : String ≃ String} {S S' : Sig} (hS : SigRel e S S') {C : Imp TS}
include hS

theorem PrimBodyAtom.retext {x : Var} {l : BLit} (h : C.PrimBodyAtom S x l) :
    (C.retext e).PrimBodyAtom S' x (Lit.retext e l) :=
  ⟨List.mem_map_of_mem h.1, h.2.1, h.2.2.1, (hS.primitive _).2 h.2.2.2⟩

theorem GivenBy.retext {x v : Var} (h : C.GivenBy S x v) : (C.retext e).GivenBy S' x v := by
  induction h with
  | body hp ht ho =>
    exact .body (hp.retext hS) (List.mem_map_of_mem ht) (Tm.occurs_retext.2 ho)
  | head hg hv => exact .head hg (by rw [retext_headVars]; exact hv)
  | @comp l ts u v hl hneg hag hc hf hargs _ ho ih =>
    refine .comp (l := Lit.retext e l) (ts := ts.map (Tm.retext e)) (u := Tm.retext e u)
      (List.mem_map_of_mem hl) hneg hag ((hS.computable _).2 hc) ((hS.functional _).2 hf) ?_ ?_
      (Tm.occurs_retext.2 ho)
    · show l.atom.args.map (Tm.retext e) = _
      rw [hargs]
      simp
    · intro t ht w hw
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
      exact ih t0 ht0 w (Tm.occurs_retext.1 hw)

theorem InPrimBodyAtomOf.retext {u v : Var} (h : C.InPrimBodyAtomOf S u v) :
    (C.retext e).InPrimBodyAtomOf S' u v := by
  obtain ⟨l, hp, t, ht, ho⟩ := h
  exact ⟨Lit.retext e l, hp.retext hS, Tm.retext e t, List.mem_map_of_mem ht,
    Tm.occurs_retext.2 ho⟩

theorem Edge.retext {u v : Var} (h : C.Edge S u v) : (C.retext e).Edge S' u v := by
  obtain ⟨hu, hv, hne, hin⟩ := h
  refine ⟨?_, ?_, hne, hin.retext hS⟩
  · rw [retext_agents]; exact hu
  · rw [retext_agents]; exact hv

theorem Connected.retext {u v : Var} (h : C.Connected S u v) : (C.retext e).Connected S' u v :=
  Relation.ReflTransGen.mono
    (fun _ _ (h : C.Edge S _ _ ∨ C.Edge S _ _) => h.imp (Edge.retext hS) (Edge.retext hS)) u v h

theorem WellFormed.retext (h : C.WellFormed S) : (C.retext e).WellFormed S' where
  form := by
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      exact h.form.1 (List.map_eq_nil_iff.1 hnil)
    · intro x hx
      rw [retext_agents]
      exact h.form.2.1 x hx
    · intro x hx
      rw [retext_agents] at hx
      exact h.form.2.2 x hx
  w1 := by
    obtain ⟨h1, h2, h3⟩ := h.w1
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      exact (hS.primitive _).2 (h1 l0 hl0)
    · intro l hl hr heq
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      exact h2 l0 hl0 ((hS.reflexive _).1 hr) (Tm.map_retext_eq_singleton_leaf heq)
    · intro l hl hneg hp
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      exact h3 l0 hl0 hneg ((hS.persistent _).1 hp)
  w2 := by
    intro l hl hneg
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    have h2 : ({ Lit.retext e l0 with neg := false } : HLit).toBody =
        Lit.retext e ({ l0 with neg := false } : HLit).toBody :=
      Lit.toBody_retext e { l0 with neg := false }
    rw [h2]
    exact List.mem_map_of_mem (h.w2 l0 hl0 hneg)
  w3 := by
    intro l hl hneg hf
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, ts, v, hargs, h2⟩ := h.w3 l0 hl0 hneg ((hS.functional _).1 hf)
    refine ⟨?_, ts.map (Tm.retext e), v.retext e, ?_, ?_⟩
    · intro l' hl' hneg' hag hpred
      obtain ⟨l1, hl1, rfl⟩ := List.mem_map.1 hl'
      rw [h1 l1 hl1 hneg' hag ((Pred.retext_eq_iff e).1 hpred)]
    · show l0.atom.args.map (Tm.retext e) = _
      rw [hargs]
      simp
    · intro hc
      rw [retext_creates] at hc
      have key : (⟨true, l0.agent, ⟨l0.atom.pred.retext e,
          (ts.map (Tm.retext e)).map (Tm.map some) ++ [Tm.leaf none]⟩⟩ : BLit) =
          Lit.retext e ⟨true, l0.agent, ⟨l0.atom.pred, ts.map (Tm.map some) ++ [Tm.leaf none]⟩⟩ := by
        simp only [Lit.retext, Atom.retext, List.map_append, List.map_map, List.map_cons,
          List.map_nil, Tm.retext_leaf, Lit.mk.injEq, Atom.mk.injEq, true_and,
          List.append_cancel_right_eq]
        exact List.map_congr_left (fun t _ => (Tm.retext_map e some t).symm)
      show (⟨true, l0.agent, ⟨l0.atom.pred.retext e,
          (ts.map (Tm.retext e)).map (Tm.map some) ++ [Tm.leaf none]⟩⟩ : BLit) ∈ _
      rw [key]
      exact List.mem_map_of_mem (h2 hc)
  w4 := by
    intro l hl hc t ht ho
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    exact h.w4 l0 hl0 ((hS.computable _).1 hc) t0 ht0 (Tm.occurs_retext.1 ho)
  w5 := by
    intro hg
    obtain ⟨h1, h2⟩ := h.w5 hg
    refine ⟨fun x hx => ?_, h2.imp ?_ ?_⟩
    · rw [retext_agents] at hx
      obtain ⟨l, hl, ha⟩ := h1 x hx
      exact ⟨Lit.retext e l, List.mem_map_of_mem hl, ha⟩
    · rintro ⟨l, hl, hn, b, hb, hbn, hba, hp, hin⟩
      refine ⟨Lit.retext e l, List.mem_map_of_mem hl, hn, Lit.retext e b, List.mem_map_of_mem hb,
        hbn, hba, congrArg (Pred.retext e) hp, ?_⟩
      simp only [Lit.retext, Atom.retext, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hin.imp (fun _ _ h => h.retext e)
    · rintro ⟨l, hl, hn, hb, hno⟩
      refine ⟨Lit.retext e l, List.mem_map_of_mem hl, hn, ?_, ?_⟩
      · have h2 : ({ Lit.retext e l with neg := false } : HLit).toBody =
            Lit.retext e ({ l with neg := false } : HLit).toBody :=
          Lit.toBody_retext e { l with neg := false }
        rw [h2]
        exact List.mem_map_of_mem hb
      · intro l' hl' hn' ha' hco
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
        refine hno l0 hl0 hn' ha' ⟨(Pred.retext_eq_iff e).1 hco.1, ?_⟩
        obtain ⟨f, f', hff⟩ := hco.2
        refine ⟨fun v => Tm.retext e.symm (f v), fun v => Tm.retext e.symm (f' v), ?_⟩
        have := congrArg (List.map (Tm.retext e.symm)) hff
        simpa [Lit.retext, Atom.retext, Function.comp_def, Tm.retext_bind, Tm.retext_cancel]
          using this
  w6 := by
    intro hg x hx
    rw [retext_headVars] at hx
    exact h.w6 hg x hx
  w7 := by
    have init : ∀ x, C.Initiator S x → (C.retext e).Initiator S' x := by
      intro x hx
      refine ⟨by rw [retext_agents]; exact hx.1, fun v hv hne => ?_⟩
      rw [retext_vars] at hv
      exact (hx.2 v hv hne).retext hS
    refine ⟨?_, fun hg => ?_⟩
    · obtain ⟨x, hx⟩ := h.w7.1
      exact ⟨x, init x hx⟩
    · obtain ⟨x, hxg, hx⟩ := h.w7.2 hg
      exact ⟨x, hxg, init x hx⟩
  w8 := by
    intro l hl hneg t ht v ho hinc
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    rcases h.w8 l0 hl0 hneg t0 ht0 v (Tm.occurs_retext.1 ho) hinc with h1 | ⟨u, hu⟩
    · left
      rw [retext_agents]
      exact h1
    · exact Or.inr ⟨u, hu.retext hS⟩
  w9 := by
    rcases h.w9 with h1 | h1
    · left
      intro u hu v hv
      rw [retext_agents] at hu hv
      exact (h1 u hu v hv).retext hS
    · right
      intro u hu
      rw [retext_agents] at hu
      obtain ⟨w, hc, hw⟩ := h1 u hu
      exact ⟨w, hc.retext hS, hw.imp id (fun h => (retext_creates e C).2 h)⟩

end Imp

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
      refine ⟨(h1 d hd).1, ?_⟩
      rcases (h1 d hd).2 with hp | ⟨name, hp⟩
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
  c1 := by
    obtain ⟨h1, h2⟩ := h.c1
    refine ⟨?_, ?_⟩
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
    · intro n' hn'
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      rcases h2 n hn with h3 | ⟨K, hK, m, hm, ρ, hρ, haug, hh⟩
      · left
        intro l' hl'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
        exact (h3 l hl).imp (declares_retext e ν).2 (fun hu => (Pred.retext_undertake_iff e).2 hu)
      · right
        refine ⟨K.retext e ν, hK.retext e ν, m.retext e ν, List.mem_map_of_mem hm, ρ, hρ, ?_, ?_⟩
        · show (n.imp.retext e).Augments ((m.imp.retext e).rename ρ n.imp.ty)
          rw [Imp.rename_retext]
          exact haug.retext e
        · intro l' hl'
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
          rcases hh l hl with h4 | h4 | h4
          · exact Or.inl ((declares_retext e ν).2 h4)
          · exact Or.inr (Or.inl ((Pred.retext_undertake_iff e).2 h4))
          · refine Or.inr (Or.inr ?_)
            show Lit.retext e l ∈ ((m.imp.retext e).rename ρ n.imp.ty).head
            rw [Imp.rename_retext]
            exact List.mem_map_of_mem h4
  c2 := by
    obtain ⟨h1, h2⟩ := h.c2
    refine ⟨?_, ?_⟩
    · intro d' hd' hp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      exact h1 d hd ((Pred.retext_person_iff e).1 hp)
    · have hd : (G.retext e ν).Declares Pred.person ↔ G.Declares Pred.person :=
        declares_retext e ν (φ := Pred.person)
      have hs : (G.retext e ν).supers = [] ↔ G.supers = [] := List.map_eq_nil_iff
      rw [hd, ne_eq, hs]
      exact h2
  c3 := by
    obtain ⟨h1, h2, h3⟩ := h.c3
    refine ⟨?_, ?_, ?_⟩
    · intro n' hn'
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      exact (h1 n hn).retext e
    · intro n' hn' hint
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
      have hint0 : n.imp.Introductory := by
        have := Imp.Introductory.retext e.symm hint
        rwa [show (n.retext e ν).imp = n.imp.retext e from rfl,
          Imp.retext_cancel (e_cancel e)] at this
      obtain ⟨h4, h5, h6⟩ := h2 n hn hint0
      refine ⟨?_, ?_, ?_⟩
      · show ν n.originContract = ν G.name
        rw [h4]
      · show n.originImp.retext e = n.imp.retext e
        rw [h5]
      · intro n2' hn2' heq
        obtain ⟨n2, hn2, rfl⟩ := List.mem_map.1 hn2'
        rw [h6 n2 hn2 (Imp.retext_injective (e_cancel e) heq)]
    · intro d' hd' hp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      have hp0 : d.pred ≠ Pred.person := fun hp0 => hp ((Pred.retext_person_iff e).2 hp0)
      obtain ⟨K, hK, hKt, name, hdec, T, hT⟩ := h3 d hd hp0
      refine ⟨K.retext e ν, ⟨K, hK, rfl⟩, ?_, name, ?_, e T, ?_⟩
      · show e K.text = e d.origin
        rw [hKt]
      · exact (declares_retext e ν (φ := Pred.decl K.text name)).2 hdec
      · show d.pred.retext e = _
        rw [hT]
        rfl
  c4 := by
    intro n' hn' l' hl' hneg
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨h1, h2⟩ := h.c4 n hn l hl hneg
    refine ⟨fun hp => h1 ((Pred.retext_person_iff e).1 hp), fun hu => ?_⟩
    obtain ⟨⟨t, hargs, ht⟩, hg1, hg2⟩ := h2 ((Pred.retext_undertake_iff e).1 hu)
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
  comp_functional := by
    intro p a b hc hf hpred ha hb ts v w hargs hbargs
    obtain ⟨a0, rfl⟩ := Atom.retext_surjective e a
    obtain ⟨b0, rfl⟩ := Atom.retext_surjective e b
    have hS := sig_retext e ν 𝒢
    have ha0 : a0.args = ts.map (Tm.retext e.symm) ++ [v.retext e.symm] := by
      have := congrArg (List.map (Tm.retext e.symm)) hargs
      rw [show (a0.retext e).args = a0.args.map (Tm.retext e) from rfl,
        map_cancel (Tm.retext_cancel (e_cancel e))] at this
      rw [this]
      simp
    have hb0 : b0.args = ts.map (Tm.retext e.symm) ++ [w.retext e.symm] := by
      have := congrArg (List.map (Tm.retext e.symm)) hbargs
      rw [show (b0.retext e).args = b0.args.map (Tm.retext e) from rfl,
        map_cancel (Tm.retext_cancel (e_cancel e))] at this
      rw [this]
      simp
    have := h.comp_functional p a0 b0 ((hS.computable _).1 hc) ((hS.functional _).1 hf)
      ((Pred.retext_eq_iff e).1 hpred) ha hb _ _ _ ha0 hb0
    exact Tm.retext_injective (e_cancel' e) this

/-- The contracts with `e⁻¹(T)` for each canonical text `T` of `𝒢`, in the world `W.pull e`. -/
theorem Setting.pull (e ν : String ≃ String) {W : World TS Ag} {𝒢 : Set (Contract TS)}
    (h : Setting W 𝒢) : Setting (W.pull e) (Contract.retext e.symm ν.symm '' 𝒢) := by
  have h' : Setting ((W.pull e).pull e.symm) 𝒢 := by
    rw [World.pull_pull]
    exact h
  exact Setting.retext e.symm ν.symm h'

end Grassroots.Calculus
