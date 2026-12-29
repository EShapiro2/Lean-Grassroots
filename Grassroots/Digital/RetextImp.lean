/-
An implication with other canonical texts is well-formed if the implication is.  Grassroots
Contracts: The Digital Sphere, Section 3, Definition (Digital contracts): "For each `G ∈ 𝒢`,
Digital `G` has the predicate declarations and the implications of `G`".
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 272835f, main.tex; and
EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 7055551f, sections/01b-contract-object.tex.
-/
import Grassroots.Digital.Retext

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

/-! ## The declarations -/

/-- The declarations `S'` are those of `S`, of the predicates with `e(T)` for `T`. -/
structure SigRel (e : String → String) (S S' : Sig TS) : Prop where
  primitive : ∀ φ, S'.primitive (φ.retext e) ↔ S.primitive φ
  computable : ∀ φ, S'.computable (φ.retext e) ↔ S.computable φ
  reflexive : ∀ φ, S'.reflexive (φ.retext e) ↔ S.reflexive φ
  persistent : ∀ φ, S'.persistent (φ.retext e) ↔ S.persistent φ
  functional : ∀ φ, S'.functional (φ.retext e) ↔ S.functional φ
  counted : ∀ φ, S'.counted (φ.retext e) ↔ S.counted φ
  clause : ∀ φ cl, S'.clause (φ.retext e) (cl.retext e) ↔ S.clause φ cl

section Equivs
variable (e : String ≃ String)

theorem e_cancel : ∀ s, e.symm (e s) = s := e.symm_apply_apply
theorem e_cancel' : ∀ s, e (e.symm s) = s := e.apply_symm_apply

theorem Pred.retext_eq_iff {φ ψ : Pred} : φ.retext e = ψ.retext e ↔ φ = ψ :=
  (Pred.retext_injective (e_cancel e)).eq_iff

theorem Pred.retext_person_iff {φ : Pred} : φ.retext e = Pred.person ↔ φ = Pred.person := by
  cases φ <;> simp [Pred.retext]

theorem Pred.retext_undertake_iff {φ : Pred} :
    φ.retext e = Pred.undertake ↔ φ = Pred.undertake := by
  cases φ <;> simp [Pred.retext]

theorem exists_decl_retext (ν : String → String) (𝒢 : Set (Contract TS)) (φ : Pred)
    (Q Q' : Decl TS → Prop) (hQ : ∀ d, Q' (d.retext e) ↔ Q d) :
    (∃ G ∈ Contract.retext e ν '' 𝒢, ∃ d ∈ G.decls, d.pred = φ.retext e ∧ Q' d) ↔
      ∃ G ∈ 𝒢, ∃ d ∈ G.decls, d.pred = φ ∧ Q d := by
  constructor
  · rintro ⟨_, ⟨G, hG, rfl⟩, d', hd', hp, hq⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact ⟨G, hG, d, hd, (Pred.retext_eq_iff e).1 hp, (hQ d).1 hq⟩
  · rintro ⟨G, hG, d, hd, rfl, hq⟩
    exact ⟨_, ⟨G, hG, rfl⟩, d.retext e, List.mem_map_of_mem hd, rfl, (hQ d).2 hq⟩

theorem sig_retext (ν : String → String) (𝒢 : Set (Contract TS)) :
    SigRel e (sig 𝒢) (sig (Contract.retext e ν '' 𝒢)) where
  primitive φ := by
    simp only [sig, Pred.retext_person_iff, Pred.retext_undertake_iff]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.computable = false ∧ d.clause = none) _
      (fun d => by simp [Decl.retext])]
  computable φ := by
    simp only [sig]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.computable = true) _ (fun _ => Iff.rfl)]
  reflexive φ := by
    simp only [sig]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.reflexive = true) _ (fun _ => Iff.rfl)]
  persistent φ := by
    simp only [sig, Pred.retext_undertake_iff]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.persistent = true) _ (fun _ => Iff.rfl)]
  functional φ := by
    simp only [sig]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.functional = true) _ (fun _ => Iff.rfl)]
  counted φ := by
    simp only [sig]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.counted = true) _ (fun _ => Iff.rfl)]
  clause φ cl := by
    simp only [sig]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.clause = some cl) _ (fun d => ?_)]
    simp only [Decl.retext, Option.map_eq_some_iff]
    constructor
    · rintro ⟨cl', h, hc⟩
      rw [h, Function.LeftInverse.injective (g := Clause.retext e.symm)
        (Clause.retext_cancel (e_cancel e)) hc]
    · exact fun h => ⟨cl, h, rfl⟩

end Equivs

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
variable {e : String ≃ String} {S S' : Sig TS} (hS : SigRel e S S') {C : Imp TS}
include hS

theorem PrimBodyAtom.retext {x : Var} {l : BLit} (h : C.PrimBodyAtom S x l) :
    (C.retext e).PrimBodyAtom S' x (Lit.retext e l) :=
  ⟨List.mem_map_of_mem h.1, h.2.1, h.2.2.1, (hS.primitive _).2 h.2.2.2⟩

theorem GivenBy.retext {x v : Var} (h : C.GivenBy S x v) : (C.retext e).GivenBy S' x v := by
  induction h with
  | body hp ht ho =>
    exact .body (hp.retext hS) (List.mem_map_of_mem ht) (Tm.occurs_retext.2 ho)
  | head hg hv hor =>
    refine .head hg (by rw [retext_headVars]; exact hv) (hor.imp id (Or.imp ?_ ?_))
    · exact (retext_creates e C).2
    · rintro ⟨I, hI, haug, hag⟩
      exact ⟨I.retext e, hI.retext e, haug.retext e, by rw [retext_agents]; exact hag⟩
  | @comp l ts u v hl hneg hag hc hf hargs hna _ ho ih =>
    refine .comp (l := Lit.retext e l) (ts := ts.map (Tm.retext e)) (u := Tm.retext e u)
      (List.mem_map_of_mem hl) hneg hag ((hS.computable _).2 hc) ((hS.functional _).2 hf) ?_
      (fun w hw => hna w (Tm.occurs_retext.1 hw)) ?_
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
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnil
      exact h.form.1 (List.map_eq_nil_iff.1 hnil)
    · intro x hx
      rw [retext_agents]
      exact h.form.2 x hx
    · intro x hx
      rw [retext_agents] at hx
      exact h.form.3 x hx
    · intro l hl hneg t ht ho
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
      exact h.form.4 l0 hl0 hneg t0 ht0 (Tm.occurs_retext.1 ho)
  typed := by
    intro l hl
    have : ∃ l0, (l0 ∈ C.head ∨ l0 ∈ C.body) ∧ l0.retext e = l := by
      rcases hl with hl | hl
      · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
        exact ⟨l0, Or.inl hl0, rfl⟩
      · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
        exact ⟨l0, Or.inr hl0, rfl⟩
    obtain ⟨l0, hl0, rfl⟩ := this
    obtain ⟨h1, h2⟩ := h.typed l0 hl0
    refine ⟨fun hc => ?_, fun hr => ?_⟩
    · obtain ⟨ts, u, hargs, hu⟩ := h1 ((hS.counted _).1 hc)
      refine ⟨ts.map (Tm.retext e), u.retext e, ?_, ?_⟩
      · show l0.atom.args.map (Tm.retext e) = _
        rw [hargs]
        simp
      · rcases hu with rfl | ⟨n, hn, rfl⟩ | ⟨v, rfl, hv⟩
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl ⟨n, hn, by simp [Const.retext]⟩)
        · exact Or.inr (Or.inr ⟨v, by simp, hv⟩)
    · obtain ⟨u, hargs, hu⟩ := h2 ((hS.reflexive _).1 hr)
      refine ⟨u.retext e, ?_, fun v hv => hu v (Tm.retext_eq_leaf.1 hv)⟩
      show l0.atom.args.map (Tm.retext e) = _
      rw [hargs]
      simp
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
    intro l hl hneg hno
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact List.mem_map_of_mem (f := Lit.retext e) (h.w2 l0 hl0 hneg
      (fun t ht ho => hno _ (List.mem_map_of_mem ht) (Tm.occurs_retext.2 ho)))
  w3 := by
    refine ⟨?_, ?_⟩
    · intro l hl hneg hf
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨h1, ts, v, hargs, h2⟩ := h.w3.1 l0 hl0 hneg ((hS.functional _).1 hf)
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
            ts.map (Tm.retext e) ++ [Tm.leaf none]⟩⟩ : BLit) =
            Lit.retext e ⟨true, l0.agent, ⟨l0.atom.pred, ts ++ [Tm.leaf none]⟩⟩ := by
          simp [Lit.retext, Atom.retext]
        show (⟨true, l0.agent, ⟨l0.atom.pred.retext e,
            ts.map (Tm.retext e) ++ [Tm.leaf none]⟩⟩ : BLit) ∈ _ ∨ (⟨true, l0.agent,
            ⟨l0.atom.pred.retext e, ts.map (Tm.retext e) ++ [Tm.leaf none]⟩⟩ : BLit) ∈ _
        rw [key]
        exact (h2 hc).imp List.mem_map_of_mem List.mem_map_of_mem
    · intro l hl l' hl' hn ha hp hc hne ts u ts' u' h1 h2 hco
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨l1, hl1, rfl⟩ := List.mem_map.1 hl'
      refine h.w3.2 l0 hl0 l1 hl1 hn ha ((Pred.retext_eq_iff e).1 hp) ((hS.counted _).1 hc)
        (fun h => hne (by rw [h])) _ _ _ _ (args_retext_split (e_cancel e) h1)
        (args_retext_split (e_cancel e) h2) ?_
      have := hco.retext e.symm
      simpa [Atom.retext, Lit.retext, Pred.retext_cancel (e_cancel e)] using this
  w4 := by
    refine ⟨?_, ?_⟩
    · intro l hl hc t ht ho
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
      exact h.w4.1 l0 hl0 ((hS.computable _).1 hc) t0 ht0 (Tm.occurs_retext.1 ho)
    · intro l hl cl' hcl i hi x hx
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨cl, rfl⟩ : ∃ cl : Clause TS, cl.retext e = cl' :=
        ⟨cl'.retext e.symm, Clause.retext_cancel (e_cancel' e) cl'⟩
      have hi0 : l0.atom.args[i]? = some (Tm.leaf none) := by
        have hi' : (l0.atom.args.map (Tm.retext e))[i]? = some (Tm.leaf none) := hi
        rw [List.getElem?_map, Option.map_eq_some_iff] at hi'
        obtain ⟨t, ht, hn⟩ := hi'
        rw [ht, Tm.retext_eq_leaf.1 hn]
      obtain ⟨s, hs, hsp, t, ht, ho⟩ := h.w4.2 l0 hl0 cl ((hS.clause _ _).1 hcl) i hi0 x hx
      exact ⟨s.retext e, List.mem_map_of_mem hs, (hS.primitive _).2 hsp, t.retext e,
        List.mem_map_of_mem ht, Tm.occurs_retext.2 ho⟩
  w5 := by
    intro hg
    obtain ⟨h1, h2⟩ := h.w5 hg
    refine ⟨fun x hx => ?_, h2.imp ?_ ?_⟩
    · rw [retext_agents] at hx
      obtain ⟨l, hl, ha⟩ := h1 x hx
      exact ⟨Lit.retext e l, List.mem_map_of_mem hl, ha⟩
    · rintro ⟨l, hl, hn, b, hb, hbn, hba, hin⟩
      exact ⟨Lit.retext e l, List.mem_map_of_mem hl, hn, Lit.retext e b, List.mem_map_of_mem hb,
        hbn, hba, hin.retext e⟩
    · rintro ⟨l, hl, hn, hb, hno, hanon⟩
      refine ⟨Lit.retext e l, List.mem_map_of_mem hl, hn,
        List.mem_map_of_mem (f := Lit.retext e) hb, ?_, fun hrc t ht ho => ?_⟩
      rotate_left
      · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
        exact hanon (hrc.imp (hS.reflexive _).1 (hS.counted _).1) t0 ht0 (Tm.occurs_retext.1 ho)
      intro l' hl' hn' ha' hco
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
      refine hno l0 hl0 hn' ha' ?_
      have := hco.retext e.symm
      simpa only [Lit.retext, Atom.retext_cancel (e_cancel e)] using this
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

/-- A clause with `e(T)` for each canonical text `T` is well-formed. -/
theorem Clause.WellFormed.retext {e : String ≃ String} {S S' : Sig TS} (hS : SigRel e S S')
    {cl : Clause TS} (h : cl.WellFormed S) : (cl.retext e).WellFormed S' where
  nonempty := fun hnil => h.nonempty (List.map_eq_nil_iff.1 hnil)
  distinct := h.distinct
  over := h.over
  atoms := by
    intro s hs
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs
    exact (h.atoms s0 hs0).imp (hS.primitive _).2 (hS.computable _).2
  computable := by
    intro s hs hc t ht ho
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    exact h.computable s0 hs0 ((hS.computable _).1 hc) t0 ht0 (Tm.occurs_retext.1 ho)
  bound := by
    intro s hs t ht v ho
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    rcases h.bound s0 hs0 t0 ht0 v (Tm.occurs_retext.1 ho) with h1 | h1 | ⟨s', hs', hp, t', ht', ho'⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨s'.retext e, List.mem_map_of_mem hs', (hS.primitive _).2 hp,
        t'.retext e, List.mem_map_of_mem ht', Tm.occurs_retext.2 ho'⟩)

end Grassroots.Calculus
