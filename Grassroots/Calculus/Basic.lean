/-
Grassroots Contracts Calculus, Section 3: facts of the definitions that the proofs use.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 081d6300, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Semantics
import Mathlib.Data.Set.Finite.Lattice

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem append_singleton_inj {α : Type} {xs ys : List α} {a b : α} (h : xs ++ [a] = ys ++ [b]) :
    xs = ys ∧ a = b := by
  have := List.append_inj' h rfl
  exact ⟨this.1, by simpa using this.2⟩

/-! ## Terms of a ground instance -/

theorem bind_bodyVal_map_some (g : Var → Tm Ag) (t : Tm Var) :
    Tm.bind (bodyVal g) (Tm.map some t) = Tm.map some (Tm.bind g t) := by
  simp only [Tm.map, Tm.bind_bind, Tm.bind_leaf]
  rfl

theorem occurs_bodyVal {g : Var → Tm Ag} {t : Tm (Option Var)} {q : Ag}
    (h : (Tm.bind (bodyVal g) t).Occurs (some q)) : ∃ v, t.Occurs (some v) ∧ (g v).Occurs q := by
  obtain ⟨o, ho, hq⟩ := Tm.occurs_bind.1 h
  cases o with
  | none => simp [bodyVal] at hq
  | some v =>
    obtain ⟨q', hq', e⟩ := Tm.occurs_map.1 hq
    cases e
    exact ⟨v, ho, hq'⟩

/-- An instance of a term with the anonymous variable, with values for the variables. -/
theorem Tm.IsInstance.value (g : Var → Tm Ag) {pat : Tm (Option Var)} {t : Tm Var}
    (h : IsInstance pat t) : IsInstance (bind (bodyVal g) pat) (bind g t) := by
  obtain ⟨r, rfl, rfl⟩ := h
  refine ⟨bind (Sum.elim (fun x => Tm.map Sum.inl (g x)) (fun u => leaf (Sum.inr (bind g u)))) r,
    ?_, ?_⟩
  · simp only [Tm.map, bind_bind]
    congr 1
    funext x
    cases x <;> simp [bodyVal, Tm.map, bind_bind]
  · simp only [Tm.map, bind_bind]
    congr 1
    funext x
    cases x <;> simp [bind_bind, bind_leaf_eq]

/-- A term with no anonymous variable has one instance. -/
theorem Tm.IsInstance.eq_of_some {t u : Tm Ag} (h : IsInstance (Tm.map some t) u) : u = t := by
  obtain ⟨r, h1, rfl⟩ := h
  have h2 := congrArg (bind (fun o : Option Ag => o.elim (const (.int 0)) leaf)) h1
  simp only [Tm.map, bind_bind, bind_leaf, Option.elim, bind_leaf_eq] at h2
  rw [h2]
  have h3 : ∀ r : Tm (Ag ⊕ Tm Ag), (∀ a, Occurs a r → ∃ b, a = Sum.inl b) →
      bind (Sum.elim leaf id) r =
        bind (fun x => (Sum.elim some (fun _ => none) x : Option Ag).elim (const (.int 0)) leaf) r := by
    intro r
    induction r using induct with
    | hleaf a =>
      intro h
      obtain ⟨b, rfl⟩ := h a (by simp)
      simp
    | hconst c => intro _; simp
    | happ f ts ih =>
      intro h
      simp only [bind_app, app.injEq, true_and]
      exact List.map_congr_left (fun t ht => ih t ht (fun a ha => h a (by
        simp only [occurs_app]; exact ⟨t, ht, ha⟩)))
  refine (h3 r ?_).trans rfl
  intro a ha
  cases a with
  | inl b => exact ⟨b, rfl⟩
  | inr u =>
    exfalso
    have : Occurs none (Tm.map some t) := by
      rw [h1]; exact occurs_map.2 ⟨_, ha, rfl⟩
    obtain ⟨b, -, hb⟩ := occurs_map.1 this
    exact absurd hb (by simp)

theorem Tm.map_some_injective : Function.Injective (Tm.map some : Tm Ag → Tm (Option Ag)) :=
  fun t u h => by
    have := h ▸ Tm.isInstance_map_some t
    exact this.eq_of_some

/-- Terms, each of which is a term of its variables. -/
theorem exists_eq_map_list {α β : Type} {f : β → α} {ts : List α} (h : ∀ t ∈ ts, ∃ u, t = f u) :
    ∃ us : List β, ts = us.map f := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts iht =>
    obtain ⟨u, hu⟩ := h t List.mem_cons_self
    obtain ⟨us, hus⟩ := iht (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ⟨u :: us, by rw [hu, hus]; rfl⟩

/-- A term with no anonymous variable is a term of its variables. -/
theorem Tm.exists_eq_map_some {α : Type} {t : Tm (Option α)} (h : ¬ t.Occurs none) :
    ∃ u : Tm α, t = Tm.map some u := by
  induction t using Tm.induct with
  | hleaf o =>
    cases o with
    | none => simp at h
    | some x => exact ⟨Tm.leaf x, by simp [Tm.map]⟩
  | hconst c => exact ⟨Tm.const c, by simp [Tm.map]⟩
  | happ f ts ih =>
    obtain ⟨us, rfl⟩ := exists_eq_map_list
      (fun t ht => ih t ht (fun ho => h (Tm.occurs_app.2 ⟨t, ht, ho⟩)))
    exact ⟨Tm.app f us, by simp [Tm.map]⟩

theorem exists_eq_map_some_list {α : Type} {ts : List (Tm (Option α))}
    (h : ∀ t ∈ ts, ¬ t.Occurs none) : ∃ us : List (Tm α), ts = us.map (Tm.map some) :=
  exists_eq_map_list (fun t ht => Tm.exists_eq_map_some (h t ht))

theorem Atom.up_injective : Function.Injective (Atom.up : GAtom Ag → Atom (Tm (Option Ag))) := by
  rintro ⟨p, ts⟩ ⟨q, us⟩ h
  simp only [Atom.up, Atom.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [List.map_injective_iff.2 Tm.map_some_injective h]

theorem Atom.isInstance_up (a : GAtom Ag) : Atom.IsInstance a.up a :=
  ⟨rfl, List.forall₂_map_left_iff.2 (List.forall₂_same.2 (fun t _ => Tm.isInstance_map_some t))⟩

/-- A ground atom has one instance. -/
theorem Atom.IsInstance.eq_of_up {a b : GAtom Ag} (h : Atom.IsInstance a.up b) : b = a := by
  obtain ⟨p, ts⟩ := a
  obtain ⟨q, us⟩ := b
  obtain ⟨h1, h2⟩ := h
  simp only [Atom.up, List.forall₂_map_left_iff] at h1 h2
  subst h1
  congr 1
  induction h2 with
  | nil => rfl
  | cons h _ ih => rw [h.eq_of_some, ih]

/-! ## The implications of a contract in a set of contracts -/

namespace Contract
variable {G : Contract TS} {C : Imp TS}

theorem mem_withUndertakings_head {l : HLit} :
    l ∈ (G.withUndertakings C).head ↔
      l ∈ C.head ∨ ∃ x, C.Creates x ∧ (∃ l' ∈ C.head, l'.agent = x) ∧
        ∃ T ∈ G.text :: G.supers, l = undLit x T := by
  simp only [withUndertakings, Imp.createdList, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_map, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨x, ⟨hx, hc⟩, T, hT, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hc, hx, T, hT, rfl⟩
  · rintro (h | ⟨x, hc, hx, T, hT, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, ⟨hx, hc⟩, T, hT, rfl⟩

@[simp] theorem withUndertakings_body : (G.withUndertakings C).body = C.body := rfl
@[simp] theorem withUndertakings_guards : (G.withUndertakings C).guards = C.guards := rfl
@[simp] theorem withUndertakings_ty : (G.withUndertakings C).ty = C.ty := rfl

theorem withUndertakings_agents : (G.withUndertakings C).agents = C.agents := by
  ext x
  simp only [Imp.agents, Set.mem_ofPred_eq, withUndertakings_body]
  constructor
  · rintro (⟨l, hl, rfl⟩ | h)
    · rcases mem_withUndertakings_head.1 hl with h | ⟨x, -, ⟨l', hl', rfl⟩, T, -, rfl⟩
      · exact Or.inl ⟨l, h, rfl⟩
      · exact Or.inl ⟨l', hl', rfl⟩
    · exact Or.inr h
  · rintro (⟨l, hl, rfl⟩ | h)
    · exact Or.inl ⟨l, mem_withUndertakings_head.2 (Or.inl hl), rfl⟩
    · exact Or.inr h

theorem withUndertakings_creates {x : Var} : (G.withUndertakings C).Creates x ↔ C.Creates x := by
  simp only [Imp.Creates, withUndertakings_agents, withUndertakings_guards, Imp.bodyVars,
    withUndertakings_body]

theorem impliedUndertaking_agents {x : Var} (hx : x ∈ (G.impliedUndertaking : Imp TS).agents) :
    x = undertaker := by
  rcases hx with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · simp only [impliedUndertaking, List.mem_singleton] at hl
    subst hl
    rfl
  · simp only [impliedUndertaking, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨T, -, rfl⟩ <;> rfl

theorem impliedUndertaking_not_creates {x : Var} :
    ¬ (G.impliedUndertaking : Imp TS).Creates x := by
  rintro ⟨-, hx, hg, -⟩
  have := impliedUndertaking_agents hx
  subst this
  exact hg (by simp [impliedUndertaking])

/-- A head literal of an implication of `G` in `𝒢` is a head literal of an implication of `G`, or
an undertaking. -/
theorem ImpIn.head_cases (h : G.ImpIn C) {l : HLit} (hl : l ∈ C.head) :
    (∃ n ∈ G.imps, C = G.withUndertakings n.imp ∧ l ∈ n.imp.head) ∨ ∃ x T, l = undLit x T := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · right
    simp only [impliedUndertaking, List.mem_singleton] at hl
    exact ⟨_, _, hl⟩
  · rcases mem_withUndertakings_head.1 hl with h | ⟨x, -, -, T, -, rfl⟩
    · exact Or.inl ⟨n, hn, rfl, h⟩
    · exact Or.inr ⟨x, T, rfl⟩

end Contract

section WF
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- Two declarations of one predicate, other than `person`, are one (S1, S3). -/
theorem sig_decl_eq {G K : Contract TS} (hG : G ∈ 𝒢) (hK : K ∈ 𝒢) {d d' : Decl TS}
    (hd : d ∈ G.decls) (hd' : d' ∈ K.decls) (h : d.pred = d'.pred) :
    d.pred = Pred.person ∨ d = d' := by
  rcases ((hS.wf G hG).decls.1 d hd).2.2.2 with h1 | ⟨n, h1⟩
  · exact Or.inl h1
  · rcases ((hS.wf K hK).decls.1 d' hd').2.2.2 with h2 | ⟨n', h2⟩
    · exact Or.inl (h.trans h2)
    · right
      have ht : G.text = K.text := by rw [h, h2] at h1; injection h1 with h1; exact h1.symm
      have := hS.s1 G hG K hK ht
      subst this
      exact (hS.wf G hG).decls.2 d hd d' hd' h

theorem decl_not_undertake {G : Contract TS} (hG : G ∈ 𝒢) {d : Decl TS} (hd : d ∈ G.decls) :
    d.pred ≠ Pred.undertake := by
  intro hp
  rcases ((hS.wf G hG).decls.1 d hd).2.2.2 with h | ⟨n, h⟩ <;> rw [hp] at h <;> cases h

theorem sig_not_functional_undertake : ¬ (sig 𝒢).functional Pred.undertake := by
  rintro ⟨G, hG, d, hd, hp, -⟩
  exact decl_not_undertake hS hG hd hp

theorem sig_not_counted_undertake : ¬ (sig 𝒢).counted Pred.undertake := by
  rintro ⟨G, hG, d, hd, hp, -⟩
  exact decl_not_undertake hS hG hd hp

theorem sig_not_reflexive_undertake : ¬ (sig 𝒢).reflexive Pred.undertake := by
  rintro ⟨G, hG, d, hd, hp, -⟩
  exact decl_not_undertake hS hG hd hp

theorem sig_not_reflexive_person : ¬ (sig 𝒢).reflexive Pred.person := by
  rintro ⟨G, hG, d, hd, hp, hr⟩
  have := ((hS.wf G hG).c2.1 d hd hp).2.1
  rw [this] at hr
  cases hr

theorem sig_not_counted_person : ¬ (sig 𝒢).counted Pred.person := by
  rintro ⟨G, hG, d, hd, hp, hr⟩
  have := ((hS.wf G hG).c2.1 d hd hp).2.2.2.1
  rw [this] at hr
  cases hr

theorem sig_primitive_not_computable {φ : Pred} (hp : (sig 𝒢).primitive φ) :
    ¬ (sig 𝒢).computable φ := by
  rintro ⟨G, hG, d, hd, rfl, hc⟩
  rcases hp with h | h | ⟨K, hK, d', hd', hpred, hc', -⟩
  · rw [((hS.wf G hG).c2.1 d hd h).1] at hc; cases hc
  · exact decl_not_undertake hS hG hd h
  · rcases sig_decl_eq hS hK hG hd' hd hpred with h | rfl
    · rw [((hS.wf G hG).c2.1 d hd (hpred ▸ h)).1] at hc; cases hc
    · rw [hc] at hc'; cases hc'

theorem sig_primitive_no_clause {φ : Pred} (hp : (sig 𝒢).primitive φ) (cl : Clause TS) :
    ¬ (sig 𝒢).clause φ cl := by
  rintro ⟨G, hG, d, hd, rfl, hc⟩
  rcases hp with h | h | ⟨K, hK, d', hd', hpred, -, hc'⟩
  · rw [((hS.wf G hG).c2.1 d hd h).2.2.2.2] at hc; cases hc
  · exact decl_not_undertake hS hG hd h
  · rcases sig_decl_eq hS hK hG hd' hd hpred with h | rfl
    · rw [((hS.wf G hG).c2.1 d hd (hpred ▸ h)).2.2.2.2] at hc; cases hc
    · rw [hc] at hc'; cases hc'

theorem sig_counted_not_functional {φ : Pred} (hp : (sig 𝒢).counted φ) :
    ¬ (sig 𝒢).functional φ := by
  rintro ⟨G, hG, d, hd, rfl, hc⟩
  obtain ⟨K, hK, d', hd', hpred, hc'⟩ := hp
  rcases sig_decl_eq hS hK hG hd' hd hpred with h | rfl
  · rw [((hS.wf G hG).c2.1 d hd (hpred ▸ h)).2.2.1] at hc; cases hc
  · rw [(((hS.wf K hK).decls.1 d' hd').2.2.1 hc').1] at hc; cases hc

theorem sig_counted_not_reflexive {φ : Pred} (hp : (sig 𝒢).counted φ) :
    ¬ (sig 𝒢).reflexive φ := by
  rintro ⟨G, hG, d, hd, rfl, hc⟩
  obtain ⟨K, hK, d', hd', hpred, hc'⟩ := hp
  rcases sig_decl_eq hS hK hG hd' hd hpred with h | rfl
  · rw [((hS.wf G hG).c2.1 d hd (hpred ▸ h)).2.1] at hc; cases hc
  · rw [(((hS.wf K hK).decls.1 d' hd').2.2.1 hc').2] at hc; cases hc

theorem sig_computable_not_reflexive {φ : Pred} (hp : (sig 𝒢).computable φ) :
    ¬ (sig 𝒢).reflexive φ := by
  rintro ⟨G, hG, d, hd, rfl, hc⟩
  obtain ⟨K, hK, d', hd', hpred, hc'⟩ := hp
  rcases sig_decl_eq hS hK hG hd' hd hpred with h | rfl
  · rw [((hS.wf G hG).c2.1 d hd (hpred ▸ h)).2.1] at hc; cases hc
  · rw [(((hS.wf K hK).decls.1 d' hd').1 hc').1] at hc; cases hc

omit hS in
theorem sig_primitive_person : (sig 𝒢).primitive Pred.person := Or.inl rfl
omit hS in
theorem sig_primitive_undertake : (sig 𝒢).primitive Pred.undertake := Or.inr (Or.inl rfl)

omit hS in
/-- The variables of a head literal of an undertaking are its agent. -/
theorem undLit_args {x : Var} {T : String} {t : Tm (Option Var)}
    (ht : t ∈ (Contract.undLit x T).atom.args) (v : Option Var) : ¬ t.Occurs v := by
  simp only [Contract.undLit, undertakeAtom, List.mem_singleton] at ht
  subst ht
  simp [textTm]

omit hS in
theorem Contract.withUndertakings_headVars {G : Contract TS} {C : Imp TS} :
    (G.withUndertakings C).headVars = C.headVars := by
  ext x
  constructor
  · rintro ⟨l, hl, h⟩
    rcases mem_withUndertakings_head.1 hl with h1 | ⟨y, -, ⟨l', hl', rfl⟩, T, -, rfl⟩
    · exact ⟨l, h1, h⟩
    · rcases h with h | ⟨t, ht, h⟩
      · exact ⟨l', hl', Or.inl h⟩
      · exact absurd h (undLit_args ht _)
  · rintro ⟨l, hl, h⟩
    exact ⟨l, mem_withUndertakings_head.2 (Or.inl hl), h⟩

omit hS in
theorem Contract.withUndertakings_vars {G : Contract TS} {C : Imp TS} :
    (G.withUndertakings C).vars = C.vars := by
  simp only [Imp.vars, withUndertakings_headVars]
  rfl

omit hS in
theorem Contract.withUndertakings_connected' {G : Contract TS} {C : Imp TS} (S : Sig TS) :
    (G.withUndertakings C).Connected S = C.Connected S := by
  have : (fun u v => (G.withUndertakings C).Edge S u v ∨ (G.withUndertakings C).Edge S v u) =
      (fun u v => C.Edge S u v ∨ C.Edge S v u) := by
    funext u v
    simp only [Imp.Edge, withUndertakings_agents]
    rfl
  simp only [Imp.Connected, this]

omit hS in
theorem Contract.withUndertakings_givenBy {G : Contract TS} {C : Imp TS} {S : Sig TS} {x v : Var}
    (h : C.GivenBy S x v) : (G.withUndertakings C).GivenBy S x v := by
  induction h with
  | body h1 h2 h3 => exact .body h1 h2 h3
  | head h1 h2 h3 =>
    refine .head h1 (by rw [withUndertakings_headVars]; exact h2) (h3.imp id (Or.imp ?_ ?_))
    · exact withUndertakings_creates.2
    · rintro ⟨I, hI, ⟨a1, a2, a3, a4⟩, hv⟩
      exact ⟨I, hI, ⟨fun l hl => mem_withUndertakings_head.2 (Or.inl (a1 l hl)), a2, a3,
        fun x hx => withUndertakings_creates.trans (a4 x hx)⟩, hv⟩
  | comp h1 h2 h3 h4 h5 h6 h7 _ h9 ih => exact .comp h1 h2 h3 h4 h5 h6 h7 ih h9

/-- An implication of `G` with the undertakings of the agents that it creates is well-formed. -/
theorem Contract.withUndertakings_wf {G : Contract TS} {C : Imp TS} (h : C.WellFormed (sig 𝒢)) :
    (G.withUndertakings C).WellFormed (sig 𝒢) := by
  have key : ∀ l ∈ (G.withUndertakings C).head, l ∈ C.head ∨
      ∃ x T, l = undLit x T ∧ (∃ l' ∈ C.head, l'.agent = x) ∧ C.Creates x := by
    intro l hl
    rcases mem_withUndertakings_head.1 hl with h1 | ⟨x, h1, h2, T, -, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨x, T, h3, h2, h1⟩
  have mem : ∀ {l}, l ∈ C.head → l ∈ (G.withUndertakings C).head :=
    fun hl => mem_withUndertakings_head.2 (Or.inl hl)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, h.w4, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h.form.head
    exact List.ne_nil_of_mem (mem hl)
  · simpa [withUndertakings_agents] using h.form.guards
  · simpa [withUndertakings_agents] using h.form.agents
  · intro l hl hn t ht
    rcases key l hl with h1 | ⟨x, T, rfl, -⟩
    · exact h.form.anon l h1 hn t ht
    · exact undLit_args ht _
  · intro l hl
    rcases hl with hl | hl
    · rcases key l hl with h1 | ⟨x, T, rfl, -⟩
      · exact h.typed l (Or.inl h1)
      · exact ⟨fun hc => absurd hc (sig_not_counted_undertake hS),
          fun hc => absurd hc (sig_not_reflexive_undertake hS)⟩
    · exact h.typed l (Or.inr hl)
  · intro l hl
    rcases key l hl with h1 | ⟨x, T, rfl, -⟩
    · exact h.w1.1 l h1
    · exact sig_primitive_undertake
  · intro l hl
    rcases key l hl with h1 | ⟨x, T, rfl, -⟩
    · exact h.w1.2.1 l h1
    · exact fun hc => absurd hc (sig_not_reflexive_undertake hS)
  · intro l hl hn
    rcases key l hl with h1 | ⟨x, T, rfl, -⟩
    · exact h.w1.2.2 l h1 hn
    · cases hn
  · intro l hl hn
    rcases key l hl with h1 | ⟨x, T, rfl, -⟩
    · exact h.w2 l h1 hn
    · cases hn
  · intro l hl hn hf
    rcases key l hl with h1 | ⟨x, T, rfl, -⟩
    · obtain ⟨h2, ts, v, h3, h4⟩ := h.w3.1 l h1 hn hf
      refine ⟨fun l' hl' hn' ha hp => ?_, ts, v, h3, fun hc => ?_⟩
      · rcases key l' hl' with h5 | ⟨x, T, rfl, -⟩
        · exact h2 l' h5 hn' ha hp
        · rw [← hp] at hf
          exact absurd hf (sig_not_functional_undertake hS)
      · exact (h4 (fun h5 => hc (withUndertakings_creates.2 h5))).imp id mem
    · exact absurd hf (sig_not_functional_undertake hS)
  · intro l hl l' hl' hn ha hp hc
    rcases key l hl with h1 | ⟨x, T, rfl, -⟩
    · rcases key l' hl' with h2 | ⟨x, T, rfl, -⟩
      · exact h.w3.2 l h1 l' h2 hn ha hp hc
      · rw [hp] at hc
        exact absurd hc (sig_not_counted_undertake hS)
    · exact absurd hc (sig_not_counted_undertake hS)
  · intro hg
    obtain ⟨h1, h2⟩ := h.w5 hg
    refine ⟨fun x hx => ?_, h2.imp ?_ ?_⟩
    · rw [withUndertakings_agents] at hx
      obtain ⟨l, hl, hlx⟩ := h1 x hx
      exact ⟨l, mem hl, hlx⟩
    · rintro ⟨l, hl, hr⟩
      exact ⟨l, mem hl, hr⟩
    · rintro ⟨l, hl, hn', hb, hr, hno⟩
      refine ⟨l, mem hl, hn', hb, fun l' hl' => ?_, hno⟩
      rcases key l' hl' with h3 | ⟨x, T, -, -, hc⟩
      · exact hr l' h3
      · exact absurd hg hc.1
  · intro hg x hx
    rw [withUndertakings_headVars] at hx
    exact h.w6 hg x hx
  · have hi : ∀ x, C.Initiator (sig 𝒢) x → (G.withUndertakings C).Initiator (sig 𝒢) x := by
      rintro x ⟨h1, h2⟩
      refine ⟨by rw [withUndertakings_agents]; exact h1, fun v hv hne => ?_⟩
      rw [withUndertakings_vars] at hv
      exact withUndertakings_givenBy (h2 v hv hne)
    exact h.w7.imp fun x hx => ⟨hi x hx.1, hx.2⟩
  · intro l hl hn t ht v hv hinc
    rcases key l hl with h1 | ⟨x, T, rfl, -⟩
    · rcases h.w8 l h1 hn t ht v hv hinc with h2 | h2
      · exact Or.inl (by rw [withUndertakings_agents]; exact h2)
      · exact Or.inr h2
    · exact absurd hv (undLit_args ht _)
  · rcases h.w9 with h | h
    · left
      intro u hu v hv
      rw [withUndertakings_connected' (sig 𝒢)]
      rw [withUndertakings_agents] at hu hv
      exact h u hu v hv
    · right
      intro u hu
      rw [withUndertakings_agents] at hu
      obtain ⟨w, hw, hw'⟩ := h u hu
      exact ⟨w, by rw [withUndertakings_connected' (sig 𝒢)]; exact hw,
        hw'.imp id withUndertakings_creates.2⟩

/-- The implied undertaking of a contract is well-formed. -/
theorem Contract.impliedUndertaking_wf {G : Contract TS} :
    (G.impliedUndertaking : Imp TS).WellFormed (sig 𝒢) := by
  have hh : ∀ l ∈ (G.impliedUndertaking : Imp TS).head, l = undLit undertaker G.text := by
    intro l hl
    simpa [impliedUndertaking] using hl
  have hb : ∀ l ∈ (G.impliedUndertaking : Imp TS).body, l = Imp.personLit undertaker ∨
      ∃ T, l = undLit undertaker T := by
    intro l hl
    simp only [impliedUndertaking, List.mem_cons, List.mem_map] at hl
    rcases hl with h | ⟨T, -, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨T, h.symm⟩
  have hag : undertaker ∈ (G.impliedUndertaking : Imp TS).agents :=
    Or.inl ⟨_, List.mem_singleton_self _, rfl⟩
  have hng : (G.impliedUndertaking : Imp TS).guards ≠ [] := by simp [impliedUndertaking]
  have hvars : ∀ v ∈ (G.impliedUndertaking : Imp TS).vars, v = undertaker := by
    rintro v ((⟨l, hl, h⟩ | ⟨l, hl, h⟩) | h)
    · rw [hh l hl] at h
      rcases h with h | ⟨t, ht, h⟩
      · exact h.symm
      · exact absurd h (undLit_args ht _)
    · rcases hb l hl with rfl | ⟨T, rfl⟩
      · rcases h with h | ⟨t, ht, h⟩
        · exact h.symm
        · simp [Imp.personLit] at ht
      · rcases h with h | ⟨t, ht, h⟩
        · exact h.symm
        · exact absurd h (undLit_args ht _)
    · simpa [impliedUndertaking] using h
  refine ⟨⟨by simp [impliedUndertaking], ?_, fun _ _ => TS.agent_over, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h => absurd h hng, fun _ _ _ => TS.agent_answer, ?_, ?_, ?_⟩
  · intro x hx
    simp only [impliedUndertaking, List.mem_singleton] at hx
    subst hx
    exact hag
  · intro l hl _ t ht
    rw [hh l hl] at ht
    exact undLit_args ht _
  · intro l hl
    have : l = Imp.personLit undertaker ∨ ∃ T, l = undLit undertaker T := by
      rcases hl with hl | hl
      · exact Or.inr ⟨_, hh l hl⟩
      · exact hb l hl
    rcases this with rfl | ⟨T, rfl⟩
    · exact ⟨fun hc => absurd hc (sig_not_counted_person hS),
        fun hc => absurd hc (sig_not_reflexive_person hS)⟩
    · exact ⟨fun hc => absurd hc (sig_not_counted_undertake hS),
        fun hc => absurd hc (sig_not_reflexive_undertake hS)⟩
  · intro l hl; rw [hh l hl]; exact sig_primitive_undertake
  · intro l hl hc; rw [hh l hl] at hc; exact absurd hc (sig_not_reflexive_undertake hS)
  · intro l hl hn; rw [hh l hl] at hn; cases hn
  · intro l hl hn; rw [hh l hl] at hn; cases hn
  · intro l hl _ hc; rw [hh l hl] at hc; exact absurd hc (sig_not_functional_undertake hS)
  · intro l hl _ _ _ _ _ hc; rw [hh l hl] at hc; exact absurd hc (sig_not_counted_undertake hS)
  · intro l hl hc
    rcases hb l hl with rfl | ⟨T, rfl⟩
    · exact absurd hc (sig_primitive_not_computable hS sig_primitive_person)
    · exact absurd hc (sig_primitive_not_computable hS sig_primitive_undertake)
  · intro l hl cl hc
    rcases hb l hl with rfl | ⟨T, rfl⟩
    · exact absurd hc (sig_primitive_no_clause hS sig_primitive_person cl)
    · exact absurd hc (sig_primitive_no_clause hS sig_primitive_undertake cl)
  · have hi : (G.impliedUndertaking : Imp TS).Initiator (sig 𝒢) undertaker :=
      ⟨hag, fun v hv hne => absurd (hvars v hv) hne⟩
    exact ⟨undertaker, hi, fun _ => by simp [impliedUndertaking]⟩
  · intro l hl _ t ht v hv
    rw [hh l hl] at ht
    exact absurd hv (undLit_args ht _)
  · left
    intro u hu v hv
    rw [impliedUndertaking_agents hu, impliedUndertaking_agents hv]
    exact Relation.ReflTransGen.refl

/-- The implications of a contract of `𝒢` in `𝒢` are well-formed. -/
theorem Contract.ImpIn.wf {G : Contract TS} {C : Imp TS} (hG : G ∈ 𝒢) (h : G.ImpIn C) :
    C.WellFormed (sig 𝒢) := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · exact impliedUndertaking_wf hS
  · exact withUndertakings_wf hS ((hS.wf G hG).imps n hn)

/-- The form of an implication of a contract of `𝒢` in `𝒢`. -/
theorem Contract.ImpIn.form {G : Contract TS} {C : Imp TS} (hG : G ∈ 𝒢) (h : G.ImpIn C) :
    C.Form := (h.wf hS hG).form

end WF

/-! ## One variable in place of the variables over agents with the same value -/

namespace Imp
variable {C : Imp TS} {val : Var → Tm Ag}

theorem rep_spec {v : Var} (h : v ∈ C.vars) (ho : TS.overAgents (C.ty v)) :
    C.rep val v ∈ C.vars ∧ TS.overAgents (C.ty (C.rep val v)) ∧ val (C.rep val v) = val v := by
  classical
  have : C.rep val v = Classical.epsilon
      (fun u => u ∈ C.vars ∧ TS.overAgents (C.ty u) ∧ val u = val v) := by
    simp [rep, h, ho]
  rw [this]
  exact Classical.epsilon_spec (p := fun u => u ∈ C.vars ∧ TS.overAgents (C.ty u) ∧ val u = val v)
    ⟨v, h, ho, rfl⟩

theorem rep_of_not {v : Var} (h : ¬ (v ∈ C.vars ∧ TS.overAgents (C.ty v))) : C.rep val v = v := by
  classical
  simp only [rep, h, ite_false]

theorem val_rep (v : Var) : val (C.rep val v) = val v := by
  by_cases h : v ∈ C.vars ∧ TS.overAgents (C.ty v)
  · exact (rep_spec h.1 h.2).2.2
  · rw [rep_of_not h]

theorem rep_eq {v w : Var} (hv : v ∈ C.vars) (ov : TS.overAgents (C.ty v)) (hw : w ∈ C.vars)
    (ow : TS.overAgents (C.ty w)) (h : val v = val w) : C.rep val v = C.rep val w := by
  classical
  simp only [rep, hv, ov, hw, ow, and_self, ite_true, h]

/-- If no two variables over agents have the same value, each is in its own place. -/
theorem rep_eq_self (h : ∀ x ∈ C.vars, ∀ y ∈ C.vars, TS.overAgents (C.ty x) →
    TS.overAgents (C.ty y) → x ≠ y → val x ≠ val y) (v : Var) : C.rep val v = v := by
  by_cases hv : v ∈ C.vars ∧ TS.overAgents (C.ty v)
  · by_contra hne
    obtain ⟨h1, h2, h3⟩ := rep_spec (val := val) hv.1 hv.2
    exact h _ h1 _ hv.1 h2 hv.2 hne h3
  · exact rep_of_not hv

theorem mem_merge_head {S : Sig TS} {l : HLit} : l ∈ (C.merge S val).head ↔
    ∃ h ∈ C.head, Lit.ren (C.rep val) h = l ∧ ¬ l.IsSelf S := by
  classical
  simp only [merge, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, h1, h2⟩, h3⟩; exact ⟨h, h1, h2, h3⟩
  · rintro ⟨h, h1, h2, h3⟩; exact ⟨⟨h, h1, h2⟩, h3⟩

theorem mem_merge_body {S : Sig TS} {l : BLit} : l ∈ (C.merge S val).body ↔
    ∃ h ∈ C.body, Lit.ren (C.rep val) h = l := by
  simp [merge]

theorem mem_merge_guards {S : Sig TS} {x : Var} : x ∈ (C.merge S val).guards ↔
    ∃ y ∈ C.guards, C.rep val y = x := by
  simp [merge]

theorem merge_agents {S : Sig TS} {x : Var} (h : x ∈ (C.merge S val).agents) :
    ∃ y ∈ C.agents, C.rep val y = x := by
  rcases h with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · obtain ⟨h, h1, rfl, -⟩ := mem_merge_head.1 hl
    exact ⟨h.agent, Or.inl ⟨h, h1, rfl⟩, rfl⟩
  · obtain ⟨h, h1, rfl⟩ := mem_merge_body.1 hl
    exact ⟨h.agent, Or.inr ⟨h, h1, rfl⟩, rfl⟩

theorem agents_subset_vars : C.agents ⊆ C.vars := by
  rintro x (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
  · exact Or.inl (Or.inl ⟨l, hl, Or.inl rfl⟩)
  · exact Or.inl (Or.inr ⟨l, hl, Or.inl rfl⟩)

theorem Lit.ren_id (l : BLit) : Lit.ren (fun v => v) l = l := by
  obtain ⟨n, a, p, ts⟩ := l
  have : ∀ t : Tm (Option Var), Tm.map (Option.map fun v : Var => v) t = t := by
    intro t
    rw [show (Option.map fun v : Var => v) = (fun o => o) by funext o; cases o <;> rfl]
    exact Tm.map_id t
  simp only [Lit.ren]
  rw [show Tm.map (Option.map fun v : Var => v) = id from funext this, List.map_id]

/-- If no two variables over agents have the same value, `C′` is `C`. -/
theorem merge_eq_self {S : Sig TS} (h : ∀ x ∈ C.vars, ∀ y ∈ C.vars, TS.overAgents (C.ty x) →
    TS.overAgents (C.ty y) → x ≠ y → val x ≠ val y) (h1 : C.W1 S) : C.merge S val = C := by
  classical
  have hr : C.rep val = fun v => v := funext (rep_eq_self h)
  obtain ⟨H, B, Q, ty, one⟩ := C
  simp only [merge, hr, Imp.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [show Lit.ren (fun v : Var => v) = id from funext Lit.ren_id, List.map_id,
      List.filter_eq_self]
    intro l hl
    simp only [decide_eq_true_eq]
    rintro ⟨-, h2, h3⟩
    exact h1.2.1 l hl h2 h3
  · rw [show Lit.ren (fun v : Var => v) = id from funext Lit.ren_id, List.map_id]
  · exact List.map_id _

end Imp

/-! ## Acts -/

namespace Act
variable {a : Act TS Ag}

/-- The values of a literal, with the value of each of its variables. -/
theorem bodyLit_ren (l : BLit) : a.bodyLit W (Lit.ren (a.imp.rep a.val) l) = a.bodyLit W l := by
  simp only [bodyLit, Lit.ren, Imp.val_rep, List.map_map]
  congr 2
  refine List.map_congr_left (fun t _ => ?_)
  simp only [Function.comp, Tm.bind_map]
  congr 1
  funext o
  cases o <;> simp [bodyVal, Imp.val_rep]

theorem mem_head {S : Sig TS} {l : GLit Ag} : l ∈ a.head W S ↔
    ∃ h ∈ a.imp.head, a.bodyLit W h = l ∧ ¬ l.IsReflexive S := by
  classical
  simp only [head, List.mem_filter, List.mem_map, decide_eq_true_eq, headLit]
  constructor
  · rintro ⟨⟨h, h1, h2⟩, h3⟩; exact ⟨h, h1, h2, h3⟩
  · rintro ⟨h, h1, h2, h3⟩; exact ⟨⟨h, h1, h2⟩, h3⟩

theorem mem_body {l : PLit Ag} : l ∈ a.body W ↔ ∃ b ∈ a.imp.body, a.bodyLit W b = l := by
  simp [body]

/-- The implication `C′` of an act. -/
noncomputable def merged (S : Sig TS) (a : Act TS Ag) : Imp TS := a.imp.merge S a.val

/-- The value of an agent of the implication is an agent. -/
theorem val_agent (hf : a.imp.Form) (ht : a.WellTyped W) {x : Var} (hx : x ∈ a.imp.agents) :
    a.val x = Tm.leaf (W.agentOf (a.val x)) := by
  obtain ⟨p, hp⟩ := (W.over_iff _ (hf.3 x hx) _).1 (ht x (Imp.agents_subset_vars hx))
  rw [hp, World.agentOf_leaf]

/-- A head literal of an act is one of `C′`, with these values. -/
theorem mem_head_merged {S : Sig TS} (hf : a.imp.Form) (ht : a.WellTyped W) {l : GLit Ag}
    (h : l ∈ a.head W S) :
    ∃ h ∈ (a.merged S).head, a.bodyLit W h = l := by
  obtain ⟨h, h1, h2, h3⟩ := mem_head.1 h
  refine ⟨Lit.ren (a.imp.rep a.val) h, Imp.mem_merge_head.2 ⟨h, h1, rfl, ?_⟩,
    (bodyLit_ren h).trans h2⟩
  rintro ⟨h4, h5, h6⟩
  apply h3
  rw [← h2, ← bodyLit_ren h]
  refine ⟨h4, h5, ?_⟩
  have h7 := val_agent hf ht (Or.inl ⟨h, h1, rfl⟩)
  simp only [bodyLit, h6, List.map_cons, List.map_nil, Tm.bind_leaf, bodyVal]
  simp only [Lit.ren, Imp.val_rep]
  rw [h7]
  simp [Tm.map]

theorem mem_body_merged {S : Sig TS} {l : PLit Ag} : l ∈ a.body W ↔
    ∃ b ∈ (a.merged S).body, a.bodyLit W b = l := by
  rw [mem_body]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, Imp.mem_merge_body.2 ⟨b, hb, rfl⟩, bodyLit_ren b⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨b', hb', rfl⟩ := Imp.mem_merge_body.1 hb
    exact ⟨b', hb', (bodyLit_ren b').symm⟩

theorem head_agent_mem {S : Sig TS} {l : GLit Ag} (hl : l ∈ a.head W S) :
    l.agent ∈ a.participants W := by
  obtain ⟨h, hh, rfl, -⟩ := mem_head.1 hl
  exact ⟨h.agent, Or.inl ⟨h, hh, rfl⟩, rfl⟩

theorem guards_subset (hf : a.imp.Form) : a.guards W ⊆ a.participants W := by
  rintro p ⟨x, hx, rfl⟩
  exact ⟨x, hf.2 x hx, rfl⟩

theorem created_subset : a.created W ⊆ a.participants W := by
  rintro p ⟨x, hx, rfl⟩
  exact ⟨x, hx.2.1, rfl⟩

theorem occurs_vars {C : Imp TS} {l : BLit} (hl : l ∈ C.head ∨ l ∈ C.body) {t : Tm (Option Var)}
    (ht : t ∈ l.atom.args) {v : Var} (hv : t.Occurs (some v)) : v ∈ C.vars :=
  hl.elim (fun h => Or.inl (Or.inl ⟨l, h, Or.inr ⟨t, ht, hv⟩⟩))
    (fun h => Or.inl (Or.inr ⟨l, h, Or.inr ⟨t, ht, hv⟩⟩))

theorem agents_subset_vars : a.imp.agents ⊆ a.imp.vars := Imp.agents_subset_vars

/-- Two agents of `C′` with one agent in their place are the same variable. -/
theorem agent_inj {S : Sig TS} (hf : a.imp.Form) (ht : a.WellTyped W) {x y : Var}
    (hx : x ∈ (a.merged S).agents) (hy : y ∈ (a.merged S).agents)
    (h : W.agentOf (a.val x) = W.agentOf (a.val y)) : x = y := by
  obtain ⟨x', hx', rfl⟩ := Imp.merge_agents hx
  obtain ⟨y', hy', rfl⟩ := Imp.merge_agents hy
  refine Imp.rep_eq (agents_subset_vars hx') (hf.3 _ hx') (agents_subset_vars hy') (hf.3 _ hy') ?_
  rw [Imp.val_rep (val := a.val), Imp.val_rep (val := a.val)] at h
  rw [val_agent hf ht hx', val_agent hf ht hy', h]

/-- An agent of a created variable is created by `C′`. -/
theorem created_merged {S : Sig TS} (hc : ∀ t, (∃ x, (a.merged S).Creates x ∧ a.val x = t) ↔
    ∃ x, a.imp.Creates x ∧ a.val x = t) {x : Var} (hx : (a.merged S).Creates x) :
    W.agentOf (a.val x) ∈ a.created W := by
  obtain ⟨y, hy, he⟩ := (hc _).1 ⟨x, hx, rfl⟩
  exact ⟨y, hy, by rw [he]⟩

/-- An act in which no two variables over agents have the same value. -/
theorem IsAct.of_injective (hS : ContractSet.WellFormed 𝒢) (hG : a.contract ∈ 𝒢)
    (hC : a.contract.ImpIn a.imp) (ht : a.WellTyped W)
    (h : ∀ x ∈ a.imp.vars, ∀ y ∈ a.imp.vars, TS.overAgents (a.imp.ty x) →
      TS.overAgents (a.imp.ty y) → x ≠ y → a.val x ≠ a.val y) : a.IsAct W 𝒢 := by
  have hwf := hC.wf hS hG
  have he := Imp.merge_eq_self h hwf.w1
  exact ⟨hG, hC, ht, fun x hx y hy ox oy hne heq => absurd heq (h x hx y hy ox oy hne),
    by rw [he]; exact hwf, by rw [he]; exact fun _ => Iff.rfl⟩

/-- An agent for which a volition may be willed is a participant of its acts. -/
theorem _root_.Grassroots.Calculus.GuardsVolition.mem_parts (hS : ContractSet.WellFormed 𝒢) {p : Ag}
    {i : Volition TS Ag} (h : GuardsVolition W 𝒢 p i) : p ∈ i.parts := by
  obtain ⟨a, ha, rfl, hg⟩ := h
  exact guards_subset (ha.impIn.form hS ha.mem) hg

end Act

/-! ## Named acts and volitions -/

theorem Imp.OneNamed.refl (C : Imp TS) : C.OneNamed C :=
  ⟨fun _ h => ⟨h, rfl⟩, fun _ h => h, fun _ h => h, fun _ h => ⟨Or.inl (Or.inl h), rfl⟩⟩

theorem NamedImp.SameAct.refl (n : NamedImp TS) : n.SameAct n := ⟨rfl, rfl⟩

theorem NamedImp.SameAct.symm {n m : NamedImp TS} (h : n.SameAct m) : m.SameAct n := ⟨h.1.symm, h.2.symm⟩

namespace Contract
variable {G : Contract TS} {C D : Imp TS}

theorem named_self : C ∈ G.named C := Or.inl rfl

theorem named_symm (h : D ∈ G.named C) : C ∈ G.named D := by
  rcases h with rfl | ⟨n, hn, m, hm, hs, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m, hm, n, hn, hs.symm, h2, h1⟩

theorem named_impIn (hC : G.ImpIn C) (h : D ∈ G.named C) : G.ImpIn D := by
  rcases h with rfl | ⟨n, hn, m, hm, hs, h1, h2⟩
  · exact hC
  · exact Or.inr ⟨m, hm, h2⟩

/-- C3 for a contract in which each named act has one implication. -/
theorem oneNamed_of_names (h : ∀ n ∈ G.imps, ∀ m ∈ G.imps, n.SameAct m → n.imp = m.imp) :
    ∀ n ∈ G.imps, ∀ m ∈ G.imps, n.SameAct m → n.imp.OneNamed m.imp := fun n hn m hm hs => by
  rw [h n hn m hm hs]; exact .refl _

/-- C3 for the implications with the undertakings of the agents that they create. -/
theorem named_one (hG : G.C3 𝒢) (h : D ∈ G.named C) : C.OneNamed D := by
  rcases h with rfl | ⟨n, hn, m, hm, hs, rfl, rfl⟩
  · exact .refl _
  · obtain ⟨h1, h2, h3, h4⟩ := hG.2.2.1 n hn m hm hs
    refine ⟨?_, h2, fun x => ?_, ?_⟩
    · simpa only [withUndertakings_agents, withUndertakings_ty] using h1
    · simpa only [withUndertakings_creates] using h3 x
    · simpa only [withUndertakings_headVars, withUndertakings_vars, withUndertakings_ty] using h4

/-- With the undertakings of the agents that they create, two different implications are different. -/
theorem withUndertakings_inj (h : G.withUndertakings C = G.withUndertakings D) : C = D := by
  classical
  obtain ⟨Hc, B, Q, t, o⟩ := C
  obtain ⟨Hd, B', Q', t', o'⟩ := D
  simp only [withUndertakings, Imp.mk.injEq] at h
  obtain ⟨h1, rfl, rfl, rfl, rfl⟩ := h
  let P : Var → Bool := fun x => decide (Q ≠ [] ∧ x ∉ Q ∧ x ∉ Imp.bodyVars (⟨[], B, Q, t, o⟩ : Imp TS))
  have key : ∀ H : List HLit, Imp.createdList (⟨H, B, Q, t, o⟩ : Imp TS) = (H.map fun l => l.agent).filter P := by
    intro H
    refine List.filter_congr fun x hx => decide_eq_decide.2 ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact ⟨fun ⟨a, _, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, Or.inl ⟨l, hl, rfl⟩, b, c⟩⟩
  have len : ∀ H : List HLit, ((Imp.createdList (⟨H, B, Q, t, o⟩ : Imp TS)).flatMap
      fun x => (G.text :: G.supers).map (undLit x)).length =
      ((H.map fun l => l.agent).filter P).length * (G.supers.length + 1) := by
    intro H; simp [key, List.length_flatMap]
  have le : ∀ H a : List HLit, ((H.map fun l => l.agent).filter P).length ≤
      (((H ++ a).map fun l => l.agent).filter P).length := by intro H a; simp
  have hl := congrArg List.length h1
  rw [List.length_append, List.length_append, len, len] at hl
  have e : Hc = Hd := by
    rcases List.append_eq_append_iff.1 h1 with ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩
    · have := Nat.mul_le_mul_right (G.supers.length + 1) (le Hc a)
      rw [List.length_append] at hl
      rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0), List.append_nil]
    · have := Nat.mul_le_mul_right (G.supers.length + 1) (le Hd a)
      rw [List.length_append] at hl
      rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0), List.append_nil]
  rw [e]

/-- "Each implication `C` of `G` has one origin": two implications of one named act have the same named act. -/
theorem named_named (hG : G.C3 𝒢) (h : D ∈ G.named C) : G.named D = G.named C := by
  have key : ∀ {C D : Imp TS}, D ∈ G.named C → G.named D ⊆ G.named C := by
    rintro C D (rfl | ⟨n, hn, m, hm, hs, rfl, rfl⟩) E hE
    · exact hE
    · rcases hE with rfl | ⟨n', hn', m', hm', hs', e, rfl⟩
      · exact Or.inr ⟨n, hn, m, hm, hs, rfl, rfl⟩
      · have h1 := hG.2.2.2.2.2 m hm n' hn' (congrArg Imp.parts (withUndertakings_inj e))
        exact Or.inr ⟨n, hn, m', hm', ⟨hs.1.trans (h1.1.trans hs'.1), hs.2.trans (h1.2.trans hs'.2)⟩, rfl, rfl⟩
  exact (key h).antisymm (key (named_symm h))

/-- A named act has finitely many implications. -/
theorem named_finite (G : Contract TS) (C : Imp TS) : (G.named C).Finite := by
  refine ((Set.finite_singleton C).union ((G.imps.finite_toSet).image fun n => G.withUndertakings n.imp)).subset ?_
  rintro D (rfl | ⟨n, hn, m, hm, hs, h1, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨m, hm, rfl⟩

/-- A named act of one implication. -/
theorem named_eq (h : ∀ n ∈ G.imps, ∀ m ∈ G.imps, n.SameAct m → n.imp = m.imp) : G.named C = {C} := by
  ext D
  constructor
  · rintro (rfl | ⟨n, hn, m, hm, hs, rfl, rfl⟩)
    · rfl
    · rw [h n hn m hm hs]; rfl
  · rintro rfl; exact named_self

end Contract

/-- An agent variable of an implication is an agent of it or in a primitive body atom, by W7. -/
theorem Imp.WellFormed.agentVar {C : Imp TS} {S : Sig TS} (h : C.WellFormed S) {v : Var} (hv : v ∈ C.vars)
    (hi : TS.includesAgent (C.ty v)) : v ∈ C.agents ∨ ∃ u, C.InPrimBodyAtomOf S u v := by
  obtain ⟨x, ⟨hx, h1⟩, -⟩ := h.w7
  by_cases hne : v = x
  · exact Or.inl (hne ▸ hx)
  have := h1 v hv hne
  cases this with
  | body h2 h3 h4 => exact Or.inr ⟨x, _, h2, _, h3, h4⟩
  | head h2 h3 h4 =>
    rcases h4 with h4 | h4 | ⟨I, -, h4, -, h5⟩
    · exact absurd hi h4
    · exact Or.inl h4.2.1
    · rcases h5 with ⟨l, hl, e⟩ | ⟨l, hl, e⟩
      · exact Or.inl (Or.inl ⟨l, h4.1 l hl, e⟩)
      · exact Or.inl (Or.inr ⟨l, h4.2.1 l hl, e⟩)
  | comp h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact absurd hi (h8 v h10)

namespace Act
variable {a : Act TS Ag}

@[simp] theorem withImp_self : a.withImp a.imp = a := rfl

theorem head_subset_volition {S : Sig TS} {l : GLit Ag} (h : l ∈ a.head W S) : l ∈ (a.volition W S).head :=
  ⟨a.imp, Contract.named_self, h⟩

theorem volition_finite (W : World TS Ag) (S : Sig TS) (a : Act TS Ag) : (a.volition W S).head.Finite := by
  have : (a.volition W S).head = ⋃ D ∈ a.contract.named a.imp, {l | l ∈ (a.withImp D).head W S} := by
    ext l; simp [volition]
  rw [this]
  exact Set.Finite.biUnion (Contract.named_finite _ _) fun D _ => List.finite_toSet _

/-- The values of the agents of each implication of the named act are agents. -/
theorem named_agent (hS : ContractSet.WellFormed 𝒢) (hG : a.contract ∈ 𝒢) (hC : a.contract.ImpIn a.imp)
    (ht : a.WellTyped W) {D : Imp TS} (hD : D ∈ a.contract.named a.imp) {x : Var} (hx : x ∈ D.agents) :
    x ∈ a.imp.agents ∧ ∃ p, a.val x = Tm.leaf p := by
  have h := ((Contract.named_one (hS.wf _ hG).c3 (Contract.named_symm hD)).agents x hx).1
  exact ⟨h, _, val_agent (hC.form hS hG) ht h⟩

/-- The volition of an act whose named act has one implication.
"If `N` has one implication, we write the implication for `N` and its head for `H`."
Difference: none. -/
theorem volition_eq {S : Sig TS} (h : a.contract.named a.imp = {a.imp}) :
    a.volition W S = ⟨{a.imp.parts}, a.participants W, {l | l ∈ a.head W S}⟩ := by
  simp only [volition, h, Set.image_singleton, Set.mem_singleton_iff, exists_eq_left, withImp_self]

/-- An agent of a head atom of the volition of an act is a participant or is in a primitive body atom of
the act. -/
theorem volition_occurs (hS : ContractSet.WellFormed 𝒢) (hG : a.contract ∈ 𝒢) (hC : a.contract.ImpIn a.imp)
    (ht : a.WellTyped W) {l : GLit Ag} (hl : l ∈ (a.volition W (sig 𝒢)).head) {t : Tm (Option Ag)}
    (h1 : t ∈ l.atom.args) {q : Ag} (hq : t.Occurs (some q)) :
    q ∈ a.participants W ∨ ∃ b ∈ a.imp.body, b.neg = false ∧ (sig 𝒢).primitive b.atom.pred ∧
      ∃ t ∈ (a.bodyLit W b).atom.args, t.Occurs (some q) := by
  obtain ⟨D, hD, hl⟩ := hl
  obtain ⟨h, hh, rfl, -⟩ := mem_head.1 hl
  simp only [bodyLit, List.mem_map] at h1
  obtain ⟨u, hu, rfl⟩ := h1
  obtain ⟨v, hv, hq⟩ := occurs_bodyVal hq
  obtain ⟨hva, hty⟩ := (Contract.named_one (hS.wf _ hG).c3 (Contract.named_symm hD)).head v ⟨h, hh, Or.inr ⟨u, hu, hv⟩⟩
  have hq : (a.val v).Occurs q := hq
  have hi : TS.includesAgent (a.imp.ty v) := by
    by_contra hn
    exact W.no_agent _ hn _ (ht v hva) q hq
  rcases (hC.wf hS hG).agentVar hva hi with h2 | ⟨u', b, ⟨hb, hn, -, hp⟩, t, ht', hv'⟩
  · left
    have h3 := val_agent (hC.form hS hG) ht h2
    rw [h3, Tm.occurs_leaf] at hq
    exact ⟨v, h2, hq.symm⟩
  · refine Or.inr ⟨b, hb, hn, hp, _, List.mem_map.2 ⟨t, ht', rfl⟩, ?_⟩
    exact Tm.occurs_bind.2 ⟨some v, hv', Tm.occurs_map.2 ⟨q, hq, rfl⟩⟩

/-- The volition of an act is over `V` if `V` has its participants and each agent of its primitive body atoms. -/
theorem volition_over (hS : ContractSet.WellFormed 𝒢) (hG : a.contract ∈ 𝒢) (hC : a.contract.ImpIn a.imp)
    (ht : a.WellTyped W) {V : Set Ag} (hp : a.participants W ⊆ V)
    (hb : ∀ b ∈ a.imp.body, b.neg = false → (sig 𝒢).primitive b.atom.pred →
      ∀ t ∈ (a.bodyLit W b).atom.args, ∀ q, t.Occurs (some q) → q ∈ V) :
    (a.volition W (sig 𝒢)).Over V := by
  refine ⟨hp, fun l hl t ht' q hq => ?_⟩
  rcases volition_occurs hS hG hC ht hl ht' hq with h | ⟨b, h1, h2, h3, t, h4, h5⟩
  · exact hp h
  · exact hb b h1 h2 h3 t h4 q h5

end Act

/-! ## Configurations -/

section Produce
variable {S : Sig TS}

@[simp] theorem Atom.setLast_pred {α : Type} (a : Atom (Tm α)) (m : ℤ) :
    (a.setLast m).pred = a.pred := rfl

/-- An atom of `c ⊕ h` is an atom of `c`, possibly with another last argument, or is added by `h`. -/
theorem mem_remove {h : List (GLit Ag)} {p : Ag} {s : LocalState Ag} {A : GAtom Ag}
    (hA : A ∈ remove S h p s) : ∃ B ∈ s, A = B ∨ S.counted B.pred ∧ ∃ m, A = B.setLast m := by
  rcases hA with ⟨h1, -⟩ | ⟨l, -, -, -, B, hB, n, m, hc, -, rfl⟩
  · exact ⟨A, h1, Or.inl rfl⟩
  · exact ⟨B, hB, Or.inr ⟨hc.2.1 ▸ hc.1, _, rfl⟩⟩

theorem mem_produce {c : Config Ag} {h : List (GLit Ag)} {p : Ag} {A : GAtom Ag}
    (hA : A ∈ produce S c h p) :
    (∃ B ∈ c p, A = B ∨ S.counted B.pred ∧ ∃ m, A = B.setLast m) ∨
      (⟨false, p, A.up⟩ : GLit Ag) ∈ h := by
  rcases hA with ⟨h1, -⟩ | ⟨l, h1, h2, h3, h4, -⟩ | ⟨l, -, -, -, B, hB, n, m, hc, rfl⟩
  · exact Or.inl (mem_remove h1)
  · right
    obtain ⟨n, q, s⟩ := l
    simp only at h2 h3 h4
    subst h2 h3 h4
    exact h1
  · obtain ⟨D, hD, h1 | ⟨h1, m', h1⟩⟩ := mem_remove hB
    · subst h1
      exact Or.inl ⟨B, hD, Or.inr ⟨hc.2.1 ▸ hc.1, _, rfl⟩⟩
    · subst h1
      exact Or.inl ⟨D, hD, Or.inr ⟨h1, _, by simp [Atom.setLast]; rfl⟩⟩

theorem produce_of_not_agent {c : Config Ag} {h : List (GLit Ag)} {p : Ag}
    (hp : ∀ l ∈ h, l.agent ≠ p) : produce S c h p = c p := by
  have h1 : remove S h p (c p) = c p := by
    ext s
    constructor
    · rintro (⟨h1, -⟩ | ⟨l, h1, -, h2, -⟩)
      · exact h1
      · exact absurd h2 (hp l h1)
    · exact fun h1 => Or.inl ⟨h1, fun l hl _ h2 => absurd h2 (hp l hl)⟩
  ext s
  rw [produce, h1]
  constructor
  · rintro (⟨h1, -⟩ | ⟨l, h1, -, h2, -⟩ | ⟨l, h1, -, h2, -⟩)
    · exact h1
    · exact absurd h2 (hp l h1)
    · exact absurd h2 (hp l h1)
  · exact fun h1 => Or.inl ⟨h1, fun l hl _ h2 => absurd h2 (hp l hl)⟩

theorem produce_of_not_participant {c : Config Ag} {a : Act TS Ag} {p : Ag}
    (hp : p ∉ a.participants W) : produce S c (a.head W S) p = c p :=
  produce_of_not_agent (fun _ hl e => hp (e ▸ Act.head_agent_mem hl))

/-- The local state of `p` that a head produces depends on the local state of `p`. -/
theorem produce_congr {c d : Config Ag} (h : List (GLit Ag)) {p : Ag} (hp : c p = d p) :
    produce S c h p = produce S d h p := by
  simp only [produce, hp]

/-- The atoms of a predicate in the local state that a head produces depend on the atoms of that
predicate in the local state before. -/
theorem produce_congr_pred {c d : Config Ag} (h : List (GLit Ag)) {p : Ag} {A : GAtom Ag}
    (hcd : ∀ B : GAtom Ag, B.pred = A.pred → (B ∈ c p ↔ B ∈ d p)) :
    A ∈ produce S c h p ↔ A ∈ produce S d h p := by
  have key : ∀ {c d : Config Ag}, (∀ B : GAtom Ag, B.pred = A.pred → (B ∈ c p ↔ B ∈ d p)) →
      ∀ B : GAtom Ag, B.pred = A.pred → B ∈ remove S h p (c p) → B ∈ remove S h p (d p) := by
    rintro c d hcd B hB (⟨h1, h2⟩ | ⟨l, h1, h2, h3, D, hD, n, m, h4, h5, rfl⟩)
    · exact Or.inl ⟨(hcd B hB).1 h1, h2⟩
    · exact Or.inr ⟨l, h1, h2, h3, D, (hcd D hB).1 hD, n, m, h4, h5, rfl⟩
  have hrem : ∀ B : GAtom Ag, B.pred = A.pred →
      (B ∈ remove S h p (c p) ↔ B ∈ remove S h p (d p)) := fun B hB =>
    ⟨key hcd B hB, key (fun B hB => (hcd B hB).symm) B hB⟩
  have key2 : ∀ {s t : LocalState Ag}, (∀ B : GAtom Ag, B.pred = A.pred → (B ∈ s ↔ B ∈ t)) →
      A ∈ add S h p s → A ∈ add S h p t := by
    rintro s t hst (⟨h1, h2⟩ | ⟨l, h1, h2, h3, h4, h5⟩ | ⟨l, h1, h2, h3, D, hD, n, m, h4, h5⟩)
    · exact Or.inl ⟨(hst A rfl).1 h1, h2⟩
    · refine Or.inr (Or.inl ⟨l, h1, h2, h3, h4, fun hc B hB n m hcn => ?_⟩)
      exact h5 hc B ((hst B (hcn.2.1.trans (by rw [h4]; rfl))).2 hB) n m hcn
    · refine Or.inr (Or.inr ⟨l, h1, h2, h3, D, (hst D ?_).1 hD, n, m, h4, h5⟩)
      rw [h5]; rfl
  exact ⟨key2 hrem, key2 (fun B hB => (hrem B hB).symm)⟩

/-- The local state that a head produces, of the atoms of a predicate that is not counted, or that no
literal of the head at the agent has. -/
theorem mem_produce_iff {c : Config Ag} {h : List (GLit Ag)} {p : Ag} {A : GAtom Ag}
    (hc : ∀ l ∈ h, l.agent = p → l.atom.pred = A.pred → ¬ S.counted A.pred) :
    A ∈ produce S c h p ↔ (A ∈ c p ∧ ∀ l ∈ h, l.neg = true → l.agent = p →
      ¬ Atom.IsInstance l.atom A) ∨ (⟨false, p, A.up⟩ : GLit Ag) ∈ h := by
  have hno : ∀ l ∈ h, l.agent = p → ∀ B : GAtom Ag, B.pred = A.pred → ∀ n m,
      ¬ CountsAt S l.atom B n m := fun l hl hag B hB n m hcn =>
    hc l hl hag (hcn.2.1.symm.trans hB) (hB ▸ hcn.2.1 ▸ hcn.1)
  have hrem : A ∈ remove S h p (c p) ↔ A ∈ c p ∧ ∀ l ∈ h, l.neg = true → l.agent = p →
      ¬ Atom.IsInstance l.atom A := by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨l, h1, -, h2, B, -, n, m, h3, -, rfl⟩)
      · exact ⟨h1, fun l hl hn hag => (h2 l hl hn hag).1⟩
      · exact absurd h3 (hno l h1 h2 B rfl n m)
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, fun l hl hn hag => ⟨h2 l hl hn hag, hno l hl hag A rfl⟩⟩
  constructor
  · rintro (⟨h1, -⟩ | ⟨l, h1, h2, h3, h4, -⟩ | ⟨l, h1, -, h2, B, -, n, m, h3, rfl⟩)
    · exact Or.inl (hrem.1 h1)
    · right
      obtain ⟨n, q, s⟩ := l
      simp only at h2 h3 h4
      subst h2 h3 h4
      exact h1
    · exact absurd h3 (hno l h1 h2 B rfl n m)
  · rintro (h1 | h1)
    · exact Or.inl ⟨hrem.2 h1, fun l hl _ hag => hno l hl hag A rfl⟩
    · exact Or.inr (Or.inl ⟨_, h1, rfl, rfl, rfl, fun hcA => absurd hcA (hc _ h1 rfl rfl)⟩)

/-- An agent that occurs in an atom with another last argument occurs in the atom. -/
theorem Atom.setLast_occurs {A : GAtom Ag} {m : ℤ} {t : Tm Ag} (ht : t ∈ (A.setLast m).args) {q : Ag}
    (hq : t.Occurs q) : t ∈ A.args := by
  simp only [Atom.setLast, List.mem_append, List.mem_singleton] at ht
  rcases ht with h | rfl
  · exact List.mem_of_mem_dropLast h
  · simp at hq

end Produce

end Grassroots.Calculus
