/-
Grassroots Contracts Calculus, Section 5, Proposition (Wards).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 0ac70ad3,
sections/01b-contract-object.tex and sections/01d-grassroots.tex.
-/
import Grassroots.Calculus.Projections

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)}
  {P P' : Set Ag}

/-! ## The three implications -/

section Implications
variable (TS)

/-- The atom `x:φ(y)`. -/
def aAtom (φ : Pred) (x y : Var) : BLit := ⟨false, x, ⟨φ, [Tm.leaf (some y)]⟩⟩

/-- The atom `x:φ`. -/
def nAtom (φ : Pred) (x : Var) : BLit := ⟨false, x, ⟨φ, []⟩⟩

@[simp] theorem aAtom_agent (φ : Pred) (x y : Var) : (aAtom φ x y).agent = x := rfl

@[simp] theorem nAtom_agent (φ : Pred) (x : Var) : (nAtom φ x).agent = x := rfl

@[simp] theorem personLit_agent (x : Var) : (Imp.personLit x).agent = x := rfl

/-- An implication by which two agents come to know each other: `x:knows(y), y:knows(x) ← B`,
guarded by `Alice, Bob`, with the pairs `o` of its variables possibly one. -/
def knImp (kn : Pred) (x y : Var) (B : List BLit) (o : List (Var × Var)) : Imp TS where
  head := [aAtom kn x y, aAtom kn y x]
  body := B
  guards := ["Alice", "Bob"]
  ty := fun _ => TS.agent
  one := o

/-- "Acquaint of Acquaintance:1 is the implication
`Alice:knows(Bob), Bob:knows(Alice) ← Alice:person, Bob:person` guarded by `Alice, Bob`."
Difference: representation.  Decision 55. -/
def acquaint (kn : Pred) (o : List (Var × Var)) : Imp TS :=
  knImp TS kn "Alice" "Bob" [Imp.personLit "Alice", Imp.personLit "Bob"] o

/-- "Ward acquaint of Guardians:3 is the implication
`Wendy:knows(Bob), Bob:knows(Wendy) ← Wendy:ward, Alice:guardian(Wendy), Wendy:has_guardian(Alice),
Alice:knows(Bob), Alice:person, Bob:person` guarded by `Alice, Bob`."
Difference: representation.  Decision 55. -/
def wardAcquaint (kn wd gd hg : Pred) (o : List (Var × Var)) : Imp TS :=
  knImp TS kn "Wendy" "Bob" [nAtom wd "Wendy", aAtom gd "Alice" "Wendy", aAtom hg "Wendy" "Alice",
    aAtom kn "Alice" "Bob", Imp.personLit "Alice", Imp.personLit "Bob"] o

/-- "Wards acquaint of Guardians:4 is the implication
`Wendy:knows(Will), Will:knows(Wendy) ← Wendy:ward, Alice:guardian(Wendy), Wendy:has_guardian(Alice),
Will:ward, Will:has_guardian(Bob), Alice:person, Bob:person, Alice:knows(Will), Alice:knows(Bob),
Bob:knows(Alice)` guarded by `Alice, Bob`."
Difference: representation.  Decision 55. -/
def wardsAcquaint (kn wd gd hg : Pred) (o : List (Var × Var)) : Imp TS :=
  knImp TS kn "Wendy" "Will" [nAtom wd "Wendy", aAtom gd "Alice" "Wendy", aAtom hg "Wendy" "Alice",
    nAtom wd "Will", aAtom hg "Will" "Bob", Imp.personLit "Alice", Imp.personLit "Bob",
    aAtom kn "Alice" "Will", aAtom kn "Alice" "Bob", aAtom kn "Bob" "Alice"] o

variable {TS}

theorem acquaint_introductory (kn : Pred) (o : List (Var × Var)) :
    (acquaint TS kn o).IntroductoryAt "Alice" "Bob" := by
  refine ⟨by decide, ?_, by simp [acquaint, knImp], by simp [acquaint, knImp], ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [Imp.agents, acquaint, knImp, aAtom, Imp.personLit, Set.mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (⟨l, rfl | rfl, rfl⟩ | ⟨l, rfl | rfl, rfl⟩) <;> simp
    · rintro (rfl | rfl)
      · exact Or.inl ⟨_, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨_, Or.inr rfl, rfl⟩
  · intro l
    simp [acquaint, knImp]
  · intro l hl
    simp only [acquaint, knImp, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> rfl
  · intro l hl hx
    simp only [acquaint, knImp, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, List.mem_singleton_self _, by simp⟩
    · simp [aAtom] at hx
  · intro l hl hy
    simp only [acquaint, knImp, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp [aAtom] at hy
    · exact ⟨_, List.mem_singleton_self _, by simp⟩

/-- An implication that creates no agent is its implication in `𝒢`. -/
theorem Contract.withUndertakings_of_not_creates (G : Contract TS) {C : Imp TS}
    (h : ∀ x, ¬ C.Creates x) : G.withUndertakings C = C := by
  have hc : C.createdList = [] := by
    simp [Imp.createdList, h]
  cases C
  simp only [Contract.withUndertakings, hc, List.flatMap_nil, List.append_nil]

end Implications

/-! ## An act by which two agents come to know each other -/

section KnAct
variable {kn : Pred} {x y : Var} {B : List BLit} {o : List (Var × Var)} {f : Var → Ag}

/-- The ground instance of `C` with the agent `f v` for each variable `v`, taken with `K`. -/
def agAct (K : Contract TS) (C : Imp TS) (f : Var → Ag) : Act TS Ag :=
  ⟨K, C, fun v => Tm.leaf (f v)⟩

variable (hS : Setting W 𝒢) {K : Contract TS} (hK : K ∈ 𝒢) {n : NamedImp TS}
  (hn : n ∈ K.imps) (he : n.imp = knImp TS kn x y B o)
include hS hK hn he

theorem knImp_kn : (sig 𝒢).primitive kn ∧ ¬ (sig 𝒢).counted kn := by
  have hwf := (hS.wf.wf K hK).imps n hn
  have hm : aAtom kn x y ∈ n.imp.head := by rw [he]; simp [knImp]
  refine ⟨hwf.w1.1 _ hm, fun hc => ?_⟩
  obtain ⟨ts, u, h1, h2⟩ := (hwf.typed _ (Or.inl hm)).1 hc
  have h3 : ([] : List (Tm (Option Var))) ++ [Tm.leaf (some y)] = ts ++ [u] := h1
  obtain ⟨-, rfl⟩ := append_singleton_inj h3
  rcases h2 with h | ⟨_, _, h⟩ | ⟨v, -, hv⟩
  · simp at h
  · simp at h
  · rw [he] at hv
    obtain ⟨p, -⟩ := W.persons_infinite.nonempty
    obtain ⟨m, -, h⟩ := W.count_val _ hv _ ((W.over_iff _ TS.agent_over _).2 ⟨p, rfl⟩)
    simp at h

theorem knImp_undertake : kn ≠ Pred.undertake := by
  intro h
  have hm : aAtom kn x y ∈ n.imp.head := by rw [he]; simp [knImp]
  obtain ⟨⟨t, h1, h2⟩, -⟩ := ((hS.wf.wf K hK).c4 n hn _ hm rfl).2 h
  have h3 : t = Tm.leaf (some y) := by
    have h3 : [Tm.leaf (some y)] = [t] := h1
    simpa using h3.symm
  subst h3
  rcases h2 with ⟨G, -, h⟩ | ⟨v, -, hv⟩
  · simp [textTm] at h
  · rw [he] at hv
    obtain ⟨p, -⟩ := W.persons_infinite.nonempty
    obtain ⟨G, -, h⟩ := (hS.contract_values _ hv _).1 ((W.over_iff _ TS.agent_over _).2 ⟨p, rfl⟩)
    simp [textTm] at h

variable (hcr : ∀ z ∈ (knImp TS kn x y B o).agents, z ∈ (["Alice", "Bob"] : List Var) ∨
  ∃ l ∈ B, l.agent = z)
include hcr

omit hS hK hn he in
theorem knImp_not_creates (z : Var) : ¬ (knImp TS kn x y B o).Creates z := by
  rintro ⟨-, h1, h2, h3⟩
  rcases hcr z h1 with h | ⟨l, hl, h⟩
  · exact h2 h
  · exact h3 ⟨l, hl, Or.inl h⟩

theorem agAct_isAct
    (hinj : ∀ u ∈ (knImp TS kn x y B o).vars, ∀ v ∈ (knImp TS kn x y B o).vars, u ≠ v → f u ≠ f v) :
    (agAct K (knImp TS kn x y B o) f).IsAct W 𝒢 := by
  refine Act.IsAct.of_injective hS.wf hK (Or.inr ⟨n, hn, ?_⟩)
    (fun v _ => (W.over_iff _ TS.agent_over _).2 ⟨f v, rfl⟩) ?_
  · show knImp TS kn x y B o = K.withUndertakings n.imp
    rw [he, Contract.withUndertakings_of_not_creates K (knImp_not_creates hcr)]
  · intro u hu v hv _ _ hne h
    exact hinj u hu v hv hne (Tm.leaf.inj h)

omit hS hK hn he hcr in
theorem agAct_participants {z : Ag} : z ∈ (agAct K (knImp TS kn x y B o) f).participants W ↔
    ∃ v ∈ (knImp TS kn x y B o).agents, f v = z := Iff.rfl

omit hS hK hn he hcr in
theorem agAct_guards {z : Ag} : z ∈ (agAct K (knImp TS kn x y B o) f).guards W ↔
    z = f "Alice" ∨ z = f "Bob" := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [agAct, knImp, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [agAct]
  · rintro (rfl | rfl)
    · exact ⟨"Alice", by simp [agAct, knImp], by simp [agAct]⟩
    · exact ⟨"Bob", by simp [agAct, knImp], by simp [agAct]⟩

omit hS hK hn he hcr in
theorem agAct_head (hxy : f x ≠ f y) :
    (agAct K (knImp TS kn x y B o) f).head W (sig 𝒢) =
      [⟨false, f x, (⟨kn, [Tm.leaf (f y)]⟩ : GAtom Ag).up⟩,
        ⟨false, f y, (⟨kn, [Tm.leaf (f x)]⟩ : GAtom Ag).up⟩] := by
  simp [agAct, Act.head, Act.bodyLit, knImp, aAtom, Lit.IsReflexive, Atom.up, bodyVal, Tm.map, hxy,
    Ne.symm hxy]

omit hcr in
/-- The act keeps the atoms of the configuration and adds those of its head. -/
theorem mem_agAct (hxy : f x ≠ f y) {c : Config Ag} {q : Ag} {A : GAtom Ag} :
    A ∈ produce (sig 𝒢) c ((agAct K (knImp TS kn x y B o) f).head W (sig 𝒢)) q ↔
      A ∈ c q ∨ (q = f x ∧ A = ⟨kn, [Tm.leaf (f y)]⟩) ∨ (q = f y ∧ A = ⟨kn, [Tm.leaf (f x)]⟩) := by
  have hc := (knImp_kn hS hK hn he).2
  rw [agAct_head hxy, mem_produce_iff]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Bool.false_eq_true, false_implies, and_true, Lit.mk.injEq, true_and]
    refine or_congr Iff.rfl (or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_))
    · exact ⟨fun h => Atom.up_injective h, fun h => by rw [h]⟩
    · exact ⟨fun h => Atom.up_injective h, fun h => by rw [h]⟩
  · intro l hl _ hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> (rw [← hp]; exact hc)

/-- The two guards, two persons, will the volition of the act, and it may then be taken, if its body
holds and its participants have undertaken its contract.  "Extend `r` … by a Will for each of `g` and
`q` of the volition of Ward acquaint … and then by that act." -/
theorem agAct_reach
    (hinj : ∀ u ∈ (knImp TS kn x y B o).vars, ∀ v ∈ (knImp TS kn x y B o).vars, u ≠ v → f u ≠ f v)
    (hxy : x ≠ y) {V : Set Ag} (hV : ∀ v ∈ (knImp TS kn x y B o).agents, f v ∈ V)
    (pa : W.person (f "Alice")) (pb : W.person (f "Bob")) (s : State Ag)
    (hu : ∀ v ∈ (knImp TS kn x y B o).agents, Undertaken s.conf (f v) K.text)
    (hbody : ∀ l ∈ B, l.neg = false ∧ TrueAt W (sig 𝒢) s.conf (f l.agent)
      ((agAct K (knImp TS kn x y B o) f).bodyLit W l).atom) :
    ∃ s', Reach W 𝒢 V s s' ∧ s'.conf = s.conf ∧
      MayBeTaken W 𝒢 V s' (agAct K (knImp TS kn x y B o) f) := by
  have hact := agAct_isAct (W := W) (f := f) hS hK hn he hcr hinj
  have hax : x ∈ (knImp TS kn x y B o).agents := Or.inl ⟨aAtom kn x y, by simp [knImp], rfl⟩
  have hay : y ∈ (knImp TS kn x y B o).agents := Or.inl ⟨aAtom kn y x, by simp [knImp], rfl⟩
  have hfxy : f x ≠ f y :=
    hinj x (Imp.agents_subset_vars hax) y (Imp.agents_subset_vars hay) hxy
  have hover : ((agAct K (knImp TS kn x y B o) f).volition W (sig 𝒢)).Over V := by
    constructor
    · rintro z ⟨v, hv, rfl⟩
      exact hV v hv
    · intro l hl t ht q hq
      have hl' : l ∈ (agAct K (knImp TS kn x y B o) f).head W (sig 𝒢) := hl
      rw [agAct_head hfxy] at hl'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · simp only [Atom.up, List.map_cons, List.map_nil, List.mem_singleton] at ht
        subst ht
        have : q = f y := by simpa [Tm.map] using hq
        rw [this]; exact hV y hay
      · simp only [Atom.up, List.map_cons, List.map_nil, List.mem_singleton] at ht
        subst ht
        have : q = f x := by simpa [Tm.map] using hq
        rw [this]; exact hV x hax
  have hga : f "Alice" ∈ (agAct K (knImp TS kn x y B o) f).guards W := agAct_guards.2 (Or.inl rfl)
  have hgb : f "Bob" ∈ (agAct K (knImp TS kn x y B o) f).guards W := agAct_guards.2 (Or.inr rfl)
  obtain ⟨s1, hr1, hc1, hw1, -⟩ := reach_will (Q := fun _ => True) s ⟨_, hact, rfl, hga⟩ hover
    (Or.inl pa)
  obtain ⟨s2, hr2, hc2, hw2, hsub⟩ := reach_will (Q := fun _ => True) s1 ⟨_, hact, rfl, hgb⟩ hover
    (Or.inl pb)
  have hconf : s2.conf = s.conf := hc2.trans hc1
  refine ⟨s2, hr1.reach.trans hr2.reach, hconf, hact, ?_, ?_, ?_⟩
  · rintro z ⟨v, hv, rfl⟩
    exact hV v hv
  · rw [hconf]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨b, hb, rfl⟩ := Act.mem_body.1 hl
      obtain ⟨h1, h2⟩ := hbody b hb
      exact ⟨fun _ => h2, fun h => by rw [show b.neg = true from h] at h1; cases h1⟩
    · rintro z ⟨v, hv, rfl⟩
      exact Or.inl (hu v hv)
    · rintro z ⟨v, hv, -⟩
      exact absurd hv (knImp_not_creates hcr v)
    · intro z T hz
      exfalso
      have hz' : (⟨false, z, undertakeAtom T⟩ : GLit Ag) ∈
        (agAct K (knImp TS kn x y B o) f).head W (sig 𝒢) := hz
      have hknU := knImp_undertake hS hK hn he
      rw [agAct_head hfxy] at hz'
      simp only [List.mem_cons, List.not_mem_nil, or_false, undertakeAtom, Lit.mk.injEq,
        Atom.up, Atom.mk.injEq] at hz'
      rcases hz' with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> exact hknU h.symm
  · intro z hz
    rcases agAct_guards.1 hz with rfl | rfl
    · exact hsub hw1
    · exact hw2

end KnAct

/-! ## The agents and the variables of the three implications -/

section Names
variable {kn wd gd hg : Pred} {o : List (Var × Var)}

theorem acquaint_agents {z : Var} (h : z ∈ (acquaint TS kn o).agents) : z = "Alice" ∨ z = "Bob" := by
  simp only [Imp.agents, acquaint, knImp, aAtom, Imp.personLit, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨l, rfl | rfl, rfl⟩ | ⟨l, rfl | rfl, rfl⟩ <;> simp

theorem acquaint_vars {z : Var} (h : z ∈ (acquaint TS kn o).vars) : z = "Alice" ∨ z = "Bob" := by
  simp only [Imp.vars, Imp.headVars, Imp.bodyVars, acquaint, knImp, aAtom, Imp.personLit,
    Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (⟨l, rfl | rfl, h⟩ | ⟨l, rfl | rfl, h⟩) | h
  all_goals (try simp at h)
  all_goals (rcases h with rfl | rfl <;> simp)

theorem wardAcquaint_agents {z : Var} (h : z ∈ (wardAcquaint TS kn wd gd hg o).agents) :
    z = "Wendy" ∨ z = "Alice" ∨ z = "Bob" := by
  simp only [Imp.agents, wardAcquaint, knImp, aAtom, nAtom, Imp.personLit, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨l, rfl | rfl, rfl⟩ | ⟨l, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp

theorem wardAcquaint_vars {z : Var} (h : z ∈ (wardAcquaint TS kn wd gd hg o).vars) :
    z = "Wendy" ∨ z = "Alice" ∨ z = "Bob" := by
  simp only [Imp.vars, Imp.headVars, Imp.bodyVars, wardAcquaint, knImp, aAtom, nAtom, Imp.personLit,
    Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (⟨l, rfl | rfl, h⟩ | ⟨l, rfl | rfl | rfl | rfl | rfl | rfl, h⟩) | h
  all_goals (try simp at h)
  all_goals (rcases h with rfl | rfl <;> simp)

theorem wardsAcquaint_agents {z : Var} (h : z ∈ (wardsAcquaint TS kn wd gd hg o).agents) :
    z = "Wendy" ∨ z = "Will" ∨ z = "Alice" ∨ z = "Bob" := by
  simp only [Imp.agents, wardsAcquaint, knImp, aAtom, nAtom, Imp.personLit, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨l, rfl | rfl, rfl⟩ |
    ⟨l, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp

theorem wardsAcquaint_vars {z : Var} (h : z ∈ (wardsAcquaint TS kn wd gd hg o).vars) :
    z = "Wendy" ∨ z = "Will" ∨ z = "Alice" ∨ z = "Bob" := by
  simp only [Imp.vars, Imp.headVars, Imp.bodyVars, wardsAcquaint, knImp, aAtom, nAtom, Imp.personLit,
    Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (⟨l, rfl | rfl, h⟩ |
    ⟨l, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩) | h
  all_goals (try simp at h)
  all_goals (rcases h with rfl | rfl <;> simp)

/-- The values: `p` for `Wendy`, `q` for `Will`, `g` for `Alice` and `g'` for `Bob`. -/
def names (p q g g' : Ag) : Var → Ag := fun v =>
  if v = "Wendy" then p else if v = "Will" then q else if v = "Alice" then g else g'

variable {p q g g' : Ag}
@[simp] theorem names_wendy : names p q g g' "Wendy" = p := by simp [names]
@[simp] theorem names_will : names p q g g' "Will" = q := by simp [names]
@[simp] theorem names_alice : names p q g g' "Alice" = g := by simp [names]
@[simp] theorem names_bob : names p q g g' "Bob" = g' := by simp [names]

end Names

/-! ## Runs -/

/-- A finite run, further transitions and an act that may then be taken: the run is a prefix of a
correct run that takes the act.  "By Lemma (Extension) the extended run is a prefix of a correct
run." -/
theorem exists_correct_taking (hS : Setting W 𝒢) {V : Set Ag} (r : Run W 𝒢 V) {L : ℕ} (hend : r.label L = none)
    (hL : ∀ m, m < L → r.label m ≠ none) {s' : State Ag} (hreach : Reach W 𝒢 V (r.state L) s')
    {a : Act TS Ag} (hm : MayBeTaken W 𝒢 V s' a) :
    ∃ r3 : Run W 𝒢 V, r.IsPrefix r3 ∧ r3.Correct ∧ ∃ n, r3.Takes n a := by
  obtain ⟨r1, L1, hLL1, hend1, hL1, hs1, hlab1, hst1⟩ := r.exists_reach hend hL hreach
  have hstep : Step W 𝒢 V (r1.state L1) (.act a) _ := Step.act (hs1 ▸ hm)
  let r2 := r1.snoc L1 hL1 _ _ hstep
  have hfin2 : r2.Finite := by
    refine ⟨L1 + 1, ?_⟩
    show (if L1 + 1 < L1 then _ else if L1 + 1 = L1 then _ else none) = none
    have h1 : ¬ (L1 + 1 < L1) := by omega
    have h2 : ¬ (L1 + 1 = L1) := by omega
    simp [h1]
  have h2lab : ∀ m, m < L1 → r2.label m = r1.label m := by
    intro m hm
    show (if m < L1 then r1.label m else _) = _
    simp [hm]
  have h2lab' : r2.label L1 = some (.act a) := by
    show (if L1 < L1 then _ else if L1 = L1 then _ else none) = _
    simp
  have h2st : ∀ m, m ≤ L1 → r2.state m = r1.state m := by
    intro m hm
    show (if m ≤ L1 then r1.state m else _) = _
    simp [hm]
  obtain ⟨r3, ⟨N, hN, hlab3, hst3⟩, hcorr⟩ := extension hS.wf r2 hfin2
  have hN1 : L1 < N := by
    by_contra hcon
    have hle : N ≤ L1 := Nat.le_of_not_lt hcon
    rcases Nat.lt_or_ge N L1 with h | h
    · rw [h2lab N h] at hN
      exact hL1 N h hN
    · have : N = L1 := Nat.le_antisymm hle h
      rw [this, h2lab'] at hN
      cases hN
  refine ⟨r3, ⟨L, hend, ?_, ?_⟩, hcorr, L1, ?_⟩
  · intro m hm
    rw [← hlab3 m (by omega), h2lab m (by omega), hlab1 m hm]
  · intro m hm
    rw [← hst3 m (by omega), h2st m (by omega), hst1 m hm]
  · show r3.label L1 = _
    rw [← hlab3 L1 hN1, h2lab']

theorem cnt_eq_of_no_kept {α β : Type} {sel : β → Option α} {l : ℕ → Option β} {n : ℕ}
    (h : ∀ m, n ≤ m → ¬ Kept sel l m) {n' : ℕ} (hn : n ≤ n') : cnt sel l n' = cnt sel l n := by
  induction n', hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [cnt_succ_of_not_kept (h m hm), ih]

section
variable (hS : Setting W 𝒢)
include hS

/-- "`undertake` is persistent", in a run. -/
theorem Run.undertaken_mono (r : Run W 𝒢 P) {n n' : ℕ} (hle : n ≤ n') {p : Ag} {T : String}
    (hu : Undertaken (r.state n).conf p T) : Undertaken (r.state n').conf p T := by
  induction n', hle using Nat.le_induction with
  | base => exact hu
  | succ m _ ih =>
    cases hl : r.label m with
    | none => rw [(r.stop m hl).1]; exact ih
    | some l =>
      have hstep := r.step m l hl
      cases l with
      | will x i =>
        rw [show (r.state (m + 1)).conf = (r.state m).conf from
          funext fun q => hstep.conf_eq (fun a h => by cases h)]
        exact ih
      | unwill x i =>
        rw [show (r.state (m + 1)).conf = (r.state m).conf from
          funext fun q => hstep.conf_eq (fun a h => by cases h)]
        exact ih
      | act a =>
        obtain ⟨hmt, hst⟩ := hstep.mayBeTaken
        rw [hst]
        exact Act.undertaken_persists hS.wf hmt.isAct ih

/-- The part at `G` of the local states after the last act of the activity. -/
theorem Run.mem_of_end (r : Run W 𝒢 P) {G : Contract TS} {n0 n1 : ℕ}
    (h0 : ∀ m, n0 ≤ m → ¬ Kept (actSel W 𝒢 G) r.label m)
    (h1 : ∀ m, n1 ≤ m → ¬ Kept (actSel W 𝒢 G) r.label m) {p : Ag} {A : GAtom Ag}
    (hA : G.HasPred 𝒢 A.pred ∨ A.pred = Pred.undertake) (h : A ∈ (r.state n0).conf p) :
    A ∈ (r.state n1).conf p := by
  have e0 := cnt_eq_of_no_kept h0 (Nat.le_max_left n0 n1)
  have e1 := cnt_eq_of_no_kept h1 (Nat.le_max_right n0 n1)
  exact (r.partEq_of_cnt_eq' hS G (e0.symm.trans e1) p A hA).1 h

/-- A participant of an activity under `G` has undertaken `G` after the last act of the
activity, by R2. -/
theorem Run.undertaken_of_participant (r : Run W 𝒢 P) {G : Contract TS} {n1 : ℕ}
    (h1 : ∀ m, n1 ≤ m → ¬ Kept (actSel W 𝒢 G) r.label m) {p : Ag}
    (hp : Participant W G (projection W 𝒢 G r.speechActs) p) :
    Undertaken (r.state n1).conf p G.text := by
  obtain ⟨k, a, hk, rfl, hpa⟩ := hp
  rw [projection_speechActs] at hk
  obtain ⟨m, b, hb, hsel, -⟩ := subseq_eq_some.1 hk
  obtain ⟨rfl, -⟩ := actSel_eq_some hsel
  have hm : m < n1 := by
    by_contra hge
    exact h1 m (by omega) ⟨_, hb, by rw [hsel]; simp⟩
  have hmt := r.mayBeTaken hb
  rcases hmt.ready.r2 p hpa with hu | hu
  · exact r.undertaken_mono hS (Nat.le_of_lt hm) hu
  · refine r.undertaken_mono hS (show m + 1 ≤ n1 from hm) ?_
    rw [(r.step m _ hb).mayBeTaken.2]
    refine (mem_produce_iff (fun _ _ _ _ => sig_not_counted_undertake hS.wf)).2 (Or.inr ?_)
    simpa [Act.Undertakes, Atom.up, undertakeAtom, textTm, Tm.map] using hu

end

/-! ## The acts by which a ward meets -/

section Keys
variable (hS : Setting W 𝒢) {G : Contract TS} (hG : G ∈ 𝒢) {kn wd gd hg : Pred}
  {K : Contract TS} (hK : K ∈ 𝒢) (hKG : K = G ∨ K.text ∈ G.supers) {na : NamedImp TS}
  (hna : na ∈ K.imps) {oa : List (Var × Var)} (hnae : na.imp = acquaint TS kn oa)

/-- `g` is a guardian of the ward `x` in `c`. -/
structure WardOf (c : Config Ag) (wd gd hg : Pred) (x g : Ag) : Prop where
  ward : (⟨wd, []⟩ : GAtom Ag) ∈ c x
  guardian : (⟨gd, [Tm.leaf x]⟩ : GAtom Ag) ∈ c g
  has : (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ c x

theorem WardOf.mono {c c' : Config Ag} {x g : Ag} (h : WardOf c wd gd hg x g)
    (hc : ∀ p, c p ⊆ c' p) : WardOf c' wd gd hg x g :=
  ⟨hc _ h.ward, hc _ h.guardian, hc _ h.has⟩

/-- An atom `x:φ(y)` of a body is true if the agent of `x` has it. -/
theorem trueAt_aAtom {c : Config Ag} {C : Imp TS} {f : Var → Ag} {φ : Pred} {x y : Var}
    (hφ : (sig 𝒢).primitive φ) (h : (⟨φ, [Tm.leaf (f y)]⟩ : GAtom Ag) ∈ c (f x)) :
    TrueAt W (sig 𝒢) c (f x) ((agAct K C f).bodyLit W (aAtom φ x y)).atom := by
  have := trueAt_of_mem (W := W) (S := sig 𝒢) (s := (⟨φ, [Tm.leaf (f y)]⟩ : GAtom Ag).up) hφ h
    (Atom.isInstance_up _)
  simpa [agAct, Act.bodyLit, aAtom, Atom.up, bodyVal, Tm.map] using this

theorem trueAt_nAtom {c : Config Ag} {C : Imp TS} {f : Var → Ag} {φ : Pred} {x : Var}
    (hφ : (sig 𝒢).primitive φ) (h : (⟨φ, []⟩ : GAtom Ag) ∈ c (f x)) :
    TrueAt W (sig 𝒢) c (f x) ((agAct K C f).bodyLit W (nAtom φ x)).atom := by
  have := trueAt_of_mem (W := W) (S := sig 𝒢) (s := (⟨φ, []⟩ : GAtom Ag).up) hφ h
    (Atom.isInstance_up _)
  simpa [agAct, Act.bodyLit, nAtom, Atom.up] using this

theorem trueAt_personLit {c : Config Ag} {C : Imp TS} {f : Var → Ag} {x : Var} (h : W.person (f x)) :
    TrueAt W (sig 𝒢) c (f x) ((agAct K C f).bodyLit W (Imp.personLit x)).atom := by
  simpa [agAct, Act.bodyLit, Imp.personLit] using trueAt_person (𝒢 := 𝒢) (c := c) h

include hS hG hK hKG hna hnae

/-- "Extend `r` as in the proof of item 2 by Acquaint of `g` and `q`": the two persons have
undertaken `G` and know each other, and no agent loses an atom. -/
theorem reach_acquaint {V : Set Ag} (s : State Ag) {g g' : Ag} (hgV : g ∈ V) (hgV' : g' ∈ V)
    (pg : W.person g) (pg' : W.person g') (hne : g ≠ g') :
    ∃ s', Reach W 𝒢 V s s' ∧ (∀ p, s.conf p ⊆ s'.conf p) ∧
      Undertaken s'.conf g G.text ∧ Undertaken s'.conf g' G.text ∧
      (⟨kn, [Tm.leaf g']⟩ : GAtom Ag) ∈ s'.conf g ∧ (⟨kn, [Tm.leaf g]⟩ : GAtom Ag) ∈ s'.conf g' := by
  obtain ⟨s1, hr1, hg1, hu1, hu1'⟩ := reach_undertake_all hS.wf hgV pg _ G hG rfl s
  obtain ⟨s2, hr2, hg2, hu2, hu2'⟩ := reach_undertake_all hS.wf hgV' pg' _ G hG rfl s1
  have hugK : Undertaken s2.conf g K.text := by
    rcases hKG with rfl | h
    · exact hg2.undertaken hu1
    · exact hg2.undertaken (hu1' _ h)
  have hugK' : Undertaken s2.conf g' K.text := by
    rcases hKG with rfl | h
    · exact hu2
    · exact hu2' _ h
  have hv : ∀ v, v = "Alice" ∨ v = "Bob" →
      names g g g g' v = g ∧ v = "Alice" ∨ names g g g g' v = g' ∧ v = "Bob" := by
    rintro v (rfl | rfl) <;> simp
  obtain ⟨s3, hr3, hc3, hm⟩ := agAct_reach (f := names g g g g') hS hK hna hnae
    (fun z hz => by rcases acquaint_agents hz with rfl | rfl <;> simp)
    (fun u hu v hv' huv => by
      rcases acquaint_vars hu with rfl | rfl <;> rcases acquaint_vars hv' with rfl | rfl <;>
        first | exact absurd rfl huv | simpa using hne | simpa using hne.symm)
    (by decide) (V := V)
    (fun v hv' => by rcases acquaint_agents hv' with rfl | rfl <;> simpa)
    (by simpa using pg) (by simpa using pg') s2
    (fun v hv' => by rcases acquaint_agents hv' with rfl | rfl <;> simpa)
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨rfl, trueAt_personLit (by simpa using pg)⟩
      · exact ⟨rfl, trueAt_personLit (by simpa using pg')⟩)
  have hmem := fun {q A} => mem_agAct (f := names g g g g') (x := "Alice") (y := "Bob") hS hK hna hnae
    (by simpa using hne) (c := s3.conf) (q := q) (A := A)
  refine ⟨_, ((hr1.reach.trans hr2.reach).trans hr3).trans (Reach.step (Step.act hm)), ?_, ?_, ?_,
    ?_, ?_⟩
  · intro p A hA
    exact hmem.2 (Or.inl (by rw [hc3]; exact (hg2 p).1 ((hg1 p).1 hA)))
  · exact hmem.2 (Or.inl (by rw [hc3]; exact hg2.undertaken hu1))
  · exact hmem.2 (Or.inl (by rw [hc3]; exact hu2))
  · exact hmem.2 (Or.inr (Or.inl (by simp)))
  · exact hmem.2 (Or.inr (Or.inr (by simp)))

variable {nw : NamedImp TS} (hnw : nw ∈ G.imps) {ow : List (Var × Var)}
  (hnwe : nw.imp = wardAcquaint TS kn wd gd hg ow)
  (hp : (sig 𝒢).primitive wd ∧ (sig 𝒢).primitive gd ∧ (sig 𝒢).primitive hg)
include hnw hnwe hp

omit hKG in
/-- "then by a Will for each of `g` and `q` of the volition of Ward acquaint with `p` for `Wendy`, `g`
for `Alice` and `q` for `Bob`, and then by that act.  Its body holds, since after Acquaint `g` knows
`q`." -/
theorem reach_wardAcquaint {V : Set Ag} (s : State Ag) {x g y : Ag} (hxV : x ∈ V) (hgV : g ∈ V)
    (hyV : y ∈ V) (pg : W.person g) (py : W.person y) (h1 : x ≠ g) (h2 : x ≠ y) (h3 : g ≠ y)
    (hw : WardOf s.conf wd gd hg x g) (hk : (⟨kn, [Tm.leaf y]⟩ : GAtom Ag) ∈ s.conf g)
    (hux : Undertaken s.conf x G.text) (hug : Undertaken s.conf g G.text)
    (huy : Undertaken s.conf y G.text) :
    ∃ s' a, Reach W 𝒢 V s s' ∧ s'.conf = s.conf ∧ MayBeTaken W 𝒢 V s' a ∧ a.contract = G ∧
      x ∈ a.participants W ∧ y ∈ a.participants W ∧ y ∈ a.guards W ∧
      ∀ q A, A ∈ produce (sig 𝒢) s'.conf (a.head W (sig 𝒢)) q ↔ A ∈ s'.conf q ∨
        (q = x ∧ A = ⟨kn, [Tm.leaf y]⟩) ∨ (q = y ∧ A = ⟨kn, [Tm.leaf x]⟩) := by
  have hkn := (knImp_kn hS hK hna hnae).1
  obtain ⟨s1, hr1, hc1, hm⟩ := agAct_reach (f := names x x g y) hS hG hnw hnwe
    (fun z hz => by rcases wardAcquaint_agents hz with rfl | rfl | rfl <;> simp [nAtom, aAtom])
    (fun u hu v hv' huv => by
      rcases wardAcquaint_vars hu with rfl | rfl | rfl <;>
        rcases wardAcquaint_vars hv' with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | simp [h1, h2, h3, h1.symm, h2.symm, h3.symm])
    (by decide) (V := V)
    (fun v hv' => by rcases wardAcquaint_agents hv' with rfl | rfl | rfl <;> simpa)
    (by simpa using pg) (by simpa using py) s
    (fun v hv' => by rcases wardAcquaint_agents hv' with rfl | rfl | rfl <;> simpa)
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, trueAt_nAtom hp.1 (by simpa using hw.ward)⟩
      · exact ⟨rfl, trueAt_aAtom hp.2.1 (by simpa using hw.guardian)⟩
      · exact ⟨rfl, trueAt_aAtom hp.2.2 (by simpa using hw.has)⟩
      · exact ⟨rfl, trueAt_aAtom hkn (by simpa using hk)⟩
      · exact ⟨rfl, trueAt_personLit (by simpa using pg)⟩
      · exact ⟨rfl, trueAt_personLit (by simpa using py)⟩)
  refine ⟨s1, _, hr1, hc1, hm, rfl, ⟨"Wendy", Or.inl ⟨aAtom kn "Wendy" "Bob", by simp [agAct, knImp],
    rfl⟩, by simp [agAct]⟩, ⟨"Bob", Or.inl ⟨aAtom kn "Bob" "Wendy", by simp [agAct, knImp], rfl⟩,
    by simp [agAct]⟩, agAct_guards.2 (Or.inr (by simp)), fun q A => ?_⟩
  simpa using mem_agAct (f := names x x g y) (x := "Wendy") (y := "Bob") hS hG hnw hnwe
    (by simpa using h2) (c := s1.conf) (q := q) (A := A)

/-- The case of a ward `x`, with `g` a guardian of `x`, and a person `y`. -/
theorem ward_person_key {V : Set Ag} (s : State Ag) {x g y : Ag}
    (hxV : x ∈ V) (hgV : g ∈ V) (hyV : y ∈ V) (pg : W.person g) (py : W.person y)
    (h1 : x ≠ g) (h2 : x ≠ y) (h3 : g ≠ y) (hw : WardOf s.conf wd gd hg x g)
    (hux : Undertaken s.conf x G.text) :
    ∃ s' a, Reach W 𝒢 V s s' ∧ MayBeTaken W 𝒢 V s' a ∧ a.contract = G ∧
      x ∈ a.participants W ∧ y ∈ a.participants W ∧ y ∈ a.guards W := by
  obtain ⟨s1, hr1, hs1, hu1, hu2, hk, -⟩ := reach_acquaint hS hG hK hKG hna hnae s hgV hyV pg py h3
  obtain ⟨s2, a, hr2, -, hm, ha, hpx, hpy, hgy, -⟩ := reach_wardAcquaint hS hG hK hna hnae hnw hnwe
    hp s1 hxV hgV hyV pg py h1 h2 h3 (hw.mono hs1) hk (hs1 x hux) hu1 hu2
  exact ⟨s2, a, hr1.trans hr2, hm, ha, hpx, hpy, hgy⟩

/-- "Extend `r` as in the proof of item 2 by Acquaint of `g` and `g'`, then by Ward acquaint with `q`
for `Wendy`, `g'` for `Alice` and `g` for `Bob`, and then by Wards acquaint with `p` for `Wendy`, `q` for
`Will`, `g` for `Alice` and `g'` for `Bob`, each of the two after a Will of its volition for each of `g`
and `g'`.  By Ward acquaint `g` comes to know `q`, so the body of each of the two acts holds." -/
theorem wards_key {nww : NamedImp TS} (hnww : nww ∈ G.imps) {oww : List (Var × Var)}
    (hnwwe : nww.imp = wardsAcquaint TS kn wd gd hg oww)
    {V : Set Ag} (s : State Ag) {x y g g' : Ag} (hxV : x ∈ V) (hyV : y ∈ V) (hgV : g ∈ V)
    (hgV' : g' ∈ V) (pg : W.person g) (pg' : W.person g') (h1 : x ≠ y) (h2 : x ≠ g)
    (h3 : x ≠ g') (h4 : y ≠ g) (h5 : y ≠ g') (h6 : g ≠ g')
    (hw : WardOf s.conf wd gd hg x g) (hw' : WardOf s.conf wd gd hg y g')
    (hux : Undertaken s.conf x G.text) (huy : Undertaken s.conf y G.text) :
    ∃ s' a, Reach W 𝒢 V s s' ∧ MayBeTaken W 𝒢 V s' a ∧ a.contract = G ∧
      x ∈ a.participants W ∧ y ∈ a.participants W := by
  have hkn := (knImp_kn hS hK hna hnae).1
  obtain ⟨s1, hr1, hs1, hu1, hu2, hk, hk'⟩ :=
    reach_acquaint hS hG hK hKG hna hnae s hgV hgV' pg pg' h6
  obtain ⟨s2, a, hr2, hc2, hm, -, -, -, -, hmem⟩ := reach_wardAcquaint hS hG hK hna hnae hnw hnwe
    hp s1 hyV hgV' hgV pg' pg h5 h4 h6.symm (hw'.mono hs1) hk' (hs1 y huy) hu2 hu1
  have hstep := Step.act hm
  set s3 : State Ag := ⟨produce (sig 𝒢) s2.conf (a.head W (sig 𝒢)),
    {z ∈ s2.wills | z.2 ≠ a.volition W (sig 𝒢)}⟩ with hs3
  have h13 : ∀ p, s1.conf p ⊆ s3.conf p := fun p A hA => (hmem p A).2 (Or.inl (by rw [hc2]; exact hA))
  have h03 : ∀ p, s.conf p ⊆ s3.conf p := fun p => (hs1 p).trans (h13 p)
  have hkq : (⟨kn, [Tm.leaf y]⟩ : GAtom Ag) ∈ s3.conf g := (hmem g _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have ux : Undertaken s3.conf x G.text := h03 x hux
  have uy : Undertaken s3.conf y G.text := h03 y huy
  have ug : Undertaken s3.conf g G.text := h13 g hu1
  have ug' : Undertaken s3.conf g' G.text := h13 g' hu2
  have hw3 := hw.mono h03
  have hw3' := hw'.mono h03
  obtain ⟨s4, hr4, hc4, hm4⟩ := agAct_reach (f := names x y g g') hS hG hnww hnwwe
    (fun z hz => by
      rcases wardsAcquaint_agents hz with rfl | rfl | rfl | rfl <;> simp [nAtom, aAtom])
    (fun u hu v hv' huv => by
      rcases wardsAcquaint_vars hu with rfl | rfl | rfl | rfl <;>
        rcases wardsAcquaint_vars hv' with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl huv
          | simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm])
    (by decide) (V := V)
    (fun v hv' => by rcases wardsAcquaint_agents hv' with rfl | rfl | rfl | rfl <;> simpa)
    (by simpa using pg) (by simpa using pg') s3
    (fun v hv' => by
      rcases wardsAcquaint_agents hv' with rfl | rfl | rfl | rfl
      · simpa using ux
      · simpa using uy
      · simpa using ug
      · simpa using ug')
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, trueAt_nAtom hp.1 (by simpa using hw3.ward)⟩
      · exact ⟨rfl, trueAt_aAtom hp.2.1 (by simpa using hw3.guardian)⟩
      · exact ⟨rfl, trueAt_aAtom hp.2.2 (by simpa using hw3.has)⟩
      · exact ⟨rfl, trueAt_nAtom hp.1 (by simpa using hw3'.ward)⟩
      · exact ⟨rfl, trueAt_aAtom hp.2.2 (by simpa using hw3'.has)⟩
      · exact ⟨rfl, trueAt_personLit (by simpa using pg)⟩
      · exact ⟨rfl, trueAt_personLit (by simpa using pg')⟩
      · exact ⟨rfl, trueAt_aAtom hkn (by simpa using hkq)⟩
      · exact ⟨rfl, trueAt_aAtom hkn (by simpa using h13 g hk)⟩
      · exact ⟨rfl, trueAt_aAtom hkn (by simpa using h13 g' hk')⟩)
  exact ⟨s4, _, ((hr1.trans hr2).trans (Reach.step hstep)).trans hr4, hm4, rfl,
    ⟨"Wendy", Or.inl ⟨aAtom kn "Wendy" "Will", by simp [agAct, knImp], rfl⟩, by simp [agAct]⟩,
    ⟨"Will", Or.inl ⟨aAtom kn "Will" "Wendy", by simp [agAct, knImp], rfl⟩, by simp [agAct]⟩⟩

end Keys

/-! ## Proposition (Wards) -/

/-- "A ward with a guardian that is a person at the end of its activity": `p` is not a person, and
after the last act of the activity under `G` of the run, `p` has `ward` and `has_guardian(g)`, and `g`
has `guardian(p)`, with `g` a person.
Difference: reading.  Decision 56. -/
def WardAtEnd (r : Run W 𝒢 P) (G : Contract TS) (wd gd hg : Pred) (p : Ag) : Prop :=
  ¬ W.person p ∧ ∃ g, W.person g ∧ ∃ n, (∀ m, n ≤ m → ¬ Kept (actSel W 𝒢 G) r.label m) ∧
    WardOf (r.state n).conf wd gd hg p g

/-- The end of the interleaving of the two runs that has the acts of the two activities: the
local states of the agents of `P` are those of `r` after the last act of its activity, and they
record only agents of `P`; and so of `P'`. -/
structure EndFacts (G : Contract TS) (r : Run W 𝒢 P) (r' : Run W 𝒢 P')
    (c : Config Ag) : Prop where
  left : ∃ n, (∀ m, n ≤ m → ¬ Kept (actSel W 𝒢 G) r.label m) ∧
    ∀ x ∈ P, c x = (r.state n).conf x
  right : ∃ n, (∀ m, n ≤ m → ¬ Kept (actSel W 𝒢 G) r'.label m) ∧
    ∀ x ∈ P', c x = (r'.state n).conf x
  recs : ∀ x ∈ P, ∀ y, Records (c x) y → y ∈ P
  recs' : ∀ x ∈ P', ∀ y, Records (c x) y → y ∈ P'
  local_ : ∀ x, IsLocalState (sig 𝒢) (c x)

/-- A place of the interleaving at which it takes element `k` of the first sequence. -/
theorem SeqInterleaving.exists_advance {β : Type} {l l' : ℕ → Option β}
    (J : SeqInterleaving l l') (hstep : ∀ m, J.f m ≤ J.f (m + 1) ∧ J.f (m + 1) ≤ J.f m + 1)
    {L k : ℕ} (hk : J.f L ≤ k) :
    ∀ m1, k < J.f m1 → ∃ m0, L ≤ m0 ∧ J.f m0 = k ∧ J.f (m0 + 1) = k + 1 := by
  have hmono : ∀ {m m'}, m ≤ m' → J.f m ≤ J.f m' := by
    intro m m' h
    induction m', h using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact ih.trans (hstep n).1
  intro m1
  induction m1 with
  | zero => intro h; rw [J.f_zero] at h; exact absurd h (Nat.not_lt_zero k)
  | succ m1 ih =>
    intro h
    by_cases hlt : k < J.f m1
    · exact ih hlt
    · have h2 := (hstep m1).2
      refine ⟨m1, ?_, by omega, by omega⟩
      by_contra hcon
      have := hmono (show m1 + 1 ≤ L by omega)
      omega

section
variable (hS : Setting W 𝒢) (hdisj : ∀ p, p ∈ P → p ∉ P')
include hS hdisj

/-- "Let `r` be as in the proof of Corollary (Grassroots contracts)": the interleaving of the two
runs, up to the last act of the two activities.  If further transitions from its end lead to an
act of `G` with `p` and `q` as participants, which each of them that is a person guards, then the
interleaving of the two activities is a prefix of an activity in which `p` and `q` interact. -/
theorem meet_of_key {G : Contract TS} {r : Run W 𝒢 P} {r' : Run W 𝒢 P'} (hr : r.Correct)
    (hr' : r'.Correct) (hfin : SeqFinite (projection W 𝒢 G r.speechActs))
    (hfin' : SeqFinite (projection W 𝒢 G r'.speechActs)) {p q : Ag}
    (J : SeqInterleaving (projection W 𝒢 G r.speechActs) (projection W 𝒢 G r'.speechActs))
    (hkey : ∀ s : State Ag, EndFacts G r r' s.conf →
      ∃ s' a, Reach W 𝒢 (P ∪ P') s s' ∧ MayBeTaken W 𝒢 (P ∪ P') s' a ∧ a.contract = G ∧
        p ∈ a.participants W ∧ q ∈ a.participants W ∧ (W.person p → p ∈ a.guards W) ∧
        (W.person q → q ∈ a.guards W)) :
    ∃ u, IsActivity W 𝒢 G (P ∪ P') u ∧ SeqPrefix J.seq u ∧ Interact W 𝒢 G u p q := by
  have hdisj' : ∀ p, p ∈ P' → p ∉ P := fun p hp hp' => hdisj p hp' hp
  obtain ⟨I, -, hJ⟩ := exists_run_of_interleaving hS.wf hdisj hr hr' rfl rfl J
  have hIstep : ∀ m, I.f m ≤ I.f (m + 1) ∧ I.f (m + 1) ≤ I.f m + 1 := I.f_step
  have hIstep' : ∀ m, I.f' m ≤ I.f' (m + 1) ∧ I.f' (m + 1) ≤ I.f' m + 1 := I.f'_step
  have hstate : ∀ m, ((I.run hS.wf hdisj).state m) = (r.state (I.f m)).join (r'.state (I.f' m)) :=
    fun _ => rfl
  have hlabel : (I.run hS.wf hdisj).label = I.label := rfl
  have hU : ∀ m a, (I.run hS.wf hdisj).Takes m a →
      a.participants W ⊆ P ∨ a.participants W ⊆ P' := by
    intro m a h
    exact participants_one_side hS.wf hdisj ((I.run hS.wf hdisj).mayBeTaken h)
  generalize hR : I.run hS.wf hdisj = R at hJ hstate hlabel hU
  obtain ⟨M, hM⟩ := exists_bound_of_subseq_finite (sel := actSel W 𝒢 G) (l := R.label)
    (by rw [hJ]; exact J.seq_finite hfin hfin')
  have hfin0 : (R.truncate M).Finite := ⟨M, by simp [Run.truncate]⟩
  obtain ⟨L, hend, hL⟩ := hfin0.exists_length
  have hLM : L ≤ M := by
    by_contra hcon
    exact hL M (by omega) (by simp [Run.truncate])
  have hstL : (R.truncate M).state L = R.state L := by
    show R.state (min L M) = _
    rw [Nat.min_eq_left hLM]
  -- the interleaving takes no act of the projection from `L` on
  have hnoR : ∀ m, L ≤ m → ¬ Kept (actSel W 𝒢 G) R.label m := by
    intro m hm
    by_cases hmM : M ≤ m
    · exact hM m hmM
    · have h2 : L < M := by omega
      have hend' : R.label L = none := by
        have := hend
        simp only [Run.truncate, h2, ite_true] at this
        exact this
      rintro ⟨b, hb, -⟩
      rw [R.closed.of_le hend' hm] at hb
      cases hb
  have hno : ∀ k, I.f L ≤ k → ¬ Kept (actSel W 𝒢 G) r.label k := by
    intro k hk hkept
    obtain ⟨b, hb, hsel⟩ := id hkept
    obtain ⟨m1, hm1⟩ := I.fair k (by rw [hb]; simp)
    obtain ⟨m0, hm0, hf0, hf1⟩ := SeqInterleaving.exists_advance I hIstep hk m1 hm1
    have hlab := I.label_of_f_advance (by rw [hf1, hf0])
    rw [hf0] at hlab
    exact hnoR m0 hm0 ⟨b, by rw [hlabel, hlab]; exact hb, hsel⟩
  have hno' : ∀ k, I.f' L ≤ k → ¬ Kept (actSel W 𝒢 G) r'.label k := by
    intro k hk hkept
    obtain ⟨b, hb, hsel⟩ := id hkept
    obtain ⟨m1, hm1⟩ := I.fair' k (by rw [hb]; simp)
    obtain ⟨m0, hm0, hf0, hf1⟩ := SeqInterleaving.exists_advance
      (⟨I.f', I.f, fun m => (I.side m).map not, I.f'_zero, I.f_zero, fun m h => by
          have : I.side m = some true := by
            cases hs : I.side m with
            | none => rw [hs] at h; cases h
            | some b => rw [hs] at h; cases b <;> simp_all
          exact I.right m this,
        fun m h => by
          have : I.side m = some false := by
            cases hs : I.side m with
            | none => rw [hs] at h; cases h
            | some b => rw [hs] at h; cases b <;> simp_all
          exact I.left m this,
        fun m h => by
          have : I.side m = none := by
            cases hs : I.side m with
            | none => rfl
            | some b => rw [hs] at h; cases h
          obtain ⟨a1, a2, a3, a4⟩ := I.stop m this
          exact ⟨a2, a1, a4, a3⟩,
        I.fair', I.fair⟩ : SeqInterleaving r'.label r.label) hIstep' hk m1 hm1
    change I.f' m0 = k at hf0
    change I.f' (m0 + 1) = k + 1 at hf1
    have hlab := I.label_of_f'_advance (by rw [hf1, hf0])
    rw [hf0] at hlab
    exact hnoR m0 hm0 ⟨b, by rw [hlabel, hlab]; exact hb, hsel⟩
  have hfacts : EndFacts G r r' ((R.truncate M).state L).conf := by
    rw [hstL]
    refine ⟨⟨I.f L, hno, fun x hx => ?_⟩, ⟨I.f' L, hno', fun x hx => ?_⟩, ?_, ?_, ?_⟩
    · rw [hstate]
      exact State.join_conf_left hdisj (r'.isOver hS.wf _) hx
    · rw [hstate, State.join_comm]
      exact State.join_conf_left hdisj' (r.isOver hS.wf _) hx
    · exact records hS.wf R P L
        (fun m _ a ha => (hU m a ha).imp id (fun h x hx hxP => hdisj x hxP (h hx)))
    · exact records hS.wf R P' L
        (fun m _ a ha => (hU m a ha).symm.imp id (fun h x hx hxP' => hdisj x (h hx) hxP'))
    · exact (R.isOver hS.wf L).local_
  obtain ⟨s', a, hreach, hmt, haG, hpa, hqa, hgp, hgq⟩ := hkey _ hfacts
  obtain ⟨r2, ⟨n, hn, hlab, -⟩, hcorr, na, htake⟩ :=
    exists_correct_taking hS (R.truncate M) hend hL hreach hmt
  have hsup : a.contract = G ∨ G.IsSuper 𝒢 a.contract := Or.inl haG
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
  · exact ⟨_, a, projection_takes r2 htake hsup, hsup, hpa, hqa, hgp, hgq⟩

/-- Proposition (Wards).  "Let two finite activities under Guardians, of runs of Guardians, be
over disjoint sets of agents.  Let `p` be a participant of one and `q` of the other, each a
person or a ward with a guardian that is a person at the end of its activity."  "An interleaving
of the two activities is a prefix of an activity in which `p` and `q` interact."  Guardians is a
contract `G` of `𝒢` with the implications Ward acquaint and Wards acquaint, and `G` or a
supercontract of `G` has Acquaint.
Difference: widening, narrowing, reading.  Decisions 15, 55, 56.
Implies: By decision 55, `G` is Guardians, with Ward acquaint (`nw`) and Wards acquaint (`nww`),
and `K` is `G` or a supercontract of `G` with Acquaint (`na`).  `oa`, `ow` and `oww` are the pairs of
their variables possibly one.  The two activities are the
projections on `G` of the speech acts of the correct runs `r` over `P` and `r'` over `P'`, and are
finite (`hfin`, `hfin'`).  `hpw` and `hqw` are that each of `p` and `q` is a person or a ward with
a guardian that is a person at the end of its activity, by decision 56.  `J` is an interleaving of
the two activities, and `u` is an activity under `G` over `P ∪ P'` with `J.seq` as a prefix, in
which `p` and `q` interact.  The Lean statement assumes `Setting W 𝒢`: the canonical texts of the
contracts of `𝒢` are the values of the type contract. -/
theorem wards {G : Contract TS} (hG : G ∈ 𝒢) {kn wd gd hg : Pred} {K : Contract TS} (hK : K ∈ 𝒢)
    (hKG : K = G ∨ K.text ∈ G.supers) {na : NamedImp TS} (hna : na ∈ K.imps)
    {oa ow oww : List (Var × Var)}
    (hnae : na.imp = acquaint TS kn oa) {nw : NamedImp TS} (hnw : nw ∈ G.imps)
    (hnwe : nw.imp = wardAcquaint TS kn wd gd hg ow) {nww : NamedImp TS} (hnww : nww ∈ G.imps)
    (hnwwe : nww.imp = wardsAcquaint TS kn wd gd hg oww) {r : Run W 𝒢 P} {r' : Run W 𝒢 P'}
    (hr : r.Correct) (hr' : r'.Correct) (hfin : SeqFinite (projection W 𝒢 G r.speechActs))
    (hfin' : SeqFinite (projection W 𝒢 G r'.speechActs)) {p q : Ag}
    (hp : Participant W G (projection W 𝒢 G r.speechActs) p)
    (hq : Participant W G (projection W 𝒢 G r'.speechActs) q)
    (hpw : W.person p ∨ WardAtEnd r G wd gd hg p) (hqw : W.person q ∨ WardAtEnd r' G wd gd hg q)
    (J : SeqInterleaving (projection W 𝒢 G r.speechActs) (projection W 𝒢 G r'.speechActs)) :
    ∃ u, IsActivity W 𝒢 G (P ∪ P') u ∧ SeqPrefix J.seq u ∧ Interact W 𝒢 G u p q := by
  have hsg : G.SyntacticallyGrassroots 𝒢 :=
    ⟨K, hK, hKG, na, hna, by rw [hnae]; exact ⟨_, _, acquaint_introductory kn oa⟩⟩
  have hpP : p ∈ P := hp.mem rfl
  have hqP' : q ∈ P' := hq.mem rfl
  have hpq : p ≠ q := by
    rintro rfl
    exact hdisj p hpP hqP'
  have hPred : ∀ l ∈ (wardAcquaint TS kn wd gd hg ow).body,
      G.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake := by
    rw [← hnwe]; exact ((hS.wf.wf G hG).c1.1 nw hnw).2
  have hwdP := hPred (nAtom wd "Wendy") (by simp [wardAcquaint, knImp])
  have hgdP := hPred (aAtom gd "Alice" "Wendy") (by simp [wardAcquaint, knImp])
  have hhgP := hPred (aAtom hg "Wendy" "Alice") (by simp [wardAcquaint, knImp])
  -- what a ward and its guardian have at the end of the interleaving
  have ward : ∀ {Q : Set Ag} {r0 : Run W 𝒢 Q} {c : Config Ag},
      (∃ n, (∀ m, n ≤ m → ¬ Kept (actSel W 𝒢 G) r0.label m) ∧ ∀ x ∈ Q, c x = (r0.state n).conf x) →
      (∀ x, IsLocalState (sig 𝒢) (c x)) → (∀ x ∈ Q, ∀ y, Records (c x) y → y ∈ Q) →
      ∀ {x : Ag}, WardAtEnd r0 G wd gd hg x → x ∈ Q → ∃ g, W.person g ∧ g ∈ Q ∧ x ≠ g ∧
        WardOf c wd gd hg x g ∧ (sig 𝒢).primitive wd ∧ (sig 𝒢).primitive gd ∧
          (sig 𝒢).primitive hg := by
    rintro Q r0 c ⟨n1, h1, hc⟩ hl hrec x ⟨npx, g, pg, n0, h0, hA⟩ hx
    have a1 : (⟨wd, []⟩ : GAtom Ag) ∈ c x := by
      rw [hc x hx]; exact r0.mem_of_end hS h0 h1 hwdP hA.ward
    have a2 : (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ c x := by
      rw [hc x hx]; exact r0.mem_of_end hS h0 h1 hhgP hA.has
    have hgQ : g ∈ Q := hrec x hx g ⟨_, a2, _, List.mem_singleton_self _, Tm.occurs_leaf.2 rfl⟩
    have a3 : (⟨gd, [Tm.leaf x]⟩ : GAtom Ag) ∈ c g := by
      rw [hc g hgQ]; exact r0.mem_of_end hS h0 h1 hgdP hA.guardian
    exact ⟨g, pg, hgQ, fun h => npx (h ▸ pg), ⟨a1, a3, a2⟩, (hl x).primitive _ a1,
      (hl g).primitive _ a3, (hl x).primitive _ a2⟩
  have hupL : ∀ {c : Config Ag}, EndFacts G r r' c → Undertaken c p G.text := by
    intro c hf
    obtain ⟨n1, h1, hc⟩ := hf.left
    rw [Undertaken, hc p hpP]
    exact r.undertaken_of_participant hS h1 hp
  have hupR : ∀ {c : Config Ag}, EndFacts G r r' c → Undertaken c q G.text := by
    intro c hf
    obtain ⟨n1, h1, hc⟩ := hf.right
    rw [Undertaken, hc q hqP']
    exact r'.undertaken_of_participant hS h1 hq
  rcases hpw with pp | hpw
  · rcases hqw with pq | hqw
    · -- "If `p` and `q` are persons, the claim holds by Corollary (Grassroots contracts)."
      exact activity_meet hS.wf hdisj hG hsg ⟨r, hr, rfl⟩ ⟨r', hr', rfl⟩ hfin hfin' hp hq pp pq J
    · -- `q` is such a ward and `p` a person
      refine meet_of_key hS hdisj hr hr' hfin hfin' J ?_
      intro s hf
      obtain ⟨g', pg', hg'P, hqg, hA, hprim⟩ := ward hf.right hf.local_ hf.recs' hqw hqP'
      obtain ⟨s', a, h1, h2, h3, h4, h5, h6⟩ := ward_person_key hS hG hK hKG hna hnae hnw hnwe
        hprim s (V := P ∪ P') (x := q) (g := g') (y := p) (Or.inr hqP') (Or.inr hg'P) (Or.inl hpP)
        pg' pp hqg hpq.symm (fun h => hdisj p hpP (h ▸ hg'P)) hA (hupR hf)
      exact ⟨s', a, h1, h2, h3, h5, h4, fun _ => h6, fun pq => absurd pq hqw.1⟩
  · rcases hqw with pq | hqw
    · -- "Let `p` be such a ward and `q` a person"
      refine meet_of_key hS hdisj hr hr' hfin hfin' J ?_
      intro s hf
      obtain ⟨g, pg, hgP', hpg, hA, hprim⟩ := ward hf.left hf.local_ hf.recs hpw hpP
      obtain ⟨s', a, h1, h2, h3, h4, h5, h6⟩ := ward_person_key hS hG hK hKG hna hnae hnw hnwe
        hprim s (V := P ∪ P') (x := p) (g := g) (y := q) (Or.inl hpP) (Or.inl hgP') (Or.inr hqP')
        pg pq hpg hpq (fun h => hdisj g hgP' (h ▸ hqP')) hA (hupL hf)
      exact ⟨s', a, h1, h2, h3, h4, h5, fun pp => absurd pp hpw.1, fun _ => h6⟩
    · -- "If `q` is such a ward, let `g` be a guardian of `p` and `g'` a guardian of `q`"
      refine meet_of_key hS hdisj hr hr' hfin hfin' J ?_
      intro s hf
      obtain ⟨g, pg, hgP', hpg, hA, hprim⟩ := ward hf.left hf.local_ hf.recs hpw hpP
      obtain ⟨g', pg', hg'P, hqg, hA', -⟩ := ward hf.right hf.local_ hf.recs' hqw hqP'
      obtain ⟨s', a, h1, h2, h3, h4, h5⟩ := wards_key hS hG hK hKG hna hnae hnw hnwe hprim hnww hnwwe
        s (V := P ∪ P') (x := p) (y := q) (g := g) (g' := g') (Or.inl hpP) (Or.inr hqP')
        (Or.inl hgP') (Or.inr hg'P) pg pg' hpq hpg (fun h => hdisj p hpP (h ▸ hg'P))
        (fun h => hdisj g hgP' (h ▸ hqP')) hqg (fun h => hdisj g hgP' (h ▸ hg'P)) hA hA'
        (hupL hf) (hupR hf)
      exact ⟨s', a, h1, h2, h3, h4, h5, fun pp => absurd pp hpw.1, fun pq => absurd pq hqw.1⟩

end

end Grassroots.Calculus
