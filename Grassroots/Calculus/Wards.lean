/-
Grassroots Contracts Calculus, Section 5, Proposition (Wards).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5,
sections/01b-contract-object.tex and sections/01d-grassroots.tex.
-/
import Grassroots.Calculus.Projections

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)}
  {P P' : Set Ag}

/-! ## The three implications -/

section Implications
variable (TS)

/-- The head atom `x:φ(y)`. -/
def hAtom (φ : Pred) (x y : Var) : HLit := ⟨false, x, ⟨φ, [Tm.leaf y]⟩⟩

/-- The body atom `x:φ(y)`. -/
def bAtom (φ : Pred) (x y : Var) : BLit := ⟨false, x, ⟨φ, [Tm.leaf (some y)]⟩⟩

/-- "Acquaint of Acquaintance:1 is the implication
`Alice:knows(Bob), Bob:knows(Alice) ← Alice:person, Bob:person` guarded by `Alice, Bob`."
Difference: representation.  Decision 55. -/
def acquaint (kn : Pred) : Imp TS where
  head := [hAtom kn "Alice" "Bob", hAtom kn "Bob" "Alice"]
  body := [Imp.personLit "Alice", Imp.personLit "Bob"]
  guards := ["Alice", "Bob"]
  ty := fun _ => TS.agent

/-- "Ward acquaint of Guardians:3 is the implication
`Wendy:knows(Bob), Bob:knows(Wendy) ← Wendy:has_guardian(Alice), Alice:person, Bob:person`
guarded by `Alice, Bob`."
Difference: representation.  Decision 55. -/
def wardAcquaint (kn hg : Pred) : Imp TS where
  head := [hAtom kn "Wendy" "Bob", hAtom kn "Bob" "Wendy"]
  body := [bAtom hg "Wendy" "Alice", Imp.personLit "Alice", Imp.personLit "Bob"]
  guards := ["Alice", "Bob"]
  ty := fun _ => TS.agent

/-- "Wards acquaint of Guardians:4 is the implication
`Wendy:knows(Will), Will:knows(Wendy) ← Wendy:has_guardian(Alice), Will:has_guardian(Bob),
Alice:person, Bob:person, Alice:knows(Bob), Bob:knows(Alice)` guarded by `Alice, Bob`."
Difference: representation.  Decision 55. -/
def wardsAcquaint (kn hg : Pred) : Imp TS where
  head := [hAtom kn "Wendy" "Will", hAtom kn "Will" "Wendy"]
  body := [bAtom hg "Wendy" "Alice", bAtom hg "Will" "Bob", Imp.personLit "Alice",
    Imp.personLit "Bob", bAtom kn "Alice" "Bob", bAtom kn "Bob" "Alice"]
  guards := ["Alice", "Bob"]
  ty := fun _ => TS.agent

variable {TS}

theorem acquaint_introductory (kn : Pred) : (acquaint TS kn).IntroductoryAt "Alice" "Bob" := by
  refine ⟨by decide, ?_, by simp [acquaint], by simp [acquaint], ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [Imp.agents, acquaint, hAtom, Imp.personLit, Set.mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (⟨l, rfl | rfl, rfl⟩ | ⟨l, rfl | rfl, rfl⟩) <;> simp
    · rintro (rfl | rfl)
      · exact Or.inl ⟨_, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨_, Or.inr rfl, rfl⟩
  · intro l
    simp [acquaint]
  · intro l hl
    simp only [acquaint, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> rfl
  · intro l hl hx
    simp only [acquaint, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, List.mem_singleton_self _, by simp⟩
    · simp [hAtom] at hx
  · intro l hl hy
    simp only [acquaint, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp [hAtom] at hy
    · exact ⟨_, List.mem_singleton_self _, by simp⟩

/-- An implication that creates no agent is its implication in `𝒢`. -/
theorem Contract.withUndertakings_of_not_creates (G : Contract TS) {C : Imp TS}
    (h : ∀ x, ¬ C.Creates x) : G.withUndertakings C = C := by
  have hc : C.createdList = [] := by
    simp [Imp.createdList, h]
  cases C
  simp only [Contract.withUndertakings, hc, List.flatMap_nil, List.append_nil]

end Implications

/-! ## The act of Ward acquaint -/

section WardAct

/-- The values: `p` for `Wendy`, `g` for `Alice` and `q` for `Bob`. -/
def wardVal (p g q : Ag) : Var → Tm Ag := fun v =>
  if v = "Wendy" then Tm.leaf p else if v = "Alice" then Tm.leaf g else Tm.leaf q

/-- "The ground instance of Ward acquaint with `p` for `Wendy`, a guardian of `p` that is a person
for `Alice` and `q` for `Bob`", taken with `G`. -/
def wardAct (G : Contract TS) (kn hg : Pred) (p g q : Ag) : Act TS Ag :=
  ⟨G, wardAcquaint TS kn hg, wardVal p g q⟩

variable {G : Contract TS} {kn hg : Pred} {p g q : Ag}

theorem wardAct_head :
    (wardAct G kn hg p g q).head W =
      [⟨false, p, ⟨kn, [Tm.leaf q]⟩⟩, ⟨false, q, ⟨kn, [Tm.leaf p]⟩⟩] := by
  simp [wardAct, Act.head, Act.headLit, wardAcquaint, hAtom, wardVal]

theorem wardAct_body :
    (wardAct G kn hg p g q).body W =
      [⟨false, p, ⟨hg, [Tm.map some (Tm.leaf g)]⟩⟩, ⟨false, g, ⟨Pred.person, []⟩⟩,
        ⟨false, q, ⟨Pred.person, []⟩⟩] := by
  simp [wardAct, Act.body, Act.bodyLit, wardAcquaint, bAtom, wardVal, Imp.personLit, bodyVal]

theorem wardAcquaint_agents {x : Var} :
    x ∈ (wardAcquaint TS kn hg).agents ↔ x = "Wendy" ∨ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.agents, wardAcquaint, hAtom, bAtom, Imp.personLit, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨l, rfl | rfl, rfl⟩ | ⟨l, rfl | rfl | rfl, rfl⟩) <;> simp
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨_, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact Or.inl ⟨_, Or.inr rfl, rfl⟩

theorem wardAcquaint_vars {x : Var} (hx : x ∈ (wardAcquaint TS kn hg).vars) :
    x = "Wendy" ∨ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.vars, Imp.headVars, Imp.bodyVars, wardAcquaint, hAtom, bAtom, Imp.personLit,
    Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (⟨l, rfl | rfl, h⟩ | ⟨l, rfl | rfl | rfl, h⟩) | h
  all_goals (try simp at h)
  all_goals (rcases h with rfl | rfl <;> simp)

theorem wardAcquaint_not_creates (x : Var) : ¬ (wardAcquaint TS kn hg).Creates x := by
  rintro ⟨-, hag, hng, hnb⟩
  rcases wardAcquaint_agents.1 hag with rfl | rfl | rfl
  · exact hnb ⟨bAtom hg "Wendy" "Alice", by simp [wardAcquaint], Or.inl rfl⟩
  · exact hng (by simp [wardAcquaint])
  · exact hng (by simp [wardAcquaint])

theorem wardAct_participants {x : Ag} :
    x ∈ (wardAct G kn hg p g q).participants W ↔ x = p ∨ x = g ∨ x = q := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases wardAcquaint_agents.1 hv with rfl | rfl | rfl <;> simp [wardAct, wardVal]
  · rintro (rfl | rfl | rfl)
    · exact ⟨"Wendy", wardAcquaint_agents.2 (Or.inl rfl), by simp [wardAct, wardVal]⟩
    · exact ⟨"Alice", wardAcquaint_agents.2 (Or.inr (Or.inl rfl)), by simp [wardAct, wardVal]⟩
    · exact ⟨"Bob", wardAcquaint_agents.2 (Or.inr (Or.inr rfl)), by simp [wardAct, wardVal]⟩

theorem wardAct_guards {x : Ag} :
    x ∈ (wardAct G kn hg p g q).guards W ↔ x = g ∨ x = q := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [wardAct, wardAcquaint, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [wardAct, wardVal]
  · rintro (rfl | rfl)
    · exact ⟨"Alice", by simp [wardAct, wardAcquaint], by simp [wardAct, wardVal]⟩
    · exact ⟨"Bob", by simp [wardAct, wardAcquaint], by simp [wardAct, wardVal]⟩

/-- The ground instance is proper, so it is an act of `G`. -/
theorem wardAct_isAct (hG : G ∈ 𝒢) {n : NamedImp TS} (hn : n ∈ G.imps)
    (he : n.imp = wardAcquaint TS kn hg) (h1 : p ≠ g) (h2 : p ≠ q) (h3 : g ≠ q) :
    (wardAct G kn hg p g q).IsAct W 𝒢 := by
  refine ⟨hG, Or.inr ⟨n, hn, ?_⟩, ?_, ?_⟩
  · show wardAcquaint TS kn hg = G.withUndertakings n.imp
    rw [he, Contract.withUndertakings_of_not_creates G wardAcquaint_not_creates]
  · intro x
    show W.hasType (wardVal p g q x) TS.agent
    unfold wardVal
    split_ifs <;> exact (W.over_iff _ TS.agent_over _).2 ⟨_, rfl⟩
  · intro x hx y hy _ _ hne
    rcases wardAcquaint_vars hx with rfl | rfl | rfl <;>
      rcases wardAcquaint_vars hy with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | simp [wardAct, wardVal, h1, h2, h3, h1.symm, h2.symm, h3.symm]

theorem wardAct_over {V : Set Ag} (hp : p ∈ V) (hg' : g ∈ V) (hq : q ∈ V) :
    ((wardAct G kn hg p g q).volition W).Over V := by
  constructor
  · intro x hx
    rcases wardAct_participants.1 hx with rfl | rfl | rfl <;> assumption
  · intro l hl t ht y hy
    have hl' : l ∈ (wardAct G kn hg p g q).head W := hl
    rw [wardAct_head] at hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · simp only [List.mem_singleton] at ht
      subst ht
      rw [Tm.occurs_leaf.1 hy]; exact hq
    · simp only [List.mem_singleton] at ht
      subst ht
      rw [Tm.occurs_leaf.1 hy]; exact hp

/-- The truth of `person` at a person. -/
theorem trueAt_person {c : Config Ag} {x : Ag} (hx : W.person x) :
    TrueAt W (sig 𝒢) c x ⟨Pred.person, []⟩ :=
  Or.inl ⟨Or.inl rfl, ⟨Pred.person, []⟩, Or.inr (Or.inr ⟨hx, rfl, rfl⟩), rfl, List.Forall₂.nil⟩

/-- The truth of a primitive atom `φ(y)` of the local state. -/
theorem trueAt_atom {c : Config Ag} {x y : Ag} {φ : Pred} (hφ : (sig 𝒢).primitive φ)
    (h : (⟨φ, [Tm.leaf y]⟩ : GAtom Ag) ∈ c x) :
    TrueAt W (sig 𝒢) c x ⟨φ, [Tm.map some (Tm.leaf y)]⟩ :=
  Or.inl ⟨hφ, _, Or.inl h, rfl, List.Forall₂.cons (Tm.isInstance_map_some _) List.Forall₂.nil⟩

/-- "Its body holds, each literal of its head changes the configuration, and it is guarded by the
guardian and `q`." -/
theorem wardAct_ready {c : Config Ag} (hgP : (sig 𝒢).primitive hg) (hknU : kn ≠ Pred.undertake)
    (pg : W.person g) (pq : W.person q) (hA : (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ c p)
    (hup : Undertaken c p G.text) (hug : Undertaken c g G.text) (huq : Undertaken c q G.text)
    (hrp : ¬ Records (c p) q) (hrq : ¬ Records (c q) p) :
    Ready W 𝒢 c (wardAct G kn hg p g q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [wardAct_body] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨fun _ => trueAt_atom hgP hA, fun h => by cases h⟩
    · exact ⟨fun _ => trueAt_person pg, fun h => by cases h⟩
    · exact ⟨fun _ => trueAt_person pq, fun h => by cases h⟩
  · intro l hl
    rw [wardAct_head] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨fun _ hm => hrp ⟨_, hm, _, List.mem_singleton_self _, Tm.occurs_leaf.2 rfl⟩,
        fun h => by cases h⟩
    · exact ⟨fun _ hm => hrq ⟨_, hm, _, List.mem_singleton_self _, Tm.occurs_leaf.2 rfl⟩,
        fun h => by cases h⟩
  · intro x hx
    rcases wardAct_participants.1 hx with rfl | rfl | rfl
    · exact Or.inl hup
    · exact Or.inl hug
    · exact Or.inl huq
  · rintro x ⟨v, hv, -⟩
    exact absurd hv (wardAcquaint_not_creates v)
  · intro x T hu
    exfalso
    have hu' : (⟨false, x, undertakeAtom T⟩ : GLit Ag) ∈ (wardAct G kn hg p g q).head W := hu
    rw [wardAct_head] at hu'
    simp only [List.mem_cons, List.not_mem_nil, or_false, undertakeAtom, Lit.mk.injEq,
      Atom.mk.injEq] at hu'
    rcases hu' with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> exact hknU h.symm

end WardAct

/-! ## The act of Wards acquaint -/

section WardsAct

/-- The values: `p` for `Wendy`, `q` for `Will`, `g` for `Alice` and `g'` for `Bob`. -/
def wardsVal (p q g g' : Ag) : Var → Tm Ag := fun v =>
  if v = "Wendy" then Tm.leaf p else if v = "Will" then Tm.leaf q
  else if v = "Alice" then Tm.leaf g else Tm.leaf g'

/-- "Wards acquaint with `p` for `Wendy`, `q` for `Will`, `g` for `Alice` and `g'` for `Bob`", taken with
`G`. -/
def wardsAct (G : Contract TS) (kn hg : Pred) (p q g g' : Ag) : Act TS Ag :=
  ⟨G, wardsAcquaint TS kn hg, wardsVal p q g g'⟩

variable {G : Contract TS} {kn hg : Pred} {p q g g' : Ag}

theorem wardsAct_head :
    (wardsAct G kn hg p q g g').head W =
      [⟨false, p, ⟨kn, [Tm.leaf q]⟩⟩, ⟨false, q, ⟨kn, [Tm.leaf p]⟩⟩] := by
  simp [wardsAct, Act.head, Act.headLit, wardsAcquaint, hAtom, wardsVal]

theorem wardsAct_body :
    (wardsAct G kn hg p q g g').body W =
      [⟨false, p, ⟨hg, [Tm.map some (Tm.leaf g)]⟩⟩, ⟨false, q, ⟨hg, [Tm.map some (Tm.leaf g')]⟩⟩,
        ⟨false, g, ⟨Pred.person, []⟩⟩, ⟨false, g', ⟨Pred.person, []⟩⟩,
        ⟨false, g, ⟨kn, [Tm.map some (Tm.leaf g')]⟩⟩,
        ⟨false, g', ⟨kn, [Tm.map some (Tm.leaf g)]⟩⟩] := by
  simp [wardsAct, Act.body, Act.bodyLit, wardsAcquaint, bAtom, wardsVal, Imp.personLit, bodyVal]

theorem wardsAcquaint_agents {x : Var} :
    x ∈ (wardsAcquaint TS kn hg).agents ↔
      x = "Wendy" ∨ x = "Will" ∨ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.agents, wardsAcquaint, hAtom, bAtom, Imp.personLit, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨l, rfl | rfl, rfl⟩ | ⟨l, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩) <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨_, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨_, Or.inr rfl, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩

theorem wardsAcquaint_vars {x : Var} (hx : x ∈ (wardsAcquaint TS kn hg).vars) :
    x = "Wendy" ∨ x = "Will" ∨ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.vars, Imp.headVars, Imp.bodyVars, wardsAcquaint, hAtom, bAtom, Imp.personLit,
    Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (⟨l, rfl | rfl, h⟩ | ⟨l, rfl | rfl | rfl | rfl | rfl | rfl, h⟩) | h
  all_goals (try simp at h)
  all_goals (rcases h with rfl | rfl <;> simp)

theorem wardsAcquaint_not_creates (x : Var) : ¬ (wardsAcquaint TS kn hg).Creates x := by
  rintro ⟨-, hag, hng, hnb⟩
  rcases wardsAcquaint_agents.1 hag with rfl | rfl | rfl | rfl
  · exact hnb ⟨bAtom hg "Wendy" "Alice", by simp [wardsAcquaint], Or.inl rfl⟩
  · exact hnb ⟨bAtom hg "Will" "Bob", by simp [wardsAcquaint], Or.inl rfl⟩
  · exact hng (by simp [wardsAcquaint])
  · exact hng (by simp [wardsAcquaint])

theorem wardsAct_participants {x : Ag} :
    x ∈ (wardsAct G kn hg p q g g').participants W ↔ x = p ∨ x = q ∨ x = g ∨ x = g' := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases wardsAcquaint_agents.1 hv with rfl | rfl | rfl | rfl <;> simp [wardsAct, wardsVal]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨"Wendy", wardsAcquaint_agents.2 (Or.inl rfl), by simp [wardsAct, wardsVal]⟩
    · exact ⟨"Will", wardsAcquaint_agents.2 (Or.inr (Or.inl rfl)), by simp [wardsAct, wardsVal]⟩
    · exact ⟨"Alice", wardsAcquaint_agents.2 (Or.inr (Or.inr (Or.inl rfl))),
        by simp [wardsAct, wardsVal]⟩
    · exact ⟨"Bob", wardsAcquaint_agents.2 (Or.inr (Or.inr (Or.inr rfl))),
        by simp [wardsAct, wardsVal]⟩

theorem wardsAct_guards {x : Ag} :
    x ∈ (wardsAct G kn hg p q g g').guards W ↔ x = g ∨ x = g' := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [wardsAct, wardsAcquaint, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [wardsAct, wardsVal]
  · rintro (rfl | rfl)
    · exact ⟨"Alice", by simp [wardsAct, wardsAcquaint], by simp [wardsAct, wardsVal]⟩
    · exact ⟨"Bob", by simp [wardsAct, wardsAcquaint], by simp [wardsAct, wardsVal]⟩

theorem wardsAct_isAct (hG : G ∈ 𝒢) {n : NamedImp TS} (hn : n ∈ G.imps)
    (he : n.imp = wardsAcquaint TS kn hg) (h1 : p ≠ q) (h2 : p ≠ g) (h3 : p ≠ g') (h4 : q ≠ g)
    (h5 : q ≠ g') (h6 : g ≠ g') : (wardsAct G kn hg p q g g').IsAct W 𝒢 := by
  refine ⟨hG, Or.inr ⟨n, hn, ?_⟩, ?_, ?_⟩
  · show wardsAcquaint TS kn hg = G.withUndertakings n.imp
    rw [he, Contract.withUndertakings_of_not_creates G wardsAcquaint_not_creates]
  · intro x
    show W.hasType (wardsVal p q g g' x) TS.agent
    unfold wardsVal
    split_ifs <;> exact (W.over_iff _ TS.agent_over _).2 ⟨_, rfl⟩
  · intro x hx y hy _ _ hne
    rcases wardsAcquaint_vars hx with rfl | rfl | rfl | rfl <;>
      rcases wardsAcquaint_vars hy with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | simp [wardsAct, wardsVal, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm,
            h5.symm, h6.symm]

theorem wardsAct_over {V : Set Ag} (hp : p ∈ V) (hq : q ∈ V) (hgV : g ∈ V) (hgV' : g' ∈ V) :
    ((wardsAct G kn hg p q g g').volition W).Over V := by
  constructor
  · intro x hx
    rcases wardsAct_participants.1 hx with rfl | rfl | rfl | rfl <;> assumption
  · intro l hl t ht y hy
    have hl' : l ∈ (wardsAct G kn hg p q g g').head W := hl
    rw [wardsAct_head] at hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · simp only [List.mem_singleton] at ht
      subst ht
      rw [Tm.occurs_leaf.1 hy]; exact hq
    · simp only [List.mem_singleton] at ht
      subst ht
      rw [Tm.occurs_leaf.1 hy]; exact hp

/-- "Its body holds and each literal of its head changes the configuration." -/
theorem wardsAct_ready {c : Config Ag} (hgP : (sig 𝒢).primitive hg)
    (hknP : (sig 𝒢).primitive kn) (hknU : kn ≠ Pred.undertake)
    (pg : W.person g) (pg' : W.person g') (hA : (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ c p)
    (hA' : (⟨hg, [Tm.leaf g']⟩ : GAtom Ag) ∈ c q)
    (hk : (⟨kn, [Tm.leaf g']⟩ : GAtom Ag) ∈ c g) (hk' : (⟨kn, [Tm.leaf g]⟩ : GAtom Ag) ∈ c g')
    (hup : Undertaken c p G.text) (huq : Undertaken c q G.text) (hug : Undertaken c g G.text)
    (hug' : Undertaken c g' G.text) (hrp : ¬ Records (c p) q) (hrq : ¬ Records (c q) p) :
    Ready W 𝒢 c (wardsAct G kn hg p q g g') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [wardsAct_body] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ => trueAt_atom hgP hA, fun h => by cases h⟩
    · exact ⟨fun _ => trueAt_atom hgP hA', fun h => by cases h⟩
    · exact ⟨fun _ => trueAt_person pg, fun h => by cases h⟩
    · exact ⟨fun _ => trueAt_person pg', fun h => by cases h⟩
    · exact ⟨fun _ => trueAt_atom hknP hk, fun h => by cases h⟩
    · exact ⟨fun _ => trueAt_atom hknP hk', fun h => by cases h⟩
  · intro l hl
    rw [wardsAct_head] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨fun _ hm => hrp ⟨_, hm, _, List.mem_singleton_self _, Tm.occurs_leaf.2 rfl⟩,
        fun h => by cases h⟩
    · exact ⟨fun _ hm => hrq ⟨_, hm, _, List.mem_singleton_self _, Tm.occurs_leaf.2 rfl⟩,
        fun h => by cases h⟩
  · intro x hx
    rcases wardsAct_participants.1 hx with rfl | rfl | rfl | rfl
    · exact Or.inl hup
    · exact Or.inl huq
    · exact Or.inl hug
    · exact Or.inl hug'
  · rintro x ⟨v, hv, -⟩
    exact absurd hv (wardsAcquaint_not_creates v)
  · intro x T hu
    exfalso
    have hu' : (⟨false, x, undertakeAtom T⟩ : GLit Ag) ∈ (wardsAct G kn hg p q g g').head W := hu
    rw [wardsAct_head] at hu'
    simp only [List.mem_cons, List.not_mem_nil, or_false, undertakeAtom, Lit.mk.injEq,
      Atom.mk.injEq] at hu'
    rcases hu' with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> exact hknU h.symm

end WardsAct

/-! ## Runs -/

/-- A finite run, further transitions and an act that may then be taken: the run is a prefix of a
correct run that takes the act.  "By Lemma (Extension) the extended run is a prefix of a correct
run." -/
theorem exists_correct_taking {V : Set Ag} (r : Run W 𝒢 V) {L : ℕ} (hend : r.label L = none)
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
  obtain ⟨r3, ⟨N, hN, hlab3, hst3⟩, hcorr⟩ := extension r2 hfin2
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
        refine Or.inl ⟨ih, fun hlit => ?_⟩
        have := (Act.head_undertake hS hmt.isAct hlit rfl).1
        cases this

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
    exact Or.inr hu

end

/-! ## The acts by which a ward meets -/

section Keys
variable (hS : Setting W 𝒢) {G : Contract TS} (hG : G ∈ 𝒢) {kn hg : Pred}
  (hgP : (sig 𝒢).primitive hg) (hknU : kn ≠ Pred.undertake)
include hS hG hgP hknU

/-- "Take the ground instance of Ward acquaint with `p` for `Wendy`, a guardian of `p` that is a
person for `Alice` and `q` for `Bob`.  Its body holds, each literal of its head changes the
configuration, and it is guarded by the guardian and `q`.  The proof of item 2 applies from
here." -/
theorem ward_person_key {nw : NamedImp TS} (hnw : nw ∈ G.imps)
    (hnwe : nw.imp = wardAcquaint TS kn hg) {V : Set Ag} (s : State Ag) {x g y : Ag}
    (hxV : x ∈ V) (hgV : g ∈ V) (hyV : y ∈ V) (pg : W.person g) (py : W.person y)
    (h1 : x ≠ g) (h2 : x ≠ y) (h3 : g ≠ y) (hA : (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ s.conf x)
    (hux : Undertaken s.conf x G.text) (hrx : ¬ Records (s.conf x) y)
    (hry : ¬ Records (s.conf y) x) :
    ∃ s' a, Reach W 𝒢 V s s' ∧ MayBeTaken W 𝒢 V s' a ∧ a.contract = G ∧
      x ∈ a.participants W ∧ y ∈ a.participants W ∧ y ∈ a.guards W := by
  obtain ⟨s1, hr1, hg1, hu1, -⟩ := reach_undertake_all hS.wf hgV pg _ G hG rfl s
  obtain ⟨s2, hr2, hg2, hu2, -⟩ := reach_undertake_all hS.wf hyV py _ G hG rfl s1
  have hg12 := hg1.trans hg2
  have hact : (wardAct G kn hg x g y).IsAct W 𝒢 := wardAct_isAct hG hnw hnwe h1 h2 h3
  have hvol : IsVolition W 𝒢 ((wardAct G kn hg x g y).volition W) := ⟨_, hact, rfl⟩
  have hover := wardAct_over (W := W) (G := G) (kn := kn) (hg := hg) hxV hgV hyV
  obtain ⟨s3, hr3, hc3, hw3, -⟩ :=
    reach_will s2 hvol hover (wardAct_participants.2 (Or.inr (Or.inl rfl))) pg
  obtain ⟨s4, hr4, hc4, hw4, hsub4⟩ :=
    reach_will s3 hvol hover (wardAct_participants.2 (Or.inr (Or.inr rfl))) py
  have hconf : s4.conf = s2.conf := hc4.trans hc3
  refine ⟨s4, wardAct G kn hg x g y, ((hr1.trans hr2).trans hr3).trans hr4, ⟨hact, ?_, ?_, ?_⟩,
    rfl, wardAct_participants.2 (Or.inl rfl), wardAct_participants.2 (Or.inr (Or.inr rfl)),
    wardAct_guards.2 (Or.inr rfl)⟩
  · intro z hz
    rcases wardAct_participants.1 hz with rfl | rfl | rfl <;> assumption
  · rw [hconf]
    exact wardAct_ready hgP hknU pg py ((hg12 x).1 hA) (hg12.undertaken hux)
      (hg2.undertaken hu1) hu2 (fun h => hrx (hg12.records h)) (fun h => hry (hg12.records h))
  · intro z hz
    rcases wardAct_guards.1 hz with rfl | rfl
    · exact hsub4 hw3
    · exact hw4

/-- "Extend `r` as in the proof of item 2 by Acquaint of `g` and `g'`, then by a Will for each of
`g` and `g'` of the volition of Wards acquaint with `p` for `Wendy`, `q` for `Will`, `g` for `Alice` and
`g'` for `Bob`, and then by that act.  Its body holds and each literal of its head changes the
configuration, since Acquaint changes no local state of `p` or `q`." -/
theorem wards_key {K : Contract TS} (hK : K ∈ 𝒢) (hKG : K = G ∨ K.text ∈ G.supers)
    {na : NamedImp TS} (hna : na ∈ K.imps) (hnae : na.imp = acquaint TS kn)
    {nww : NamedImp TS} (hnww : nww ∈ G.imps) (hnwwe : nww.imp = wardsAcquaint TS kn hg)
    {V : Set Ag} (s : State Ag) {x y g g' : Ag} (hxV : x ∈ V) (hyV : y ∈ V) (hgV : g ∈ V)
    (hgV' : g' ∈ V) (pg : W.person g) (pg' : W.person g') (h1 : x ≠ y) (h2 : x ≠ g)
    (h3 : x ≠ g') (h4 : y ≠ g) (h5 : y ≠ g') (h6 : g ≠ g')
    (hA : (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ s.conf x)
    (hA' : (⟨hg, [Tm.leaf g']⟩ : GAtom Ag) ∈ s.conf y)
    (hux : Undertaken s.conf x G.text) (huy : Undertaken s.conf y G.text)
    (hrx : ¬ Records (s.conf x) y) (hry : ¬ Records (s.conf y) x)
    (hrg : ¬ Records (s.conf g) g') (hrg' : ¬ Records (s.conf g') g) :
    ∃ s' a, Reach W 𝒢 V s s' ∧ MayBeTaken W 𝒢 V s' a ∧ a.contract = G ∧
      x ∈ a.participants W ∧ y ∈ a.participants W := by
  have hI : na.imp.IntroductoryAt "Alice" "Bob" := hnae ▸ acquaint_introductory kn
  have hknP : (sig 𝒢).primitive kn := by
    have := ((hS.wf.wf K hK).imps na hna).w1.1 (hAtom kn "Alice" "Bob")
      (by rw [hnae]; simp [acquaint])
    exact this
  obtain ⟨hiact, hiparts, higp, higq, hiover, hiready⟩ :=
    introAct_facts (W := W) hS.wf hK hna hI h6
  -- the guardians undertake `G` and its supercontracts
  obtain ⟨s1, hr1, hg1, hu1, hu1'⟩ := reach_undertake_all hS.wf hgV pg _ G hG rfl s
  obtain ⟨s2, hr2, hg2, hu2, hu2'⟩ := reach_undertake_all hS.wf hgV' pg' _ G hG rfl s1
  have hg12 := hg1.trans hg2
  have hugK : Undertaken s2.conf g K.text := by
    rcases hKG with rfl | h
    · exact hg2.undertaken hu1
    · exact hg2.undertaken (hu1' _ h)
  have hugK' : Undertaken s2.conf g' K.text := by
    rcases hKG with rfl | h
    · exact hu2
    · exact hu2' _ h
  -- Acquaint of `g` and `g'`
  set ia := introAct W K na.imp "Alice" "Bob" g g' with hia
  have hivol : IsVolition W 𝒢 (ia.volition W) := ⟨_, hiact, rfl⟩
  obtain ⟨s3, hr3, hc3, hw3, -⟩ :=
    reach_will s2 hivol (hiover V hgV hgV') ((hiparts g).2 (Or.inl rfl)) pg
  obtain ⟨s4, hr4, hc4, hw4, hsub4⟩ :=
    reach_will s3 hivol (hiover V hgV hgV') ((hiparts g').2 (Or.inr rfl)) pg'
  have hconf4 : s4.conf = s2.conf := hc4.trans hc3
  have him : MayBeTaken W 𝒢 V s4 ia := by
    refine ⟨hiact, ?_, ?_, ?_⟩
    · intro z hz
      rcases (hiparts z).1 hz with rfl | rfl <;> assumption
    · rw [hconf4]
      exact hiready s2.conf pg pg' hugK hugK' (fun h => hrg (hg12.records h))
        (fun h => hrg' (hg12.records h))
    · intro z hz
      have hz' := Act.guards_subset (W := W) (Contract.ImpIn.form hS.wf hK hiact.impIn) hz
      rcases (hiparts z).1 hz' with rfl | rfl
      · exact hsub4 hw3
      · exact hw4
  have hstep5 := Step.act him
  set s5 : State Ag := ⟨produce s4.conf (ia.head W), {z ∈ s4.wills | z.2 ≠ ia.volition W}⟩
    with hs5
  -- the configuration after Acquaint
  have hnotp : ∀ z, z ≠ g → z ≠ g' → s5.conf z = s2.conf z := by
    intro z hz hz'
    show produce s4.conf (ia.head W) z = _
    rw [produce_of_not_participant (fun hzp => by
      rcases (hiparts z).1 hzp with h | h
      · exact hz h
      · exact hz' h), hconf4]
  have hkeep : ∀ z T, Undertaken s2.conf z T → Undertaken s5.conf z T := by
    intro z T hu
    refine Or.inl ⟨by rw [hconf4]; exact hu, fun hlit => ?_⟩
    have := (Act.head_undertake hS hiact hlit rfl).1
    cases this
  have hk : (⟨kn, [Tm.leaf g']⟩ : GAtom Ag) ∈ s5.conf g := by
    refine Or.inr (Act.mem_head.2 ⟨hAtom kn "Alice" "Bob", ?_, ?_⟩)
    · exact Contract.mem_withUndertakings_head.2 (Or.inl (by rw [hnae]; simp [acquaint]))
    · simp [hia, Act.headLit, introAct, hAtom]
  have hk' : (⟨kn, [Tm.leaf g]⟩ : GAtom Ag) ∈ s5.conf g' := by
    refine Or.inr (Act.mem_head.2 ⟨hAtom kn "Bob" "Alice", ?_, ?_⟩)
    · exact Contract.mem_withUndertakings_head.2 (Or.inl (by rw [hnae]; simp [acquaint]))
    · simp [hia, Act.headLit, introAct, hAtom]
  -- Wards acquaint
  have hact : (wardsAct G kn hg x y g g').IsAct W 𝒢 :=
    wardsAct_isAct hG hnww hnwwe h1 h2 h3 h4 h5 h6
  have hvol : IsVolition W 𝒢 ((wardsAct G kn hg x y g g').volition W) := ⟨_, hact, rfl⟩
  have hover := wardsAct_over (W := W) (G := G) (kn := kn) (hg := hg) hxV hyV hgV hgV'
  obtain ⟨s6, hr6, hc6, hw6, -⟩ :=
    reach_will s5 hvol hover (wardsAct_participants.2 (Or.inr (Or.inr (Or.inl rfl)))) pg
  obtain ⟨s7, hr7, hc7, hw7, hsub7⟩ :=
    reach_will s6 hvol hover (wardsAct_participants.2 (Or.inr (Or.inr (Or.inr rfl)))) pg'
  have hconf7 : s7.conf = s5.conf := hc7.trans hc6
  refine ⟨s7, wardsAct G kn hg x y g g',
    (((((hr1.trans hr2).trans hr3).trans hr4).trans (Reach.step hstep5)).trans hr6).trans hr7,
    ⟨hact, ?_, ?_, ?_⟩, rfl, wardsAct_participants.2 (Or.inl rfl),
    wardsAct_participants.2 (Or.inr (Or.inl rfl))⟩
  · intro z hz
    rcases wardsAct_participants.1 hz with rfl | rfl | rfl | rfl <;> assumption
  · rw [hconf7]
    refine wardsAct_ready hgP hknP hknU pg pg' ?_ ?_ hk hk' ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hnotp x h2 h3]; exact (hg12 x).1 hA
    · rw [hnotp y h4 h5]; exact (hg12 y).1 hA'
    · exact hkeep _ _ (hg12.undertaken hux)
    · exact hkeep _ _ (hg12.undertaken huy)
    · exact hkeep _ _ (hg2.undertaken hu1)
    · exact hkeep _ _ hu2
    · rw [hnotp x h2 h3]; exact fun h => hrx (hg12.records h)
    · rw [hnotp y h4 h5]; exact fun h => hry (hg12.records h)
  · intro z hz
    rcases wardsAct_guards.1 hz with rfl | rfl
    · exact hsub7 hw6
    · exact hw7

end Keys

/-! ## Proposition (Wards) -/

/-- "A ward with a guardian that is a person at the end of its activity": `p` is not a person,
and after the last act of the activity under `G` of the run, the local state of `p` has
`has_guardian(g)`, with `g` a person.
Difference: reading.  Decision 56. -/
def WardAtEnd (r : Run W 𝒢 P) (G : Contract TS) (hg : Pred) (p : Ag) : Prop :=
  ¬ W.person p ∧ ∃ g, W.person g ∧ ∃ n, (∀ m, n ≤ m → ¬ Kept (actSel W 𝒢 G) r.label m) ∧
    (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ (r.state n).conf p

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
    exists_correct_taking (R.truncate M) hend hL hreach hmt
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
and `K` is `G` or a supercontract of `G` with Acquaint (`na`).  The two activities are the
projections on `G` of the speech acts of the correct runs `r` over `P` and `r'` over `P'`, and are
finite (`hfin`, `hfin'`).  `hpw` and `hqw` are that each of `p` and `q` is a person or a ward with
a guardian that is a person at the end of its activity, by decision 56.  `J` is an interleaving of
the two activities, and `u` is an activity under `G` over `P ∪ P'` with `J.seq` as a prefix, in
which `p` and `q` interact.  The Lean statement assumes `Setting W 𝒢`: the canonical texts of the
contracts of `𝒢` are the values of the type contract. -/
theorem wards {G : Contract TS} (hG : G ∈ 𝒢) {kn hg : Pred} {K : Contract TS} (hK : K ∈ 𝒢)
    (hKG : K = G ∨ K.text ∈ G.supers) {na : NamedImp TS} (hna : na ∈ K.imps)
    (hnae : na.imp = acquaint TS kn) {nw : NamedImp TS} (hnw : nw ∈ G.imps)
    (hnwe : nw.imp = wardAcquaint TS kn hg) {nww : NamedImp TS} (hnww : nww ∈ G.imps)
    (hnwwe : nww.imp = wardsAcquaint TS kn hg) {r : Run W 𝒢 P} {r' : Run W 𝒢 P'}
    (hr : r.Correct) (hr' : r'.Correct) (hfin : SeqFinite (projection W 𝒢 G r.speechActs))
    (hfin' : SeqFinite (projection W 𝒢 G r'.speechActs)) {p q : Ag}
    (hp : Participant W G (projection W 𝒢 G r.speechActs) p)
    (hq : Participant W G (projection W 𝒢 G r'.speechActs) q)
    (hpw : W.person p ∨ WardAtEnd r G hg p) (hqw : W.person q ∨ WardAtEnd r' G hg q)
    (J : SeqInterleaving (projection W 𝒢 G r.speechActs) (projection W 𝒢 G r'.speechActs)) :
    ∃ u, IsActivity W 𝒢 G (P ∪ P') u ∧ SeqPrefix J.seq u ∧ Interact W 𝒢 G u p q := by
  have hdisj' : ∀ p, p ∈ P' → p ∉ P := fun p hp hp' => hdisj p hp' hp
  have hsg : G.SyntacticallyGrassroots 𝒢 :=
    ⟨K, hK, hKG, na, hna, by rw [hnae]; exact ⟨_, _, acquaint_introductory kn⟩⟩
  have hpP : p ∈ P := hp.mem rfl
  have hqP' : q ∈ P' := hq.mem rfl
  have hpq : p ≠ q := by
    rintro rfl
    exact hdisj p hpP hqP'
  have hknU : kn ≠ Pred.undertake := by
    intro h
    have := (((hS.wf.wf K hK).c4 na hna (hAtom kn "Alice" "Bob")
      (by rw [hnae]; simp [acquaint]) rfl).2 h).2.1
    exact this (by rw [hnae]; simp [acquaint, hAtom])
  have hgPred : G.HasPred 𝒢 hg ∨ hg = Pred.undertake :=
    ((hS.wf.wf G hG).c1.1 nw hnw).2 (bAtom hg "Wendy" "Alice") (by rw [hnwe]; simp [wardAcquaint])
  -- what a ward has at the end of the interleaving
  have wardL : ∀ {x : Ag}, WardAtEnd r G hg x → ∀ {c : Config Ag}, EndFacts G r r' c → x ∈ P →
      ∃ g, W.person g ∧ g ∈ P ∧ x ≠ g ∧ (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ c x ∧
        (sig 𝒢).primitive hg := by
    rintro x ⟨npx, g, pg, n0, h0, hA⟩ c hf hx
    obtain ⟨n1, h1, hc⟩ := hf.left
    have hA' : (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ c x := by
      rw [hc x hx]
      exact r.mem_of_end hS h0 h1 hgPred hA
    exact ⟨g, pg, hf.recs x hx g ⟨_, hA', _, List.mem_singleton_self _, Tm.occurs_leaf.2 rfl⟩,
      fun h => npx (h ▸ pg), hA', (hf.local_ x).primitive _ hA'⟩
  have wardR : ∀ {x : Ag}, WardAtEnd r' G hg x → ∀ {c : Config Ag}, EndFacts G r r' c → x ∈ P' →
      ∃ g, W.person g ∧ g ∈ P' ∧ x ≠ g ∧ (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ c x ∧
        (sig 𝒢).primitive hg := by
    rintro x ⟨npx, g, pg, n0, h0, hA⟩ c hf hx
    obtain ⟨n1, h1, hc⟩ := hf.right
    have hA' : (⟨hg, [Tm.leaf g]⟩ : GAtom Ag) ∈ c x := by
      rw [hc x hx]
      exact r'.mem_of_end hS h0 h1 hgPred hA
    exact ⟨g, pg, hf.recs' x hx g ⟨_, hA', _, List.mem_singleton_self _, Tm.occurs_leaf.2 rfl⟩,
      fun h => npx (h ▸ pg), hA', (hf.local_ x).primitive _ hA'⟩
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
      obtain ⟨g', pg', hg'P, hqg, hA, hgP⟩ := wardR hqw hf hqP'
      obtain ⟨s', a, h1, h2, h3, h4, h5, h6⟩ := ward_person_key hS hG hgP hknU hnw hnwe s
        (V := P ∪ P') (x := q) (g := g') (y := p) (Or.inr hqP') (Or.inr hg'P) (Or.inl hpP) pg' pp
        hqg hpq.symm (fun h => hdisj p hpP (h ▸ hg'P)) hA (hupR hf)
        (fun h => hdisj p hpP (hf.recs' q hqP' p h))
        (fun h => hdisj q (hf.recs p hpP q h) hqP')
      exact ⟨s', a, h1, h2, h3, h5, h4, fun _ => h6, fun pq => absurd pq hqw.1⟩
  · rcases hqw with pq | hqw
    · -- "Let `p` be such a ward and `q` a person"
      refine meet_of_key hS hdisj hr hr' hfin hfin' J ?_
      intro s hf
      obtain ⟨g, pg, hgP', hpg, hA, hgP⟩ := wardL hpw hf hpP
      obtain ⟨s', a, h1, h2, h3, h4, h5, h6⟩ := ward_person_key hS hG hgP hknU hnw hnwe s
        (V := P ∪ P') (x := p) (g := g) (y := q) (Or.inl hpP) (Or.inl hgP') (Or.inr hqP') pg pq
        hpg hpq (fun h => hdisj g hgP' (h ▸ hqP')) hA (hupL hf)
        (fun h => hdisj q (hf.recs p hpP q h) hqP')
        (fun h => hdisj p hpP (hf.recs' q hqP' p h))
      exact ⟨s', a, h1, h2, h3, h4, h5, fun pp => absurd pp hpw.1, fun _ => h6⟩
    · -- "If `q` is such a ward, let `g` be a guardian of `p` and `g'` a guardian of `q`, two
      -- persons neither of whom records the other."
      refine meet_of_key hS hdisj hr hr' hfin hfin' J ?_
      intro s hf
      obtain ⟨g, pg, hgP', hpg, hA, hgP⟩ := wardL hpw hf hpP
      obtain ⟨g', pg', hg'P, hqg, hA', -⟩ := wardR hqw hf hqP'
      obtain ⟨s', a, h1, h2, h3, h4, h5⟩ := wards_key hS hG hgP hknU hK hKG hna hnae hnww hnwwe s
        (V := P ∪ P') (x := p) (y := q) (g := g) (g' := g') (Or.inl hpP) (Or.inr hqP')
        (Or.inl hgP') (Or.inr hg'P) pg pg' hpq hpg (fun h => hdisj p hpP (h ▸ hg'P))
        (fun h => hdisj g hgP' (h ▸ hqP')) hqg (fun h => hdisj g hgP' (h ▸ hg'P)) hA hA'
        (hupL hf) (hupR hf)
        (fun h => hdisj q (hf.recs p hpP q h) hqP')
        (fun h => hdisj p hpP (hf.recs' q hqP' p h))
        (fun h => hdisj g' (hf.recs g hgP' g' h) hg'P)
        (fun h => hdisj g hgP' (hf.recs' g' hg'P g h))
      exact ⟨s', a, h1, h2, h3, h4, h5, fun pp => absurd pp hpw.1, fun pq => absurd pq hqw.1⟩

end

end Grassroots.Calculus
