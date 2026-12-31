/-
The acts that an agent can always take: an act of an implication given by data is ready in a configuration of a
run in which its body holds.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 8fec415b, sections/01b-contract-object.tex, for a use
in EShapiro2/SGLP, commit 36b771d, sections/appendix-cascade.tex.
-/
import Grassroots.CSSN.Consent

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {Ag : Type} {W : World TS Ag} {F : FContract} {P : Set Ag}

/-- An agent with an atom of the contract is of `P`, and has undertaken the contract. -/
theorem home (hF : F.Ok) (r : Run W F.set P) (n : ℕ) {p : Ag} {s : String} {ts : List (Tm Ag)}
    (hs : s ≠ "undertake") (h : Has F (r.state n).conf p s ts) :
    p ∈ P ∧ Undertaken (r.state n).conf p F.text := by
  have hW := hF.wellFormed
  revert p s ts
  refine (r.induction (Inv := fun S => NoPerson S.conf ∧ ∀ {p s ts}, s ≠ "undertake" → Has F S.conf p s ts →
    p ∈ P ∧ Undertaken S.conf p F.text)
    ⟨fun p A hA => absurd hA (by simp [State.initial]), fun _ h => absurd h (by simp [State.initial, Has])⟩
    ?_ n).2
  intro n l hl ih
  have hstep := r.step n l hl
  refine ⟨r.noPerson hW (n + 1), ?_⟩
  cases l with
  | will p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih.2
  | unwill p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih.2
  | act a =>
    obtain ⟨hmt, hst⟩ := hstep.mayBeTaken
    intro p s ts hs h
    rw [hst] at h ⊢
    dsimp only at h ⊢
    by_cases h0 : Has F (r.state n).conf p s ts
    · exact ⟨(ih.2 hs h0).1, Act.undertaken_persists hW hmt.isAct (ih.2 hs h0).2⟩
    rcases act_cases hmt.isAct with ⟨G, h1⟩ | ⟨b, hb, hK, -⟩
    · rcases ((fire_idle hF hmt.isAct h1 _).after p s ts hs).1 h with ⟨h2, -⟩ | ⟨l, h2, -⟩
      · exact absurd h2 h0
      · simp [idle] at h2
    · have hp : p ∈ a.participants W := by
        by_contra hp
        rw [Has, produce_of_not_participant hp] at h
        exact h0 h
      refine ⟨hmt.parts hp, ?_⟩
      have h3 := hmt.ready.r2 p hp
      rw [hK] at h3
      rcases h3 with hu | hu
      · exact Act.undertaken_persists hW hmt.isAct hu
      · refine (mem_produce_iff (fun _ _ _ _ => sig_not_counted_undertake hW)).2 (Or.inr ?_)
        simpa [Act.Undertakes, Atom.up, undertakeAtom, textTm, Tm.map, FContract.contract] using hu

/-- The values of the variables of `C`: the agent `f x` for a variable `x` over agents, and `m` for each other. -/
def FImp.valOf (C : FImp) (f : Var → Ag) (m : Tm Ag) (x : Var) : Tm Ag := if C.ty x = .agent then Tm.leaf (f x) else m

/-- The value of an argument. -/
def FArg.val (g : Var → Tm Ag) : FArg → Tm Ag
  | .var x => g x
  | .any => Tm.const (.str "")
  | .str s => Tm.const (.str s)

theorem match_val {g : Var → Tm Ag} {as : List FArg} (h : FArg.any ∉ as) {ts : List (Tm Ag)} :
    Match g as ts ↔ ts = as.map (FArg.val g) := by
  induction as generalizing ts with
  | nil => simp
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at h
    rw [match_cons]
    simp only [ih h.2, List.map_cons]
    constructor
    · rintro ⟨t, us, h1, rfl, rfl⟩
      cases a <;> simp_all [MatchArg, FArg.val]
    · rintro rfl
      exact ⟨_, _, by cases a <;> simp_all [MatchArg, FArg.val], rfl, rfl⟩

/-- The act of the implication `C` with the values `g`. -/
def FContract.act (F : FContract) (C : FImp) (g : Var → Tm Ag) : Act TS Ag := ⟨F.contract, C.imp F.text, g⟩

/-- The literal holds in `c`, with the values `g` and the agents `f`. -/
def LTrue (F : FContract) (c : Config Ag) (g : Var → Tm Ag) (f : Var → Ag) (l : FLit) : Prop :=
  if l.neg then FImp.FPrim F l.pred ∧ ¬ FImp.FRefl F l.pred ∧ l.pred ≠ "person" ∧
    ¬ Has F c (f l.agent) l.pred (l.args.map (FArg.val g))
  else FImp.FPrim F l.pred ∧ (Has F c (f l.agent) l.pred (l.args.map (FArg.val g)) ∨
    (l.pred = "knows" ∧ FImp.FRefl F "knows" ∧ l.args.map (FArg.val g) = [Tm.leaf (f l.agent)]))

/-- What `p` can do in the configuration `c`: an act that `p` alone guards, or that has no guard, is ready, of
agents of `P`, and `R` holds of the configuration after it. -/
def Can (W : World TS Ag) (F : FContract) (P : Set Ag) (c : Config Ag) (Q : Set Ag) (R : Config Ag → Prop) : Prop :=
  ∃ a : Act TS Ag, a.IsAct W F.set ∧ a.participants W ⊆ P ∧ Ready W F.set c a ∧ a.guards W = Q ∧
    R (produce (sig F.set) c (a.head W (sig F.set)))

section
variable (hF : F.Ok) {C : FImp} (hC : ∃ b ∈ F.acts, b.imp = C) (hn : ∀ x ∈ C.agents, ¬ C.Creates x)
  (hu : ∀ l ∈ C.head, l.pred ≠ "undertake") (hany : ∀ l ∈ C.body, FArg.any ∉ l.args)
  {f : Var → Ag} {g : Var → Tm Ag}
include hF hC hn hu hany

omit hF hu hany in
theorem act_impIn : (F.act C g).contract.ImpIn (F.act C g).imp := by
  obtain ⟨b, hb, rfl⟩ := hC
  refine Or.inr ⟨_, List.mem_map_of_mem hb, ?_⟩
  refine (Contract.withUndertakings_of_not_creates _ fun x hx => ?_).symm
  have hx := FImp.creates_iff.1 hx
  exact hn x hx.2.1 hx

/-- An act of the implication `C` is ready if its body holds and its participants have undertaken the contract,
and it has the effects that its head says. -/
theorem can_of (ha : (F.act C g).IsAct W F.set) (r : Run W F.set P) (n : ℕ)
    (hg : ∀ x ∈ C.agents, g x = Tm.leaf (f x))
    (hb : ∀ l ∈ C.body, LTrue F (r.state n).conf g f l)
    (hp : ∀ x ∈ C.agents, ∃ s ts, s ≠ "undertake" ∧ Has F (r.state n).conf (f x) s ts)
    {R : Config Ag → Prop}
    (hR : ∀ c', Fire W F (r.state n).conf c' C g (fun x => W.agentOf (g x)) ((F.act C g).guards W) → R c') :
    Can W F P (r.state n).conf {q | ∃ x ∈ C.guards, f x = q} R := by
  have hW := hF.wellFormed
  have hag : ∀ x ∈ C.agents, W.agentOf (g x) = f x := fun x hx => by rw [hg x hx]; exact World.agentOf_leaf _ _
  have hC' := hC
  obtain ⟨b, hbF, rfl⟩ := hC'
  have hok := hF.imps b hbF
  have hready : Ready W F.set (r.state n).conf (F.act b.imp g) := by
    have hun : ∀ p T, ¬ (F.act b.imp g).Undertakes W (sig F.set) p T := by
      intro p T h
      obtain ⟨l, h1, h2, -⟩ := Act.mem_head.1 h
      obtain ⟨m, hm, rfl⟩ := FImp.mem_head.1 h1
      have := congrArg (fun l : GLit Ag => l.atom.pred) h2
      exact hu m hm (toPred_inj (this.trans (by simp [toPred, undertakeAtom])))
    refine ⟨fun l hl => ?_, fun p hp' => ?_, fun p hp' => ?_, fun p T h => absurd h (hun p T)⟩
    · obtain ⟨m, hm, rfl⟩ := Act.mem_body.1 hl
      obtain ⟨l, hlb, rfl⟩ := FImp.mem_body.1 hm
      clear hl
      have h1 := hb l hlb
      have hal : W.agentOf (g l.agent) = f l.agent := hag _ (mem_agents_of (Or.inr hlb))
      have key : FImp.FPrim F l.pred →
          (TrueAt W (sig F.set) (r.state n).conf (f l.agent) ((F.act b.imp g).bodyLit W (l.lit F.text)).atom ↔
          ∃ A ∈ model W (sig F.set) (r.state n).conf (f l.agent),
            Atom.IsInstance ((F.act b.imp g).bodyLit W (l.lit F.text)).atom A) := by
        intro hp'
        rw [trueAt_primitive hW (by exact (FContract.sig_primitive hF).2 hp'), TrueIn]
        simp only [FContract.sig_counted, false_and, or_false]
      have he : ((F.act b.imp g).bodyLit W (l.lit F.text)).agent = f l.agent := hal
      rw [he]
      refine ⟨fun hn' => ?_, fun hn' => ?_⟩
      · have hn'' : l.neg = false := hn'
        simp only [LTrue, hn'', Bool.false_eq_true, ite_false] at h1
        refine (key h1.1).2 ⟨⟨toPred F.text l.pred, l.args.map (FArg.val g)⟩, ?_,
          isInstance_lit.2 ⟨rfl, (match_val (hany l hlb)).2 rfl⟩⟩
        rcases h1.2 with h2 | ⟨h2, h3, h4⟩
        · exact Or.inl h2
        · exact Or.inr (Or.inl ⟨(FContract.sig_reflexive hF).2 (h2 ▸ h3), h4⟩)
      · have hn'' : l.neg = true := hn'
        simp only [LTrue, hn'', ite_true] at h1
        rw [key h1.1]
        rintro ⟨⟨φ, ts⟩, hA, hi⟩
        obtain rfl : toPred F.text l.pred = φ := hi.1
        obtain rfl := (match_val (hany l hlb)).1 (isInstance_lit.1 hi).2
        rcases hA with hA | ⟨hA, -⟩ | ⟨-, hA, -⟩
        · exact h1.2.2.2 hA
        · exact h1.2.1 ((FContract.sig_reflexive hF).1 hA)
        · exact h1.2.2.1 (toPred_inj (hA.trans (by simp [toPred])))
    · obtain ⟨x, hx, rfl⟩ := hp'
      have hx := FImp.mem_agents.1 hx
      obtain ⟨s, ts, hs, h1⟩ := hp x hx
      refine Or.inl ?_
      show Undertaken _ (W.agentOf (g x)) F.text
      rw [hag x hx]
      exact (home hF r n hs h1).2
    · obtain ⟨x, hx, -⟩ := hp'
      have hx := FImp.creates_iff.1 hx
      exact absurd hx (hn x hx.2.1)
  refine ⟨F.act b.imp g, ha, ?_, hready, ?_, hR _ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx := FImp.mem_agents.1 hx
    obtain ⟨s, ts, hs, h1⟩ := hp x hx
    show W.agentOf (g x) ∈ P
    rw [hag x hx]
    exact (home hF r n hs h1).1
  · ext q
    refine exists_congr fun x => and_congr_right fun hx => ?_
    show W.agentOf (g x) = q ↔ _
    rw [hag x (hok.guards x hx)]
  · refine fire_of_imp hF ha (r.noPerson hW n) hready hbF ?_
    exact (Contract.withUndertakings_of_not_creates _ fun x hx =>
      hn x (FImp.creates_iff.1 hx).2.1 (FImp.creates_iff.1 hx)).symm

omit hu hany in
/-- An act whose variables over agents have different values. -/
theorem isAct_of (hf : ∀ x ∈ C.vars, ∀ y ∈ C.vars, C.ty x = .agent → C.ty y = .agent → x ≠ y → f x ≠ f y)
    {m : Tm Ag} (hm : ∀ x ∈ C.vars, C.ty x ≠ .agent → W.hasType m (C.ty x)) :
    (F.act C (C.valOf f m)).IsAct W F.set := by
  refine Act.IsAct.of_injective hF.wellFormed (FContract.mem_set.2 (Or.inr rfl)) (act_impIn hC hn) ?_ ?_
  · intro x hx
    have hx := FImp.mem_vars.1 hx
    show W.hasType (C.valOf f m x) (C.ty x)
    by_cases h : C.ty x = .agent
    · rw [FImp.valOf, ite_eq_left h]
      exact (W.over_iff _ (by rw [h]; exact TS.agent_over) _).2 ⟨_, rfl⟩
    · rw [FImp.valOf, ite_eq_right h]; exact hm x hx h
  · intro x hx y hy tx ty hxy
    have hx := FImp.mem_vars.1 hx
    have hy := FImp.mem_vars.1 hy
    have hx' : C.ty x = .agent := tx
    have hy' : C.ty y = .agent := ty
    show C.valOf f m x ≠ C.valOf f m y
    simp only [FImp.valOf, hx', hy', ite_true, ne_eq, Tm.leaf.injEq]
    exact hf x hx y hy hx' hy' hxy

end

/-! ## Two variables with one value -/

def FArg.ren (ρ : Var → Var) : FArg → FArg
  | .var x => .var (ρ x)
  | a => a
def FLit.ren (ρ : Var → Var) (l : FLit) : FLit := ⟨l.neg, ρ l.agent, l.pred, l.args.map (FArg.ren ρ)⟩
/-- `C` with the variable `ρ x` in place of `x`. -/
def FImp.ren (ρ : Var → Var) (C : FImp) : FImp :=
  { C with head := C.head.map (FLit.ren ρ), body := C.body.map (FLit.ren ρ), guards := C.guards.map ρ }
/-- `b` in place of `a`. -/
def sub (a b x : Var) : Var := if x = a then b else x

theorem lit_ren {T : String} {ρ σ : Var → Var} {l : FLit} (h : ρ l.agent = σ l.agent)
    (h' : ∀ x, FArg.var x ∈ l.args → ρ x = σ x) : Lit.ren ρ (l.lit T) = (l.ren σ).lit T := by
  simp only [Lit.ren, FLit.lit, FLit.ren, h, List.map_map, Lit.mk.injEq, Atom.mk.injEq, true_and]
  refine List.map_congr_left fun a ha => ?_
  cases a with
  | var x => simp [FArg.tm, FArg.ren, Tm.map, h' x ha]
  | any => simp [FArg.tm, FArg.ren, Tm.map]
  | str s => simp [FArg.tm, FArg.ren, Tm.map]

theorem merge_ren (hF : F.Ok) {C : FImp} (hr : ∀ l ∈ C.head, ¬ FImp.FRefl F l.pred) {g : Var → Tm Ag}
    {ρ : Var → Var} (h : ∀ x ∈ C.vars, (C.imp F.text).rep g x = ρ x) :
    (C.imp F.text).merge (sig F.set) g = (C.ren ρ).imp F.text := by
  classical
  have key : ∀ l, l ∈ C.head ∨ l ∈ C.body →
      Lit.ren ((C.imp F.text).rep g) (l.lit F.text) = (l.ren ρ).lit F.text := fun l hl =>
    lit_ren (h _ (mem_vars_agent hl)) (fun x hx => h _ (mem_vars_arg hl hx))
  unfold Imp.merge FImp.imp FImp.ren
  simp only [List.map_map]
  congr 1
  · rw [List.filter_eq_self.2]
    · exact List.map_congr_left fun l hl => key l (Or.inl hl)
    · intro l hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      refine decide_eq_true fun h1 => hr m hm ((FContract.sig_reflexive hF).1 h1.2.1)
  · exact List.map_congr_left fun l hl => key l (Or.inr hl)
  · exact List.map_congr_left fun x hx => h x (List.mem_append_right _ hx)

/-- An act in which the variables `a` and `b`, possibly one, have one value, and each two others have different
values. -/
theorem isAct_one (hF : F.Ok) {C : FImp} (hC : ∃ b ∈ F.acts, b.imp = C) (hn : ∀ x ∈ C.agents, ¬ C.Creates x)
    (hr : ∀ l ∈ C.head, ¬ FImp.FRefl F l.pred) {f : Var → Ag} {a b : Var} (hab : (a, b) ∈ C.one)
    (ha : C.AgentVar a) (hb : C.AgentVar b) (he : f a = f b)
    (hf : ∀ x ∈ C.vars, ∀ y ∈ C.vars, C.ty x = .agent → C.ty y = .agent → x ≠ y → f x = f y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (h1 : (C.ren (sub a b)).Ok F ∧ ∀ x ∈ (C.ren (sub a b)).agents, ¬ (C.ren (sub a b)).Creates x)
    (h2 : (C.ren (sub b a)).Ok F ∧ ∀ x ∈ (C.ren (sub b a)).agents, ¬ (C.ren (sub b a)).Creates x)
    {m : Tm Ag} (hm : ∀ x ∈ C.vars, C.ty x ≠ .agent → W.hasType m (C.ty x)) :
    (F.act C (C.valOf f m)).IsAct W F.set := by
  have hv : ∀ x, C.ty x = .agent → C.valOf f m x = Tm.leaf (f x) := fun x h => by rw [FImp.valOf, ite_eq_left h]
  have hone : ∀ x ∈ C.vars, ∀ y ∈ C.vars, C.ty x = .agent → C.ty y = .agent → x ≠ y →
      C.valOf f m x = C.valOf f m y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x hx y hy tx ty hxy e
    rw [hv x tx, hv y ty, Tm.leaf.injEq] at e
    exact hf x hx y hy tx ty hxy e
  -- the one variable in place of the two
  have hrep : ∃ ρ, (ρ = sub a b ∨ ρ = sub b a) ∧ ∀ x ∈ C.vars, (C.imp F.text).rep (C.valOf f m) x = ρ x := by
    have spec : ∀ x ∈ C.vars, C.ty x = .agent → (C.imp F.text).rep (C.valOf f m) x ∈ C.vars ∧
        C.ty ((C.imp F.text).rep (C.valOf f m) x) = .agent ∧
        C.valOf f m ((C.imp F.text).rep (C.valOf f m) x) = C.valOf f m x := fun x hx tx => by
      have h3 := Imp.rep_spec (C := C.imp F.text) (val := C.valOf f m) (FImp.mem_vars.2 hx) tx
      exact ⟨FImp.mem_vars.1 h3.1, h3.2.1, h3.2.2⟩
    have heq : (C.imp F.text).rep (C.valOf f m) a = (C.imp F.text).rep (C.valOf f m) b :=
      Imp.rep_eq (FImp.mem_vars.2 ha.1) ha.2 (FImp.mem_vars.2 hb.1) hb.2 (by rw [hv a ha.2, hv b hb.2, he])
    have hoth : ∀ x ∈ C.vars, x ≠ a → x ≠ b → (C.imp F.text).rep (C.valOf f m) x = x := by
      intro x hx hxa hxb
      by_cases tx : C.ty x = .agent
      · obtain ⟨h3, h4, h5⟩ := spec x hx tx
        by_contra hne
        rcases hone _ h3 _ hx h4 tx hne h5 with ⟨-, h6⟩ | ⟨-, h6⟩
        · exact hxb h6
        · exact hxa h6
      · exact Imp.rep_of_not fun h3 => tx h3.2
    have hab' : (C.imp F.text).rep (C.valOf f m) a = a ∨ (C.imp F.text).rep (C.valOf f m) a = b := by
      obtain ⟨h3, h4, h5⟩ := spec a ha.1 ha.2
      by_cases hne : (C.imp F.text).rep (C.valOf f m) a = a
      · exact Or.inl hne
      · rcases hone _ h3 _ ha.1 h4 ha.2 hne h5 with ⟨h6, -⟩ | ⟨h6, -⟩
        · exact Or.inl h6
        · exact Or.inr h6
    rcases hab' with h3 | h3
    · refine ⟨sub b a, Or.inr rfl, fun x hx => ?_⟩
      unfold sub
      split_ifs with h4
      · rw [h4, ← heq, h3]
      · by_cases h5 : x = a
        · rw [h5, h3]
        · exact hoth x hx h5 h4
    · refine ⟨sub a b, Or.inl rfl, fun x hx => ?_⟩
      unfold sub
      split_ifs with h4
      · rw [h4, h3]
      · by_cases h5 : x = b
        · rw [h5, ← heq, h3]
        · exact hoth x hx h4 h5
  obtain ⟨ρ, hρ, hrep⟩ := hrep
  have hOk : (C.ren ρ).Ok F ∧ ∀ x ∈ (C.ren ρ).agents, ¬ (C.ren ρ).Creates x := by
    rcases hρ with rfl | rfl
    · exact h1
    · exact h2
  have hmerge := merge_ren hF hr hrep
  refine ⟨FContract.mem_set.2 (Or.inr rfl), act_impIn hC hn, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx := FImp.mem_vars.1 hx
    show W.hasType (C.valOf f m x) (C.ty x)
    by_cases h : C.ty x = .agent
    · rw [hv x h]
      exact (W.over_iff _ (by rw [h]; exact TS.agent_over) _).2 ⟨_, rfl⟩
    · rw [FImp.valOf, ite_eq_right h]; exact hm x hx h
  · intro x hx y hy tx ty hxy e
    rcases hone x (FImp.mem_vars.1 hx) y (FImp.mem_vars.1 hy) tx ty hxy e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · show ((C.imp F.text).merge (sig F.set) (C.valOf f m)).WellFormed (sig F.set)
    rw [hmerge]
    exact hOk.1.wellFormed hF
  · intro t
    show (∃ x, ((C.imp F.text).merge (sig F.set) (C.valOf f m)).Creates x ∧ _) ↔ ∃ x, (C.imp F.text).Creates x ∧ _
    rw [hmerge]
    refine ⟨fun ⟨x, hx, _⟩ => ?_, fun ⟨x, hx, _⟩ => ?_⟩
    · have hx := FImp.creates_iff.1 hx
      exact absurd hx (hOk.2 x hx.2.1)
    · have hx := FImp.creates_iff.1 hx
      exact absurd hx (hn x hx.2.1)

end Grassroots.CSSN
