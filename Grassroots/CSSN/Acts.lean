/-
What an act of a contract given by data requires and changes: its body, its head, its guards and the agent
that it creates, in the local states of its participants.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 081d6300, sections/01b-contract-object.tex.
-/
import Grassroots.CSSN.Flat
import Grassroots.Calculus.Projections

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {Ag : Type} {W : World TS Ag} {F : FContract} {P : Set Ag}

/-- The local state of `p` has the atom `s(ts)` of the contract. -/
def Has (F : FContract) (c : Config Ag) (p : Ag) (s : String) (ts : List (Tm Ag)) : Prop :=
  (⟨toPred F.text s, ts⟩ : GAtom Ag) ∈ c p

/-- The term `t` is in the place of the argument, for the values `val`. -/
def MatchArg (val : Var → Tm Ag) : FArg → Tm Ag → Prop
  | .var x, t => t = val x
  | .any, _ => True
  | .str s, t => t = Tm.const (.str s)

def Match (val : Var → Tm Ag) (as : List FArg) (ts : List (Tm Ag)) : Prop :=
  List.Forall₂ (MatchArg val) as ts

theorem isInstance_tm {val : Var → Tm Ag} {a : FArg} {t : Tm Ag} :
    Tm.IsInstance (Tm.bind (bodyVal val) a.tm) t ↔ MatchArg val a t := by
  cases a with
  | var x =>
    simp only [FArg.tm, Tm.bind_leaf, bodyVal, MatchArg]
    exact ⟨fun h => h.eq_of_some, fun h => h ▸ Tm.isInstance_map_some _⟩
  | any =>
    simp only [FArg.tm, Tm.bind_leaf, bodyVal, MatchArg, iff_true]
    exact Tm.isInstance_anon t
  | str s =>
    have h1 : (Tm.const (.str s) : Tm (Option Ag)) = Tm.map some (Tm.const (.str s)) := by simp [Tm.map]
    simp only [FArg.tm, Tm.bind_const, MatchArg]
    rw [h1]
    exact ⟨fun h => h.eq_of_some, fun h => h ▸ Tm.isInstance_map_some _⟩

/-- An implication with no literal, in place of the implied undertaking, which changes no atom of a predicate
of the contract. -/
def idle : FImp := ⟨[], [], ["x"], [], [], []⟩

/-- The implications of the contract, with `idle`. -/
def FContract.imps (F : FContract) : List FImp := idle :: F.acts.map FAct.imp

/-- What a ground instance of the implication `C` with the values `val` requires of `c` and changes in it.
`f x` is the agent that is the value of `x`, and `Q` the guards. -/
structure Fire (W : World TS Ag) (F : FContract) (c c' : Config Ag) (C : FImp) (val : Var → Tm Ag)
    (f : Var → Ag) (Q : Set Ag) : Prop where
  val_eq : ∀ x ∈ C.vars, C.ty x = .agent → val x = Tm.leaf (f x)
  ne : ∀ x ∈ C.vars, ∀ y ∈ C.vars, C.ty x = .agent → C.ty y = .agent → x ≠ y → (x, y) ∉ C.one →
    (y, x) ∉ C.one → f x ≠ f y
  guards : ∀ q, q ∈ Q ↔ ∃ x ∈ C.guards, f x = q
  created : ∀ x, C.Creates x → ¬ W.person (f x) ∧ c (f x) = ∅
  after : ∀ p s ts, s ≠ "undertake" → (Has F c' p s ts ↔
    (Has F c p s ts ∧ ∀ l ∈ C.head, l.neg = true → l.pred = s → f l.agent = p → ¬ Match val l.args ts) ∨
    ∃ l ∈ C.head, l.neg = false ∧ l.pred = s ∧ f l.agent = p ∧ Match val l.args ts ∧
      ¬ (FImp.FRefl F s ∧ ts = [Tm.leaf p]))
  pos : ∀ l ∈ C.body, l.neg = false → FImp.FPrim F l.pred → l.pred ≠ "person" →
    ∃ ts, Match val l.args ts ∧ (Has F c (f l.agent) l.pred ts ∨
      (FImp.FRefl F l.pred ∧ ts = [Tm.leaf (f l.agent)]))
  neg : ∀ l ∈ C.body, l.neg = true → FImp.FPrim F l.pred → l.pred ≠ "person" → ∀ ts, Match val l.args ts →
    ¬ Has F c (f l.agent) l.pred ts
  comp : ∀ l ∈ C.body, l.neg = false → FImp.FComp F l.pred →
    ∃ ts, Match val l.args ts ∧ W.compTrue (f l.agent) (c (f l.agent)) ⟨toPred F.text l.pred, ts⟩
  person : ∀ x, FImp.person x ∈ C.body → W.person (f x)
  typed : ∀ x ∈ C.vars, W.hasType (val x) (C.ty x)

section
variable (hF : F.Ok)
include hF

omit hF in
/-- The implication of an act: the implied undertaking of one of the two contracts, or an implication of the
contract. -/
theorem act_cases {a : Act TS Ag} (ha : a.IsAct W F.set) :
    (∃ G : Contract TS, a.imp = G.impliedUndertaking) ∨
      ∃ b ∈ F.acts, a.contract = F.contract ∧ a.imp = F.contract.withUndertakings (b.imp.imp F.text) := by
  rcases ha.impIn with h | ⟨n, hn, h⟩
  · exact Or.inl ⟨_, h⟩
  · right
    rcases FContract.mem_set.1 ha.mem with h1 | h1
    · rw [h1] at hn; simp [identity] at hn
    · rw [h1] at hn h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
      exact ⟨b, hb, h1, h⟩

omit hF in
/-- A literal of a body with the values of an act is an instance of an atom iff its arguments are. -/
theorem isInstance_lit {a : Act TS Ag} {l : FLit} {T : String} {s : String} {ts : List (Tm Ag)} :
    Atom.IsInstance (a.bodyLit W (l.lit T)).atom (⟨toPred T s, ts⟩ : GAtom Ag) ↔
      l.pred = s ∧ Match a.val l.args ts := by
  simp only [Atom.IsInstance, Act.bodyLit, FLit.lit, Match, List.map_map, List.forall₂_map_left_iff,
    Function.comp, isInstance_tm]
  exact and_congr_left fun _ => ⟨fun h => toPred_inj h, fun h => h ▸ rfl⟩

omit hF in
/-- The atoms of the contract after an act. -/
theorem has_produce {a : Act TS Ag} {c : Config Ag} (p : Ag) (s : String) (ts : List (Tm Ag)) :
    Has F (produce (sig F.set) c (a.head W (sig F.set))) p s ts ↔ (Has F c p s ts ∧
      ∀ l ∈ a.head W (sig F.set), l.neg = true → l.agent = p →
        ¬ Atom.IsInstance l.atom (⟨toPred F.text s, ts⟩ : GAtom Ag)) ∨
      (⟨false, p, (⟨toPred F.text s, ts⟩ : GAtom Ag).up⟩ : GLit Ag) ∈ a.head W (sig F.set) :=
  mem_produce_iff (fun _ _ _ _ => FContract.sig_counted)

/-- What an implied undertaking requires and changes. -/
theorem fire_idle {a : Act TS Ag} (ha : a.IsAct W F.set) {G : Contract TS} (h : a.imp = G.impliedUndertaking)
    (c : Config Ag) : Fire W F c (produce (sig F.set) c (a.head W (sig F.set))) idle a.val
      (fun x => W.agentOf (a.val x)) (a.guards W) := by
  have hafter := fun p s ts (_ : s ≠ "undertake") => has_produce (W := W) (F := F) (a := a) (c := c) p s ts
  have hhead : ∀ l ∈ a.head W (sig F.set), l.neg = false ∧ l.atom.pred = Pred.undertake := by
    intro l hl
    obtain ⟨l0, h1, rfl, -⟩ := Act.mem_head.1 hl
    rw [h] at h1
    simp only [Contract.impliedUndertaking, List.mem_singleton] at h1
    subst h1
    exact ⟨rfl, rfl⟩
  exact {
    val_eq := by
      intro x hx _
      obtain rfl : x = "x" := by simpa [FImp.vars, idle] using hx
      refine Act.val_agent (ha.impIn.form hF.wellFormed ha.mem) ha.wellTyped ?_
      rw [h]
      exact Or.inl ⟨_, List.mem_singleton_self _, rfl⟩
    ne := by
      intro x hx y hy _ _ hne
      obtain rfl : x = "x" := by simpa [FImp.vars, idle] using hx
      obtain rfl : y = "x" := by simpa [FImp.vars, idle] using hy
      exact absurd rfl hne
    guards := by
      intro q
      simp only [Act.guards, h, Contract.impliedUndertaking, idle, Set.mem_ofPred_eq]
      rfl
    created := by
      intro x hx
      exact absurd hx.2.1 (by simp [FImp.agents, idle])
    after := by
      intro p s ts hs
      rw [hafter p s ts hs]
      simp only [idle, List.not_mem_nil, false_and, exists_false, or_false, false_implies, implies_true,
        and_true]
      constructor
      · rintro (h1 | h1)
        · exact h1.1
        · exact absurd (toPred_inj ((hhead _ h1).2.trans (by simp [toPred]))) hs
      · exact fun h1 => Or.inl ⟨h1, fun l hl hn => by rw [(hhead l hl).1] at hn; cases hn⟩
    pos := by simp [idle]
    neg := by simp [idle]
    comp := by simp [idle]
    person := by simp [idle]
    typed := by
      intro x hx
      obtain rfl : x = "x" := by simpa [FImp.vars, idle] using hx
      have := ha.wellTyped "x" (by rw [h]; exact Or.inr (List.mem_singleton_self _))
      rw [h] at this
      exact this }

/-- What an act of an implication of the contract requires and changes. -/
theorem fire_of_imp {a : Act TS Ag} (ha : a.IsAct W F.set) {c : Config Ag} (hc : NoPerson c ∧ ∀ p, ∀ A ∈ c p, (sig F.set).primitive A.pred)
    (hr : Ready W F.set c a) {b : FAct} (hb : b ∈ F.acts)
    (h : a.imp = F.contract.withUndertakings (b.imp.imp F.text)) :
    Fire W F c (produce (sig F.set) c (a.head W (sig F.set))) b.imp a.val
      (fun x => W.agentOf (a.val x)) (a.guards W) := by
  have hafter := fun p s ts (_ : s ≠ "undertake") => has_produce (W := W) (F := F) (a := a) (c := c) p s ts
  have hvars : ∀ x, x ∈ a.imp.vars ↔ x ∈ b.imp.vars := fun x => by
    rw [h, Contract.withUndertakings_vars, FImp.mem_vars]
  have hty : a.imp.ty = b.imp.ty := by rw [h]; rfl
  have hval : ∀ x ∈ b.imp.vars, b.imp.ty x = .agent → a.val x = Tm.leaf (W.agentOf (a.val x)) := by
    intro x hx ht
    have h1 := ha.wellTyped x ((hvars x).2 hx)
    rw [hty, ht] at h1
    obtain ⟨p, hp⟩ := (W.over_iff _ TS.agent_over _).1 h1
    rw [hp]; rfl
  have hbody : ∀ l ∈ b.imp.body, a.bodyLit W (l.lit F.text) ∈ a.body W := fun l hl =>
    Act.mem_body.2 ⟨_, by rw [h]; exact FImp.lit_mem_body.2 hl, rfl⟩
  have htrue : ∀ l ∈ b.imp.body, FImp.FPrim F l.pred →
      (TrueAt W (sig F.set) c (W.agentOf (a.val l.agent)) (a.bodyLit W (l.lit F.text)).atom ↔
        ∃ A ∈ model W (sig F.set) c (W.agentOf (a.val l.agent)),
          Atom.IsInstance (a.bodyLit W (l.lit F.text)).atom A) := by
    intro l hl hp
    exact trueAt_uncounted hF.wellFormed (by exact (FContract.sig_primitive hF).2 hp) FContract.sig_counted
  have hmem : ∀ l : GLit Ag, l ∈ a.head W (sig F.set) ↔
      (∃ m ∈ b.imp.head, a.bodyLit W (m.lit F.text) = l ∧ ¬ l.IsReflexive (sig F.set)) ∨
      (∃ x T, a.bodyLit W (Contract.undLit x T) = l ∧ l ∈ a.head W (sig F.set)) := by
    intro l
    rw [Act.mem_head]
    constructor
    · rintro ⟨m, hm, h1, h2⟩
      rw [h] at hm
      rcases Contract.mem_withUndertakings_head.1 hm with h3 | ⟨x, -, -, T, -, rfl⟩
      · obtain ⟨m', h4, rfl⟩ := FImp.mem_head.1 h3
        exact Or.inl ⟨m', h4, h1, h2⟩
      · exact Or.inr ⟨x, T, h1, _, by rw [h]; exact hm, h1, h2⟩
    · rintro (⟨m, hm, h1, h2⟩ | ⟨x, T, h1, h2⟩)
      · exact ⟨_, by rw [h]; exact Contract.mem_withUndertakings_head.2 (Or.inl (FImp.lit_mem_head.2 hm)), h1, h2⟩
      · exact h2
  exact {
    val_eq := hval
    ne := by
      intro x hx y hy hx' hy' hne h1 h2 he
      have := ha.one x ((hvars x).2 hx) y ((hvars y).2 hy) (by rw [hty]; exact hx') (by rw [hty]; exact hy') hne
        (by rw [hval x hx hx', hval y hy hy', he])
      rw [h] at this
      exact this.elim h1 h2
    guards := by
      intro q
      simp only [Act.guards, h, Set.mem_ofPred_eq]
      rfl
    created := by
      intro x hx
      refine hr.r3 _ ⟨x, ?_, rfl⟩
      rw [h]
      exact Contract.withUndertakings_creates.2 (FImp.creates_iff.2 hx)
    after := by
      intro p s ts hs
      rw [hafter p s ts hs]
      refine or_congr (and_congr_right fun _ => ⟨fun h1 l hl hn hp hag hm => ?_, fun h1 l hl hn hag hi => ?_⟩) ?_
      · refine h1 _ ((hmem _).2 (Or.inl ⟨l, hl, rfl, fun hr => ?_⟩)) hn hag (isInstance_lit.2 ⟨hp, hm⟩)
        have := hr.1
        simp only [Act.bodyLit, FLit.lit_neg, hn] at this
        cases this
      · rcases (hmem l).1 hl with ⟨m, hm, rfl, -⟩ | ⟨x, T, rfl, -⟩
        · obtain ⟨h3, h4⟩ := isInstance_lit.1 hi
          exact h1 m hm hn h3 hag h4
        · cases hn
      · constructor
        · intro h1
          rcases (hmem _).1 h1 with ⟨m, hm, h2, h3⟩ | ⟨x, T, h2, -⟩
          · have h4 : Atom.IsInstance (a.bodyLit W (m.lit F.text)).atom (⟨toPred F.text s, ts⟩ : GAtom Ag) := by
              rw [h2]; exact Atom.isInstance_up _
            obtain ⟨h5, h6⟩ := isInstance_lit.1 h4
            refine ⟨m, hm, congrArg Lit.neg h2, h5, congrArg Lit.agent h2, h6, ?_⟩
            rintro ⟨h7, rfl⟩
            exact h3 ⟨rfl, (FContract.sig_reflexive hF).2 h7, by simp [Atom.up, Tm.map]⟩
          · have := congrArg (fun l : GLit Ag => l.atom.pred) h2
            exact absurd (toPred_inj (this.symm.trans (by simp [toPred, Act.bodyLit, Contract.undLit, undertakeAtom]))) hs
        · rintro ⟨m, hm, h2, h3, h4, h5, h6⟩
          refine (hmem _).2 (Or.inl ⟨m, hm, ?_, ?_⟩)
          · obtain ⟨A, hA⟩ := bodyLit_ground (W := W) (a := a) (l := m.lit F.text)
              (occurs_none.2 ((hF.imps b hb).anon m hm h2))
            have h7 := (isInstance_lit (W := W) (T := F.text)).2 ⟨h3, h5⟩
            rw [hA] at h7
            have h8 := h7.eq_of_up
            have h9 : a.bodyLit W (m.lit F.text) = ⟨m.neg, W.agentOf (a.val m.agent), A.up⟩ := by
              rw [← hA]; rfl
            rw [h9, h2, h4, ← h8]
          · rintro ⟨-, h7, h8⟩
            refine h6 ⟨(FContract.sig_reflexive hF).1 h7, ?_⟩
            have h9 : ts.map (Tm.map some) = [Tm.leaf p].map (Tm.map some) := by
              simpa [Atom.up, Tm.map] using h8
            exact List.map_injective_iff.2 Tm.map_some_injective h9
    pos := by
      intro l hl hn hp hne
      obtain ⟨A, hA, hi⟩ := (htrue l hl hp).1 ((hr.body _ (hbody l hl)).1 hn)
      obtain ⟨φ, ts⟩ := A
      obtain rfl : toPred F.text l.pred = φ := hi.1
      refine ⟨ts, (isInstance_lit.1 hi).2, ?_⟩
      rcases hA with hA | ⟨h1, h2⟩ | ⟨-, h1, -⟩
      · exact Or.inl hA
      · exact Or.inr ⟨(FContract.sig_reflexive hF).1 h1, h2⟩
      · exact absurd (toPred_inj (h1.trans (by simp [toPred]))) hne
    neg := by
      intro l hl hn hp hne ts hm h1
      refine (hr.body _ (hbody l hl)).2 hn ((htrue l hl hp).2 ⟨_, Or.inl h1, isInstance_lit.2 ⟨rfl, hm⟩⟩)
    comp := by
      intro l hl hn hco
      have hc' : (sig F.set).computable (a.bodyLit W (l.lit F.text)).atom.pred := (FContract.sig_computable hF).2 hco
      have h := (hr.body _ (hbody l hl)).1 hn
      rw [trueAt_iff, trueIn_base] at h
      rcases h with (⟨A, hA | ⟨hA, -⟩ | ⟨-, hA, -⟩, hi⟩ | ⟨A, ⟨hA, -⟩, -⟩ | ⟨-, ⟨φ, ts⟩, h1, hi⟩) | ⟨cl, h2, -⟩
      · exact absurd (hi.1 ▸ hc' : (sig F.set).computable A.pred) (sig_primitive_not_computable hF.wellFormed (hc.2 _ A hA))
      · exact absurd hA (sig_computable_not_reflexive hF.wellFormed (hi.1 ▸ hc'))
      · exact absurd (hi.1 ▸ hc' : (sig F.set).computable A.pred) (sig_primitive_not_computable hF.wellFormed (Or.inl hA))
      · exact absurd hA FContract.sig_counted
      · obtain rfl : toPred F.text l.pred = φ := hi.1
        exact ⟨ts, (isInstance_lit.1 hi).2, h1⟩
      · exact absurd h2 FContract.sig_clause
    person := by
      intro x hx
      have h1 := (hr.body _ (hbody _ hx)).1 rfl
      refine TrueAt.person hF.wellFormed (c := c) hc.1 (q := W.agentOf (a.val x)) ?_
      simpa [Act.bodyLit, FImp.person, FLit.lit, toPred] using h1
    typed := by
      intro x hx
      rw [← hty]
      exact ha.wellTyped x ((hvars x).2 hx) }

/-- What an act requires and changes. -/
theorem fire_of_act {a : Act TS Ag} (ha : a.IsAct W F.set) {c : Config Ag} (hc : NoPerson c ∧ ∀ p, ∀ A ∈ c p, (sig F.set).primitive A.pred)
    (hr : Ready W F.set c a) : ∃ C ∈ F.imps, Fire W F c (produce (sig F.set) c (a.head W (sig F.set))) C a.val
      (fun x => W.agentOf (a.val x)) (a.guards W) := by
  rcases act_cases ha with ⟨G, h⟩ | ⟨b, hb, -, h⟩
  · exact ⟨idle, List.mem_cons_self, fire_idle hF ha h c⟩
  · exact ⟨b.imp, List.mem_cons_of_mem _ (List.mem_map_of_mem hb), fire_of_imp hF ha hc hr hb h⟩

/-- A property of configurations of the atoms of the contract holds in every run, if it holds of the empty
configuration and an act keeps it. -/
theorem run_induction (r : Run W F.set P) (I : Config Ag → Prop) (h0 : I (fun _ => ∅))
    (h1 : ∀ c c' C val f Q, C ∈ F.imps → Fire W F c c' C val f Q → I c → I c') (n : ℕ) : I (r.state n).conf := by
  refine (r.induction (Inv := fun s => I s.conf)
    h0 ?_ n)
  intro n l hl ih
  have hstep := r.step n l hl
  cases l with
  | will p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih
  | unwill p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih
  | act a =>
    obtain ⟨hmt, hst⟩ := hstep.mayBeTaken
    obtain ⟨C, hC, hf⟩ := fire_of_act hF hmt.isAct ⟨r.noPerson hF.wellFormed n, r.primitive hF.wellFormed n⟩ hmt.ready
    rw [hst]
    exact h1 _ _ C _ _ _ hC hf ih

/-- An act that a run takes, by what it requires and changes. -/
theorem fire_of_takes (r : Run W F.set P) {n : ℕ} {a : Act TS Ag} (ht : r.Takes n a) :
    ∃ C ∈ F.imps, Fire W F (r.state n).conf (r.state (n + 1)).conf C a.val (fun x => W.agentOf (a.val x))
      (a.guards W) := by
  obtain ⟨hmt, hst⟩ := (r.step n _ ht).mayBeTaken
  rw [hst]
  exact fire_of_act hF hmt.isAct ⟨r.noPerson hF.wellFormed n, r.primitive hF.wellFormed n⟩ hmt.ready

end

end Grassroots.CSSN
