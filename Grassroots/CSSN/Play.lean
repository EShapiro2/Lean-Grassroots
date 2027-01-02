/-
Runs of a contract given by data, computed: a check, by computation, that an act may be taken in a state whose atoms
are a list, and the list after it.  With it Lean decides that a list of acts is taken in a run.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 06c348d1, sections/01b-contract-object.tex.
-/
import Grassroots.CSSN.Properties
import Grassroots.Calculus.Activity

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

variable {F : FContract}

/-! ## A world for the contract -/

/-- The world of the examples, with the canonical texts of Identity and of the contract as the values of the type
contract.  The even numbers are persons, and 1, 5, 9, … are operated agents. -/
def world (F : FContract) : World TS ℕ :=
  { Examples.W with
    hasType := fun t τ => match τ with
      | ExTy.agent => ∃ p, t = Tm.leaf p
      | ExTy.contract => ∃ G ∈ F.set, t = textTm G.text
      | ExTy.data => ∃ s, t = Tm.const (Const.str s)
    over_iff := by rintro τ rfl t; rfl
    no_agent := by
      intro τ hτ t ht p hp
      cases τ with
      | agent => exact hτ rfl
      | contract => obtain ⟨G, -, rfl⟩ := ht; simp [textTm] at hp
      | data => obtain ⟨s, rfl⟩ := ht; simp at hp
    inhabited := by
      intro τ
      cases τ with
      | agent => exact ⟨Tm.leaf 0, 0, rfl⟩
      | contract => exact ⟨textTm identity.text, identity, FContract.mem_set.2 (Or.inl rfl), rfl⟩
      | data => exact ⟨Tm.const (Const.str ""), "", rfl⟩
    count_val := fun _ h => h.elim }

theorem world_person {n : ℕ} : (world F).person n ↔ n % 2 = 0 := Iff.rfl
theorem world_operated {n : ℕ} : (world F).operated n ↔ n % 4 = 1 := Iff.rfl

/-- The assumptions of Definition (Operational semantics) hold of this world and the contract with Identity. -/
theorem world_setting (hF : F.Ok) : Setting (world F) F.set where
  wf := hF.wellFormed
  contract_values := by rintro τ rfl t; rfl
  comp_local := fun _ _ _ _ _ _ _ _ => Iff.rfl
  comp_functional := fun _ _ _ _ _ _ _ h => absurd h (by intro h; exact h)

/-! ## The state as a list -/

/-- A ground argument: an agent or a name. -/
inductive Arg
  | ag (n : ℕ)
  | str (s : String)
  deriving DecidableEq

def Arg.tm : Arg → Tm ℕ
  | .ag n => Tm.leaf n
  | .str s => Tm.const (.str s)

theorem Arg.tm_inj : Function.Injective Arg.tm := by
  intro a b h
  cases a <;> cases b <;> simp_all [Arg.tm]

def Arg.isStr : Arg → Bool
  | .ag _ => false
  | .str _ => true

def Arg.agent : Arg → ℕ
  | .ag n => n
  | .str _ => 0

/-- An atom at an agent. -/
abbrev Row := ℕ × String × List Arg

/-- The values of the variables of an act. -/
abbrev Vals := List (Var × Arg)
def Vals.val (g : Vals) (x : Var) : Arg := (g.lookup x).getD (.ag 0)
def Vals.at (g : Vals) (x : Var) : ℕ := (g.val x).agent

def fits (g : Vals) : List FArg → List Arg → Bool
  | [], [] => true
  | .var x :: as, t :: ts => decide (t = g.val x) && fits g as ts
  | .any :: as, _ :: ts => fits g as ts
  | .str s :: as, t :: ts => decide (t = .str s) && fits g as ts
  | _, _ => false

theorem fits_iff {g : Vals} : ∀ {as : List FArg} {ts : List Arg},
    fits g as ts = true ↔ Match (fun x => (g.val x).tm) as (ts.map Arg.tm)
  | [], [] => by simp [fits, Match]
  | [], t :: ts => by simp [fits, Match]
  | a :: as, [] => by cases a <;> simp [fits, Match]
  | a :: as, t :: ts => by
    have ih := fits_iff (g := g) (as := as) (ts := ts)
    cases a <;> simp only [fits, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, Match, List.forall₂_cons,
      MatchArg, true_and]
    · exact and_congr_left fun _ => Arg.tm_inj.eq_iff.symm
    · exact and_congr_left fun _ => (Arg.tm_inj.eq_iff (b := Arg.str _)).symm

/-- The value of an argument. -/
def FArg.at (g : Vals) : FArg → Arg
  | .var x => g.val x
  | .any => .str ""
  | .str s => .str s

/-- The atoms after an act of the implication `C`. -/
def next (C : FImp) (g : Vals) (db : List Row) : List Row :=
  db.filter (fun r => decide (∀ l ∈ C.head, l.neg = true → l.pred = r.2.1 → g.at l.agent = r.1 →
    fits g l.args r.2.2 = false)) ++
  (C.head.filter fun l => !l.neg).map fun l => (g.at l.agent, l.pred, l.args.map (FArg.at g))

/-- The literal is true, in the state with the atoms `db`. -/
def LitOk (F : FContract) (g : Vals) (db : List Row) (l : FLit) : Prop :=
  if l.pred = "person" then l.args = [] ∧ (l.neg = false ↔ g.at l.agent % 2 = 0)
  else FImp.FPrim F l.pred ∧ l.pred ≠ "undertake" ∧
    if l.neg then ¬ FImp.FRefl F l.pred ∧ ∀ r ∈ db, r.1 = g.at l.agent → r.2.1 = l.pred → fits g l.args r.2.2 = false
    else ∃ r ∈ db, r.1 = g.at l.agent ∧ r.2.1 = l.pred ∧ fits g l.args r.2.2 = true
instance (g db l) : Decidable (LitOk F g db l) := by unfold LitOk; infer_instance

/-- An act of the implication `C` may be taken by agents of `V`, those of `U` having undertaken the contract. -/
structure Takes (F : FContract) (V U : List ℕ) (db : List Row) (C : FImp) (g : Vals) : Prop where
  mem : F.HasImp C
  typed : ∀ x ∈ C.vars, (C.ty x = .agent ∧ g.val x = .ag (g.at x) ∧ g.at x ∈ V) ∨
    (C.ty x = .data ∧ (g.val x).isStr = true)
  inj : ∀ x ∈ C.vars, ∀ y ∈ C.vars, C.ty x = .agent → C.ty y = .agent → x ≠ y → g.at x ≠ g.at y
  heads : ∀ l ∈ C.head, l.pred ≠ "undertake" ∧ (l.neg = false → l.args.map (FArg.at g) ≠ [.ag (g.at l.agent)])
  body : ∀ l ∈ C.body, LitOk F g db l
  parts : ∀ x ∈ C.agents, (C.Creates x ∧ g.at x % 2 = 1 ∧ g.at x ∉ U) ∨ (¬ C.Creates x ∧ g.at x ∈ U)
  guards : ∀ x ∈ C.guards, g.at x % 2 = 0 ∨ (g.at x % 4 = 1 ∧ g.at x ∈ U)

instance (V U db C g) : Decidable (Takes F V U db C g) := decidable_of_iff
  (F.HasImp C ∧ (∀ x ∈ C.vars, (C.ty x = .agent ∧ g.val x = .ag (g.at x) ∧ g.at x ∈ V) ∨
    (C.ty x = .data ∧ (g.val x).isStr = true)) ∧
    (∀ x ∈ C.vars, ∀ y ∈ C.vars, C.ty x = .agent → C.ty y = .agent → x ≠ y → g.at x ≠ g.at y) ∧
    (∀ l ∈ C.head, l.pred ≠ "undertake" ∧ (l.neg = false → l.args.map (FArg.at g) ≠ [.ag (g.at l.agent)])) ∧
    (∀ l ∈ C.body, LitOk F g db l) ∧
    (∀ x ∈ C.agents, (C.Creates x ∧ g.at x % 2 = 1 ∧ g.at x ∉ U) ∨ (¬ C.Creates x ∧ g.at x ∈ U)) ∧
    (∀ x ∈ C.guards, g.at x % 2 = 0 ∨ (g.at x % 4 = 1 ∧ g.at x ∈ U)))
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-! ## Taking an act -/

section
variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- A ready act over `P` whose guards are persons, or operated agents with a local state, comes to be taken. -/
theorem reach_act {s : State TS Ag} {a : Act TS Ag} (ha : a.IsAct W 𝒢) (ho : (a.volition W (sig 𝒢)).Over P)
    (hr : Ready W 𝒢 s.conf a) {L : List Ag} (hL : ∀ q ∈ a.guards W, q ∈ L)
    (hg : ∀ q ∈ a.guards W, W.person q ∨ W.operated q ∧ s.conf q ≠ ∅) :
    ∃ s', Reach W 𝒢 P s s' ∧ s'.conf = produce (sig 𝒢) s.conf (a.head W (sig 𝒢)) := by
  have key : ∀ L : List Ag, ∃ s1, Reach W 𝒢 P s s1 ∧ s1.conf = s.conf ∧
      ∀ q ∈ L, q ∈ a.guards W → (q, a.volition W (sig 𝒢)) ∈ s1.wills := by
    intro L
    induction L with
    | nil => exact ⟨s, Relation.ReflTransGen.refl, rfl, by simp⟩
    | cons q L ih =>
      obtain ⟨s1, h1, h2, h3⟩ := ih
      by_cases hq : q ∈ a.guards W
      · obtain ⟨s2, h4, h5, h6, h7⟩ := reach_will (Q := fun _ => True) s1 ⟨a, ha, rfl, hq⟩ ho (by rw [h2]; exact hg q hq)
        refine ⟨s2, h1.trans h4.reach, h5.trans h2, fun q' h8 h9 => ?_⟩
        rcases List.mem_cons.1 h8 with rfl | h8
        · exact h6
        · exact h7 (h3 q' h8 h9)
      · refine ⟨s1, h1, h2, fun q' h8 h9 => ?_⟩
        rcases List.mem_cons.1 h8 with rfl | h8
        · exact absurd h9 hq
        · exact h3 q' h8 h9
  obtain ⟨s1, h1, h2, h3⟩ := key L
  refine ⟨_, h1.trans (Reach.step (.act ⟨ha, ho.1, h2 ▸ hr, fun q hq => h3 q (hL q hq) hq⟩)), ?_⟩
  rw [h2]
end

/-- The state `s` of a run over `V` has the atoms `db`, and the agents of `U` have undertaken the contract. -/
structure Rep (F : FContract) (V U : List ℕ) (db : List Row) (s : State TS ℕ) : Prop where
  reach : Reach (world F) F.set {p | p ∈ V} State.initial s
  rows : ∀ p t ts, t ≠ "undertake" → (Has F s.conf p t ts ↔ ∃ as, (p, t, as) ∈ db ∧ ts = as.map Arg.tm)
  undertaken : ∀ p ∈ U, Undertaken s.conf p F.text ∧ Undertaken s.conf p TI
  empty : ∀ p, p ∉ U → s.conf p = ∅

theorem rep_initial (V : List ℕ) : Rep F V [] [] State.initial where
  reach := Relation.ReflTransGen.refl
  rows := by simp [Has, State.initial]
  undertaken := by simp
  empty := fun _ _ => rfl

/-- The state is one of a run. -/
theorem Rep.run {V U db s} (h : Rep F V U db s) : ∃ (r : Run (world F) F.set {p | p ∈ V}) (n : ℕ), r.state n = s := by
  obtain ⟨r, n, -, -, -, h1, -⟩ := (Run.empty (world F) F.set {p | p ∈ V}).exists_reach (L := 0) rfl (by simp) h.reach
  exact ⟨r, n, h1⟩

variable (hF : F.Ok)
include hF

/-- A person undertakes Identity and the contract. -/
theorem Rep.undertake {V U db s} (h : Rep F V U db s) {p : ℕ} (hp : p ∈ V) (h2 : p % 2 = 0) :
    ∃ s', Rep F V (p :: U) db s' := by
  by_cases hU : p ∈ U
  · exact ⟨s, h.reach, h.rows, fun q hq => h.undertaken q (by rcases List.mem_cons.1 hq with rfl | hq <;> assumption),
      fun q hq => h.empty q fun h => hq (List.mem_cons_of_mem _ h)⟩
  have hW := hF.wellFormed
  have one : ∀ {K : Contract TS} {s : State TS ℕ}, K ∈ F.set → (∀ T ∈ K.supers, Undertaken s.conf p T) →
      ¬ Undertaken s.conf p K.text → ∃ s', Reach (world F) F.set {p | p ∈ V} s s' ∧
        ∀ q A, A ∈ s'.conf q ↔ A ∈ s.conf q ∨ q = p ∧ A = undertakeAtom K.text := by
    intro K s hK h3 h4
    obtain ⟨s', h5, h6⟩ := reach_act (undertakeAct_isAct (W := world F) hW hK p)
      (undertakeAct_volition_over (V := {p | p ∈ V}) hW hK hp) (undertakeAct_ready hW hK h2 h3 h4) (L := [p])
      (by rw [undertakeAct_guards]; rintro q rfl; exact List.mem_singleton_self _)
      (by rw [undertakeAct_guards]; rintro q rfl; exact Or.inl h2)
    refine ⟨s', h5, fun q A => ?_⟩
    rw [h6, undertakeAct_head hW]
    exact produce_undertake hW
  have he := h.empty p hU
  obtain ⟨s1, h3, h4⟩ := one (K := identity) (s := s) (FContract.mem_set.2 (Or.inl rfl)) (by simp [identity])
    (by simp [Undertaken, he])
  obtain ⟨s2, h5, h6⟩ := one (K := F.contract) (s := s1) (FContract.mem_set.2 (Or.inr rfl))
    (by intro T hT; obtain rfl := List.mem_singleton.1 hT; exact (h4 p _).2 (Or.inr ⟨rfl, rfl⟩))
    (by
      intro h7
      rcases (h4 p _).1 h7 with h7 | ⟨-, h7⟩
      · simp [he] at h7
      · simp only [undertakeAtom, textTm, Atom.mk.injEq, List.cons.injEq, Tm.const.injEq, Const.text.injEq, and_true,
          true_and] at h7
        exact hF.text h7)
  have key : ∀ q A, A ∈ s2.conf q ↔ A ∈ s.conf q ∨ q = p ∧ (A = undertakeAtom TI ∨ A = undertakeAtom F.text) := by
    intro q A
    rw [h6, h4, or_assoc, ← and_or_left]
    rfl
  refine ⟨s2, (h.reach.trans h3).trans h5, fun q t ts ht => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [← h.rows q t ts ht, Has, key]
    refine or_iff_left ?_
    rintro ⟨-, h7 | h7⟩ <;> exact ht (toPred_inj ((congrArg Atom.pred h7).trans (by simp [toPred, undertakeAtom])))
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨(key _ _).2 (Or.inr ⟨rfl, Or.inr rfl⟩), (key _ _).2 (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨(key _ _).2 (Or.inl (h.undertaken q hq).1), (key _ _).2 (Or.inl (h.undertaken q hq).2)⟩
  · simp only [List.mem_cons, not_or] at hq
    refine Set.eq_empty_iff_forall_notMem.2 fun A hA => ?_
    rcases (key q A).1 hA with h7 | h7
    · rw [h.empty q hq.2] at h7; exact h7
    · exact hq.1 h7.1

/-- An act that may be taken by the check is taken, and the atoms after it are those of `next`. -/
theorem Rep.act {V U db s} (h : Rep F V U db s) {C : FImp} {g : Vals} (ht : Takes F V U db C g) :
    ∃ s', Rep F V ((C.agents.filter fun x => C.Creates x).map g.at ++ U) (next C g db) s' := by
  have hW := hF.wellFormed
  obtain ⟨b, hb, rfl⟩ := ht.mem
  set C := b.imp with hC
  let a : Act TS ℕ := ⟨F.contract, F.contract.withUndertakings (C.imp F.text), fun x => (g.val x).tm⟩
  have hok := hF.imps b hb
  have hvars : ∀ x, x ∈ a.imp.vars ↔ x ∈ C.vars := fun x => by
    show x ∈ (F.contract.withUndertakings (C.imp F.text)).vars ↔ _
    rw [Contract.withUndertakings_vars, FImp.mem_vars]
  have hav : ∀ x ∈ C.agents, x ∈ C.vars := fun x hx => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact mem_vars_agent (List.mem_append.1 hl)
  have hag : ∀ x ∈ C.vars, C.ty x = .agent → (g.val x).tm = Tm.leaf (g.at x) := by
    intro x hx hty
    rcases ht.typed x hx with ⟨-, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; rfl
    · rw [hty] at h1; cases h1
  have hval : ∀ x ∈ C.agents, (world F).agentOf (a.val x) = g.at x := fun x hx => by
    show (world F).agentOf (g.val x).tm = _
    rw [hag x (hav x hx) (hok.agents x hx)]; exact World.agentOf_leaf _ _
  have hparts : ∀ q, q ∈ a.participants (world F) ↔ ∃ x ∈ C.agents, g.at x = q := by
    intro q
    show (∃ x ∈ (F.contract.withUndertakings (C.imp F.text)).agents, _) ↔ _
    simp only [Contract.withUndertakings_agents, FImp.mem_agents]
    exact exists_congr fun x => and_congr_right fun hx => by rw [hval x hx]
  have hguards : ∀ q, q ∈ a.guards (world F) ↔ ∃ x ∈ C.guards, g.at x = q := by
    intro q
    refine exists_congr fun x => and_congr_right fun hx => ?_
    rw [hval x (hok.guards x hx)]
  have hcreates : ∀ x, a.imp.Creates x ↔ C.Creates x := fun x =>
    Contract.withUndertakings_creates.trans FImp.creates_iff
  have hU : ∀ x ∈ C.agents, C.Creates x ∨ g.at x ∈ U := fun x hx => (ht.parts x hx).imp (fun h => h.1) (fun h => h.2)
  have hpred : ∀ l ∈ C.head, (a.bodyLit (world F) (l.lit F.text)).atom.pred ≠ Pred.undertake := fun l hl e =>
    (ht.heads l hl).1 (toPred_inj (e.trans (by simp [toPred])))
  have hlit : ∀ x T, C.Creates x → a.bodyLit (world F) (Contract.undLit x T) = ⟨false, g.at x, undertakeAtom T⟩ := by
    intro x T hx
    simp only [Act.bodyLit, Contract.undLit, hval x hx.2.1]
    simp [undertakeAtom, textTm]
  have hund : ∀ q T, a.Undertakes (world F) (sig F.set) q T ↔
      (∃ x, C.Creates x ∧ g.at x = q) ∧ (T = F.text ∨ T = TI) := by
    intro q T
    rw [Act.Undertakes, Act.mem_head]
    constructor
    · rintro ⟨m, hm, h1, -⟩
      rcases Contract.mem_withUndertakings_head.1 hm with h2 | ⟨x, hx, -, T', hT', rfl⟩
      · obtain ⟨l, hl, rfl⟩ := FImp.mem_head.1 h2
        exact absurd (congrArg (fun l : GLit ℕ => l.atom.pred) h1) (hpred l hl)
      · have hx := FImp.creates_iff.1 hx
        rw [hlit x T' hx] at h1
        simp only [Lit.mk.injEq, undertakeAtom, textTm, Atom.mk.injEq, List.cons.injEq, Tm.const.injEq,
          Const.text.injEq, and_true, true_and] at h1
        obtain ⟨h3, rfl⟩ := h1
        refine ⟨⟨x, hx, h3⟩, ?_⟩
        simpa [FContract.contract] using hT'
    · rintro ⟨⟨x, hx, rfl⟩, hT⟩
      refine ⟨Contract.undLit x T, Contract.mem_withUndertakings_head.2 (Or.inr ⟨x, FImp.creates_iff.2 hx, ?_, T, ?_, rfl⟩),
        hlit x T hx, fun h1 => ?_⟩
      · obtain ⟨l, hl, h1⟩ := List.mem_map.1 hx.2.1
        rcases List.mem_append.1 hl with hl | hl
        · exact ⟨_, FImp.lit_mem_head.2 hl, h1⟩
        · exact absurd ⟨l, hl, Or.inl h1⟩ hx.2.2.2
      · simpa [FContract.contract] using hT
      · exact sig_not_reflexive_undertake hW h1.2.1
  have hact : a.IsAct (world F) F.set := by
    refine Act.IsAct.of_injective hW (FContract.mem_set.2 (Or.inr rfl)) (Or.inr ⟨_, List.mem_map_of_mem hb, rfl⟩) ?_ ?_
    · intro x hx
      show (world F).hasType (g.val x).tm (C.ty x)
      rcases ht.typed x ((hvars x).1 hx) with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨_, rfl⟩
      · rw [h1]
        cases h3 : g.val x with
        | ag n => rw [h3] at h2; cases h2
        | str s => exact ⟨s, rfl⟩
    · intro x hx y hy tx ty hxy
      have hx := (hvars x).1 hx
      have hy := (hvars y).1 hy
      show (g.val x).tm ≠ (g.val y).tm
      rw [hag x hx tx, hag y hy ty]
      exact fun h => ht.inj x hx y hy tx ty hxy (Tm.leaf.inj h)
  have hnp : NoPerson s.conf ∧ ∀ p, ∀ A ∈ s.conf p, (sig F.set).primitive A.pred := by
    obtain ⟨r, n, rfl⟩ := h.run
    exact ⟨r.noPerson hW n, r.primitive hW n⟩
  have hready : Ready (world F) F.set s.conf a := by
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_, fun q T hu K hK hT => ?_⟩
    · intro l hl
      obtain ⟨m, hm, rfl⟩ := Act.mem_body.1 hl
      obtain ⟨l, hlb, rfl⟩ := FImp.mem_body.1 hm
      clear hl
      have hal : (world F).agentOf (a.val l.agent) = g.at l.agent := hval _ (mem_agents_of (Or.inr hlb))
      have h1 := ht.body l hlb
      show (l.neg = false → TrueAt _ _ _ ((world F).agentOf (a.val l.agent)) _) ∧
        (l.neg = true → ¬ TrueAt _ _ _ ((world F).agentOf (a.val l.agent)) _)
      rw [hal]
      by_cases hpe : l.pred = "person"
      · simp only [LitOk, hpe, ite_true] at h1
        have he : (a.bodyLit (world F) (l.lit F.text)).atom = ⟨Pred.person, []⟩ := by
          simp [Act.bodyLit, FLit.lit, hpe, h1.1, toPred]
        rw [he]
        refine ⟨fun hn => trueAt_person (h1.2.1 hn), fun hn h3 => ?_⟩
        have := h1.2.2 (TrueAt.person hW hnp.1 h3)
        rw [this] at hn; cases hn
      · simp only [LitOk, hpe, ite_false] at h1
        obtain ⟨h3, h4, h1⟩ := h1
        rw [trueAt_uncounted hW (by exact (FContract.sig_primitive hF).2 h3) FContract.sig_counted, TrueIn]
        refine ⟨fun hn => ?_, fun hn => ?_⟩
        · simp only [hn, Bool.false_eq_true, ite_false] at h1
          obtain ⟨⟨p, t, as⟩, h5, rfl, rfl, h6⟩ := h1
          exact ⟨_, Or.inl ((h.rows _ _ _ h4).2 ⟨as, h5, rfl⟩), isInstance_lit.2 ⟨rfl, fits_iff.1 h6⟩⟩
        · simp only [hn, ite_true] at h1
          rintro ⟨⟨φ, ts⟩, hA, hi⟩
          obtain rfl : toPred F.text l.pred = φ := hi.1
          rcases hA with hA | ⟨hA, -⟩ | ⟨-, hA, -⟩
          · obtain ⟨as, h5, rfl⟩ := (h.rows _ _ _ h4).1 hA
            have := h1.2 _ h5 rfl rfl
            rw [← Bool.not_eq_true, fits_iff] at this
            exact this (isInstance_lit.1 hi).2
          · exact h1.1 ((FContract.sig_reflexive hF).1 hA)
          · exact hpe (toPred_inj (hA.trans (by simp [toPred])))
    · obtain ⟨x, hx, rfl⟩ := (hparts q).1 hq
      rcases hU x hx with h1 | h1
      · exact Or.inr ((hund _ _).2 ⟨⟨x, h1, rfl⟩, Or.inl rfl⟩)
      · exact Or.inl (h.undertaken _ h1).1
    · obtain ⟨x, hx, rfl⟩ := hq
      have hx := (hcreates x).1 hx
      rw [hval x hx.2.1]
      have h2 : g.at x % 2 = 1 ∧ g.at x ∉ U := by
        rcases ht.parts x hx.2.1 with h1 | h1
        · exact h1.2
        · exact absurd hx h1.1
      exact ⟨fun h3 => by have := world_person.1 h3; omega, h.empty _ h2.2⟩
    · obtain ⟨⟨x, hx, rfl⟩, h1⟩ := (hund _ _).1 hu
      refine ⟨fun T' hT' => Or.inr ((hund _ _).2 ⟨⟨x, hx, rfl⟩, ?_⟩), fun _ h2 => absurd ?_ h2⟩
      · rcases FContract.mem_set.1 hK with rfl | rfl
        · simp [identity] at hT'
        · exact Or.inr (List.mem_singleton.1 hT')
      · exact ⟨x, (hcreates x).2 hx, hval x hx.2.1⟩
  have hover : (a.volition (world F) (sig F.set)).Over {p | p ∈ V} := by
    have hin : ∀ x ∈ C.vars, C.ty x = .agent → g.at x ∈ V := by
      intro x hx hty
      rcases ht.typed x hx with h1 | ⟨h1, -⟩
      · exact h1.2.2
      · rw [hty] at h1; cases h1
    refine Act.volition_over hW hact.mem hact.impIn hact.wellTyped (fun q hq => ?_) (fun l0 hl0 _ _ t htt q hq => ?_)
    · obtain ⟨x, hx, rfl⟩ := (hparts q).1 hq
      exact hin x (hav x hx) (hok.agents x hx)
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 htt
      obtain ⟨v, hv, hqv⟩ := occurs_bodyVal hq
      have hvv := (hvars v).1 (Act.occurs_vars (Or.inr hl0) ht0 hv)
      have hqv : (g.val v).tm.Occurs q := hqv
      rcases ht.typed v hvv with ⟨h1, h2, h3⟩ | ⟨-, h2⟩
      · rw [h2] at hqv
        rw [Tm.occurs_leaf.1 hqv]; exact h3
      · cases h3 : g.val v with
        | ag n => rw [h3] at h2; cases h2
        | str s => rw [h3] at hqv; simp [Arg.tm] at hqv
  obtain ⟨s', h1, h2⟩ := reach_act hact hover hready (L := C.guards.map g.at)
    (fun q hq => by obtain ⟨x, hx, rfl⟩ := (hguards q).1 hq; exact List.mem_map_of_mem hx)
    (fun q hq => by
      obtain ⟨x, hx, rfl⟩ := (hguards q).1 hq
      rcases ht.guards x hx with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · refine Or.inr ⟨h3, fun h5 => ?_⟩
        have := (h.undertaken _ h4).1
        rw [Undertaken, h5] at this
        exact this)
  have hf := fire_of_imp hF hact hnp hready hb rfl
  refine ⟨s', h.reach.trans h1, fun p t ts hne => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [h2, hf.after p t ts hne]
    have hat : ∀ as : List FArg, (as.map (FArg.at g)).map Arg.tm = as.map (FArg.val a.val) := by
      intro as
      rw [List.map_map]
      exact List.map_congr_left fun x _ => by cases x <;> rfl
    have hvh : ∀ l ∈ C.head, (world F).agentOf (a.val l.agent) = g.at l.agent := fun l hl =>
      hval _ (mem_agents_of (Or.inl hl))
    simp only [next, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq, or_and_right, exists_or]
    refine or_congr ?_ ?_
    · rw [h.rows p t ts hne]
      constructor
      · rintro ⟨⟨as, h3, rfl⟩, h4⟩
        refine ⟨as, ⟨h3, fun l hl hn he hp => ?_⟩, rfl⟩
        have := h4 l hl hn he ((hvh l hl).trans hp)
        rw [← Bool.not_eq_true, fits_iff]
        exact this
      · rintro ⟨as, ⟨h3, h4⟩, rfl⟩
        refine ⟨⟨as, h3, rfl⟩, fun l hl hn he hp hm => ?_⟩
        have := h4 l hl hn he ((hvh l hl).symm.trans hp)
        rw [← Bool.not_eq_true, fits_iff] at this
        exact this hm
    · constructor
      · rintro ⟨l, hl, hn, he, hp, hm, -⟩
        refine ⟨_, ⟨l, ⟨hl, by simp [hn]⟩, ?_⟩, ((match_val (hok.anon l hl hn)).1 hm).trans (hat _).symm⟩
        rw [← hvh l hl, ← he, ← hp]
      · rintro ⟨as, ⟨l, ⟨hl, hn⟩, h3⟩, rfl⟩
        simp only [Prod.mk.injEq] at h3
        obtain ⟨h3, h4, rfl⟩ := h3
        have hn : l.neg = false := by simpa using hn
        refine ⟨l, hl, hn, h4, (hvh l hl).trans h3, (match_val (hok.anon l hl hn)).2 (hat _), ?_⟩
        rintro ⟨-, h5⟩
        refine (ht.heads l hl).2 hn (List.map_injective_iff.2 Arg.tm_inj (h5.trans ?_))
        rw [← h3]; rfl
  · have hun : ∀ T, Undertaken s'.conf p T ↔ Undertaken s.conf p T ∨ a.Undertakes (world F) (sig F.set) p T := by
      intro T
      have he : (undertakeAtom T : Atom (Tm (Option ℕ))) = (undertakeAtom T : GAtom ℕ).up := by
        simp [Atom.up, undertakeAtom, textTm, Tm.map]
      rw [Undertaken, h2, mem_produce_iff (fun _ _ _ _ => FContract.sig_counted), Act.Undertakes, he]
      refine or_congr (and_iff_left ?_) Iff.rfl
      intro l hl hn _ hi
      obtain ⟨m, hm, rfl, -⟩ := Act.mem_head.1 hl
      rcases Contract.mem_withUndertakings_head.1 hm with h3 | ⟨x, -, -, T', -, rfl⟩
      · obtain ⟨l, hlh, rfl⟩ := FImp.mem_head.1 h3
        exact hpred l hlh hi.1
      · cases hn
    rw [hun, hun]
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      have hx : C.Creates x := by simpa using (List.mem_filter.1 hx).2
      exact ⟨Or.inr ((hund _ _).2 ⟨⟨x, hx, rfl⟩, Or.inl rfl⟩), Or.inr ((hund _ _).2 ⟨⟨x, hx, rfl⟩, Or.inr rfl⟩)⟩
    · exact ⟨Or.inl (h.undertaken p hp).1, Or.inl (h.undertaken p hp).2⟩
  · rw [h2, produce_of_not_participant, h.empty p fun h3 => hp (List.mem_append_right _ h3)]
    intro h3
    obtain ⟨x, hx, rfl⟩ := (hparts p).1 h3
    rcases hU x hx with h4 | h4
    · exact hp (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, by simpa using h4⟩)))
    · exact hp (List.mem_append_right _ h4)

/-- The agents that have undertaken the contract and the atoms, after the acts of a list, if each may be taken. -/
def plays (F : FContract) (V : List ℕ) : List (FImp × Vals) → List ℕ × List Row → Option (List ℕ × List Row)
  | [], S => some S
  | (C, g) :: l, (U, db) => if Takes F V U db C g then
      plays F V l ((C.agents.filter fun x => C.Creates x).map g.at ++ U, next C g db) else none

theorem Rep.plays {V : List ℕ} : ∀ (l : List (FImp × Vals)) {U db S s}, Rep F V U db s →
    plays F V l (U, db) = some S → ∃ s', Rep F V S.1 S.2 s'
  | [], _, _, _, s, h, e => by cases e; exact ⟨s, h⟩
  | (C, g) :: l, U, db, S, s, h, e => by
    unfold CSSN.plays at e
    split at e
    · next ht =>
      obtain ⟨s', h'⟩ := h.act hF ht
      exact Rep.plays l h' e
    · cases e

theorem Rep.persons {V : List ℕ} : ∀ (l : List ℕ), (∀ p ∈ l, p ∈ V ∧ p % 2 = 0) → ∃ s, Rep F V l [] s
  | [], _ => ⟨_, rep_initial V⟩
  | p :: l, h => by
    obtain ⟨s, h'⟩ := Rep.persons l fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact h'.undertake hF (h p List.mem_cons_self).1 (h p List.mem_cons_self).2

/-- After the acts of a list that may each be taken there is a run with the atoms computed. -/
theorem exists_run {V U : List ℕ} {l : List (FImp × Vals)} {S : List ℕ × List Row} (hU : ∀ p ∈ U, p ∈ V ∧ p % 2 = 0)
    (e : plays F V l (U, []) = some S) : ∃ (r : Run (world F) F.set {p | p ∈ V}) (n : ℕ),
      ∀ p t ts, t ≠ "undertake" → (Has F (r.state n).conf p t ts ↔ ∃ as, (p, t, as) ∈ S.2 ∧ ts = as.map Arg.tm) := by
  obtain ⟨s, h⟩ := Rep.persons hF U hU
  obtain ⟨s', h'⟩ := h.plays hF l e
  obtain ⟨r, n, h1⟩ := h'.run
  exact ⟨r, n, h1 ▸ h'.rows⟩

end Grassroots.CSSN
