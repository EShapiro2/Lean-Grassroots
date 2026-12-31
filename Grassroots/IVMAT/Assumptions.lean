/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 over the contracts of the
Calculus: the acts of `𝒢` over `P` have what the proofs of Section 4 assume of them, so its theorems
hold of the contracts of the Calculus.
Source: EShapiro2/IVMAT, commit 48e5add, sections/cvgi.tex and sections/cvgi-correct.tex.
-/
import Grassroots.Calculus.Countable
import Grassroots.Calculus.NoGuard
import Grassroots.IVMAT.Conflict
import Grassroots.IVMAT.Complete
import Grassroots.IVMAT.Eventual
import Grassroots.IVMAT.Insufficient

namespace Grassroots.IVMAT

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag)

/-! ## The agents of an act, and those that its conditions name -/

/-- The agents of a volition: its participants and the agents that occur in its head. -/
def AgentOf (i : Volition TS Ag) (q : Ag) : Prop :=
  q ∈ i.parts ∨ ∃ l ∈ i.head, ∃ t ∈ l.atom.args, t.Occurs (some q)

/-- "The conditions on `x` name an agent `z` if `z` occurs in a primitive atom of `B_x`."
Difference: none. -/
def NamedAt (a : Act TS Ag) (x z : Ag) : Prop :=
  ∃ l ∈ a.body W, l.neg = false ∧ l.agent = x ∧ (sig 𝒢).primitive l.atom.pred ∧
    ∃ t ∈ l.atom.args, t.Occurs (some z)

/-- The participants for the initiators of the implication of the act, which has one variable in place of
each set of variables over agents with one value. -/
def InitiatorAt (a : Act TS Ag) (x : Ag) : Prop :=
  ∃ v, (a.merged (sig 𝒢)).Initiator (sig 𝒢) v ∧ W.agentOf (a.val v) = x

/-- The body has `x:person`. -/
def PersonIn (a : Act TS Ag) (x : Ag) : Prop := (⟨false, x, personAtom⟩ : PLit Ag) ∈ a.body W

/-- "A guard of `C` that is an initiator of `C` is a first proposer of `C`."  "By W7 also, one of two holds of
each other agent `z` of `C` or of `H` that `C` does not create:" "the conditions on `y` name `z`; or" "`z` is
a guard of `C` and `B` has `y:person` and `z:person`, so `y` and `z` meet."  Lean has the second sentence in the definition, and `firstProposer_of` proves it.
Difference: representation.  Decision 149. -/
structure FirstProposer (a : Act TS Ag) (y : Ag) : Prop where
  guard : y ∈ a.guards W
  initiator : InitiatorAt W 𝒢 a y
  records : ∀ z, AgentOf (a.volition W (sig 𝒢)) z → z ≠ y → z ∉ a.created W →
    NamedAt W 𝒢 a y z ∨ (z ∈ a.guards W ∧ PersonIn W a y ∧ PersonIn W a z)

section
variable {W 𝒢 P} (hS : ContractSet.WellFormed 𝒢)

theorem merged_vars {a : Act TS Ag} {v : Var} (hv : v ∈ (a.merged (sig 𝒢)).vars) : v ∈ a.imp.vars := by
  have rep : ∀ {u}, u ∈ a.imp.vars → a.imp.rep a.val u ∈ a.imp.vars := by
    intro u hu
    by_cases ho : TS.overAgents (a.imp.ty u)
    · exact (Imp.rep_spec hu ho).1
    · rwa [Imp.rep_of_not (fun h => ho h.2)]
  have key : ∀ b : BLit, b ∈ a.imp.head ∨ b ∈ a.imp.body →
      ((Lit.ren (a.imp.rep a.val) b).agent = v ∨
        ∃ t ∈ (Lit.ren (a.imp.rep a.val) b).atom.args, t.Occurs (some v)) → v ∈ a.imp.vars := by
    rintro b hb (rfl | ⟨t, ht, ho⟩)
    · exact rep (Imp.agents_subset_vars (hb.imp (fun h => ⟨b, h, rfl⟩) (fun h => ⟨b, h, rfl⟩)))
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht
      obtain ⟨u, hu, hv⟩ := Tm.occurs_map.1 ho
      cases u with
      | none => simp at hv
      | some u =>
        simp only [Option.map_some, Option.some.injEq] at hv
        exact hv ▸ rep (Act.occurs_vars hb (by assumption) hu)
  rcases hv with (⟨l, hl, h⟩ | ⟨l, hl, h⟩) | h
  · obtain ⟨b, hb, rfl, -⟩ := Imp.mem_merge_head.1 hl
    exact key b (Or.inl hb) h
  · obtain ⟨b, hb, rfl⟩ := Imp.mem_merge_body.1 hl
    exact key b (Or.inr hb) h
  · obtain ⟨y, hy, rfl⟩ := Imp.mem_merge_guards.1 h
    exact rep (Or.inr hy)

theorem merged_occurs {a : Act TS Ag} {v : Var} {l : BLit}
    (hl : l ∈ (a.merged (sig 𝒢)).head ∨ l ∈ (a.merged (sig 𝒢)).body) {t : Tm (Option Var)}
    (ht : t ∈ l.atom.args) (ho : t.Occurs (some v)) : v ∈ (a.merged (sig 𝒢)).vars :=
  Act.occurs_vars hl ht ho

/-- The value of an agent of the merged implication is an agent. -/
theorem merged_val {a : Act TS Ag} (ha : a.IsAct W 𝒢) {v : Var}
    (hv : v ∈ (a.merged (sig 𝒢)).agents) : a.val v = Tm.leaf (W.agentOf (a.val v)) := by
  obtain ⟨p, hp⟩ := (W.over_iff _ (ha.wf.form.agents v hv) _).1
    (ha.wellTyped v (merged_vars (Imp.agents_subset_vars hv)))
  rw [hp]; rfl

/-- What an agent that is an initiator has of the agents in the value of a variable, by W7. -/
theorem given_named {a : Act TS Ag} (ha : a.IsAct W 𝒢) {x v : Var}
    (h : (a.merged (sig 𝒢)).GivenBy (sig 𝒢) x v) (hv : v ∈ (a.merged (sig 𝒢)).vars) {q : Ag}
    (hq : (a.val v).Occurs q) :
    NamedAt W 𝒢 a (W.agentOf (a.val x)) q ∨ q ∈ a.created W ∨
      (x ∈ (a.merged (sig 𝒢)).guards ∧ ∃ I : Imp TS, I.Introductory ∧
        (a.merged (sig 𝒢)).Augments I ∧ x ∈ I.agents ∧ v ∈ I.agents) := by
  have hno : ¬ ¬ TS.includesAgent (a.imp.ty v) := fun hi =>
    W.no_agent _ hi _ (ha.wellTyped v (merged_vars hv)) q hq
  cases h with
  | @body l t _ hl ht ho =>
    refine Or.inl ⟨a.bodyLit W l, Act.mem_body_merged.2 ⟨l, hl.1, rfl⟩, hl.2.1, ?_, hl.2.2.2, _,
      List.mem_map_of_mem ht, ?_⟩
    · simp only [Act.bodyLit, hl.2.2.1]
    · exact Tm.occurs_bind.2 ⟨some v, ho, Tm.occurs_map_of_occurs hq⟩
  | head hx _ h =>
    rcases h with h | h | h
    · exact absurd h hno
    · refine Or.inr (Or.inl ?_)
      have := Act.created_merged (W := W) ha.creates h
      rw [merged_val ha h.2.1] at hq
      rwa [Tm.occurs_leaf.1 hq]
    · exact Or.inr (Or.inr ⟨hx, h⟩)
  | comp _ _ _ _ _ _ hi _ ho => exact absurd (hi v ho) hno

include hS

/-- Each agent of an act that the act does not create is in the value of a variable of the implication
with one variable for each set. -/
theorem agent_var {a : Act TS Ag} (ha : a.IsAct W 𝒢) {q : Ag}
    (h : AgentOf (a.volition W (sig 𝒢)) q) :
    q ∈ a.created W ∨ ∃ v ∈ (a.merged (sig 𝒢)).vars, (a.val v).Occurs q := by
  have hform := ha.impIn.form hS ha.mem
  rcases h with ⟨y, hy, rfl⟩ | ⟨l, hl, t, ht, ho⟩
  · have hval := Act.val_agent hform ha.wellTyped hy
    -- `y` is in the body, or is a guard, or `C` creates it
    have hin : (a.imp.rep a.val y ∈ (a.merged (sig 𝒢)).vars) →
        ∃ v ∈ (a.merged (sig 𝒢)).vars, (a.val v).Occurs (W.agentOf (a.val y)) := fun h =>
      ⟨_, h, by rw [Imp.val_rep (C := a.imp) (val := a.val)]; rw [hval]; exact Tm.Occurs.leaf⟩
    have hbody : y ∈ a.imp.bodyVars → a.imp.rep a.val y ∈ (a.merged (sig 𝒢)).vars := by
      rintro ⟨l, hl, h⟩
      refine Or.inl (Or.inr ⟨_, Imp.mem_merge_body.2 ⟨l, hl, rfl⟩, ?_⟩)
      rcases h with rfl | ⟨t, ht, ho⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_, List.mem_map_of_mem ht, Tm.occurs_map_of_occurs (f := Option.map _) ho⟩
    by_cases hb : y ∈ a.imp.bodyVars
    · exact Or.inr (hin (hbody hb))
    by_cases hg : y ∈ a.imp.guards
    · exact Or.inr (hin (Or.inr (Imp.mem_merge_guards.2 ⟨y, hg, rfl⟩)))
    by_cases hq : a.imp.guards = []
    · exfalso
      have wf := ha.impIn.wf hS ha.mem
      obtain ⟨x, ⟨hx, hgiv⟩, -⟩ := wf.w7
      -- each variable that `x` has is in the body
      have key : ∀ v, a.imp.GivenBy (sig 𝒢) x v → v ∈ a.imp.bodyVars ∧ x ∈ a.imp.bodyVars := by
        intro v h
        cases h with
        | body hl ht ho => exact ⟨⟨_, hl.1, Or.inr ⟨_, ht, ho⟩⟩, ⟨_, hl.1, Or.inl hl.2.2.1⟩⟩
        | head hx => rw [hq] at hx; simp at hx
        | comp hl _ hag _ _ he _ _ ho =>
          exact ⟨⟨_, hl, Or.inr ⟨_, by rw [he]; simp, ho⟩⟩, ⟨_, hl, Or.inl hag⟩⟩
      obtain ⟨b, hbm⟩ : ∃ b, b ∈ a.imp.body := by
        rcases (wf.w5 hq).2 with ⟨_, _, _, b, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> exact ⟨_, hb⟩
      have hbx : x ∈ a.imp.bodyVars := by
        by_cases he : b.agent = x
        · exact ⟨b, hbm, Or.inl he⟩
        · exact (key _ (hgiv b.agent (Or.inl (Or.inr ⟨b, hbm, Or.inl rfl⟩)) he)).2
      by_cases he : y = x
      · exact hb (he ▸ hbx)
      · exact hb (key _ (hgiv y (Imp.agents_subset_vars hy) he)).1
    · exact Or.inl ⟨y, ⟨hq, hy, hg, hb⟩, rfl⟩
  · obtain ⟨l0, hl0, rfl⟩ := Act.mem_head_merged hform ha.wellTyped hl
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    obtain ⟨v, hv, hqv⟩ := occurs_bodyVal ho
    exact Or.inr ⟨v, merged_occurs (Or.inl hl0) ht0 hv, hqv⟩

/-- An initiator has each other agent of the act by its conditions, or the act creates the agent, or the
two are of an introductory implication that the implication is or augments. -/
theorem initiator_named {a : Act TS Ag} (ha : a.IsAct W 𝒢) {x : Var}
    (hx : (a.merged (sig 𝒢)).Initiator (sig 𝒢) x) {z : Ag}
    (hz : AgentOf (a.volition W (sig 𝒢)) z) (hne : z ≠ W.agentOf (a.val x)) (hc : z ∉ a.created W) :
    NamedAt W 𝒢 a (W.agentOf (a.val x)) z ∨
      (x ∈ (a.merged (sig 𝒢)).guards ∧ ∃ I : Imp TS, I.Introductory ∧
        (a.merged (sig 𝒢)).Augments I ∧ x ∈ I.agents ∧ ∃ v ∈ I.agents, v ≠ x ∧ W.agentOf (a.val v) = z) := by
  obtain ⟨v, hv, hq⟩ := (agent_var hS ha hz).resolve_left hc
  have hvx : v ≠ x := by
    rintro rfl
    rw [merged_val ha hx.1] at hq
    exact hne (Tm.occurs_leaf.1 hq)
  rcases given_named ha (hx.2 v hv hvx) hv hq with h | h | ⟨h1, I, h2, h3, h5, h4⟩
  · exact Or.inl h
  · exact absurd h hc
  · refine Or.inr ⟨h1, I, h2, h3, h5, v, h4, hvx, ?_⟩
    obtain ⟨p, r, -, hag, -, -, hb, -⟩ := h2
    have hva : v ∈ (a.merged (sig 𝒢)).agents := by
      rcases (hag v).1 h4 with rfl | rfl
      · exact Or.inr ⟨_, h3.2.1 _ ((hb _).2 (Or.inl rfl)), rfl⟩
      · exact Or.inr ⟨_, h3.2.1 _ ((hb _).2 (Or.inr rfl)), rfl⟩
    rw [merged_val ha hva] at hq
    exact (Tm.occurs_leaf.1 hq).symm

/-- "A guard of `C` that is an initiator of `C` is a first proposer of `C`."  "By W7 also, one of two holds of
each other agent `z` of `C` or of `H` that `C` does not create".  "The first of the two holds of `z` unless
`C` is or augments an introductory implication with the agents `y` and `z`, and then the second holds."
Difference: widening.  Decision 149. -/
theorem firstProposer_of {a : Act TS Ag} (ha : a.IsAct W 𝒢) {x : Var}
    (hg : x ∈ (a.merged (sig 𝒢)).guards) (hx : (a.merged (sig 𝒢)).Initiator (sig 𝒢) x) :
    FirstProposer W 𝒢 a (W.agentOf (a.val x)) := by
  have guard : ∀ {v}, v ∈ (a.merged (sig 𝒢)).guards → W.agentOf (a.val v) ∈ a.guards W := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Imp.mem_merge_guards.1 hv
    exact ⟨y, hy, by rw [Imp.val_rep (C := a.imp) (val := a.val)]⟩
  refine ⟨guard hg, ⟨x, hx, rfl⟩, fun z hz hne hc => ?_⟩
  refine (initiator_named hS ha hx hz hne hc).imp id ?_
  rintro ⟨-, I, h2, h3, h5, v, h4, hvx, rfl⟩
  obtain ⟨p, r, -, hag, hgp, hgr, hb, -⟩ := h2
  have per : ∀ u ∈ I.agents, u ∈ (a.merged (sig 𝒢)).guards ∧ PersonIn W a (W.agentOf (a.val u)) := by
    intro u hu
    have h6 : u ∈ I.guards ∧ Imp.personLit u ∈ I.body := by
      rcases (hag u).1 hu with rfl | rfl
      · exact ⟨hgp, (hb _).2 (Or.inl rfl)⟩
      · exact ⟨hgr, (hb _).2 (Or.inr rfl)⟩
    exact ⟨h3.2.2.1 _ h6.1, Act.mem_body_merged.2 ⟨_, h3.2.1 _ h6.2, rfl⟩⟩
  exact ⟨guard (per v h4).1, (per x h5).2, (per v h4).2⟩

omit hS in
/-- Each of the two persons of an introductory implication is an initiator of it. -/
theorem introductory_initiator {C : Imp TS} {S : Sig TS} (hw : C.WellFormed S) {x y : Var}
    (h : C.IntroductoryAt x y) : C.Initiator S x ∧ C.Initiator S y := by
  have hI : C.Introductory := ⟨x, y, h⟩
  obtain ⟨-, hag, hx, hy, hb, hn, hhx, hhy⟩ := h
  -- both agents are in the head: each head atom at one of the two has the other in it
  have hhead : ∀ v ∈ C.agents, v ∈ C.headVars := by
    intro v hv
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hw.form.head
    rcases (hag l.agent).1 (Or.inl ⟨l, hl, rfl⟩) with he | he <;> rcases (hag v).1 hv with rfl | rfl
    · exact ⟨l, hl, Or.inl he⟩
    · exact ⟨l, hl, Or.inr (hhx l hl he)⟩
    · exact ⟨l, hl, Or.inr (hhy l hl he)⟩
    · exact ⟨l, hl, Or.inl he⟩
  have key : ∀ u, u ∈ C.guards → u ∈ C.agents → C.Initiator S u := by
    refine fun u hu hua => ⟨hua, fun v hv hne => ?_⟩
    have intro : v ∈ C.agents → C.GivenBy S u v := fun h =>
      .head hu (hhead v h) (Or.inr (Or.inr ⟨C, hI, ⟨fun _ h => h, fun _ h => h, fun _ h => h,
        fun _ _ => Iff.rfl⟩, hua, h⟩))
    rcases hv with (hv | ⟨l, hl, hv⟩) | hv
    · obtain ⟨l, hl, hv'⟩ := hv
      rcases hv' with rfl | ⟨t, ht, ho⟩
      · exact intro (Or.inl ⟨l, hl, rfl⟩)
      · by_cases hi : TS.includesAgent (C.ty v)
        · rcases hw.w8 l hl (hn l hl) t ht v ho hi with h | ⟨w, l', ⟨hl', -⟩, t', ht', -⟩
          · exact intro h
          · rcases (hb l').1 hl' with rfl | rfl <;> simp [Imp.personLit] at ht'
        · exact .head hu ⟨l, hl, Or.inr ⟨t, ht, ho⟩⟩ (Or.inl hi)
    · rcases hv with rfl | ⟨t, ht, -⟩
      · exact intro (Or.inr ⟨l, hl, rfl⟩)
      · rcases (hb l).1 hl with rfl | rfl <;> simp [Imp.personLit] at ht
    · exact intro (hw.form.guards v hv)
  exact ⟨key x hx ((hag x).2 (Or.inl rfl)), key y hy ((hag y).2 (Or.inr rfl))⟩

end

/-! ## The choices of the mapping, and the rules -/

/-- An initiator `x` has the variable `v` by the literals `B` of the body.  It has a variable of the
volition `i`, if `C` has a guard, and itself.  It has a variable of a primitive atom of `B` at `x`, and one of
the last argument of a functional computable atom of `B` at `x` if this argument has no variable over agents, and `x`
has each variable of the others.
"So Propose has also in its body the atoms of `B_p` by which `p` has the variables of `t` that are not in `i`
(W7 of the Calculus)."
Difference: reading.  Decision 209. -/
inductive GivenVia (S : Sig TS) (C : Imp TS) (x : Var) (B : BLit → Prop) : Var → Prop
  | self : GivenVia S C x B x
  | volition {v : Var} : C.guards ≠ [] → v ∈ C.headVars ∨ v ∈ C.agents → GivenVia S C x B v
  | body {l : BLit} {t : Tm (Option Var)} {v : Var} : B l → C.PrimBodyAtom S x l → t ∈ l.atom.args →
      t.Occurs (some v) → GivenVia S C x B v
  | comp {l : BLit} {ts : List (Tm (Option Var))} {u : Tm (Option Var)} {v : Var} : B l →
      l ∈ C.body → l.neg = false → l.agent = x → S.computable l.atom.pred →
      S.functional l.atom.pred → l.atom.args = ts ++ [u] →
      (∀ w, u.Occurs (some w) → ¬ TS.includesAgent (C.ty w)) →
      (∀ t ∈ ts, ∀ w, t.Occurs (some w) → GivenVia S C x B w) → u.Occurs (some v) → GivenVia S C x B v

/-- By W7 an initiator has each variable by the primitive and the computable atoms of the body at it. -/
theorem _root_.Grassroots.Calculus.Imp.GivenBy.via {S : Sig TS} {C : Imp TS} {x v : Var}
    (h : C.GivenBy S x v) : GivenVia S C x (fun l => l ∈ C.body ∧ l.neg = false ∧ l.agent = x ∧
      (S.primitive l.atom.pred ∨ S.computable l.atom.pred)) v := by
  induction h with
  | body h1 h2 h3 => exact .body ⟨h1.1, h1.2.1, h1.2.2.1, .inl h1.2.2.2⟩ h1 h2 h3
  | head h1 h2 _ => exact .volition (List.ne_nil_of_mem h1) (.inl h2)
  | comp h1 h2 h3 h4 h5 h6 h7 _ h8 ih => exact .comp ⟨h1, h2, h3, .inr h4⟩ h1 h2 h3 h4 h5 h6 h7 ih h8

theorem GivenVia.mono {S : Sig TS} {C : Imp TS} {x v : Var} {B B' : BLit → Prop} (hB : ∀ l, B l → B' l)
    (h : GivenVia S C x B v) : GivenVia S C x B' v := by
  induction h with
  | self => exact .self
  | volition h1 h2 => exact .volition h1 h2
  | body h1 h2 h3 h4 => exact .body (hB _ h1) h2 h3 h4
  | comp h1 h2 h3 h4 h5 h6 h7 h8 _ h9 ih => exact .comp (hB _ h1) h2 h3 h4 h5 h6 h7 h8 ih h9

/-- What the mapping chooses for each act: the voters, the guard that starts the agents that the act
creates, the proposer of an act with no guard, the literals of the body of Propose by which an
initiator has the values that the volition does not have, and which acts conflict.
"Each implication `C` of a contract of `𝒢` has voters, a set of agents of `C` that has each guard of
`C`."  "If `C` has no guard, it has an initiator of `C` and an agent `x` as in W5 of the Calculus."  "Each agent of `C`
is a voter of `C` if `C` creates an agent."  "So is each agent at which the head of `C` has a negative literal or an
atom of a functional or counted predicate."  "Two acts with the same volition have the same voters."  "The guard `y` is
an initiator of `C`"  "If `C` has no guard, its proposer is an initiator of `C`."
Difference: widening.  Decisions 150, 209, 217. -/
structure Choice where
  voters : ActOver W 𝒢 P → Set P
  starter : ActOver W 𝒢 P → P
  proposer : ActOver W 𝒢 P → P
  guards : ∀ g, ∀ x : P, x.1 ∈ g.1.guards W → x ∈ voters g
  parts : ∀ g, ∀ x ∈ voters g, x.1 ∈ g.1.participants W
  creating : ∀ g, g.1.created W ≠ ∅ → ∀ x : P, x.1 ∈ g.1.participants W → x ∈ voters g
  w5 : ∀ g, g.1.guards W = ∅ → ∃ x ∈ voters g, g.1.W5At W 𝒢 x.1
  removing : ∀ g, ∀ l ∈ g.1.head W (sig 𝒢),
    l.neg = true ∨ (sig 𝒢).functional l.atom.pred ∨ (sig 𝒢).counted l.atom.pred →
      ∀ x : P, l.agent = x.1 → x ∈ voters g
  same : ∀ g g', g.1.volition W (sig 𝒢) = g'.1.volition W (sig 𝒢) → voters g = voters g'
  /-- "By W7 of the Calculus `C` has one", a first proposer.  "If `C` creates an agent, then `y` is also the guard whose Willing creates it." -/
  first : ∀ g, g.1.guards W ≠ ∅ → FirstProposer W 𝒢 g.1 (starter g).1
  init : ∀ g, g.1.guards W = ∅ → InitiatorAt W 𝒢 g.1 (proposer g).1
  init_voter : ∀ g, g.1.guards W = ∅ → proposer g ∈ voters g
  /-- "the atoms of `B_p` by which `p` has the variables of `t` that are not in `i`" -/
  gives : ActOver W 𝒢 P → P → BLit → Prop
  gives_body : ∀ g x l, gives g x l → l ∈ (g.1.merged (sig 𝒢)).body
  gives_atom : ∀ g x l, gives g x l → l.neg = false ∧ (g.1.bodyLit W l).agent = x.1 ∧
    ((sig 𝒢).primitive l.atom.pred ∨ (sig 𝒢).computable l.atom.pred)
  given : ∀ g (x : P) v₀, (g.1.merged (sig 𝒢)).Initiator (sig 𝒢) v₀ → W.agentOf (g.1.val v₀) = x.1 →
    ∀ v ∈ (g.1.merged (sig 𝒢)).vars, GivenVia (sig 𝒢) (g.1.merged (sig 𝒢)) v₀ (gives g x) v
  /-- The acts that conflict at a participant: at least those of Definition (Conflict). -/
  conflict : ActOver W 𝒢 P → ActOver W 𝒢 P → P → Prop
  conflict_symm : ∀ g g' x, conflict g g' x → conflict g' g x
  conflict_of : ∀ g g' x, Conflicts W 𝒢 g.1 g'.1 x.1 → conflict g g' x
  /-- "Let `a` be one of these atoms, and let two acts that change the state of `p` not conflict at `p`.  We assume that
  `a` is true at `p` after the second alone, if it is true before the two, after the first, and after both."  Lean assumes
  it only of two acts that `p` is a voter of, and in a local state in which both are ready at `p`. -/
  skips : ∀ g x l, gives g x l → ∀ g₁ g₂, x ∈ voters g₁ → x ∈ voters g₂ → ¬ conflict g₂ g₁ x →
    ∀ s, IsLocalState (sig 𝒢) s → ReadyAt W 𝒢 g₁.1 x.1 s → ReadyAt W 𝒢 g₂.1 x.1 s →
      LitAt W 𝒢 x.1 s (g.1.bodyLit W l) → LitAt W 𝒢 x.1 (newState W 𝒢 g₁.1 x.1 s) (g.1.bodyLit W l) →
        LitAt W 𝒢 x.1 (newState W 𝒢 g₂.1 x.1 (newState W 𝒢 g₁.1 x.1 s)) (g.1.bodyLit W l) →
          LitAt W 𝒢 x.1 (newState W 𝒢 g₂.1 x.1 s) (g.1.bodyLit W l)

/-- A literal of `B_x` that W2 or W3 of the Calculus requires for `H_x`: `x:s` for a literal `¬x:s` of
`H` with no anonymous variable, and `¬x:φ(t₁, …, tₖ, _)` for an atom `x:φ(t₁, …, tₖ, v)` of a functional
predicate. -/
def HeadLit (a : Act TS Ag) (l : PLit Ag) : Prop :=
  (l.neg = false ∧ (⟨true, l.agent, l.atom⟩ : GLit Ag) ∈ a.head W (sig 𝒢)) ∨
  (l.neg = true ∧ (sig 𝒢).functional l.atom.pred ∧ ∃ h ∈ a.head W (sig 𝒢), h.neg = false ∧
    h.agent = l.agent ∧ h.atom.pred = l.atom.pred)

variable {W 𝒢 P} in
/-- The rules of the mapping for the acts of `𝒢` over `P`.
"`B°_x` has the primitive atoms of `B_x` in which an agent other than `x` occurs.  It has also `met(z)`
for each other agent `z` of `C` or of `H` that the conditions on `x` do not name and that `C` does not
create."  "So Propose has also in its body the atoms of `B_p` by which `p` has the variables of `t` that
are not in `i`"  "Decide with the commit has also
in its body the literals of `B_p` that W2 and W3 of the Calculus require for `H_p`, and Close with the
commit of a voter `x` those of `B_x` for `H_x`."
Difference: reading.  Decisions 150, 209. -/
def Choice.rules (Ch : Choice W 𝒢 P) : Rules W 𝒢 P where
  voters := Ch.voters
  initiators g := {x | InitiatorAt W 𝒢 g.1 x.1}
  starter := Ch.starter
  proposer := Ch.proposer
  condOther g x s := ∀ l ∈ g.1.body W, l.neg = false → l.agent = x.1 → (sig 𝒢).primitive l.atom.pred →
    (∃ z, z ≠ x.1 ∧ ∃ t ∈ l.atom.args, t.Occurs (some z)) → LitAt W 𝒢 x.1 s l
  condInit g x s := ∀ l, Ch.gives g x l → LitAt W 𝒢 x.1 s (g.1.bodyLit W l)
  condHead g x s := ∀ l ∈ g.1.body W, l.agent = x.1 → HeadLit W 𝒢 g.1 l → LitAt W 𝒢 x.1 s l
  unnamed g x := {z | z ≠ x ∧ AgentOf (g.1.volition W (sig 𝒢)) z.1 ∧ z.1 ∉ g.1.created W ∧
    ¬ NamedAt W 𝒢 g.1 x.1 z.1}
  conflict := Ch.conflict

section
variable {W 𝒢 P} (hS : Setting W 𝒢)

theorem produce_congr_head {S : Sig TS} {c : Config Ag} {h h' : List (GLit Ag)}
    (e : ∀ l, l ∈ h ↔ l ∈ h') : Calculus.produce S c h = Calculus.produce S c h' := by
  funext p
  simp only [Calculus.produce, add, remove, e]

theorem head_iff {a b : Act TS Ag} (h : a.volition W (sig 𝒢) = b.volition W (sig 𝒢)) (l : GLit Ag) :
    l ∈ a.head W (sig 𝒢) ↔ l ∈ b.head W (sig 𝒢) := by
  have := congrArg Volition.head h
  exact Set.ext_iff.1 this l

theorem newState_congr {a b : Act TS Ag} (h : a.volition W (sig 𝒢) = b.volition W (sig 𝒢)) :
    newState W 𝒢 a = newState W 𝒢 b := by
  funext x s
  exact congrFun (produce_congr_head (head_iff h)) x

theorem adds_congr {a b : Act TS Ag} (h : a.volition W (sig 𝒢) = b.volition W (sig 𝒢)) (x : Ag)
    (s : LocalState Ag) : adds W 𝒢 a x s = adds W 𝒢 b x s := by
  simp only [adds, newState_congr h, head_iff h]

theorem dels_congr {a b : Act TS Ag} (h : a.volition W (sig 𝒢) = b.volition W (sig 𝒢)) (x : Ag)
    (s : LocalState Ag) : dels W 𝒢 a x s = dels W 𝒢 b x s := by
  simp only [dels, newState_congr h, head_iff h]

theorem newState_outside {a : Act TS Ag} {x : Ag} (hx : x ∉ a.participants W) (s : LocalState Ag) :
    newState W 𝒢 a x s = s := produce_of_not_participant hx

theorem initiator_part {a : Act TS Ag} {x : Ag} (h : InitiatorAt W 𝒢 a x) : x ∈ a.participants W := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := Imp.merge_agents hv.1
  exact ⟨y, hy, by rw [Imp.val_rep (C := a.imp) (val := a.val)]⟩

theorem created_empty {a : Act TS Ag} (h : a.guards W = ∅) : a.created W = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hx.1
  have h1 : W.agentOf (a.val y) ∈ a.guards W := ⟨y, hy, rfl⟩
  rw [h] at h1; exact h1

include hS

theorem headLit_primitive {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : PLit Ag} (hh : HeadLit W 𝒢 a l) :
    (sig 𝒢).primitive l.atom.pred := by
  rcases hh with ⟨-, h2⟩ | ⟨-, -, b, hb, -, -, he⟩
  · exact Act.head_primitive hS.wf (l := ⟨true, l.agent, l.atom⟩) ha h2
  · exact he ▸ Act.head_primitive hS.wf ha hb

theorem guards_empty (Ch : Choice W 𝒢 P) {g : ActOver W 𝒢 P}
    (h : (sysOf W 𝒢 P Ch.rules).guards g = ∅) : g.1.guards W = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q hq => ?_
  have hqP : q ∈ P := g.2.2.1.1 (Act.guards_subset (g.2.1.impIn.form hS.wf g.2.1.mem) hq)
  have h1 : (⟨q, hqP⟩ : P) ∈ (sysOf W 𝒢 P Ch.rules).guards g := hq
  rw [h] at h1; exact h1

/-- The acts of `𝒢` over `P` are as Definition (Voters, Recipient) and the Calculus have them. -/
theorem contracts_wf (Ch : Choice W 𝒢 P) : (sysOf W 𝒢 P Ch.rules).WF where
  guards_voters g x hx := Ch.guards g x hx
  voters_parts g x hx := Ch.parts g x hx
  creating g h := by
    refine Set.Subset.antisymm (Ch.parts g) (Ch.creating g fun h0 => h ?_)
    refine Set.eq_empty_of_forall_notMem fun q (hq : q.1 ∈ g.1.created W) => ?_
    rw [h0] at hq; exact hq
  initiators_parts g x hx := initiator_part hx
  proposer g h := by
    have h0 := guards_empty hS Ch h
    exact Ch.init g h0
  proposer_voter g h := Ch.init_voter g (guards_empty hS Ch h)
  vol_voters g g' h := Ch.same g g' h
  vol_parts g g' h := by
    have := congrArg Volition.parts h
    ext x
    exact Set.ext_iff.1 this x.1
  vol_add g g' h := by
    funext x s
    exact adds_congr h x.1 s
  vol_del g g' h := by
    funext x s
    exact dels_congr h x.1 s
  add_parts g x s hx := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro b (⟨-, h⟩ | ⟨-, h, h'⟩)
    · exact hx (Act.head_agent_mem h)
    · rw [newState_outside hx] at h; exact h' h
  del_parts g x s hx := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro b (⟨-, l, hl, -, h, -⟩ | ⟨-, h, h'⟩)
    · have h1 := Act.head_agent_mem (W := W) hl
      rw [h] at h1; exact hx h1
    · rw [newState_outside hx] at h'; exact h' h
  permanent g x s b hb := by
    rintro ⟨T, rfl⟩
    rcases hb with ⟨-, l, hl, hn, -, hi⟩ | ⟨h, -⟩
    · obtain ⟨l0, hl0, rfl⟩ := Act.mem_head_merged (g.2.1.impIn.form hS.wf g.2.1.mem) g.2.1.wellTyped hl
      refine g.2.1.wf.w1.2.2 l0 hl0 hn ?_
      rw [show l0.atom.pred = Pred.undertake from hi.1]
      exact Or.inl rfl
    · exact sig_not_counted_undertake hS.wf h
  local_reach s h x := by
    obtain ⟨r, n, -, hst⟩ := sysOf_reach_run hS Ch.rules h
    rw [hst.conf x]
    exact (r.isOver hS.wf n).local_ x.1
  local_subset _ _ h hts := h.subset hts
  local_finite _ h := h.finite
  local_loose s hs d h := by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨hs.finite.union (Set.finite_singleton _), ?_, ?_, ?_⟩
    · rintro a (ha | rfl)
      · exact hs.primitive a ha
      · exact h1
    · rintro a (ha | rfl) b (hb | rfl) hf he
      · exact hs.functional a ha b hb hf he
      · rw [he] at hf; exact absurd hf (not_or.2 ⟨h2, h3⟩)
      · exact absurd hf (not_or.2 ⟨h2, h3⟩)
      · exact absurd hf (not_or.2 ⟨h2, h3⟩)
    · rintro a (ha | rfl) hc
      · exact hs.counted a ha hc
      · exact absurd hc h3
  local_put g x s _ hs hd hc := by
    have hc : ReadyAt W 𝒢 g.1 x.1 s := hc
    show IsLocalState (sig 𝒢) ((s \ dels W 𝒢 g.1 x.1 s) ∪ adds W 𝒢 g.1 x.1 s)
    rw [newState_eq]
    exact Act.produce_isLocalState hS.wf g.2.1 (c := fun _ => s) (fun l hl hag hn => (hc.body l hl hag).2 hn)
      (fun hcr b hb => (hd (fun a ha ⟨T, hT⟩ => (hc.r3 hcr).2 T (hT ▸ ha)) b hb).2.1) hs
  undertaken_put g x s hx hc := by
    have hc : ReadyAt W 𝒢 g.1 x.1 s := hc
    have hn := sig_not_counted_undertake hS.wf
    refine ⟨undertakeAtom g.1.contract.text, ?_, _, rfl⟩
    show _ ∈ (s \ dels W 𝒢 g.1 x.1 s) ∪ adds W 𝒢 g.1 x.1 s
    rw [newState_eq]
    refine (mem_produce_iff (fun _ _ _ _ => hn)).2 ?_
    rcases hc.r2 with h | h
    · refine .inl ⟨h, fun l hl hneg _ hi => ?_⟩
      obtain ⟨l0, hl0, rfl⟩ := Act.mem_head_merged (g.2.1.impIn.form hS.wf g.2.1.mem) g.2.1.wellTyped hl
      refine g.2.1.wf.w1.2.2 l0 hl0 hneg ?_
      rw [show l0.atom.pred = Pred.undertake from hi.1]
      exact Or.inl rfl
    · exact .inr (by simpa [Act.Undertakes, Atom.up, undertakeAtom, textTm, Tm.map] using h)
  add_finite g x s hs := by
    refine ((((List.finite_toSet (g.1.head W (sig 𝒢))).image fun l : GLit Ag => l.atom).preimage
      (f := Atom.up) Atom.up_injective.injOn).union
        (produce_finite (S := sig 𝒢) (c := fun _ => s) (h := g.1.head W (sig 𝒢)) (p := x.1) hs)).subset ?_
    rintro b (⟨-, h⟩ | ⟨-, h, -⟩)
    · exact .inl ⟨_, h, rfl⟩
    · exact .inr h
  conflict_symm := Ch.conflict_symm
  conflict_vol g g' x hx h := Ch.conflict_of g g' x ⟨Ch.parts g x hx, by
    have := Set.ext_iff.1 (congrArg Volition.parts h) x.1
    exact this.1 (Ch.parts g x hx), .inl h⟩
  apart g g' x hx hx' hn s s' b hb := not_changes_of_not_conflicts (Ch.parts g x hx) (Ch.parts g' x hx')
    (fun h => hn (Ch.conflict_of g' g x h)) hb
  indiff g x hx s s' h := by
    have h1 : ∀ b, ¬ (b ∈ s ↔ b ∈ s') → ¬ Concerns W 𝒢 g.1 x.1 b := fun b hb => by
      obtain ⟨g', t, h2, h3, h4⟩ := h b hb
      exact not_concerns (Ch.parts g x hx) (Ch.parts g' x h2) (fun h => h3 (Ch.conflict_of g' g x h)) h4
    refine ⟨ready_iff_of_not_concerns hS (Ch.parts g x hx) h1, ?_, changes_same h1⟩
    refine forall₂_congr fun l hl => forall₂_congr fun hag hh => ?_
    obtain ⟨neg, ag, u⟩ := l
    simp only at hag
    subst hag
    have hp : (sig 𝒢).primitive u.pred := headLit_primitive hS g.2.1 hh
    have := trueWith_congr h1 (u := u) (by
      cases neg with
      | false => exact .inl ⟨Ch.parts g x hx, .inl ⟨hp, hl⟩⟩
      | true => exact .inr ⟨Ch.parts g x hx, .inl ⟨hp, hl⟩⟩)
    simp only [LitAt, trueWith_iff hS.wf hp, this]

/-- An agent that occurs in a primitive atom of the conditions on `x` occurs in an atom of the local
state, if the atom holds and the agent is not `x`. -/
theorem named_occurs {a : Act TS Ag} {x z : Ag} {s : LocalState Ag} {l : PLit Ag}
    (hp : (sig 𝒢).primitive l.atom.pred) (hn : l.neg = false) (h : LitAt W 𝒢 x s l) (hne : z ≠ x)
    {t : Tm (Option Ag)} (ht : t ∈ l.atom.args) (ho : t.Occurs (some z)) :
    ∃ b ∈ s, ∃ u ∈ b.args, u.Occurs z := by
  have := TrueAt.records hS.wf hp (h.1 hn) ht ho
  exact this.resolve_right hne

omit hS in
/-- An atom that an act adds has only agents of its volition. -/
theorem adds_agents {a : Act TS Ag} {x : Ag} {s : LocalState Ag} {b : GAtom Ag}
    (hb : b ∈ adds W 𝒢 a x s) {t : Tm Ag} (ht : t ∈ b.args) {q : Ag} (hq : t.Occurs q) :
    AgentOf (a.volition W (sig 𝒢)) q := by
  have up : ∀ {l : GLit Ag} {d : GAtom Ag} {n m : ℤ}, l ∈ a.head W (sig 𝒢) →
      CountsAt (sig 𝒢) l.atom d n m → t ∈ d.args → AgentOf (a.volition W (sig 𝒢)) q := by
    intro l d n m hl hc htd
    obtain ⟨-, -, ts, h1, h2⟩ := hc
    rw [h2] at htd
    rcases List.mem_append.1 htd with h | h
    · exact Or.inr ⟨l, hl, Tm.map some t, by
        rw [h1]; exact List.mem_append_left _ (List.mem_map_of_mem h), Tm.occurs_map_of_occurs hq⟩
    · rw [List.mem_singleton.1 h] at hq; exact absurd hq Tm.not_occurs_const
  rcases hb with ⟨-, h⟩ | ⟨hk, h, h'⟩
  · exact Or.inr ⟨_, h, _, List.mem_map_of_mem ht, Tm.occurs_map_of_occurs hq⟩
  · rcases h with ⟨h, -⟩ | ⟨l, hl, -, -, he, -⟩ | ⟨l, hl, -, -, d, -, n, m, hc, rfl⟩
    · rcases h with ⟨h, -⟩ | ⟨l, hl, -, -, d, -, n, m, hc, -, rfl⟩
      · exact absurd h h'
      · exact up hl hc (Atom.setLast_occurs ht hq)
    · exact Or.inr ⟨l, hl, _, by rw [he]; exact List.mem_map_of_mem ht, Tm.occurs_map_of_occurs hq⟩
    · exact up hl hc (Atom.setLast_occurs ht hq)

/-- The agents of the acts, with what W7 has of them. -/
def contracts_names (Ch : Choice W 𝒢 P) : Names (sysOf W 𝒢 P Ch.rules) where
  occ b := {q | ∃ t ∈ b.args, t.Occurs q.1}
  names i := {q | AgentOf i q.1}
  parts g x hx := Or.inl hx
  add g x s b hb q hq := by
    obtain ⟨t, ht, ho⟩ := hq
    exact adds_agents hb ht ho
  other g x s hx hc z hz hzx := by
    have hne : z.1 ≠ x.1 := fun h => hzx (Subtype.ext h)
    by_cases h1 : z.1 ∈ g.1.created W
    · exact Or.inr (Or.inl h1)
    by_cases h2 : NamedAt W 𝒢 g.1 x.1 z.1
    · obtain ⟨l, hl, hn, hag, hp, t, ht, ho⟩ := h2
      exact Or.inr (Or.inr (named_occurs (a := g.1) hS hp hn
        (hc l hl hn hag hp ⟨z.1, hne, t, ht, ho⟩) hne ht ho))
    · exact Or.inl ⟨hzx, hz, h1, h2⟩
  init g x s h hx hc z hz hzx := by
    have h0 := guards_empty hS Ch h
    have hne : z.1 ≠ x.1 := fun h => hzx (Subtype.ext h)
    obtain ⟨v₀, hv, hvx⟩ := (hx : InitiatorAt W 𝒢 g.1 x.1)
    obtain ⟨v, h1, h2⟩ := (agent_var hS.wf g.2.1 hz).resolve_left (by rw [created_empty h0]; exact id)
    cases Ch.given g x v₀ hv hvx v h1 with
    | self =>
      rw [merged_val g.2.1 hv.1] at h2
      exact absurd ((Tm.occurs_leaf.1 h2).trans hvx) hne
    | volition h3 => exact absurd (Act.merged_guards_nil h0) h3
    | @body l t _ h3 h4 h5 h6 =>
      exact named_occurs (a := g.1) hS h4.2.2.2 h4.2.1 (hc l h3) hne (List.mem_map_of_mem h5)
        (Tm.occurs_bind.2 ⟨some v, h6, Tm.occurs_map_of_occurs h2⟩)
    | comp _ _ _ _ _ _ _ h3 _ h4 =>
      exact absurd h2 (W.no_agent _ (not_not.1 fun hi => h3 v h4 (not_not.1 hi)) _
        (g.2.1.wellTyped v (merged_vars h1)) z.1)

/-- The literals that W2 and W3 require are of the conditions, and hold with deliveries added. -/
theorem contracts_heads (Ch : Choice W 𝒢 P) {Δ : P → Set (GAtom Ag)}
    (hΔ : ∀ m, ∀ d ∈ Δ m, ¬ (sig 𝒢).functional d.pred) : Heads (sysOf W 𝒢 P Ch.rules) Δ where
  of_cond g x s h l hl hag _ := h.body l hl hag
  keeps g x _ s D hD h := by
    intro l hl hag hh
    have h1 := h l hl hag hh
    have hprim : (sig 𝒢).primitive l.atom.pred := headLit_primitive hS g.2.1 hh
    simp only [LitAt, trueAt_primitive hS.wf hprim] at h1 ⊢
    refine ⟨fun hn => TrueIn.mono (fun b hb => Or.imp .inl id hb) (h1.1 hn), fun hn ht => h1.2 hn ?_⟩
    have hf : (sig 𝒢).functional l.atom.pred := by
      rcases hh with ⟨h2, -⟩ | ⟨-, h2, -⟩
      · rw [hn] at h2; cases h2
      · exact h2
    refine (trueIn_congr_pred fun b hb => ?_).1 ht
    have : b ∉ D := fun hd => hΔ x b (hD hd) (hb ▸ hf)
    simp only [model, Set.mem_ofPred_eq, Set.mem_union, this, or_false]

/-- What Definition (Runs of Contracts) and the paragraphs The first proposer and The proposer have of the
acts. -/
theorem contracts_firsts (Ch : Choice W 𝒢 P) : Firsts (sysOf W 𝒢 P Ch.rules) where
  first g h := by
    have h0 : g.1.guards W ≠ ∅ := by
      rintro h0
      refine h (Set.eq_empty_of_forall_notMem fun q (hq : q.1 ∈ g.1.guards W) => ?_)
      rw [h0] at hq; exact hq
    have hf := Ch.first g h0
    refine ⟨Ch.starter g, hf.guard, hf.initiator, fun _ => rfl, ?_⟩
    rintro z ⟨hzx, hz, hc, hn⟩
    obtain ⟨h1, h2, h3⟩ := (hf.records z.1 hz (fun h => hzx (Subtype.ext h)) hc).resolve_left hn
    refine ⟨hzx, h1, fun s hs => ?_⟩
    obtain ⟨r, n, -, hst⟩ := sysOf_reach_run hS Ch.rules hs
    have per : ∀ x : P, PersonIn W g.1 x.1 → ReadyAt W 𝒢 g.1 x.1 (s.conf x) → W.person x.1 := by
      intro x hp hr
      have := (hr.body _ hp rfl).1 rfl
      rw [trueAt_congr (d := (r.state n).conf) (hst.conf x)] at this
      exact TrueAt.person hS.wf (r.noPerson hS.wf n) this
    exact fun h4 h5 => ⟨per _ h2 h4, per _ h3 h5⟩
  other g x s h l hl hn hag hp _ := h.body l hl hag
  init g x s h l hl := h.body _ (Act.mem_body_merged.2 ⟨l, Ch.gives_body g x l hl, rfl⟩) (Ch.gives_atom g x l hl).2.1
  created g z s hz h := by
    obtain ⟨h1, h2⟩ := h.r3 hz
    refine ⟨fun hp => h1 (trueAt_person hp), ?_⟩
    rintro b hb ⟨T, rfl⟩
    exact h2 T hb
  guarded g h := by
    refine Set.eq_empty_of_forall_notMem fun q (hq : q.1 ∈ g.1.created W) => ?_
    rw [created_empty (guards_empty hS Ch h)] at hq; exact hq
  creates g z hz s := by
    refine ⟨undertakeAtom g.1.contract.text, Or.inl ⟨sig_not_counted_undertake hS.wf, ?_⟩, _, rfl⟩
    obtain ⟨x, hx, hxz⟩ := (hz : z.1 ∈ g.1.created W)
    refine Act.mem_head.2 ⟨Contract.undLit x g.1.contract.text, ?_, ?_, fun h =>
      sig_not_reflexive_undertake hS.wf h.2.1⟩
    · rcases g.2.1.impIn with h | ⟨n, hn, h⟩
      · rw [h] at hx; exact absurd hx Contract.impliedUndertaking_not_creates
      · rw [h] at hx ⊢
        have hx' := Contract.withUndertakings_creates.1 hx
        refine Contract.mem_withUndertakings_head.2 (Or.inr ⟨x, hx', ?_, _, List.mem_cons_self, rfl⟩)
        rcases hx'.2.1 with h1 | ⟨l, hl, h1⟩
        · exact h1
        · exact absurd ⟨l, hl, Or.inl h1⟩ hx'.2.2.2
    · simp [Act.bodyLit, Contract.undLit, undertakeAtom, textTm, Atom.up, hxz, Tm.map]
  part g x s hx h := by
    by_cases hc : x.1 ∈ g.1.created W
    · exact Or.inl hc
    by_cases hg : x.1 ∈ g.1.guards W
    · exact Or.inr (Or.inl hg)
    refine Or.inr (Or.inr ⟨undertakeAtom g.1.contract.text, ?_, _, rfl⟩)
    exact h.r2.elim id fun hu => ((h.r4 _ g.2.1.mem hu).2 hg hc).2

/-- What the proof of Liveness needs of the acts: W5, W7, R2 and the form of an implication. -/
theorem contracts_acts (Ch : Choice W 𝒢 P) : Acts (sysOf W 𝒢 P Ch.rules) where
  changes g h := by
    obtain ⟨x, hx, h5⟩ := Ch.w5 g (guards_empty hS Ch h)
    refine ⟨x, hx, fun s hs hr => ?_⟩
    obtain ⟨r, n, -, hst⟩ := sysOf_reach_run hS Ch.rules hs
    have hr' : ReadyAt W 𝒢 g.1 x.1 (s.conf x) := hr
    have := h5.changes hS.wf (r.isOver hS.wf n).local_ g.2.1 fun l hl hag => by
      have := hr'.body l hl hag
      rw [LitAt, trueAt_congr (d := (r.state n).conf) (hst.conf x)] at this
      exact this
    rw [show s.conf = fun x : P => (r.state n).conf x.1 from funext hst.conf, sysOf_produce Ch.rules]
    exact this
  guard_initiator g h := (contracts_firsts hS Ch).first g h |>.imp fun y hy => ⟨hy.1, hy.2.1⟩
  init_cond g x s _ h l hl := h.body _ (Act.mem_body_merged.2 ⟨l, Ch.gives_body g x l hl, rfl⟩) (Ch.gives_atom g x l hl).2.1
  undertaken g x s h hx hc := by
    have h0 := guards_empty hS Ch h
    rcases (contracts_firsts hS Ch).part g x s (initiator_part hx) hc with h1 | h1 | ⟨b, hb, -⟩
    · have : x.1 ∈ g.1.created W := h1
      rw [created_empty h0] at this; exact absurd this id
    · have : x.1 ∈ g.1.guards W := h1
      rw [h0] at this; exact absurd this id
    · exact ⟨b, hb⟩
  created_parts g x hx := Act.created_subset hx

/-- The acts of `𝒢` over `P` are countable. -/
theorem countable_acts : Countable (ActOver W 𝒢 P) := by
  have := W.countable
  choose f hf using fun g : ActOver W 𝒢 P => exists_actOf hS.wf g.2.1
  refine Function.Injective.countable (f := f) fun g g' h => Subtype.ext ?_
  exact congrArg Subtype.val (ActOver.eq_of_same (((hf g).trans (h ▸ (hf g').symm)).same _))

/-! ## The theorems of Section 4, of the contracts of the Calculus -/

/-- "a vote tests" the deliveries "only for their presence": the atoms that an act requires at a voter are
finitely many. -/
theorem requires_finite (a : Act TS Ag) (m : Ag) : {u | Requires W 𝒢 a m u}.Finite := by
  have h1 : ((fun l : PLit Ag => l.atom) '' {l | l ∈ a.body W}).Finite :=
    (List.finite_toSet _).image _
  have h2 : {K | K ∈ 𝒢 ∧ a.Undertakes W (sig 𝒢) m K.text}.Finite := by
    refine Set.Finite.of_finite_image (f := fun K : Contract TS => (undertakeAtom K.text : PatAtom Ag))
      (((List.finite_toSet (a.head W (sig 𝒢))).image fun l : GLit Ag => l.atom).subset ?_) ?_
    · rintro _ ⟨K, h, rfl⟩
      exact ⟨_, h.2, rfl⟩
    · intro K h K' h' e
      refine hS.wf.s1 K h.1 K' h'.1 ?_
      simpa [undertakeAtom, textTm] using e
  have h3 := h2.biUnion fun K _ =>
    (List.finite_toSet K.supers).image fun T => (undertakeAtom T : PatAtom Ag)
  refine ((h1.union h3).union (Set.finite_singleton (undertakeAtom a.contract.text : PatAtom Ag))).subset ?_
  rintro u ⟨-, ⟨-, h⟩ | ⟨T, rfl, -, rfl | ⟨K, hK, h, hT⟩⟩ | ⟨rfl, -⟩⟩
  · exact Or.inl (Or.inl ⟨_, h, rfl⟩)
  · exact Or.inr rfl
  · exact Or.inl (Or.inr (Set.mem_biUnion (show K ∈ {K | K ∈ 𝒢 ∧ _} from ⟨hK, h⟩) ⟨T, hT, rfl⟩))
  · exact Or.inr rfl

omit hS in
/-- A local state with the atoms in `a` present makes `u` true, by one of them. -/
theorem trueWith_iff_exists {m : Ag} {s : LocalState Ag} {u : PatAtom Ag} :
    TrueWith W 𝒢 m s u ↔ (∃ b, AtomOf W 𝒢 m b ∧ TrueIn (sig 𝒢) {b} u) ∨
      ∃ b ∈ s, TrueIn (sig 𝒢) {b} u := by
  constructor
  · rintro (⟨b, hb, hi⟩ | ⟨hk, b, hb, hi⟩)
    · exact hb.elim (fun h => Or.inr ⟨b, h, Or.inl ⟨b, rfl, hi⟩⟩) (fun h => Or.inl ⟨b, h, Or.inl ⟨b, rfl, hi⟩⟩)
    · exact hb.elim (fun h => Or.inr ⟨b, h, Or.inr ⟨hk, b, rfl, hi⟩⟩)
        (fun h => Or.inl ⟨b, h, Or.inr ⟨hk, b, rfl, hi⟩⟩)
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact TrueIn.mono (by rintro _ rfl; exact Or.inr hb) h
    · exact TrueIn.mono (by rintro _ rfl; exact Or.inl hb) h

/-- The atoms by which the conditions at a voter test the deliveries. -/
def contracts_tests (Ch : Choice W 𝒢 P) {Δ : P → Set (GAtom Ag)} (hD : Deliveries Ch.voters Δ) :
    Tests (sysOf W 𝒢 P Ch.rules) Δ where
  atoms g q := (fun u => {b | TrueIn (sig 𝒢) {b} u}) '' {u | Requires W 𝒢 g.1 q.1 u}
  finite g q := (requires_finite hS g.1 q.1).image _
  tests g q hq s D hDΔ hl0 hc hw := by
    have hp := Ch.parts g q hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := (conditions hS.wf hp).1 hc
    refine (conditions hS.wf hp).2 ⟨⟨fun u hu => ?_, fun u hu ht => ?_⟩, fun l hl hag hn => ?_⟩
    · rcases trueWith_iff_exists.1 (h1 u hu) with h | ⟨b, hb, h⟩
      · exact trueWith_iff_exists.2 (Or.inl h)
      · exact trueWith_iff_exists.2 (Or.inr (by
          obtain ⟨d, h4, h5⟩ := hw _ ⟨u, hu, rfl⟩ ⟨b, h, hb⟩
          exact ⟨d, h5, h4⟩))
    · exact h2 u hu (TrueIn.mono (fun b hb => Or.imp .inl id hb) ht)
    · exact (hD.others_union hq hl0 hDΔ hl hag hn).1 (h3 l hl hag hn)
  conflict g q hq a ha g' s hq' d hd h := by
    obtain ⟨u, hu, rfl⟩ := ha
    exact Ch.conflict_of g' g q (conflicts_of_requires (Ch.parts g q hq) hq' hu hd h)

/-- "the atoms of `B_p` by which `p` has the variables of `t` that are not in `i`", as the proof of Liveness reads
them.  An atom that is true by the atoms of `p` is true in each local state. -/
def contracts_inits (Ch : Choice W 𝒢 P) {Δ : P → Set (GAtom Ag)} (hD : Deliveries Ch.voters Δ) :
    Inits (sysOf W 𝒢 P Ch.rules) Δ where
  prims g p := {a | ∃ l, Ch.gives g p l ∧ (sig 𝒢).primitive l.atom.pred ∧
    ¬ (∃ b, AtomOf W 𝒢 p.1 b ∧ TrueIn (sig 𝒢) {b} (g.1.bodyLit W l).atom) ∧
    a = {b | TrueIn (sig 𝒢) {b} (g.1.bodyLit W l).atom}}
  comps g p := {c | ∃ l, Ch.gives g p l ∧ (sig 𝒢).computable l.atom.pred ∧
    c = ({b | DependsOn W 𝒢 l.atom.pred b.pred}, fun s => LitAt W 𝒢 p.1 s (g.1.bodyLit W l))}
  prims_finite g p := by
    refine ((List.finite_toSet (g.1.merged (sig 𝒢)).body).image fun l =>
      {b | TrueIn (sig 𝒢) {b} (g.1.bodyLit W l).atom}).subset ?_
    rintro _ ⟨l, hl, -, -, rfl⟩
    exact ⟨l, Ch.gives_body g p l hl, rfl⟩
  comps_finite g p := by
    refine ((List.finite_toSet (g.1.merged (sig 𝒢)).body).image fun l =>
      ({b : GAtom Ag | DependsOn W 𝒢 l.atom.pred b.pred}, fun s => LitAt W 𝒢 p.1 s (g.1.bodyLit W l))).subset ?_
    rintro _ ⟨l, hl, -, rfl⟩
    exact ⟨l, Ch.gives_body g p l hl, rfl⟩
  of_all g p s _ _ h1 h2 l hl := by
    obtain ⟨hn, hag, hp | hc⟩ := Ch.gives_atom g p l hl
    · refine ⟨fun _ => ?_, fun hn' => absurd (hn.symm.trans hn') (by simp)⟩
      rw [trueWith_iff hS.wf (u := (g.1.bodyLit W l).atom) hp, trueWith_iff_exists]
      by_cases h : ∃ b, AtomOf W 𝒢 p.1 b ∧ TrueIn (sig 𝒢) {b} (g.1.bodyLit W l).atom
      · exact .inl h
      · obtain ⟨d, h3, h4⟩ := h1 _ ⟨l, hl, hp, h, rfl⟩
        exact .inr ⟨d, h4, h3⟩
    · exact h2 _ ⟨l, hl, hc, rfl⟩
  of_cond g p s _ _ h := by
    have key : ∀ l, Ch.gives g p l → LitAt W 𝒢 p.1 s (g.1.bodyLit W l) := fun l hl =>
      h.body _ (Act.mem_body_merged.2 ⟨l, Ch.gives_body g p l hl, rfl⟩) (Ch.gives_atom g p l hl).2.1
    constructor
    · rintro _ ⟨l, hl, hp, hno, rfl⟩
      have h1 := (key l hl).1 (Ch.gives_atom g p l hl).1
      rw [trueWith_iff hS.wf (u := (g.1.bodyLit W l).atom) hp, trueWith_iff_exists] at h1
      obtain ⟨b, h2, h3⟩ := h1.resolve_left hno
      exact ⟨b, h3, h2⟩
    · rintro _ ⟨l, hl, -, rfl⟩
      exact key l hl
  prim_conflict g p hp := by
    rintro _ ⟨l, hl, hpr, -, rfl⟩ g₁ s hq d hd h
    obtain ⟨hn, hag, -⟩ := Ch.gives_atom g p l hl
    refine Ch.conflict_of g₁ g p (conflicts_of_requires (Ch.parts g p hp) hq (u := (g.1.bodyLit W l).atom)
      ⟨Ch.parts g p hp, .inl ⟨hpr, ?_⟩⟩ hd h)
    have := Act.mem_body_merged (a := g.1) (W := W).2 ⟨l, Ch.gives_body g p l hl, rfl⟩
    rwa [show g.1.bodyLit W l = ⟨false, p.1, (g.1.bodyLit W l).atom⟩ by rw [← hag, ← hn]; rfl] at this
  comp_conflict g p hp := by
    rintro _ ⟨l, hl, hc, rfl⟩ g₁ s hq d hd h
    exact Ch.conflict_of g₁ g p (conflicts_of_derives (Ch.parts g p hp) hq
      ⟨_, Act.mem_body_merged.2 ⟨l, Ch.gives_body g p l hl, rfl⟩, (Ch.gives_atom g p l hl).2.1, .inl hd⟩ h)
  prim_skips g p hp := by
    rintro _ ⟨l, hl, hpr, hno, rfl⟩ g₁ g₂ s h1 h2 h3 hs hr₁ hr₂ h4 h5 h6
    have lit : ∀ t, LitAt W 𝒢 p.1 t (g.1.bodyLit W l) ↔ ∃ d ∈ {b | TrueIn (sig 𝒢) {b} (g.1.bodyLit W l).atom}, d ∈ t := by
      intro t
      have hn := (Ch.gives_atom g p l hl).1
      have e : LitAt W 𝒢 p.1 t (g.1.bodyLit W l) ↔ TrueAt W (sig 𝒢) (fun _ => t) p.1 (g.1.bodyLit W l).atom :=
        ⟨fun h => h.1 hn, fun h => ⟨fun _ => h, fun hn' => absurd (hn.symm.trans hn') (by simp)⟩⟩
      rw [e, trueWith_iff hS.wf (u := (g.1.bodyLit W l).atom) hpr, trueWith_iff_exists, or_iff_right hno]
      exact exists_congr fun d => and_comm
    have e : ∀ (k : ActOver W 𝒢 P) t, (sysOf W 𝒢 P Ch.rules).put p t k = newState W 𝒢 k.1 p.1 t := fun k t =>
      newState_eq k.1 p.1 t
    rw [e] at h5 h6
    rw [e] at h6
    rw [e]
    exact (lit _).1 (Ch.skips g p l hl g₁ g₂ h1 h2 h3 s hs hr₁ hr₂ ((lit _).2 h4) ((lit _).2 h5) ((lit _).2 h6))
  comp_skips g p hp := by
    rintro _ ⟨l, hl, hc, rfl⟩ g₁ g₂ s h1 h2 h3 hs hr₁ hr₂ h4 h5 h6
    have e : ∀ (k : ActOver W 𝒢 P) t, (sysOf W 𝒢 P Ch.rules).put p t k = newState W 𝒢 k.1 p.1 t := fun k t =>
      newState_eq k.1 p.1 t
    rw [e] at h5 h6
    rw [e] at h6
    rw [e]
    exact Ch.skips g p l hl g₁ g₂ h1 h2 h3 s hs hr₁ hr₂ h4 h5 h6
  comp_only g p := by
    rintro _ ⟨l, hl, hc, rfl⟩ s s' h
    exact litAt_congr_comp hS (l := g.1.bodyLit W l) hc h
  comp_delivery g p hp := by
    rintro _ ⟨l, hl, hc, rfl⟩ s hs d hd
    exact hD.others g p hp d hd s hs _ (Act.mem_body_merged.2 ⟨l, Ch.gives_body g p l hl, rfl⟩)
      (Ch.gives_atom g p l hl).2.1 fun h => sig_primitive_not_computable hS.wf h hc

/-- Theorem (Sufficient Voters), item 1, of the contracts of the Calculus: "Let the voters have
deliveries."  "If the voters suffice, then the mapping with `σ` is a correct and complete implementation of `𝒢`."
Difference: representation.  Decision 150. -/
theorem sufficient_voters_contracts [Finite P] [LinearOrder P] (Ch : Choice W 𝒢 P)
    {Δ : P → Set (GAtom Ag)} (hD : Deliveries Ch.voters Δ) (hs : (sysOf W 𝒢 P Ch.rules).Suffice) :
    let S := sysOf W 𝒢 P Ch.rules
    (∀ r : PRun S, S.IsRun (induced r) (inducedLab r)) ∧
    (∀ r : PRun S, r.CorrectWith ∅ → S.CorrectFor (induced r) (inducedLab r) Set.univ) ∧
    ∀ ρ lab, S.IsRun ρ lab → S.CorrectFor ρ lab Set.univ →
      ∃ r : PRun S, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) := by
  have := countable_acts (P := P) hS
  exact sufficient_voters (contracts_wf hS Ch) (contracts_heads hS Ch fun m d hd => (hD.atoms m d hd).2.1)
    (hD.has hS Ch.rules) ⟨contracts_acts hS Ch, ⟨contracts_tests hS Ch hD⟩, ⟨contracts_inits hS Ch hD⟩, hs⟩ (contracts_firsts hS Ch)
    (contracts_names hS Ch)

/-- Theorem (Sufficient Voters), item 2, of the contracts of the Calculus: "If the voters do not suffice,
then the implementation is not correct."
Difference: representation.  Decision 150. -/
theorem insufficient_voters_contracts [Finite P] [LinearOrder P] (Ch : Choice W 𝒢 P)
    (hs : ¬ (sysOf W 𝒢 P Ch.rules).Suffice) :
    let S := sysOf W 𝒢 P Ch.rules
    ∃ r : PRun S, ¬ S.IsRun (induced r) (inducedLab r) :=
  insufficient_voters (contracts_wf hS Ch)
    (contracts_heads (Δ := fun _ => ∅) hS Ch fun _ _ h => absurd h id).of_cond (contracts_acts hS Ch)
    (contracts_firsts hS Ch) (contracts_names hS Ch) hs

/-- Corollary (Strong Consistency), of the contracts of the Calculus: "With each participant of
each act a voter of it, the mapping with `σ` is a correct and complete implementation of `𝒢`."
Difference: representation.  Decision 150. -/
theorem strong_consistency_contracts [Finite P] [LinearOrder P] (Ch : Choice W 𝒢 P)
    (hv : ∀ g, ∀ x : P, x.1 ∈ g.1.participants W → x ∈ Ch.voters g) :
    let S := sysOf W 𝒢 P Ch.rules
    (∀ r : PRun S, S.IsRun (induced r) (inducedLab r)) ∧
    (∀ r : PRun S, r.CorrectWith ∅ → S.CorrectFor (induced r) (inducedLab r) Set.univ) ∧
    ∀ ρ lab, S.IsRun ρ lab → S.CorrectFor ρ lab Set.univ →
      ∃ r : PRun S, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) := by
  have := countable_acts (P := P) hS
  exact strong_consistency_complete (contracts_wf hS Ch) (contracts_acts hS Ch) (contracts_firsts hS Ch)
    (contracts_names hS Ch) (contracts_heads (Δ := fun _ => ∅) hS Ch fun _ _ h => absurd h id).of_cond
    (fun g => Set.Subset.antisymm (Ch.parts g) (hv g))
    (contracts_inits (Δ := fun _ => ∅) hS Ch ⟨fun _ _ h => absurd h id, fun g m hm hm' => absurd (hv g m hm) hm',
      fun _ _ _ _ _ _ h => absurd h id, fun _ _ _ _ _ _ h => absurd h id, fun _ _ _ _ h => absurd h id⟩)

/-- Section 6, after Proposition (The Check): "So the mapping with `σ` is a correct and
complete implementation of `𝒢`".
Difference: representation.  Decision 150. -/
theorem check_contracts [Finite P] [LinearOrder P] (Ch : Choice W 𝒢 P) {Δ : P → Set (GAtom Ag)}
    (h : PassCheck Ch.voters Δ) :
    let S := sysOf W 𝒢 P Ch.rules
    (∀ r : PRun S, S.IsRun (induced r) (inducedLab r)) ∧
    (∀ r : PRun S, r.CorrectWith ∅ → S.CorrectFor (induced r) (inducedLab r) Set.univ) ∧
    ∀ ρ lab, S.IsRun ρ lab → S.CorrectFor ρ lab Set.univ →
      ∃ r : PRun S, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) := by
  obtain ⟨h1, h2⟩ := the_check hS Ch.rules h Ch.parts
  exact sufficient_voters_contracts hS Ch h1 h2

end

end Grassroots.IVMAT
