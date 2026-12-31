/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the
rounds of the proof of Proposition (Completeness).
Source: EShapiro2/IVMAT, commit 48e5add, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Induced

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {Δ : Ag → Set Atom}

/-! ## Finite sequences of transitions -/

/-- The acts that a transition of `𝒢^P` takes, by Decide with the commit. -/
def PLabel.takes : PLabel Ag Vol A → List A
  | .loc _ (.commit _ g) => [g]
  | _ => []

/-- A transition that gives up no act. -/
def PLabel.Keeps : PLabel Ag Vol A → Prop
  | .loc _ (.giveUp _ _) | .loc _ (.dropGiveUp _ _) => False
  | _ => True

/-- `L` has the labels and the states of a finite sequence of transitions from `s` to `s'`,
none of which gives up an act. -/
def Exec (S : Sys Ag Atom Vol A) : PState Ag Atom Vol A → List (PLabel Ag Vol A × PState Ag Atom Vol A) →
    PState Ag Atom Vol A → Prop
  | s, [], s' => s = s'
  | s, (l, t) :: L, s' => (PStep S s l t ∧ l.Keeps) ∧ Exec S t L s'

theorem Exec.append {s t u : PState Ag Atom Vol A} {L L' : List (PLabel Ag Vol A × PState Ag Atom Vol A)}
    (h : Exec S s L t) (h' : Exec S t L' u) : Exec S s (L ++ L') u := by
  induction L generalizing s with
  | nil => cases h; exact h'
  | cons a L ih => exact ⟨h.1, ih h.2⟩

/-- A finite sequence of transitions from `s` to `s'` takes the acts `as`, in their order. -/
def Goes (S : Sys Ag Atom Vol A) (s : PState Ag Atom Vol A) (as : List A) (s' : PState Ag Atom Vol A) : Prop :=
  ∃ L, Exec S s L s' ∧ L.flatMap (fun x => x.1.takes) = as

theorem Goes.refl (s : PState Ag Atom Vol A) : Goes S s [] s := ⟨[], rfl, rfl⟩

theorem Goes.trans {s t u : PState Ag Atom Vol A} {as bs : List A} (h : Goes S s as t)
    (h' : Goes S t bs u) : Goes S s (as ++ bs) u := by
  obtain ⟨L, h1, rfl⟩ := h
  obtain ⟨L', h2, rfl⟩ := h'
  exact ⟨L ++ L', h1.append h2, by simp⟩

theorem Goes.one {s t : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (h : PStep S s l t)
    (hk : l.Keeps := by trivial) : Goes S s l.takes t := ⟨[(l, t)], ⟨⟨h, hk⟩, rfl⟩, by simp⟩

theorem Goes.quietly {s t u : PState Ag Atom Vol A} {as : List A} (h : Goes S s [] t)
    (h' : Goes S t as u) : Goes S s as u := h.trans h'

/-- A finite set of agents is taken in one by one. -/
theorem Goes.each [Finite Ag] {s : Set Ag → PState Ag Atom Vol A} (V : Set Ag)
    (h : ∀ Y y, y ∈ V → y ∉ Y → Goes S (s Y) [] (s (insert y Y))) : Goes S (s ∅) [] (s V) := by
  have key : ∀ F : Set Ag, F ⊆ V → Goes S (s ∅) [] (s F) := by
    intro F
    induction F, Set.toFinite F using Set.Finite.induction_on with
    | empty => exact fun _ => .refl _
    | @insert a F hn _ ih =>
      intro hF
      exact (ih fun x hx => hF (.inr hx)).trans (h F a (hF (.inl rfl)) hn)
  exact key V subset_rfl

/-! ## Quiet states -/

/-- The atoms that an agent `x` may have in a quiet state. -/
def QAtom (x : Ag) : PAtom Ag Atom Vol A → Prop
  | .app _ | .joined | .count _ | .met _ | .started _ | .maker _ | .refused _ _ _ | .unchanged _ => True
  | .recd (.no _ _ y) => y = x
  | _ => False

/-- "each atom of the protocol at an agent is of `count`, `rec`, `refused`, `unchanged`, `met`, `started` or
`maker`, and each message in the record of an agent is a vote no of that agent"
Difference: none. -/
def Quiet (c : PConf Ag Atom Vol A) : Prop := ∀ x b, b ∈ c x → QAtom x b

/-- The atom of `willing` of an agent, if it guards the act. -/
def wAt (S : Sys Ag Atom Vol A) (g : A) (x : Ag) : PLoc Ag Atom Vol A :=
  {b | x ∈ S.guards g ∧ b = .willing (S.vol g)}

/-! ## The votes yes -/

section Yes
open Classical
variable (S)

/-- The local states after the voters in `Y` voted yes on the attempt `e` of `g` by `p`. -/
noncomputable def yConf (q : PConf Ag Atom Vol A) (g : A) (p : Ag) (e : Att Ag) (K : ℕ) (Y : Set Ag) :
    PConf Ag Atom Vol A := fun x =>
  if x = p then q p ∪ wAt S g p ∪ {.recd (.att e g), .busy e, .prop K 1 g} ∪
      {b | ∃ y ∈ S.voters g, y ≠ p ∧ y ∉ Y ∧ b = .send (.att e g) y} ∪
      {b | ∃ y ∈ Y, b = .recd (.yes e g y)}
  else if x ∈ Y then q x ∪ wAt S g x ∪ {.recd (.att e g), .recd (.yes e g x), .busy e}
  else q x

variable {S}

theorem will_then {c : PConf Ag Atom Vol A} {x : Ag} {i : Vol} {D N : PLoc Ag Atom Vol A}
    (hx : S.person x ∨ S.operated x) (hj : .joined ∈ c x) (hf : Fires S x (c x) (.willing i) D N) :
    Goes S ⟨c, ∅⟩ [] ⟨Function.update c x ((c x \ D) ∪ N), ∅⟩ := by
  have h1 : PStep S ⟨c, ∅⟩ (.will x (.willing x i)) ⟨c, insert (x, .willing x i) ∅⟩ :=
    .will (by cases hf <;> exact .willing ‹_›) (hx.imp id fun h => ⟨h, ⟨_, hj⟩⟩) id
  have h2 := PStep.loc (w := insert (x, .willing x i) ∅) hj hf (by
    intro v hv; simp only [Rule.vol, Option.some.injEq] at hv; subst hv; exact .inl rfl)
  have e : ({z ∈ (insert (x, .willing x i) ∅ : Set (Ag × PVol Ag Vol A)) |
      some z.2 ≠ (Rule.willing i : Rule Ag Vol A).vol x} : Set _) = ∅ := by
    ext z; simp [Rule.vol]; rintro rfl; rfl
  rw [e] at h2
  exact (Goes.one h1).trans (Goes.one h2)

theorem loc_go {c : PConf Ag Atom Vol A} {x : Ag} {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A}
    (hj : .joined ∈ c x) (hf : Fires S x (c x) l D N) (hv : l.vol x = none) :
    PStep S ⟨c, ∅⟩ (.loc x l) ⟨Function.update c x ((c x \ D) ∪ N), ∅⟩ := by
  have h := PStep.loc (w := ∅) hj hf (by simp [hv])
  have e : ({z ∈ (∅ : Set (Ag × PVol Ag Vol A)) | some z.2 ≠ l.vol x} : Set _) = ∅ := by ext; simp
  rwa [e] at h

theorem _root_.Grassroots.IVMAT.PStep.to {s : PState Ag Atom Vol A} {l : PLabel Ag Vol A} {c c' : PConf Ag Atom Vol A}
    (h : PStep S s l ⟨c, ∅⟩) (e : c = c') : PStep S s l ⟨c', ∅⟩ := e ▸ h

theorem comm_go {c : PConf Ag Atom Vol A} {x y : Ag} {μ : Msg Ag A} (hxy : x ≠ y)
    (hx : .joined ∈ c x) (hy : .joined ∈ c y) (h : .send μ y ∈ c x) :
    Goes S ⟨c, ∅⟩ [] ⟨Function.update (Function.update c x (c x \ {.send μ y})) y
      (insert (.recd μ) (c y)), ∅⟩ := Goes.one (.communicate hxy hx hy h)

/-- "Each other voter votes yes on the attempt …  Each vote is communicated to the proposer." -/
theorem yes_step {q : PConf Ag Atom Vol A} (hq : Quiet q) {g : A} {p : Ag} {e : Att Ag} {K : ℕ}
    (he : e.by_ = p) {Y : Set Ag} {y : Ag} (hy : y ∈ S.voters g) (hyp : y ≠ p) (hyY : y ∉ Y)
    (hg : y ∈ S.guards g → (S.person y ∨ S.operated y) ∧ Present S y (q y))
    (hc : S.cond g y (q y).app) (hjp : .joined ∈ q p) (hjy : .joined ∈ q y) :
    Goes S ⟨yConf S q g p e K Y, ∅⟩ [] ⟨yConf S q g p e K (insert y Y), ∅⟩ := by
  have Q := hq y
  have h1 := comm_go (S := S) (c := yConf S q g p e K Y) (x := p) (y := y) (μ := .att e g) hyp.symm
    (by simp [yConf, hjp]) (by simp [yConf, hyp, hyY, hjy]) (by simp [yConf, hy, hyp, hyY])
  refine h1.quietly ?_
  generalize hc1 : Function.update (Function.update (yConf S q g p e K Y) p _) y _ = c1
  have ey : c1 y = insert (.recd (.att e g)) (q y) := by rw [← hc1]; simp [yConf, hyp, hyY]
  have ex : ∀ x, x ≠ y → x ≠ p → c1 x = yConf S q g p e K Y x := by
    intro x h h'; rw [← hc1]; simp [h, h']
  have ep : c1 p = yConf S q g p e K Y p \ {.send (.att e g) y} := by
    rw [← hc1]; simp [hyp.symm]
  -- Willing
  have h2 : ∃ c2, Goes S ⟨c1, ∅⟩ [] ⟨c2, ∅⟩ ∧ c2 y = insert (.recd (.att e g)) (q y ∪ wAt S g y) ∧
      ∀ x, x ≠ y → c2 x = c1 x := by
    by_cases hyg : y ∈ S.guards g
    · obtain ⟨k1, k2⟩ := hg hyg
      refine ⟨_, will_then k1 (by rw [ey]; exact .inr hjy)
        (.willingAtt (g := g) (r := e) hyg (by rw [ey]; exact .inl rfl) ?_ ?_), ?_, ?_⟩
      · intro g' r' z _ h; rw [ey] at h; simp at h; exact Q _ h
      · exact k2.imp id fun ⟨a, h, h'⟩ => ⟨a, h, by rw [ey]; exact .inr h'⟩
      · simp only [Function.update_self, ey]; ext b; simp [wAt, hyg]; tauto
      · intro x hx; simp [hx]
    · refine ⟨c1, .refl _, ?_, fun _ _ => rfl⟩
      rw [ey]; congr 1; ext b; simp [wAt, hyg]
  obtain ⟨c2, h2, e2, e2'⟩ := h2
  refine h2.quietly ?_
  -- Vote
  have h3 := Goes.one (loc_go (S := S) (c := c2) (x := y) (l := .voteYes e)
    (by rw [e2]; exact .inr (.inl hjy))
    (.voteYes (g := g) hy (by rw [he]; exact hyp) (by rw [e2]; exact .inl rfl)
      (fun h => by rw [e2]; exact .inr (.inr ⟨h, rfl⟩))
      (by
        have : (c2 y).app = (q y).app := by ext a; rw [e2]; simp [PLoc.app, wAt]
        rw [this]; exact hc)
      (free_of (by intro r' h; rw [e2] at h; simp [wAt] at h; exact Q _ h))
      (by
        constructor
        · intro r' g' h _; rw [e2] at h; simp [wAt] at h
          rcases h with ⟨rfl, -⟩ | h
          · simp [Att.Older]
          · exact absurd (Q _ h) id
        · intro k a g' h _; rw [e2] at h; simp [wAt] at h; exact absurd (Q _ h) id)) rfl)
  refine h3.quietly ?_
  -- the vote arrives
  generalize hc3 : Function.update c2 y _ = c3
  have e3 : c3 y = q y ∪ wAt S g y ∪ {.recd (.att e g), .recd (.yes e g y), .busy e} ∪
      {.send (.yes e g y) p} := by
    rw [← hc3, he]; simp only [Function.update_self, e2]; ext b; simp; tauto
  have e3' : ∀ x, x ≠ y → c3 x = c1 x := by
    intro x hx; rw [← hc3]; simp [hx, e2' x hx]
  have h4 := comm_go (S := S) (c := c3) (x := y) (y := p) (μ := .yes e g y) hyp
    (by rw [e3]; simp [hjy]) (by rw [e3' p hyp.symm, ep]; simp [yConf, hjp])
    (by rw [e3]; simp)
  have hfin : Function.update (Function.update c3 y (c3 y \ {.send (.yes e g y) p})) p
      (insert (.recd (.yes e g y)) (c3 p)) = yConf S q g p e K (insert y Y) := by
    funext x
    by_cases hxp : x = p
    · subst hxp
      simp only [Function.update_self, e3' x hyp.symm, ep]
      ext b
      simp only [yConf, ite_true, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      have := fun h => (hq x b h)
      cases b <;> simp [wAt]
      case recd μ => cases μ <;> simp; grind
      case send μ z =>
        have h5 : ∀ μ z, .send μ z ∉ q x := fun _ _ h => hq x _ h
        simp [h5]; grind
    · by_cases hxy : x = y
      · subst hxy
        simp only [Function.update_apply, hxp, ite_false, ite_true, e3, yConf, Set.mem_insert_iff,
          true_or]
        ext b
        have h5 : ∀ μ z, .send μ z ∉ q x := fun _ _ h => Q _ h
        simp [wAt]
        grind
      · simp [Function.update_apply, hxp, hxy, e3' x hxy, ex x hxy hxp, yConf]
  rw [← hfin]
  exact h4

/-! ## The commit -/

variable (S) in
/-- The local states that the head of `g` produces. -/
noncomputable def made (q : PConf Ag Atom Vol A) (g : A) : PConf Ag Atom Vol A := fun x =>
  if x ∈ S.parts g then (q x \ (.app '' S.del g x (q x).app ∪ Set.range .unchanged)) ∪ .app '' S.add g x (q x).app else q x

theorem Quiet.made {q : PConf Ag Atom Vol A} (hq : Quiet q) (g : A) : Quiet (made S q g) := by
  intro x b hb
  unfold IVMAT.made at hb
  split at hb
  · rcases hb with hb | ⟨a, -, rfl⟩
    · exact hq x b hb.1
    · trivial
  · exact hq x b hb

variable (S) in
/-- The local states after the commit, and after the participants in `Z` took the transaction. -/
noncomputable def cConf (q : PConf Ag Atom Vol A) (g : A) (p : Ag) (e : Att Ag) (Z : Set Ag) :
    PConf Ag Atom Vol A := fun x =>
  if x = p then made S q g p ∪ {b | ∃ z ∈ S.parts g, z ≠ p ∧ z ∉ Z ∧ b = .send (.commit e g) z}
  else if x ∈ Z then made S q g x
  else if x ∈ S.voters g then q x ∪ wAt S g x ∪ {.recd (.att e g), .recd (.yes e g x), .busy e}
  else q x

theorem commit_step {q : PConf Ag Atom Vol A} (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    (hq : Quiet q) {g : A} {p : Ag} {K : ℕ} (hp : p ∈ S.voters g) (hc : S.cond g p (q p).app)
    (hjp : .joined ∈ q p) :
    PStep S ⟨yConf S q g p ⟨p, K, 1⟩ K {y | y ∈ S.voters g ∧ y ≠ p}, ∅⟩ (.loc p (.commit ⟨p, K, 1⟩ g))
      ⟨cConf S q g p ⟨p, K, 1⟩ ∅, ∅⟩ := by
  set c := yConf S q g p ⟨p, K, 1⟩ K {y | y ∈ S.voters g ∧ y ≠ p} with hcdef
  have ep : c p = q p ∪ wAt S g p ∪ {.recd (.att ⟨p, K, 1⟩ g), .busy ⟨p, K, 1⟩, .prop K 1 g} ∪
      {b | ∃ y, (y ∈ S.voters g ∧ y ≠ p) ∧ b = .recd (.yes ⟨p, K, 1⟩ g y)} := by
    rw [hcdef]; simp only [yConf, ite_true]; ext b
    have : (∃ y ∈ S.voters g, y ≠ p ∧ ¬ (y ∈ S.voters g ∧ y ≠ p) ∧
        b = .send (.att ⟨p, K, 1⟩ g) y) ↔ False := by simp; grind
    simp only [Set.mem_union, Set.mem_ofPred_eq, this, or_false]
  have happ : (c p).app = (q p).app := by ext a; rw [ep]; simp [PLoc.app, wAt]
  have h := loc_go (S := S) (c := c) (x := p) (l := .commit ⟨p, K, 1⟩ g) (by rw [ep]; simp [hjp])
    (.commit (g := g) (r := ⟨p, K, 1⟩) rfl (by rw [ep]; simp) (by rw [ep]; simp) (by rw [ep]; simp)
      (fun h => by rw [ep]; simp [wAt, h])
      (fun y h1 h2 => by rw [ep]; simp [h1, h2])
      (by rw [happ]; exact hh _ _ _ hc)) rfl
  rw [happ] at h
  refine h.to ?_
  · funext x
    by_cases hxp : x = p
    · subst hxp
      simp only [Function.update_self, ep, cConf, ite_true, made, wf.voters_parts _ hp]
      ext b
      have Q := hq x b
      cases b <;> simp [wAt, QAtom] at Q ⊢
      case recd μ => cases μ <;> simp at Q ⊢ <;> grind
      all_goals grind
    · simp only [Function.update_apply, hxp, ite_false, cConf, Set.mem_empty_iff_false]
      rw [hcdef]; simp [yConf, hxp]

theorem close_step {q : PConf Ag Atom Vol A} (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    (hq : Quiet q) {g : A} {p : Ag} {e : Att Ag} (he : e.by_ = p) {Z : Set Ag} {z : Ag}
    (hz : z ∈ S.parts g) (hzp : z ≠ p) (hzZ : z ∉ Z) (hc : z ∈ S.voters g → S.cond g z (q z).app)
    (hp : p ∈ S.parts g) (hjp : .joined ∈ q p) (hjz : .joined ∈ q z) :
    Goes S ⟨cConf S q g p e Z, ∅⟩ [] ⟨cConf S q g p e (insert z Z), ∅⟩ := by
  have Q := hq z
  have hjp' : .joined ∈ made S q g p := by simp [made, hp, hjp]
  have h1 := comm_go (S := S) (c := cConf S q g p e Z) (x := p) (y := z) (μ := .commit e g) hzp.symm
    (by simp [cConf, hjp']) (by simp only [cConf, hzp, hzZ, ite_false]; split <;> simp [hjz])
    (by simp [cConf, hz, hzp, hzZ])
  refine h1.quietly ?_
  generalize hc1 : Function.update (Function.update (cConf S q g p e Z) p _) z _ = c1
  have ex : ∀ x, x ≠ z → x ≠ p → c1 x = cConf S q g p e Z x := by
    intro x h h'; rw [← hc1]; simp [h, h']
  have ep : c1 p = cConf S q g p e Z p \ {.send (.commit e g) z} := by
    rw [← hc1]; simp [hzp.symm]
  have epf : c1 p = cConf S q g p e (insert z Z) p := by
    rw [ep]; simp only [cConf, ite_true]
    ext b
    have h5 : ∀ μ y, .send μ y ∉ made S q g p := fun _ _ h => (hq.made g) p _ h
    simp
    grind
  have fin : ∀ N, N = made S q g z → Function.update c1 z N = cConf S q g p e (insert z Z) := by
    intro N hN
    funext x
    by_cases hxz : x = z
    · subst hxz; simp [cConf, hzp, hN]
    · by_cases hxp : x = p
      · subst hxp; simp only [Function.update_apply, hxz, ite_false, epf]
      · simp only [Function.update_apply, hxz, ite_false, ex x hxz hxp]
        simp [cConf, hxp, hxz]
  by_cases hv : z ∈ S.voters g
  · have ez : c1 z = insert (.recd (.commit e g)) (q z ∪ wAt S g z ∪
        {.recd (.att e g), .recd (.yes e g z), .busy e}) := by
      rw [← hc1]; simp [cConf, hzp, hzZ, hv]
    have happ : (c1 z).app = (q z).app := by ext a; rw [ez]; simp [PLoc.app, wAt]
    have h2 := loc_go (S := S) (c := c1) (x := z) (l := .closeCommit e g) (by rw [ez]; simp [hjz])
      (.closeVoter hv (by rw [he]; exact hzp) (by rw [ez]; simp) (by rw [ez]; simp) (by rw [ez]; simp)
        (by rw [ez]; simp) (by rw [happ]; exact hh _ _ _ (hc hv))) rfl
    rw [happ] at h2
    rw [fin _ (by
      rw [ez]; simp only [made, hz, ite_true]
      ext b
      have Q := Q b
      cases b <;> simp [wAt, QAtom] at Q ⊢
      case recd μ => cases μ <;> simp at Q ⊢ <;> grind
      all_goals grind)] at h2
    exact Goes.one h2
  · have ez : c1 z = insert (.recd (.commit e g)) (q z) := by
      rw [← hc1]; simp [cConf, hzp, hzZ, hv]
    have happ : (c1 z).app = (q z).app := by ext a; rw [ez]; simp [PLoc.app]
    have h2 := loc_go (S := S) (c := c1) (x := z) (l := .closeCommit e g) (by rw [ez]; simp [hjz])
      (.closeRecipient hz hv (by rw [ez]; simp)) rfl
    rw [happ] at h2
    rw [fin _ (by
      rw [ez]; simp only [made, hz, ite_true]
      ext b
      have Q := Q b
      cases b <;> simp [wAt, QAtom] at Q ⊢
      case recd μ => cases μ <;> simp at Q ⊢ <;> grind
      all_goals grind)] at h2
    exact Goes.one h2

/-! ## The round of an act -/

/-- The number of the next proposal of an agent, and its local state with that number. -/
theorem next_count (s : PLoc Ag Atom Vol A) : ∃ k, .count k ∈ s ∨ k = 0 ∧ ∀ k', .count k' ∉ s := by
  by_cases h : ∃ k, .count k ∈ s
  · obtain ⟨k, h⟩ := h; exact ⟨k, .inl h⟩
  · push Not at h; exact ⟨0, .inr ⟨rfl, h⟩⟩

/-- What a round keeps of an agent: all but its atom of `count`. -/
def SameBut (s s' : PLoc Ag Atom Vol A) : Prop :=
  ∀ b, (match b with | .count _ => False | _ => True) → (b ∈ s ↔ b ∈ s')

/-- Propose and Attempt.  The proposer is willing the act, if it guards it, and nothing else is
under way. -/
theorem attempt_go {q : PConf Ag Atom Vol A} (hq : Quiet q) {g : A} {p : Ag} (hp : IsProposer S g p)
    (hi : p ∈ S.initiators g) (hci : S.condInit g p (q p).app) (hc : S.cond g p (q p).app)
    (hr : ∀ r y, .refused g r y ∉ q p) (hjp : .joined ∈ q p) :
    ∃ q' K t, Quiet q' ∧ (∀ x, x ≠ p → q' x = q x) ∧ SameBut (q p) (q' p) ∧
      PStep S ⟨Function.update q p (q p ∪ wAt S g p), ∅⟩ (.loc p (.propose g)) t ∧
      Goes S t [] ⟨yConf S q' g p ⟨p, K, 1⟩ K ∅, ∅⟩ := by
  obtain ⟨k, hk⟩ := next_count (q p)
  have Q := hq p
  have hap : ∀ a, (.app a ∈ q p ∪ wAt S g p) ↔ .app a ∈ q p := by intro a; simp [wAt]
  have happ : (q p ∪ wAt S g p : PLoc Ag Atom Vol A).app = (q p).app := Set.ext hap
  have h1 := loc_go (S := S) (c := Function.update q p (q p ∪ wAt S g p)) (x := p) (l := .propose g)
    (by simp [hjp])
    (.propose (g := g) (k := k) hp (by simpa [wAt] using hk) (fun h => .inl (by simp [wAt, h]))
      (.inl ⟨hi, by simp only [Function.update_self, happ]; exact hci⟩)
      (fun _ => .inl (by simp only [Function.update_self, happ]; exact hc))
      (by intro k a h; simp [wAt] at h; exact Q _ h) (by intro r y h; simp [wAt] at h; exact hr r y h)
      (by intro r y h; simp [wAt] at h; exact Q _ h)) rfl
  refine ⟨Function.update q p ((q p \ {.count k}) ∪ {.count (k + 1)}), k + 1, _, ?_, ?_, ?_, h1, ?_⟩
  · intro x b hb
    by_cases hx : x = p
    · subst hx
      simp only [Function.update_self] at hb
      rcases hb with hb | rfl
      · exact Q b hb.1
      · trivial
    · simp only [Function.update_apply, hx, ite_false] at hb; exact hq x b hb
  · intro x hx; simp [hx]
  · intro b hb; cases b <;> simp at hb ⊢
  · generalize hc1 : Function.update (Function.update q p (q p ∪ wAt S g p)) p _ = c1
    have ep : c1 p = ((q p \ {.count k}) ∪ {.count (k + 1)}) ∪ wAt S g p ∪ {.prop (k + 1) 0 g} := by
      rw [← hc1]; simp only [Function.update_self]; ext b; simp [wAt]; grind
    have ex : ∀ x, x ≠ p → c1 x = q x := by intro x hx; rw [← hc1]; simp [hx]
    have happ' : (c1 p).app = (q p).app := by ext a; rw [ep]; simp [PLoc.app, wAt]
    have h2 := loc_go (S := S) (c := c1) (x := p) (l := .attempt (k + 1)) (by rw [ep]; simp [hjp])
      (.attempt (g := g) (a := 0) (by rw [ep]; simp) (fun h => by rw [ep]; simp [wAt, h])
        (by rw [happ']; exact hc)
        (free_of (by intro r h; rw [ep] at h; simp [wAt] at h; exact Q _ h))
        (by
          constructor
          · intro r' g' h _; rw [ep] at h; simp [wAt] at h; exact absurd (Q _ h) id
          · intro k' a g' h _; rw [ep] at h; simp [wAt] at h
            rcases h with ⟨rfl, -⟩ | h
            · simp [Att.Older]
            · exact absurd (Q _ h) id)) rfl
    refine Goes.one (h2.to ?_)
    · funext x
      by_cases hx : x = p
      · subst hx
        simp only [Function.update_self, ep, yConf, ite_true]
        ext b
        have h5 : ∀ k a g, .prop k a g ∉ q x := fun _ _ _ h => Q _ h
        cases b <;> simp [wAt]
        case prop => grind
        case recd μ => cases μ <;> simp <;> grind
        all_goals grind
      · simp [Function.update_apply, hx, ex x hx, yConf]

theorem SameBut.app {s s' : PLoc Ag Atom Vol A} (h : SameBut s s') : s'.app = s.app :=
  Set.ext fun a => (h (.app a) trivial).symm

/-- "The round of `g`", from the state in which its proposer is willing it, to the state before
Decide, and Decide.  Its first transition is Propose of `g` by `p`. -/
theorem votes_go' [Finite Ag] (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    {q : PConf Ag Atom Vol A} (hq : Quiet q) {g : A} {p : Ag} (hp : IsProposer S g p)
    (hi : p ∈ S.initiators g) (hci : S.condInit g p (q p).app)
    (hc : ∀ y ∈ S.voters g, S.cond g y (q y).app)
    (hg : ∀ y ∈ S.guards g, (S.person y ∨ S.operated y) ∧ Present S y (q y))
    (hr : ∀ r y, .refused g r y ∉ q p) (hj : ∀ x ∈ S.voters g, .joined ∈ q x) :
    ∃ q' K t, Quiet q' ∧ (∀ x, x ≠ p → q' x = q x) ∧ SameBut (q p) (q' p) ∧
      PStep S ⟨Function.update q p (q p ∪ wAt S g p), ∅⟩ (.loc p (.propose g)) t ∧
      Goes S t []
        ⟨yConf S q' g p ⟨p, K, 1⟩ K {y | y ∈ S.voters g ∧ y ≠ p}, ∅⟩ ∧
      PStep S ⟨yConf S q' g p ⟨p, K, 1⟩ K {y | y ∈ S.voters g ∧ y ≠ p}, ∅⟩
        (.loc p (.commit ⟨p, K, 1⟩ g)) ⟨cConf S q' g p ⟨p, K, 1⟩ ∅, ∅⟩ := by
  have hpv := hp.voter wf
  obtain ⟨q', K, t, h1, h2, h3, h4, h5⟩ :=
    attempt_go (S := S) hq hp hi hci (hc p hpv) hr (hj p hpv)
  have happ : ∀ x, (q' x).app = (q x).app := by
    intro x
    by_cases hx : x = p
    · subst hx; exact h3.app
    · rw [h2 x hx]
  have hj' : ∀ x ∈ S.voters g, .joined ∈ q' x := by
    intro x hxp
    by_cases hx : x = p
    · subst hx; exact (h3 .joined trivial).1 (hj _ hxp)
    · rw [h2 x hx]; exact hj x hxp
  refine ⟨q', K, t, h1, h2, h3, h4, h5.trans ?_,
    commit_step (K := K) wf hh h1 hpv (by rw [happ]; exact hc p hpv) (hj' p hpv)⟩
  exact Goes.each (S := S) (s := fun Y => ⟨yConf S q' g p ⟨p, K, 1⟩ K Y, ∅⟩)
    {y | y ∈ S.voters g ∧ y ≠ p} fun Y y hy hyY =>
      yes_step (e := ⟨p, K, 1⟩) (K := K) h1 rfl hy.1 hy.2 hyY
        (fun hyg => by rw [h2 y hy.2]; exact hg y hyg)
        (by rw [happ]; exact hc y hy.1) (hj' p hpv) (hj' y hy.1)

/-- "The round of `g`", from the state in which its proposer is willing it, to the state before
Decide, and Decide. -/
theorem votes_go [Finite Ag] (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    {q : PConf Ag Atom Vol A} (hq : Quiet q) {g : A} {p : Ag} (hp : IsProposer S g p)
    (hi : p ∈ S.initiators g) (hci : S.condInit g p (q p).app)
    (hc : ∀ y ∈ S.voters g, S.cond g y (q y).app)
    (hg : ∀ y ∈ S.guards g, (S.person y ∨ S.operated y) ∧ Present S y (q y))
    (hr : ∀ r y, .refused g r y ∉ q p) (hj : ∀ x ∈ S.voters g, .joined ∈ q x) :
    ∃ q' K, Quiet q' ∧ (∀ x, x ≠ p → q' x = q x) ∧ SameBut (q p) (q' p) ∧
      Goes S ⟨Function.update q p (q p ∪ wAt S g p), ∅⟩ []
        ⟨yConf S q' g p ⟨p, K, 1⟩ K {y | y ∈ S.voters g ∧ y ≠ p}, ∅⟩ ∧
      PStep S ⟨yConf S q' g p ⟨p, K, 1⟩ K {y | y ∈ S.voters g ∧ y ≠ p}, ∅⟩
        (.loc p (.commit ⟨p, K, 1⟩ g)) ⟨cConf S q' g p ⟨p, K, 1⟩ ∅, ∅⟩ := by
  obtain ⟨q', K, t, h1, h2, h3, h4, h5, h6⟩ := votes_go' wf hh hq hp hi hci hc hg hr hj
  exact ⟨q', K, h1, h2, h3, (Goes.one h4).trans h5, h6⟩

/-- The whole round of `g`.  Its first transition is Propose of `g` by `p`. -/
theorem round_go [Finite Ag] (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    {q : PConf Ag Atom Vol A} (hq : Quiet q) {g : A} {p : Ag} (hp : IsProposer S g p)
    (hi : p ∈ S.initiators g) (hci : S.condInit g p (q p).app)
    (hc : ∀ y ∈ S.voters g, S.cond g y (q y).app)
    (hg : ∀ y ∈ S.guards g, (S.person y ∨ S.operated y) ∧ Present S y (q y))
    (hr : ∀ r y, .refused g r y ∉ q p) (hj : ∀ x ∈ S.parts g, .joined ∈ q x) :
    ∃ q' t, Quiet q' ∧ (∀ x, x ≠ p → q' x = q x) ∧ SameBut (q p) (q' p) ∧
      PStep S ⟨Function.update q p (q p ∪ wAt S g p), ∅⟩ (.loc p (.propose g)) t ∧
      Goes S t [g] ⟨made S q' g, ∅⟩ := by
  have hpv := hp.voter wf
  have hpp := wf.voters_parts _ hpv
  obtain ⟨q', K, t, h1, h2, h3, h0, h4, h5⟩ :=
    votes_go' wf hh hq hp hi hci hc hg hr fun x hx => hj x (wf.voters_parts _ hx)
  have happ : ∀ x, (q' x).app = (q x).app := by
    intro x
    by_cases hx : x = p
    · subst hx; exact h3.app
    · rw [h2 x hx]
  have hj' : ∀ x ∈ S.parts g, .joined ∈ q' x := by
    intro x hxp
    by_cases hx : x = p
    · subst hx; exact (h3 .joined trivial).1 (hj _ hxp)
    · rw [h2 x hx]; exact hj x hxp
  refine ⟨q', t, h1, h2, h3, h0, ?_⟩
  have g3 := Goes.each (S := S) (s := fun Z => ⟨cConf S q' g p ⟨p, K, 1⟩ Z, ∅⟩)
    {z | z ∈ S.parts g ∧ z ≠ p} fun Z z hz hzZ =>
      close_step (e := ⟨p, K, 1⟩) wf hh h1 rfl hz.1 hz.2 hzZ
        (fun hv => by rw [happ]; exact hc z hv) hpp (hj' p hpp) (hj' z hz.1)
  have hfin : cConf S q' g p ⟨p, K, 1⟩ {z | z ∈ S.parts g ∧ z ≠ p} = made S q' g := by
    funext x
    by_cases hx : x = p
    · subst hx; simp only [cConf, ite_true]; ext b; simp; grind
    · by_cases hxp : x ∈ S.parts g
      · simp [cConf, hx, hxp]
      · have : x ∉ S.voters g := fun h => hxp (wf.voters_parts _ h)
        simp [cConf, hx, hxp, this, made]
  rw [hfin] at g3
  exact h4.trans ((Goes.one h5).trans g3)

/-! ## The failing round -/

/-- The local states after `x` voted no on the attempt `e` of `g` by `p`, `p` aborted it, and the
voters in `Z` closed it.
Difference: none. -/
noncomputable def fConf (S : Sys Ag Atom Vol A) (q : PConf Ag Atom Vol A) (g : A) (p : Ag) (e : Att Ag)
    (x : Ag) (Z : Set Ag) : PConf Ag Atom Vol A := fun w =>
  if w = p then q p ∪ {.refused g e x} ∪
      {b | ∃ z ∈ S.voters g, z ≠ p ∧ z ≠ x ∧ z ∉ Z ∧ b = .send (.att e g) z} ∪
      {b | ∃ z ∈ S.voters g, z ≠ p ∧ z ∉ Z ∧ b = .send (.abort e) z}
  else if w = x then q x ∪ {.recd (.no e g x), .unchanged e} ∪ {b | x ∉ Z ∧ b = .voted e}
  else q w

theorem fail_first {q : PConf Ag Atom Vol A} (hq : Quiet q) {g : A} {p x : Ag} {K : ℕ}
    (hu : S.guards g = ∅) (hx : x ∈ S.voters g) (hxp : x ≠ p) (hc : ¬ S.cond g x (q x).app)
    (hjp : .joined ∈ q p) (hjx : .joined ∈ q x) :
    Goes S ⟨yConf S q g p ⟨p, K, 1⟩ K ∅, ∅⟩ [] ⟨fConf S q g p ⟨p, K, 1⟩ x ∅, ∅⟩ := by
  have Q := hq x
  have P := hq p
  have hw : ∀ y, wAt S g y = ∅ := by intro y; simp [wAt, hu]
  have h1 := comm_go (S := S) (c := yConf S q g p ⟨p, K, 1⟩ K ∅) (x := p) (y := x)
    (μ := .att ⟨p, K, 1⟩ g) hxp.symm
    (by simp [yConf, hjp]) (by simp [yConf, hxp, hjx]) (by simp [yConf, hx, hxp])
  refine h1.quietly ?_
  generalize hc1 : Function.update (Function.update (yConf S q g p ⟨p, K, 1⟩ K ∅) p _) x _ = c1
  have ey : c1 x = insert (.recd (.att ⟨p, K, 1⟩ g)) (q x) := by rw [← hc1]; simp [yConf, hxp]
  have ez : ∀ z, z ≠ x → z ≠ p → c1 z = q z := by
    intro z h h'; rw [← hc1]; simp [yConf, h, h']
  have ep : c1 p = q p ∪ {.recd (.att ⟨p, K, 1⟩ g), .busy ⟨p, K, 1⟩, .prop K 1 g} ∪
      {b | ∃ z ∈ S.voters g, z ≠ p ∧ z ≠ x ∧ b = .send (.att ⟨p, K, 1⟩ g) z} := by
    rw [← hc1]; simp only [Function.update_apply, hxp.symm, ite_true, ite_false, yConf, hw]
    ext b
    have h5 : ∀ μ z, .send μ z ∉ q p := fun _ _ h => P _ h
    simp; grind
  have h2 := loc_go (S := S) (c := c1) (x := x) (l := .voteNo ⟨p, K, 1⟩) (by rw [ey]; simp [hjx])
    (.voteNo (g := g) hx hxp (by rw [ey]; simp) (fun h => by simp [hu] at h)
      (by
        have : (c1 x).app = (q x).app := by ext a; rw [ey]; simp [PLoc.app]
        rw [this]; exact hc)
      (free_of (by intro r h; rw [ey] at h; simp at h; exact Q _ h))
      (by
        constructor
        · intro r' g' h _; rw [ey] at h; simp at h
          rcases h with ⟨rfl, -⟩ | h
          · simp [Att.Older]
          · exact absurd (Q _ h) id
        · intro k a g' h _; rw [ey] at h; simp at h; exact absurd (Q _ h) id)) rfl
  refine (Goes.one h2).quietly ?_
  generalize hc2 : Function.update c1 x _ = c2
  have ey2 : c2 x = q x ∪ {.recd (.no ⟨p, K, 1⟩ g x), .voted ⟨p, K, 1⟩, .unchanged ⟨p, K, 1⟩,
      .send (.no ⟨p, K, 1⟩ g x) p} := by
    rw [← hc2]; simp only [Function.update_self, ey]
    ext b
    have h5 : ∀ r g, .recd (.att r g) ∉ q x := fun _ _ h => Q _ h
    simp; grind
  have ez2 : ∀ z, z ≠ x → c2 z = c1 z := by intro z h; rw [← hc2]; simp [h]
  have h3 := comm_go (S := S) (c := c2) (x := x) (y := p) (μ := .no ⟨p, K, 1⟩ g x) hxp
    (by rw [ey2]; simp [hjx]) (by rw [ez2 p hxp.symm, ep]; simp [hjp]) (by rw [ey2]; simp)
  refine h3.quietly ?_
  generalize hc3 : Function.update (Function.update c2 x _) p _ = c3
  have ey3 : c3 x = q x ∪ {.recd (.no ⟨p, K, 1⟩ g x), .voted ⟨p, K, 1⟩, .unchanged ⟨p, K, 1⟩} := by
    rw [← hc3]; simp only [Function.update_apply, hxp, ite_false, ite_true, ey2]
    ext b
    have h5 : ∀ μ z, .send μ z ∉ q x := fun _ _ h => Q _ h
    simp; grind
  have ez3 : ∀ z, z ≠ x → z ≠ p → c3 z = q z := by
    intro z h h'; rw [← hc3]; simp [h, h', ez2 z h, ez z h h']
  have ep3 : c3 p = insert (.recd (.no ⟨p, K, 1⟩ g x)) (c1 p) := by
    rw [← hc3]; simp [ez2 p hxp.symm]
  have h4 := loc_go (S := S) (c := c3) (x := p) (l := .abort ⟨p, K, 1⟩ g)
    (by rw [ep3, ep]; simp [hjp])
    (.abortNo (g := g) (r := ⟨p, K, 1⟩) (y := x) rfl (by rw [ep3, ep]; simp) (by rw [ep3, ep]; simp)
      (by rw [ep3, ep]; simp) (by rw [ep3]; simp)) rfl
  refine Goes.one (h4.to ?_)
  funext z
  by_cases hzp : z = p
  · subst hzp
    simp only [Function.update_self, ep3, ep, fConf, ite_true]
    ext b
    have P := P b
    cases b <;> simp [QAtom] at P ⊢
    case recd μ => cases μ <;> simp at P ⊢ <;> grind
    all_goals grind
  · by_cases hzx : z = x
    · subst hzx
      simp only [Function.update_apply, hzp, ite_false, ey3, fConf, ite_true]
      ext b; simp; grind
    · simp [Function.update_apply, hzp, hzx, fConf, ez3 z hzx hzp]

theorem fail_close {q : PConf Ag Atom Vol A} (hq : Quiet q) {g : A} {p x : Ag} {e : Att Ag}
    (he : e.by_ = p) (hxp : x ≠ p) {Z : Set Ag} {z : Ag} (hz : z ∈ S.voters g) (hzp : z ≠ p)
    (hzZ : z ∉ Z) (hjp : .joined ∈ q p) (hjz : .joined ∈ q z) :
    Goes S ⟨fConf S q g p e x Z, ∅⟩ [] ⟨fConf S q g p e x (insert z Z), ∅⟩ := by
  have Q := hq z
  have P := hq p
  have h5 : ∀ μ y, .send μ y ∉ q p := fun _ _ h => P _ h
  by_cases hzx : z = x
  · subst hzx
    have h1 := comm_go (S := S) (c := fConf S q g p e z Z) (x := p) (y := z) (μ := .abort e) hzp.symm
      (by simp [fConf, hjp]) (by simp [fConf, hzp, hjz]) (by simp [fConf, hz, hzp, hzZ])
    refine h1.quietly ?_
    generalize hc1 : Function.update (Function.update (fConf S q g p e z Z) p _) z _ = c1
    have ez : c1 z = q z ∪ {.recd (.no e g z), .voted e, .unchanged e, .recd (.abort e)} := by
      rw [← hc1]; simp only [Function.update_self, fConf, hzp, ite_false, ite_true]
      ext b; simp [hzZ]; grind
    have h2 := loc_go (S := S) (c := c1) (x := z) (l := .closeAbort e) (by rw [ez]; simp [hjz])
      (.closeAbortVoted (by rw [he]; exact hzp) (by rw [ez]; simp) (by rw [ez]; simp)) rfl
    refine Goes.one (h2.to ?_)
    funext w
    by_cases hwz : w = z
    · subst hwz
      simp only [Function.update_self, ez, fConf, hzp, ite_false, ite_true]
      ext b
      have Q := Q b
      cases b <;> simp [QAtom] at Q ⊢
      case recd μ => cases μ <;> simp at Q ⊢ <;> grind
      all_goals grind
    · by_cases hwp : w = p
      · subst hwp
        simp only [Function.update_apply, hwz, ite_false, ← hc1, ite_true, fConf]
        ext b; simp; grind
      · simp [Function.update_apply, hwz, ← hc1, hwp, fConf]
  · have h1 := comm_go (S := S) (c := fConf S q g p e x Z) (x := p) (y := z) (μ := .att e g) hzp.symm
      (by simp [fConf, hjp]) (by simp [fConf, hzp, hzx, hjz]) (by simp [fConf, hz, hzp, hzZ, hzx])
    refine h1.quietly ?_
    generalize hc1 : Function.update (Function.update (fConf S q g p e x Z) p _) z _ = c1
    have ez : c1 z = insert (.recd (.att e g)) (q z) := by rw [← hc1]; simp [fConf, hzp, hzx]
    have ep : c1 p = fConf S q g p e x Z p \ {.send (.att e g) z} := by
      rw [← hc1]; simp [hzp.symm]
    have h2 := comm_go (S := S) (c := c1) (x := p) (y := z) (μ := .abort e) hzp.symm
      (by rw [ep]; simp [fConf, hjp]) (by rw [ez]; simp [hjz])
      (by rw [ep]; simp [fConf, hz, hzp, hzZ])
    refine h2.quietly ?_
    generalize hc2 : Function.update (Function.update c1 p _) z _ = c2
    have ez2 : c2 z = insert (.recd (.abort e)) (insert (.recd (.att e g)) (q z)) := by
      rw [← hc2]; simp [ez]
    have h3 := loc_go (S := S) (c := c2) (x := z) (l := .closeAbort e) (by rw [ez2]; simp [hjz])
      (.closeAbortFree (g := g) hz (by rw [he]; exact hzp) (by rw [ez2]; simp) (by rw [ez2]; simp)
        (by rw [ez2]; simp; exact fun h => Q _ h)) rfl
    refine Goes.one (h3.to ?_)
    funext w
    by_cases hwz : w = z
    · subst hwz
      simp only [Function.update_self, ez2, fConf, hzp, hzx, ite_false]
      ext b
      have Q := Q b
      cases b <;> simp [QAtom] at Q ⊢
      case recd μ => cases μ <;> simp at Q ⊢ <;> tauto
    · by_cases hwp : w = p
      · subst hwp
        simp only [Function.update_apply, hwz, ite_false, ← hc2, ite_true, ep, fConf]
        ext b; simp; grind
      · simp only [Function.update_apply, hwz, ← hc2, hwp, ← hc1, fConf, ite_false,
          Set.mem_insert_iff, Ne.symm hzx, false_or]

/-- The local states after the failing round. -/
def refuse (q : PConf Ag Atom Vol A) (g : A) (p : Ag) (e : Att Ag) (x : Ag) : PConf Ag Atom Vol A :=
  fun w => q w ∪ {b | w = p ∧ b = .refused g e x ∨ w = x ∧ (b = .recd (.no e g x) ∨ b = .unchanged e)}

/-- "The failing round of `p` and `g`."  Its first transition is Propose of `g` by `p`. -/
theorem fail_go [Finite Ag] (wf : S.WF) {q : PConf Ag Atom Vol A} (hq : Quiet q) {g : A} {p x : Ag}
    (hu : S.guards g = ∅) (hi : p = S.proposer g) (hci : S.condInit g p (q p).app)
    (hc : S.cond g p (q p).app) (hr : ∀ r y, .refused g r y ∉ q p) (hx : x ∈ S.voters g)
    (hcx : ¬ S.cond g x (q x).app) (hj : ∀ x ∈ S.voters g, .joined ∈ q x) :
    ∃ q' K t, Quiet q' ∧ (∀ x, x ≠ p → q' x = q x) ∧ SameBut (q p) (q' p) ∧
      PStep S ⟨q, ∅⟩ (.loc p (.propose g)) t ∧
      Goes S t [] ⟨refuse q' g p ⟨p, K, 1⟩ x, ∅⟩ := by
  have hp : IsProposer S g p := .inr ⟨hu, hi⟩
  have hpv := hp.voter wf
  have hxp : x ≠ p := fun h => hcx (h ▸ hc)
  obtain ⟨q', K, t, h1, h2, h3, h4, h5⟩ := attempt_go (S := S) hq hp (hi ▸ wf.proposer g hu) hci hc hr (hj p hpv)
  have e0 : Function.update q p (q p ∪ wAt S g p) = q := by simp [wAt, hu]
  rw [e0] at h4
  have hj' : ∀ x ∈ S.voters g, .joined ∈ q' x := by
    intro w hw
    by_cases hwp : w = p
    · subst hwp; exact (h3 .joined trivial).1 (hj _ hw)
    · rw [h2 w hwp]; exact hj w hw
  refine ⟨q', K, t, h1, h2, h3, h4, (h5.trans
    (fail_first h1 hu hx hxp (by rw [h2 x hxp]; exact hcx) (hj' p hpv) (hj' x hx))).trans ?_⟩
  have g3 := Goes.each (S := S) (s := fun Z => ⟨fConf S q' g p ⟨p, K, 1⟩ x Z, ∅⟩)
    {z | z ∈ S.voters g ∧ z ≠ p} fun Z z hz hzZ =>
      fail_close (e := ⟨p, K, 1⟩) h1 rfl hxp hz.1 hz.2 hzZ (hj' p hpv) (hj' z hz.1)
  have hfin : fConf S q' g p ⟨p, K, 1⟩ x {z | z ∈ S.voters g ∧ z ≠ p} = refuse q' g p ⟨p, K, 1⟩ x := by
    clear hi
    funext w
    ext b
    simp only [fConf, refuse]
    split
    · subst_vars; simp [hxp.symm]; grind
    · split
      · subst_vars; simp [hxp, hx]; tauto
      · simp [*]
  rwa [hfin] at g3

end Yes

end Grassroots.IVMAT
