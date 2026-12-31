/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the
three parts of a stage of the run of the proof of Proposition (Completeness).
Source: EShapiro2/IVMAT, commit 3547faa, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Stages

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag]

/-- What the Calculus, the paragraph The first proposer and the paragraph The proposer have of the
acts, as the proof uses them.
Difference: representation.  Decision 127. -/
structure Firsts (S : Sys Ag Atom Vol A) : Prop where
  /-- "A guard of `C` that is an initiator of `C` is a first proposer of `C`.  By W7 of the Calculus `C` has
  one": a guard that is an
  initiator, and that names each other agent, or meets it, both being persons and guards.  "If `C`
  creates an agent, then `y` is also the guard whose Willing creates it." -/
  first : ∀ g, S.guards g ≠ ∅ → ∃ y ∈ S.guards g, y ∈ S.initiators g ∧
    (S.created g ≠ ∅ → y = S.starter g) ∧ ∀ z ∈ S.unnamed g y, z ≠ y ∧ z ∈ S.guards g ∧
      ∀ s, S.Reach s → S.cond g y (s.conf y) → S.cond g z (s.conf z) → S.person y ∧ S.person z
  /-- `B°_x` has primitive atoms of `B_x`. -/
  other : ∀ g x s, S.cond g x s → S.condOther g x s
  /-- The atoms by which an initiator has the values of the act are of `B_p`. -/
  init : ∀ g x s, S.cond g x s → S.condInit g x s
  /-- R3: an agent that an act creates is not a person, and has undertaken no contract. -/
  created : ∀ g z s, z ∈ S.created g → S.cond g z s → ¬ S.person z ∧ ∀ a ∈ s, ¬ S.undertaking a
  /-- "So one guard `y` of `C` starts `z`": an act that creates an agent has a guard. -/
  guarded : ∀ g, S.guards g = ∅ → S.created g = ∅
  creates : ∀ g z, z ∈ S.created g → ∀ s, ∃ a ∈ S.add g z s, S.undertaking a
  /-- R2 and R4: "Each participant of `g` that `g` does not create has an undertaking of a contract
  of `𝒢` …, or guards `g`." -/
  part : ∀ g x s, x ∈ S.parts g → S.cond g x s →
    x ∈ S.created g ∨ x ∈ S.guards g ∨ ∃ a ∈ s, S.undertaking a

/-! ## Finite sequences with their liveness classes -/

/-- From `s` to `s'` there is a finite sequence that takes the acts `as` and has a transition of each
class of `K`. -/
def Does (S : Sys Ag Atom Vol A) (K : Set (Cls Ag Vol A)) (s : PState Ag Atom Vol A) (as : List A)
    (s' : PState Ag Atom Vol A) : Prop :=
  ∃ L, Exec S s L s' ∧ Seg.takes L = as ∧ ∀ κ ∈ K, ∃ x ∈ L, x.1.cls S = some κ

theorem Does.of {s s' : PState Ag Atom Vol A} {as : List A} (h : Goes S s as s') : Does S ∅ s as s' :=
  let ⟨L, h1, h2⟩ := h; ⟨L, h1, h2, fun _ h => absurd h id⟩

theorem Does.mono {s s' : PState Ag Atom Vol A} {as : List A} {K K' : Set (Cls Ag Vol A)}
    (h : Does S K s as s') (hK : K' ⊆ K) : Does S K' s as s' :=
  let ⟨L, h1, h2, h3⟩ := h; ⟨L, h1, h2, fun κ h => h3 κ (hK h)⟩

theorem Does.trans {s t u : PState Ag Atom Vol A} {as bs : List A} {K K' : Set (Cls Ag Vol A)}
    (h : Does S K s as t) (h' : Does S K' t bs u) : Does S (K ∪ K') s (as ++ bs) u := by
  obtain ⟨L, h1, rfl, h2⟩ := h
  obtain ⟨L', h1', rfl, h2'⟩ := h'
  refine ⟨L ++ L', h1.append h1', by simp [Seg.takes], ?_⟩
  rintro κ (h | h)
  · obtain ⟨x, h3, h4⟩ := h2 κ h; exact ⟨x, List.mem_append_left _ h3, h4⟩
  · obtain ⟨x, h3, h4⟩ := h2' κ h; exact ⟨x, List.mem_append_right _ h3, h4⟩

theorem Does.one {s t : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (h : PStep S s l t)
    (hk : l.Keeps := by trivial) :
    Does S {κ | l.cls S = some κ} s l.takes t :=
  ⟨[(l, t)], ⟨⟨h, hk⟩, rfl⟩, by simp [Seg.takes], fun κ h => ⟨(l, t), by simp, h⟩⟩

theorem Does.each {ι : Type} {s : Set ι → PState Ag Atom Vol A} {V : Set ι} (hV : V.Finite)
    (K : ι → Set (Cls Ag Vol A))
    (h : ∀ Y y, y ∈ V → y ∉ Y → Does S (K y) (s Y) [] (s (insert y Y))) :
    Does S {κ | ∃ y ∈ V, κ ∈ K y} (s ∅) [] (s V) := by
  have key : ∀ F : Set ι, F.Finite → F ⊆ V → Does S {κ | ∃ y ∈ F, κ ∈ K y} (s ∅) [] (s F) := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty => exact fun _ => (Does.of (.refl _)).mono (by simp)
    | @insert a F hn _ ih =>
      intro hF
      refine ((ih fun x hx => hF (.inr hx)).trans (h F a (hF (.inl rfl)) hn)).mono ?_
      rintro κ ⟨y, rfl | hy, hκ⟩
      · exact .inr hκ
      · exact .inl ⟨y, hy, hκ⟩
  exact key V hV subset_rfl

theorem Exec.reach {s s' : PState Ag Atom Vol A} {L : Seg Ag Atom Vol A} (h : Exec S s L s')
    (hs : PReach S s) : PReach S s' := by
  induction L generalizing s with
  | nil => cases h; exact hs
  | cons a L ih => exact ih h.2 (.step hs h.1.1)

theorem Does.reach {s s' : PState Ag Atom Vol A} {as : List A} {K : Set (Cls Ag Vol A)}
    (h : Does S K s as s') (hs : PReach S s) : PReach S s' :=
  let ⟨_, h1, _⟩ := h; h1.reach hs

theorem Goes.reach {s s' : PState Ag Atom Vol A} {as : List A} (h : Goes S s as s')
    (hs : PReach S s) : PReach S s' :=
  let ⟨_, h1, _⟩ := h; h1.reach hs

/-- A finite part of a run is followed by each transition that may be taken. -/
theorem PRun.extend (r : PRun S) {n : ℕ} {l : PLabel Ag Vol A} {s' : PState Ag Atom Vol A}
    (hs : PStep S (r.state n) l s') (h2 : ∀ k < n, r.label k ≠ none) :
    ∃ r' : PRun S, r'.state n = r.state n ∧ r'.label n = some l ∧ r'.state (n + 1) = s' ∧
      ∀ k < n + 1, r'.label k ≠ none := by
  refine ⟨⟨fun k => if k ≤ n then r.state k else s',
    fun k => if k < n then r.label k else if k = n then some l else none, by simp [r.init], ?_, ?_⟩,
    by simp, by simp, by simp, ?_⟩
  · intro k l' hl
    beta_reduce at hl ⊢
    rcases lt_trichotomy k n with h | h | h
    · rw [ite_eq_left h] at hl
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact r.step k l' hl
    · subst h
      simp at hl
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), ← hl]; exact hs
    · simp [show ¬ k < n by omega, show k ≠ n by omega] at hl
  · intro k hl
    beta_reduce at hl ⊢
    rcases lt_trichotomy k n with h | h | h
    · rw [ite_eq_left h] at hl; exact absurd hl (h2 k h)
    · subst h; simp at hl
    · simp [show ¬ k + 1 < n by omega, show k + 1 ≠ n by omega, show ¬ k ≤ n by omega,
        show ¬ k + 1 ≤ n by omega]
  · intro k hk
    show (if k < n then r.label k else if k = n then some l else none) ≠ none
    split
    · exact h2 k ‹_›
    · simp [show k = n by omega]

/-- Each state that is reached is of a run. -/
theorem PReach.run {s : PState Ag Atom Vol A} (h : PReach S s) :
    ∃ (r : PRun S) (n : ℕ), r.state n = s ∧ ∀ k < n, r.label k ≠ none := by
  induction h with
  | init => exact ⟨⟨fun _ => .initial, fun _ => none, rfl, by simp, by simp⟩, 0, rfl, by simp⟩
  | @step s l s' _ hs ih =>
    obtain ⟨r, n, rfl, h2⟩ := ih
    obtain ⟨r', -, -, h3, h4⟩ := r.extend hs h2
    exact ⟨r', n + 1, h3, h4⟩

theorem PReach.joined (wf : S.WF) (M : Names S) {s : PState Ag Atom Vol A} (h : PReach S s) :
    AllJoined M s.conf := by
  obtain ⟨r, n, rfl, -⟩ := h.run
  exact r.joined wf M n

/-! ## The state between two stages -/

/-- What holds of the state `(q, ∅)` before each stage; `c` is the configuration of the value of
`σ`. -/
structure Stage (S : Sys Ag Atom Vol A) (q : PConf Ag Atom Vol A) (c : Ag → Set Atom) : Prop where
  reach : PReach S ⟨q, ∅⟩
  quiet : Quiet q
  app : ∀ x, (q x).app = c x
  person : ∀ x, S.person x → .joined ∈ q x
  empty : ∀ x, ¬ S.person x → c x = ∅ → q x = ∅
  /-- Each refusal is of a vote no in the record of its voter. -/
  refused : ∀ p g r y, .refused g r y ∈ q p → S.guards g = ∅ ∧ r.by_ = p ∧ y ∈ S.voters g ∧ y ≠ p ∧
    .recd (.no r g y) ∈ q y
  nos : ∀ x g r y, .recd (.no r g y) ∈ q x → y = x ∧ .refused g r y ∈ q r.by_
  finite : {z : A × Att Ag × Ag | .refused z.1 z.2.1 z.2.2 ∈ q z.2.1.by_}.Finite

/-- "A quiet state is still if no liveness class of Retract is enabled in it." -/
def Still (S : Sys Ag Atom Vol A) (q : PConf Ag Atom Vol A) (c : Ag → Set Atom) : Prop :=
  ∀ p g r y, .refused g r y ∈ q p → ¬ S.cond g y (c y)

/-- "An agent `p` may now propose an act `g` with no guard in a quiet state." -/
def MayNow (S : Sys Ag Atom Vol A) (q : PConf Ag Atom Vol A) (p : Ag) (g : A) : Prop :=
  S.guards g = ∅ ∧ p = S.proposer g ∧ S.condInit g p (q p).app ∧ S.cond g p (q p).app ∧
    ∀ r y, .refused g r y ∉ q p

section
variable {q : PConf Ag Atom Vol A} {c : Ag → Set Atom} (M : Names S)

theorem Stage.joined (h : Stage S q c) (wf : S.WF) (M : Names S) {x : Ag}
    (hx : S.person x ∨ (c x).Nonempty) : .joined ∈ q x := by
  rcases hx with hx | ⟨a, ha⟩
  · exact h.person x hx
  · rw [← h.app] at ha; exact (h.reach.joined wf M x _ ha).1

include M

/-! ## The first part: Retract -/

/-- The local states after the votes no of `Y` and their refusals are removed. -/
def without (q : PConf Ag Atom Vol A) (Y : Set (A × Att Ag × Ag)) : PConf Ag Atom Vol A := fun x =>
  q x \ {b | ∃ z ∈ Y, b = .refused z.1 z.2.1 z.2.2 ∨ b = .recd (.no z.2.1 z.1 z.2.2)}

theorem retract_go (wf : S.WF) (h : Stage S q c) {Y : Set (A × Att Ag × Ag)} {g : A} {r : Att Ag}
    {y : Ag} (hz : .refused g r y ∈ q r.by_) (hY : (g, r, y) ∉ Y) (hc : S.cond g y (c y)) :
    Does S {.retract y r} ⟨without q Y, ∅⟩ [] ⟨without q (insert (g, r, y) Y), ∅⟩ := by
  obtain ⟨-, -, h2, h3, h4⟩ := h.refused _ _ _ _ hz
  have hjy := (h.reach.joined wf M y _ h4).1
  have hjp := (h.reach.joined wf M r.by_ _ hz).1
  have h5 : ∀ x μ z, .send μ z ∉ q x := fun x _ _ h' => h.quiet x _ h'
  have h6 : ∀ x r z, .recd (.retract r z) ∉ q x := fun x _ _ h' => h.quiet x _ h'
  have h7 : ∀ x, .refused g r y ∈ q x → x = r.by_ := fun x h' => (h.refused _ _ _ _ h').2.1.symm
  have h8 : ∀ x, .recd (.no r g y) ∈ q x → x = y := fun x h' => (h.nos _ _ _ _ h').1.symm
  have s1 := loc_go (S := S) (c := without q Y) (x := y) (l := .retract r)
    (by simp [without, hjy])
    (.retract (g := g) h2 h3 (by simp [without, h4]; grind)
      (by
        have : (without q Y y).app = c y := by
          rw [← h.app]; ext a; simp [without, PLoc.app]
        rw [this]; exact .inl hc)) rfl
  refine ((Does.one s1).trans (.of ?_)).mono (K' := {.retract y r}) (by
    rintro κ rfl; exact .inl rfl)
  generalize hc1 : Function.update (without q Y) y _ = c1
  have ey : c1 y = (without q Y y \ {.recd (.no r g y)}) ∪ {.send (.retract r y) r.by_} := by
    rw [← hc1]; simp
  have ex : ∀ x, x ≠ y → c1 x = without q Y x := by intro x hx; rw [← hc1]; simp [hx]
  refine (comm_go (S := S) (c := c1) (x := y) (y := r.by_) (μ := .retract r y) h3
    (by rw [ey]; simp [without, hjy]) (by rw [ex _ h3.symm]; simp [without, hjp])
    (by rw [ey]; simp)).quietly ?_
  generalize hc2 : Function.update (Function.update c1 y _) r.by_ _ = c2
  have ep : c2 r.by_ = insert (.recd (.retract r y)) (without q Y r.by_) := by
    rw [← hc2]; simp [ex _ h3.symm]
  have ey2 : c2 y = without q Y y \ {.recd (.no r g y)} := by
    rw [← hc2]; simp only [Function.update_apply, h3, ite_false, ite_true, ey]
    ext b; have := h5 y; simp [without]; grind
  have ex2 : ∀ x, x ≠ y → x ≠ r.by_ → c2 x = without q Y x := by
    intro x hx hx'; rw [← hc2]; simp [hx, hx', ex x hx]
  have s2 := loc_go (S := S) (c := c2) (x := r.by_) (l := .retract r)
    (by rw [ep]; simp [without, hjp])
    (.retracted (g := g) (y := y) rfl (by rw [ep]; simp) (by rw [ep]; simp [without, hz]; grind)) rfl
  refine Goes.one (s2.to ?_)
  funext x
  by_cases hxp : x = r.by_
  · subst hxp
    simp only [Function.update_self, ep]
    ext b
    have := h6 r.by_ r y
    have := h8 r.by_
    simp [without]; grind
  · simp only [Function.update_apply, hxp, ite_false]
    by_cases hxy : x = y
    · subst hxy
      rw [ey2]; ext b
      have := h7 x
      simp [without]; grind
    · rw [ex2 x hxy hxp]; ext b
      have := h7 x
      have := h8 x
      simp [without]; grind

/-- "First, `r` has Retract of each vote no that may be retracted, with Communicate of each
retraction, and Retract at its proposer …" -/
theorem retracts (wf : S.WF) (h : Stage S q c) :
    ∃ q', Stage S q' c ∧ Still S q' c ∧ (∀ p g r y, .refused g r y ∈ q' p → .refused g r y ∈ q p) ∧
      Does S {κ | ∃ g r y, .refused g r y ∈ q r.by_ ∧ S.cond g y (c y) ∧ κ = .retract y r}
        ⟨q, ∅⟩ [] ⟨q', ∅⟩ := by
  set V : Set (A × Att Ag × Ag) :=
    {z | .refused z.1 z.2.1 z.2.2 ∈ q z.2.1.by_ ∧ S.cond z.1 z.2.2 (c z.2.2)} with hV
  have hd := Does.each (S := S) (s := fun Y => ⟨without q Y, ∅⟩) (V := V)
    (h.finite.subset fun z hz => hz.1) (fun z => {.retract z.2.2 z.2.1})
    fun Y z hz hzY => retract_go M wf h hz.1 hzY hz.2
  have e0 : without q ∅ = q := by funext x; simp [without]
  simp only [e0] at hd
  have happ : ∀ x, (without q V x).app = c x := by
    intro x; rw [← h.app]; ext a; simp [without, PLoc.app]
  refine ⟨without q V, ⟨hd.reach h.reach, fun x b hb => h.quiet x b hb.1, happ, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, fun p g r y hh => hh.1, hd.mono ?_⟩
  · intro x hx; simp [without, h.person x hx]
  · intro x h1 h2; simp [without, h.empty x h1 h2]
  · intro p g r y hh
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.refused _ _ _ _ hh.1
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    rintro ⟨z, hz, e⟩
    simp at e
    refine hh.2 ⟨z, hz, .inl ?_⟩
    simp [e]
  · intro x g r y hh
    obtain ⟨h1, h2⟩ := h.nos _ _ _ _ hh.1
    refine ⟨h1, h2, ?_⟩
    rintro ⟨z, hz, e⟩
    simp at e
    refine hh.2 ⟨z, hz, .inr ?_⟩
    simp [e]
  · exact h.finite.subset fun z hz => hz.1
  · intro p g r y hh hc
    refine hh.2 ⟨(g, r, y), ⟨?_, hc⟩, .inl rfl⟩
    have := (h.refused _ _ _ _ hh.1).2.1
    exact this ▸ hh.1
  · rintro κ ⟨g, r, y, h1, h2, rfl⟩
    exact ⟨(g, r, y), ⟨h1, h2⟩, rfl⟩

/-! ## The second part: the failing rounds -/

omit M in
theorem mem_refuse {g : A} {p : Ag} {e : Att Ag} {x w : Ag} {b : PAtom Ag Atom Vol A} :
    b ∈ refuse q g p e x w ↔
      b ∈ q w ∨ w = p ∧ b = .refused g e x ∨ w = x ∧ (b = .recd (.no e g x) ∨ b = .unchanged e) := Iff.rfl

theorem fail_stage [Finite Ag] (wf : S.WF) (ha : Acts S) (hsuf : S.Suffice) (hrc : ∃ w, S.Reach ⟨c, w⟩)
    (h : Stage S q c) (hs : Still S q c) {p : Ag} {g : A} (hm : MayNow S q p g) (hn : ¬ S.Ready c g) :
    ∃ q', Stage S q' c ∧ Still S q' c ∧
      (∀ p' g' r y, .refused g' r y ∈ q' p' → .refused g' r y ∈ q p' ∨ p' = p ∧ g' = g) ∧
      Does S {.propose p g} ⟨q, ∅⟩ [] ⟨q', ∅⟩ := by
  obtain ⟨hu, hi, hci, hc, hr⟩ := hm
  obtain ⟨x, hx, hcx⟩ : ∃ x ∈ S.voters g, ¬ S.cond g x (c x) := by
    by_contra hno
    push Not at hno
    obtain ⟨w, hw⟩ := hrc
    exact hn (hsuf _ hw g (by simp [hu]) hno)
  rw [← h.app] at hcx
  have J := h.reach.joined wf M
  have hj : ∀ x ∈ S.voters g, .joined ∈ q x := by
    intro z hz
    by_cases hzp : z = p
    · subst hzp
      obtain ⟨a, ha⟩ := ha.undertaken g z _ hu (hi ▸ wf.proposer g hu) hc
      exact (J z _ ha).1
    · obtain ⟨a, h1, h2⟩ := M.init g p _ hu (hi ▸ wf.proposer g hu) hci z (M.parts g (wf.voters_parts g hz)) hzp
      exact (J p _ h1).2 z h2
  obtain ⟨q', K, t, h1, h2, h3, h4, h5⟩ := fail_go (S := S) wf h.quiet hu hi hci hc hr hx hcx hj
  have hxp : x ≠ p := by rintro rfl; exact hcx hc
  have same : ∀ w b, (match b with | .count _ => False | _ => True) → (b ∈ q' w ↔ b ∈ q w) := by
    intro w b hb
    by_cases hw : w = p
    · subst hw; exact (h3 b hb).symm
    · rw [h2 w hw]
  have hd : Does S {.propose p g} ⟨q, ∅⟩ [] ⟨refuse q' g p ⟨p, K, 1⟩ x, ∅⟩ :=
    ((Does.one h4).trans (.of h5)).mono (by rintro κ rfl; exact .inl rfl)
  have happ : ∀ w, (refuse q' g p ⟨p, K, 1⟩ x w).app = c w := by
    intro w; rw [← h.app]; ext a
    simp only [PLoc.app, Set.mem_ofPred_eq, mem_refuse, same w (.app a) trivial]; simp
  have hne : ∀ w, .joined ∈ q w → ¬ (¬ S.person w ∧ c w = ∅) := by
    rintro w hw ⟨h6, h7⟩; rw [h.empty w h6 h7] at hw; exact hw
  refine ⟨_, ⟨hd.reach h.reach, ?_, happ, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hd⟩
  · rintro w b (hb | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact h1 w b hb
    · trivial
    · exact rfl
    · trivial
  · intro w hw; exact .inl ((same w .joined trivial).2 (h.person w hw))
  · intro w h6 h7
    have h8 : w ≠ p := by rintro rfl; exact hne _ (hj _ (by
      exact (IsProposer.voter wf (.inr ⟨hu, hi⟩)))) ⟨h6, h7⟩
    have h9 : w ≠ x := by rintro rfl; exact hne _ (hj _ hx) ⟨h6, h7⟩
    ext b
    rw [mem_refuse, h2 w h8, h.empty w h6 h7]; simp [h8, h9]
  · intro p' g' r y hh
    simp only [mem_refuse, same p' (.refused g' r y) trivial] at hh
    rcases hh with hh | ⟨rfl, hh⟩ | ⟨-, hh⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h.refused _ _ _ _ hh
      exact ⟨a1, a2, a3, a4, .inl ((same _ (.recd _) trivial).2 a5)⟩
    · simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh
      exact ⟨hu, rfl, hx, hxp, .inr (.inr ⟨rfl, .inl rfl⟩)⟩
    · simp at hh
  · intro w g' r y hh
    simp only [mem_refuse, same w (.recd _) trivial] at hh
    rcases hh with hh | ⟨-, hh⟩ | ⟨rfl, hh⟩
    · obtain ⟨a1, a2⟩ := h.nos _ _ _ _ hh
      exact ⟨a1, .inl ((same _ (.refused _ _ _) trivial).2 a2)⟩
    · simp at hh
    · simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh
      exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  · refine (h.finite.insert (g, ⟨p, K, 1⟩, x)).subset ?_
    rintro ⟨g', r, y⟩ hz
    simp only [Set.mem_ofPred_eq, mem_refuse, same _ (.refused g' r y) trivial] at hz
    rcases hz with hz | ⟨-, hz⟩ | ⟨-, hz⟩
    · exact .inr hz
    · simp at hz; left; simp [hz]
    · simp at hz
  · intro p' g' r y hh
    simp only [mem_refuse, same p' (.refused g' r y) trivial] at hh
    rcases hh with hh | ⟨rfl, hh⟩ | ⟨-, hh⟩
    · exact hs _ _ _ _ hh
    · simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh
      rw [← h.app]; exact hcx
    · simp at hh
  · intro p' g' r y hh
    simp only [mem_refuse, same p' (.refused g' r y) trivial] at hh
    rcases hh with hh | ⟨rfl, hh⟩ | ⟨-, hh⟩
    · exact .inl hh
    · simp at hh; exact .inr ⟨rfl, hh.1⟩
    · simp at hh

/-- "Second, `r` has the failing round of each pair `(p, g)` of number at most `j` such that `g` has
no guard, `p` may now propose `g`, and `g` is not ready in `c^j`." -/
theorem fails [Finite Ag] (wf : S.WF) (ha : Acts S) (hsuf : S.Suffice) (hrc : ∃ w, S.Reach ⟨c, w⟩)
    (h : Stage S q c) (hs : Still S q c) {V : Set (Ag × A)} (hV : V.Finite) :
    ∃ q', Stage S q' c ∧ Still S q' c ∧
      Does S {κ | ∃ p g, (p, g) ∈ V ∧ MayNow S q p g ∧ ¬ S.Ready c g ∧ κ = .propose p g}
        ⟨q, ∅⟩ [] ⟨q', ∅⟩ := by
  suffices ∃ q', Stage S q' c ∧ Still S q' c ∧
      (∀ p g r y, .refused g r y ∈ q' p → .refused g r y ∈ q p ∨ (p, g) ∈ V) ∧
      Does S {κ | ∃ p g, (p, g) ∈ V ∧ MayNow S q p g ∧ ¬ S.Ready c g ∧ κ = .propose p g}
        ⟨q, ∅⟩ [] ⟨q', ∅⟩ by
    obtain ⟨q', h1, h2, -, h3⟩ := this; exact ⟨q', h1, h2, h3⟩
  induction V, hV using Set.Finite.induction_on with
  | empty =>
    exact ⟨q, h, hs, fun _ _ _ _ h => .inl h, (Does.of (.refl _)).mono (by simp)⟩
  | @insert a V hn _ ih =>
    obtain ⟨q', h1, h2, h3, h4⟩ := ih
    obtain ⟨p, g⟩ := a
    by_cases hm : MayNow S q p g ∧ ¬ S.Ready c g
    · obtain ⟨⟨m1, m2, m3, m3', m4⟩, m5⟩ := hm
      have hm' : MayNow S q' p g := ⟨m1, m2, by rw [h1.app, ← h.app]; exact m3,
        by rw [h1.app, ← h.app]; exact m3', fun r y hh => by
        rcases h3 _ _ _ _ hh with hh | hh
        · exact m4 _ _ hh
        · exact hn hh⟩
      obtain ⟨q'', k1, k2, k3, k4⟩ := fail_stage M wf ha hsuf hrc h1 h2 hm' m5
      refine ⟨q'', k1, k2, ?_, (h4.trans k4).mono ?_⟩
      · intro p' g' r y hh
        rcases k3 _ _ _ _ hh with hh | ⟨rfl, rfl⟩
        · exact (h3 _ _ _ _ hh).imp id .inr
        · exact .inr (.inl rfl)
      · rintro κ ⟨p', g', h5 | h5, h6, h7, rfl⟩
        · cases h5; exact .inr rfl
        · exact .inl ⟨p', g', h5, h6, h7, rfl⟩
    · refine ⟨q', h1, h2, fun p g r y hh => (h3 _ _ _ _ hh).imp id .inr, h4.mono ?_⟩
      rintro κ ⟨p', g', h5 | h5, h6, h7, rfl⟩
      · cases h5; exact absurd ⟨h6, h7⟩ hm
      · exact ⟨p', g', h5, h6, h7, rfl⟩

/-! ## The third part: the round of an act -/

omit M in
theorem made_other {g : A} {x : Ag} {b : PAtom Ag Atom Vol A} (hb : ∀ a, b ≠ .app a) (hb' : ∀ r, b ≠ .unchanged r) :
    b ∈ made S q g x ↔ b ∈ q x := by
  unfold made
  split
  · have h1 : b ∉ PAtom.app '' S.del g x (q x).app := by rintro ⟨a, -, rfl⟩; exact hb a rfl
    have h2 : b ∉ PAtom.app '' S.add g x (q x).app := by rintro ⟨a, -, rfl⟩; exact hb a rfl
    have h3 : b ∉ Set.range (PAtom.unchanged : Att Ag → PAtom Ag Atom Vol A) := by rintro ⟨r, rfl⟩; exact hb' r rfl
    simp only [Set.mem_union, Set.mem_sdiff, h1, h2, h3, or_false, not_false_eq_true, and_true]
  · rfl

omit M in
theorem made_app (wf : S.WF) (g : A) (x : Ag) :
    (made S q g x).app = ((q x).app \ S.del g x (q x).app) ∪ S.add g x (q x).app := by
  unfold made
  split
  · ext a; simp [mem_app]
  · rw [wf.add_parts g x _ ‹_›, wf.del_parts g x _ ‹_›]; simp

omit M in
/-- What the meetings of `y`, and the start of the agents that `g` creates, add. -/
def prep (S : Sys Ag Atom Vol A) (q : PConf Ag Atom Vol A) (g : A) (y : Ag) : PConf Ag Atom Vol A :=
  fun x => q x ∪ {b | x = y ∧ ∃ z ∈ S.unnamed g y, b = .met z} ∪
    {b | (x = y ∧ ∃ z ∈ S.created g, b = .started z) ∨
      (x ∈ S.created g ∧ (b = .joined ∨ b = .maker y))}

omit M in
theorem prep_same {g : A} {y x : Ag} {b : PAtom Ag Atom Vol A}
    (hb : match b with | .met _ | .started _ | .maker _ | .joined => False | _ => True) :
    b ∈ prep S q g y x ↔ b ∈ q x := by
  cases b <;> simp [prep] at hb ⊢

omit M in
/-- "The agent `y` meets each guard `z` of `g` with `met(z)` in `B°_y`, unless it met `z` before. … So `y` wills the volition of Willing, and Willing
is taken." -/
theorem willing_go [Finite Ag] (hq : Quiet q) {g : A} {y : Ag} (hy : y ∈ S.guards g)
    (hstart : S.created g ≠ ∅ → y = S.starter g) (hyc : y ∉ S.created g)
    (hun : ∀ z ∈ S.unnamed g y, z ≠ y ∧ S.person y ∧ S.person z ∧ .joined ∈ q z)
    (ho : S.condOther g y (q y).app) (hw : S.person y ∨ S.operated y) (hp : Present S y (q y))
    (hjy : .joined ∈ q y) (hcr : ∀ z ∈ S.created g, ¬ S.person z ∧ q z = ∅) :
    Goes S ⟨q, ∅⟩ [] ⟨Function.update (prep S q g y) y (prep S q g y y ∪ wAt S g y), ∅⟩ := by
  have g1 := Goes.each (S := S)
    (s := fun Y => ⟨fun x => q x ∪ {b | x = y ∧ ∃ z ∈ Y, b = .met z}, ∅⟩) (S.unnamed g y) (by
      intro Y z hz hzY
      obtain ⟨h1, h2, h3, h4⟩ := hun z hz
      set c : PConf Ag Atom Vol A := fun x => q x ∪ {b | x = y ∧ ∃ z ∈ Y, b = .met z}
      have s1 : PStep S ⟨c, ∅⟩ (.will y (.meet y z)) ⟨c, insert (y, .meet y z) ∅⟩ :=
        .will (.meet h1.symm) (.inl h2) id
      have s2 : PStep S ⟨c, insert (y, .meet y z) ∅⟩ (.will z (.meet y z))
          ⟨c, insert (z, .meet y z) (insert (y, .meet y z) ∅)⟩ :=
        .will (.met h1) (.inl h3) (by rintro (h | h); exact h1 (congrArg Prod.fst h); exact h)
      have s3 := PStep.meet (S := S) (c := c) (w := insert (z, .meet y z) (insert (y, .meet y z) ∅))
        h2 h3 h1.symm (.inl hjy) (.inl h4) (.inr (.inl rfl)) (.inl rfl)
      have e : ({v ∈ (insert (z, .meet y z) (insert (y, .meet y z) ∅) : Set (Ag × PVol Ag Vol A)) |
          v.2 ≠ .meet y z} : Set _) = ∅ := by
        ext v; simp; rintro (rfl | rfl) <;> rfl
      rw [e] at s3
      refine (Goes.one s1).trans ((Goes.one s2).trans (Goes.one (s3.to ?_)))
      funext x
      by_cases hx : x = y
      · subst hx; ext b; simp [c]; grind
      · simp [Function.update_apply, hx, c])
  have e0 : (fun x => q x ∪ {b | x = y ∧ ∃ z ∈ (∅ : Set Ag), b = .met z}) = q := by
    funext x; simp
  rw [e0] at g1
  refine g1.quietly ?_
  set c : PConf Ag Atom Vol A := fun x => q x ∪ {b | x = y ∧ ∃ z ∈ S.unnamed g y, b = .met z} with hc
  have happ : (c y).app = (q y).app := by ext a; simp [c, PLoc.app]
  have hk : Knows S g y (c y) := ⟨by rw [happ]; exact ho, fun z hz => .inr ⟨rfl, z, hz, rfl⟩⟩
  have hp' : Present S y (c y) := hp.imp id fun ⟨a, h, h'⟩ => ⟨a, h, .inl h'⟩
  by_cases hcg : S.created g = ∅
  · have e : prep S q g y = c := by funext x; simp [prep, hcg, c]
    rw [e]
    have := will_then (S := S) (c := c) hw (.inl hjy) (.willing hy hcg hk (by
      rintro g' r z - (h | ⟨-, w, -, h⟩)
      · exact hq y _ h
      · simp at h) hp')
    refine this.quietly ?_
    have e2 : (c y \ ∅ ∪ {.willing (S.vol g)} : PLoc Ag Atom Vol A) = c y ∪ wAt S g y := by
      ext b; simp [wAt, hy]
    rw [e2]; exact .refl _
  · have s1 : PStep S ⟨c, ∅⟩ (.will y (.create y (S.vol g) (S.created g)))
        ⟨c, insert (y, .create y (S.vol g) (S.created g)) ∅⟩ :=
      .will (.create (hstart hcg) hy (Set.ne_empty_iff_nonempty.1 hcg)) (hw.imp id fun h => ⟨h, ⟨_, .inl hjy⟩⟩) id
    have s2 := PStep.create (S := S) (c := c) (w := insert (y, .create y (S.vol g) (S.created g)) ∅) (hstart hcg) hy
      (Set.ne_empty_iff_nonempty.1 hcg) hk hp' (.inl hjy) hyc (by
        intro z hz
        obtain ⟨h1, h2⟩ := hcr z hz
        have : z ≠ y := by rintro rfl; exact hyc hz
        exact ⟨h1, by simp [c, h2, this]⟩) (.inl rfl)
    have e : ({v ∈ (insert (y, .create y (S.vol g) (S.created g)) ∅ : Set (Ag × PVol Ag Vol A)) |
        v.2 ≠ .create y (S.vol g) (S.created g)} : Set _) = ∅ := by
      ext v; simp; rintro rfl; rfl
    rw [e] at s2
    refine (Goes.one s1).trans (Goes.one (s2.to ?_))
    funext x
    by_cases hx : x = y
    · subst hx; ext b; simp [prep, c, wAt, hy, hyc]; grind
    · ext b; simp [Function.update_apply, hx, prep, c]

/-- The hypotheses of the round of `g` on the state of `𝒢` before it: the volition of `g` is willed
for each of its guards, and an agent that is not a person and has a local state that is not empty has
undertaken a contract. -/
structure Willed (S : Sys Ag Atom Vol A) (c : Ag → Set Atom) (g : A) : Prop where
  guards : ∀ y ∈ S.guards g, S.person y ∨ S.operated y ∧ (c y).Nonempty
  undertook : ∀ x, ¬ S.person x → (c x).Nonempty → ∃ a ∈ c x, S.undertaking a
  reach : ∃ w, S.Reach ⟨c, w⟩

omit M in
theorem Willed.present {g : A} (w : Willed S c g) (happ : ∀ x, (q x).app = c x) {y : Ag}
    (hy : y ∈ S.guards g) : (S.person y ∨ S.operated y) ∧ Present S y (q y) := by
  refine ⟨(w.guards y hy).imp id And.left, ?_⟩
  by_cases hp : S.person y
  · exact .inl hp
  · obtain ⟨a, h1, h2⟩ := w.undertook y hp ((w.guards y hy).resolve_left hp).2
    refine .inr ⟨a, h2, ?_⟩
    rw [← happ] at h1; exact h1

/-- The proposer of the round, and the state from which it proposes. -/
theorem proposer [Finite Ag] (wf : S.WF) (ha : Acts S) (F : Firsts S) (h : Stage S q c) {g : A}
    (w : Willed S c g) (hc : ∀ y ∈ S.voters g, S.cond g y (c y)) :
    ∃ p q₁, IsProposer S g p ∧ p ∈ S.initiators g ∧ Quiet q₁ ∧
      (∀ x b, (match b with | .met _ | .started _ | .maker _ | .joined => False | _ => True) →
        (b ∈ q₁ x ↔ b ∈ q x)) ∧
      (∀ x, .joined ∈ q x → .joined ∈ q₁ x) ∧ (∀ x ∈ S.created g, .joined ∈ q₁ x) ∧
      (∀ x, x ∉ S.parts g → q₁ x = q x) ∧
      Goes S ⟨q, ∅⟩ [] ⟨Function.update q₁ p (q₁ p ∪ wAt S g p), ∅⟩ := by
  by_cases hu : S.guards g = ∅
  · obtain ⟨p, hp, hi⟩ : ∃ p, p = S.proposer g ∧ p ∈ S.initiators g := ⟨_, rfl, wf.proposer g hu⟩
    have hcr : ∀ z, z ∉ S.created g := by
      rw [F.guarded g hu]; exact fun _ => id
    refine ⟨p, q, .inr ⟨hu, hp⟩, hi, h.quiet, fun _ _ _ => .rfl, fun _ h => h, fun x hx => absurd hx (hcr x), fun _ _ => rfl, ?_⟩
    have : Function.update q p (q p ∪ wAt S g p) = q := by simp [wAt, hu]
    rw [this]; exact .refl _
  · obtain ⟨y, hy, hi, hstart, hun⟩ := F.first g hu
    have hv := wf.guards_voters g
    have hcy : S.cond g y (c y) := hc y (hv hy)
    have hcrd : ∀ z ∈ S.created g, ¬ S.person z ∧ c z = ∅ := by
      intro z hz
      have hzv : z ∈ S.voters g := by
        rw [wf.creating g (Set.ne_empty_iff_nonempty.2 ⟨z, hz⟩)]; exact ha.created_parts g hz
      obtain ⟨h1, h2⟩ := F.created g z _ hz (hc z hzv)
      refine ⟨h1, ?_⟩
      by_contra h3
      obtain ⟨a, h4, h5⟩ := w.undertook z h1 (Set.ne_empty_iff_nonempty.1 h3)
      exact h2 a h4 h5
    have hyc : y ∉ S.created g := by
      intro hz
      obtain ⟨h1, h2⟩ := hcrd y hz
      have := (w.guards y hy).resolve_left h1
      rw [h2] at this; exact Set.not_nonempty_empty this.2
    have hjy : .joined ∈ q y := h.joined wf M ((w.guards y hy).imp id And.right)
    obtain ⟨hw, hpr⟩ := w.present h.app hy
    refine ⟨y, prep S q g y, .inl hy, hi, ?_, fun x b hb => prep_same hb, fun x hx => .inl (.inl hx),
      fun x hx => .inr (.inr ⟨hx, .inl rfl⟩), ?_, ?_⟩
    · rintro x b ((hb | ⟨-, z, -, rfl⟩) | ⟨-, z, -, rfl⟩ | ⟨-, rfl | rfl⟩)
      · exact h.quiet x b hb
      all_goals trivial
    · intro x hx
      have h1 : x ≠ y := by rintro rfl; exact hx (wf.voters_parts g (hv hy))
      have h2 : x ∉ S.created g := fun h => hx (ha.created_parts g h)
      simp [prep, h1, h2]
    · refine willing_go h.quiet hy hstart hyc ?_ (by rw [h.app]; exact F.other g y _ hcy) hw hpr hjy
        fun z hz => ⟨(hcrd z hz).1, h.empty z (hcrd z hz).1 (hcrd z hz).2⟩
      intro z hz
      obtain ⟨h1, h2, h3⟩ := hun z hz
      obtain ⟨_, hrw⟩ := w.reach
      obtain ⟨h4, h5⟩ := h3 _ hrw hcy (hc z (hv h2))
      exact ⟨h1, h4, h5, h.person z h5⟩

/-- "The round of an act", from a state in which no agent refused the act. -/
theorem act_stage [Finite Ag] (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    (ha : Acts S) (F : Firsts S) (h : Stage S q c) {g : A} (w : Willed S c g) (hr : S.Ready c g)
    (hn : ∀ p r y, .refused g r y ∉ q p) :
    ∃ q', Stage S q' (S.produce c g) ∧
      (∀ p g' r y, .refused g' r y ∈ q' p → .refused g' r y ∈ q p) ∧
      Does S {κ | S.guards g = ∅ ∧ κ = .propose (S.proposer g) g} ⟨q, ∅⟩ [g] ⟨q', ∅⟩ := by
  have hc : ∀ y ∈ S.voters g, S.cond g y (c y) := fun y hy => hr y (wf.voters_parts g hy)
  obtain ⟨p, q₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ := proposer M wf ha F h w hc
  have happ : ∀ x, (q₁ x).app = c x := by
    intro x; rw [← h.app]; ext a; exact h4 x (.app a) trivial
  have hpv := h1.voter wf
  have hj : ∀ x ∈ S.parts g, .joined ∈ q₁ x := by
    intro x hx
    rcases F.part g x _ hx (hr x hx) with h9 | h9 | ⟨a, h9, -⟩
    · exact h6 x h9
    · exact h5 x (h.joined wf M ((w.guards x h9).imp id And.right))
    · exact h5 x (h.joined wf M (.inr ⟨a, h9⟩))
  obtain ⟨q', t, k1, k2, k3, k0, k4⟩ := round_go (S := S) wf hh h3 h1 h2
    (by rw [happ]; exact ha.init_cond g p _ h2 (hc p hpv)) (fun y hy => by rw [happ]; exact hc y hy)
    (fun y hy => w.present happ hy) (fun r y hh => hn p r y ((h4 p (.refused g r y) trivial).1 hh)) hj
  have same : ∀ x b, (match b with | .count _ => False | _ => True) → (b ∈ q' x ↔ b ∈ q₁ x) := by
    intro x b hb
    by_cases hx : x = p
    · subst hx; exact (k3 b hb).symm
    · rw [k2 x hx]
  have hmade : ∀ x b, (match b with | .refused _ _ _ | .recd _ => True | _ => False) →
      (b ∈ made S q' g x ↔ b ∈ q x) := by
    intro x b hb
    rw [made_other (by rintro a rfl; exact hb) (by rintro a rfl; exact hb), same x b (by cases b <;> simp at hb ⊢),
      h4 x b (by cases b <;> simp at hb ⊢)]
  have hd := h8.trans ((Goes.one k0).trans k4)
  refine ⟨made S q' g, ⟨hd.reach h.reach, k1.made g, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ((Does.of h8).trans ((Does.one k0).trans (.of k4))).mono ?_⟩
  · intro x
    rw [made_app wf, show (q' x).app = c x by
      rw [← happ]; ext a; exact same x (.app a) trivial]; rfl
  · intro x hx
    rw [made_other (by simp) (by simp), same x .joined trivial]
    exact h5 x (h.person x hx)
  · intro x hx hx'
    by_cases hxp : x ∈ S.parts g
    · exfalso
      have key : (S.produce c g x).Nonempty := by
        have keep : ∀ a ∈ c x, S.undertaking a → (S.produce c g x).Nonempty := fun a h9 h10 =>
          ⟨a, .inl ⟨h9, fun hd => wf.permanent g x _ a hd h10⟩⟩
        rcases F.part g x _ hxp (hr x hxp) with h9 | h9 | ⟨a, h9, h10⟩
        · obtain ⟨a, h9, -⟩ := F.creates g x h9 (c x); exact ⟨a, .inr h9⟩
        · obtain ⟨a, h9, h10⟩ := w.undertook x hx ((w.guards x h9).resolve_left hx).2
          exact keep a h9 h10
        · exact keep a h9 h10
      rw [hx'] at key; exact Set.not_nonempty_empty key
    · have e1 : S.produce c g x = c x := by
        simp [Sys.produce, wf.add_parts g x _ hxp, wf.del_parts g x _ hxp]
      rw [e1] at hx'
      have e2 : x ≠ p := by rintro rfl; exact hxp (wf.voters_parts g hpv)
      simp only [made, hxp, ite_false, k2 x e2, h7 x hxp, h.empty x hx hx']
  · intro p' g' r y hh
    rw [hmade _ _ trivial] at hh
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.refused _ _ _ _ hh
    exact ⟨a1, a2, a3, a4, (hmade _ _ trivial).2 a5⟩
  · intro x g' r y hh
    rw [hmade _ _ trivial] at hh
    obtain ⟨a1, a2⟩ := h.nos _ _ _ _ hh
    exact ⟨a1, (hmade _ _ trivial).2 a2⟩
  · exact h.finite.subset fun z hz => (hmade _ _ trivial).1 hz
  · intro p' g' r y hh; exact (hmade _ _ trivial).1 hh
  · rintro κ ⟨hu, rfl⟩
    rcases h1 with h1 | ⟨-, rfl⟩
    · rw [hu] at h1; exact absurd h1 id
    · exact .inr (.inl rfl)

end

end Grassroots.IVMAT
