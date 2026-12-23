/-
Volition-Guarded Multiagent Atomic Transactions, Section 3.1: Protocols and Grassroots Protocols.
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/grassroots-protocols.tex.
-/
import Grassroots.VMAT.Closure

namespace Grassroots.VMAT

open Grassroots.Calculus (Closed SeqFinite SeqPrefix)

variable {Ag A : Type} [Inhabited A]

/-- "A local-states function maps every set of agents `P ⊂ Π` to an arbitrary set of local machine
states `S(P) ⊂ 𝒮` that includes `s₀` and satisfies `P ⊂ P' ⊂ Π ⟹ S(P) ⊂ S(P')`."
Difference: none. -/
structure LocalStates (Ag S : Type) [Inhabited S] where
  S : Set Ag → Set S
  init : ∀ P, default ∈ S P
  mono : ∀ P P', P ⊆ P' → S P ⊆ S P'

/-- Definition (Protocol): "a family of multiagent transition systems that has exactly one
transition system `𝓕(P) = (C(P), c₀(P), T(P), ∼(P))` for every `P ⊂ Π`, with agent states
`𝒜(P)`, configurations `C(P) := 𝒜(P)^P`, initial configuration `c₀(P) ∈ C(P)` … such that
`P ⊆ P' ⊂ Π` implies `𝒜(P) ⊆ 𝒜(P')` and `c₀(P)_p = c₀(P')_p` for every `p ∈ P`."
Difference: representation.  Decision 64. -/
structure Protocol (Ag A : Type) [Inhabited A] where
  sys : Set Ag → TransSys (Ag → A)
  agentStates : Set Ag → Set A
  multi : ∀ P, IsMultiagent (sys P) P (agentStates P)
  mono : ∀ P P', P ⊆ P' → agentStates P ⊆ agentStates P'

theorem Protocol.outside (F : Protocol Ag A) {P : Set Ag} {c : Ag → A} (hc : c ∈ (F.sys P).states)
    {p : Ag} (hp : p ∉ P) : c p = default := by
  rw [(F.multi P).states] at hc
  exact hc.2 p hp

/-! ## Definition (Interleaving) -/

/-- Definition (Interleaving), with the sequences of indices `(i_k)` and `(j_k)`.
"Moreover, if `r` is finite of length `n` then `i_k = n` for some `k`"
Difference: reading.  Decision 65. -/
structure IsInterleavingBy (P P' : Set Ag) (r r' e : ℕ → Option (Ag → A)) (i j : ℕ → ℕ) :
    Prop where
  closed : Closed e
  i0 : i 0 = 0
  j0 : j 0 = 0
  /-- 1 and 2: "`(e_k)_p = (c_{i_k})_p` for every `p ∈ P`", "`(e_k)_q = (d_{j_k})_q` for every
  `q ∈ P'`"; `e_k` is a configuration of `C(P ∪ P')`. -/
  agree : ∀ k ek, e k = some ek → ∃ c d, r (i k) = some c ∧ r' (j k) = some d ∧
    (∀ p, p ∈ P → ek p = c p) ∧ (∀ q, q ∈ P' → ek q = d q) ∧
    ∀ x, x ∉ P → x ∉ P' → ek x = default
  /-- 3: "if `e_{k+1}` exists, then exactly one of: … (a `P`-step), or … (a `P'`-step)". -/
  step : ∀ k, e (k + 1) ≠ none →
    (i (k + 1) = i k + 1 ∧ j (k + 1) = j k) ∨ (i (k + 1) = i k ∧ j (k + 1) = j k + 1)
  /-- "If `r` is finite of length `n` then `i_k = n` for some `k`, and if `r` is infinite then for
  every `m ≥ 0` there is a `k` with `i_k = m`." -/
  all : ∀ m, r m ≠ none → ∃ k, e k ≠ none ∧ i k = m
  all' : ∀ m, r' m ≠ none → ∃ k, e k ≠ none ∧ j k = m

/-- Definition (Interleaving): "An interleaving of `r` and `r'` is a sequence `e₀, e₁, …` of
configurations in `C(P ∪ P')` for which there exist non-decreasing sequences of indices".
"Let `P, P' ⊂ Π` be disjoint nonempty sets of agents, `r = c₀, c₁, …` a run of `𝓕(P)`, and `r' =
d₀, d₁, …` a run of `𝓕(P')`."
Difference: reading.  Decision 65. -/
def IsInterleaving (P P' : Set Ag) (r r' e : ℕ → Option (Ag → A)) : Prop :=
  ∃ i j, IsInterleavingBy P P' r r' e i j

/-! ## Definition (Interaction, Interactive Run, First Interaction) -/

open Classical in
/-- "For a configuration `c` over `Q` and `R ⊆ Q`, write `c|_R` for the restriction of `c` to
`R`."
Difference: none. -/
noncomputable def restrict (R : Set Ag) (c : Ag → A) : Ag → A :=
  fun p => if p ∈ R then c p else default

namespace Protocol
variable (F : Protocol Ag A)

/-- "A transition `e → e'` of `𝓕(Q)` is an interaction between `x ≠ y ∈ Q` if `e|_{x} ≠ e'|_{x}`
and `e|_{y} ≠ e'|_{y}`, and `e|_{x} → e'|_{x}` is not a transition of `𝓕({x})` or
`e|_{y} → e'|_{y}` is not a transition of `𝓕({y})`."
Difference: none. -/
def Interaction (Q : Set Ag) (x y : Ag) (t : (Ag → A) × (Ag → A)) : Prop :=
  t ∈ (F.sys Q).T ∧ x ∈ Q ∧ y ∈ Q ∧ x ≠ y ∧ t.1 x ≠ t.2 x ∧ t.1 y ≠ t.2 y ∧
    ((restrict {x} t.1, restrict {x} t.2) ∉ (F.sys {x}).T ∨
      (restrict {y} t.1, restrict {y} t.2) ∉ (F.sys {y}).T)

/-- "It is an interaction between disjoint nonempty `P, P' ⊆ Q` if it is an interaction between
some `x ∈ P` and some `y ∈ P'`."
Difference: none. -/
def InteractionBetween (Q P P' : Set Ag) (t : (Ag → A) × (Ag → A)) : Prop :=
  ∃ x, x ∈ P ∧ ∃ y, y ∈ P' ∧ F.Interaction Q x y t

/-- Transition `n` of the sequence is an interaction between `P` and `P'`. -/
def InteractsAt (Q P P' : Set Ag) (u : ℕ → Option (Ag → A)) (n : ℕ) : Prop :=
  ∃ s s', u n = some s ∧ u (n + 1) = some s' ∧ F.InteractionBetween Q P P' (s, s')

/-- "A run `r̂` of `𝓕(Q)` is interactive between `P` and `P'` if some transition of `r̂` is an
interaction between them."
Difference: none. -/
def Interactive (Q P P' : Set Ag) (u : ℕ → Option (Ag → A)) : Prop :=
  ∃ n, F.InteractsAt Q P P' u n

/-- "The first interaction of `P` and `P'` in `r̂` is the first such transition."
Difference: none. -/
def FirstInteraction (Q P P' : Set Ag) (u : ℕ → Option (Ag → A)) (n : ℕ) : Prop :=
  F.InteractsAt Q P P' u n ∧ ∀ m, m < n → ¬ F.InteractsAt Q P P' u m

/-! ## Definition (Oblivious, Interactive, Grassroots) -/

/-- "Oblivious if for every disjoint nonempty `P, P' ⊂ Π`, every interleaving of a correct run of
`𝓕(P)` and a correct run of `𝓕(P')` is a correct run of `𝓕(P ∪ P')`."
Difference: none.  Decision 64. -/
def Oblivious : Prop :=
  ∀ P P' : Set Ag, P.Finite → P'.Finite → P.Nonempty → P'.Nonempty → Disjoint P P' →
    ∀ r r' e, (F.sys P).IsRun r → (F.sys P).Correct r → (F.sys P').IsRun r' →
      (F.sys P').Correct r' → IsInterleaving P P' r r' e →
      (F.sys (P ∪ P')).IsRun e ∧ (F.sys (P ∪ P')).Correct e

/-- "Interactive if for every `Q ⊂ Π` and disjoint nonempty `P, P' ⊆ Q`, every prefix of a
correct run of `𝓕(Q)` containing no interaction between `P` and `P'` is a prefix of a correct run
of `𝓕(Q)` that contains one."
Difference: none.  Decision 64. -/
def IsInteractive : Prop :=
  ∀ Q P P' : Set Ag, Q.Finite → P ⊆ Q → P' ⊆ Q → P.Nonempty → P'.Nonempty → Disjoint P P' →
    ∀ u r, (F.sys Q).IsRun r → (F.sys Q).Correct r → SeqPrefix u r → ¬ F.Interactive Q P P' u →
      ∃ r₂, (F.sys Q).IsRun r₂ ∧ (F.sys Q).Correct r₂ ∧ SeqPrefix u r₂ ∧ F.Interactive Q P P' r₂

/-- "Grassroots if it is oblivious and interactive."
Difference: none. -/
def IsGrassroots : Prop := F.Oblivious ∧ F.IsInteractive

/-! ## Definition (Interaction Graph, Instance, Coalescence) -/

/-- "The interaction graph of `r` has vertices `Q` and an edge between `a ≠ b ∈ Q` whenever some
transition of `r` is an interaction between `a` and `b`."
"Let `𝓕` be a protocol, `Q ⊂ Π`, and `r` a prefix of a run of `𝓕(Q)`."
Difference: none. -/
def Edge (Q : Set Ag) (u : ℕ → Option (Ag → A)) (a b : Ag) : Prop :=
  ∃ n s s', u n = some s ∧ u (n + 1) = some s' ∧ F.Interaction Q a b (s, s')

/-- `a` and `b` are in one connected component of the interaction graph. -/
def Connected (Q : Set Ag) (u : ℕ → Option (Ag → A)) : Ag → Ag → Prop :=
  Relation.ReflTransGen (F.Edge Q u)

/-- "A nonempty `P ⊆ Q` is an instance in `r` if it is a connected component of the interaction
graph of `r`."
Difference: none. -/
def IsInstance (Q : Set Ag) (u : ℕ → Option (Ag → A)) (P : Set Ag) : Prop :=
  P.Nonempty ∧ P ⊆ Q ∧ ∀ a, a ∈ P → ∀ b, b ∈ P ↔ b ∈ Q ∧ F.Connected Q u a b

/-- "Disjoint nonempty `P, P' ⊆ Q` coalesce in a run `r̂` of `𝓕(Q)` if they are instances in some
prefix of `r̂` and lie in one component of the interaction graph of a longer prefix of `r̂`."
Difference: reading.  Decision 66. -/
def Coalesce (Q : Set Ag) (r : ℕ → Option (Ag → A)) (P P' : Set Ag) : Prop :=
  ∃ u u', SeqPrefix u u' ∧ SeqPrefix u' r ∧ F.IsInstance Q u P ∧ F.IsInstance Q u P' ∧
    ∀ a, a ∈ P → ∀ b, b ∈ P' → F.Connected Q u' a b

theorem Edge.mono {Q : Set Ag} {u u' : ℕ → Option (Ag → A)} {a b : Ag}
    (h : F.Edge Q u a b) (hp : SeqPrefix u u') : F.Edge Q u' a b := by
  obtain ⟨n, s, s', hs, hs', hi⟩ := h
  obtain ⟨L, hnone, heq⟩ := hp
  have h1 : n + 1 < L := by
    by_contra hlt
    rw [hnone (n + 1) (by omega)] at hs'
    exact absurd hs' (by simp)
  exact ⟨n, s, s', by rw [← heq n (by omega)]; exact hs, by rw [← heq (n + 1) h1]; exact hs', hi⟩

theorem Connected.mono {Q : Set Ag} {u u' : ℕ → Option (Ag → A)} {a b : Ag}
    (h : F.Connected Q u a b) (hp : SeqPrefix u u') : F.Connected Q u' a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact Relation.ReflTransGen.tail ih (Edge.mono F he hp)

/-- The argument of the proof of Proposition (Coalescence): two disjoint instances in `u` coalesce
in a run that `u` is a prefix of and that has an interaction between them. -/
theorem coalescence_of_interactive {Q P P' : Set Ag} (hdisj : Disjoint P P')
    {u : ℕ → Option (Ag → A)} (hI : F.IsInstance Q u P) (hI' : F.IsInstance Q u P')
    (hstep : ¬ F.Interactive Q P P' u →
      ∃ r₂, (F.sys Q).IsRun r₂ ∧ (F.sys Q).Correct r₂ ∧ SeqPrefix u r₂ ∧
        F.Interactive Q P P' r₂) :
    ∃ r₂, (F.sys Q).IsRun r₂ ∧ (F.sys Q).Correct r₂ ∧ SeqPrefix u r₂ ∧ F.Coalesce Q r₂ P P' := by
  have hno : ¬ F.Interactive Q P P' u := by
    rintro ⟨n, s, s', hs, hs', x, hx, y, hy, hint⟩
    have : y ∈ P := (hI.2.2 x hx y).2
      ⟨hint.2.2.1, Relation.ReflTransGen.single ⟨n, s, s', hs, hs', hint⟩⟩
    exact Set.disjoint_left.1 hdisj this hy
  obtain ⟨r₂, hrun, hcorr, hpre, n, s, s', hs, hs', x, hx, y, hy, hint⟩ := hstep hno
  refine ⟨r₂, hrun, hcorr, hpre, ?_⟩
  obtain ⟨L, hnone, heq⟩ := hpre
  set N := max L (n + 2) with hN
  refine ⟨u, fun m => if m < N then r₂ m else none, ⟨L, hnone, ?_⟩, ⟨N, ?_, ?_⟩, hI, hI', ?_⟩
  · intro m hm
    have : m < N := by omega
    simp [this, heq m hm]
  · intro m hm
    have : ¬ m < N := by omega
    simp [this]
  · intro m hm
    simp [hm]
  · intro a ha b hb
    have hpre' : SeqPrefix u (fun m => if m < N then r₂ m else none) := by
      refine ⟨L, hnone, ?_⟩
      intro m hm
      have : m < N := by omega
      simp [this, heq m hm]
    have h1 : F.Connected Q (fun m => if m < N then r₂ m else none) a x :=
      Connected.mono F ((hI.2.2 a ha x).1 hx).2 hpre'
    have h2 : F.Connected Q (fun m => if m < N then r₂ m else none) y b :=
      Connected.mono F ((hI'.2.2 y hy b).1 hb).2 hpre'
    have h3 : F.Edge Q (fun m => if m < N then r₂ m else none) x y := by
      refine ⟨n, s, s', ?_, ?_, hint⟩
      · have : n < N := by omega
        simp [this, hs]
      · have : n + 1 < N := by omega
        simp [this, hs']
    exact h1.trans ((Relation.ReflTransGen.single h3).trans h2)

/-- Proposition (Coalescence): "Let `𝓕` be a grassroots protocol, `Q ⊂ Π`, and `P, P' ⊆ Q`
disjoint instances in a prefix `r` of a correct run of `𝓕(Q)`.  Then `r` is a prefix of a correct
run of `𝓕(Q)` in which `P` and `P'` coalesce."
Difference: reading.  Decisions 64, 66.
Implies: `hG` is that `𝓕` is grassroots, and `hQ` that `Q` is finite, as the paper assumes of a
set of agents.  `u` is a prefix of the correct run `r` of `𝓕(Q)`, and `P` and `P'` are disjoint
instances in `u`.  `r₂` is a correct run of `𝓕(Q)` with `u` as a prefix, in which `P` and `P'`
coalesce, by decision 66. -/
theorem coalescence (hG : F.IsGrassroots) {Q P P' : Set Ag} (hQ : Q.Finite)
    (hdisj : Disjoint P P') {u r : ℕ → Option (Ag → A)} (hr : (F.sys Q).IsRun r)
    (hc : (F.sys Q).Correct r) (hu : SeqPrefix u r) (hI : F.IsInstance Q u P)
    (hI' : F.IsInstance Q u P') :
    ∃ r₂, (F.sys Q).IsRun r₂ ∧ (F.sys Q).Correct r₂ ∧ SeqPrefix u r₂ ∧ F.Coalesce Q r₂ P P' :=
  coalescence_of_interactive F hdisj hI hI'
    (hG.2 Q P P' hQ hI.2.1 hI'.2.1 hI.1 hI'.1 hdisj u r hr hc hu)

end Protocol

end Grassroots.VMAT
