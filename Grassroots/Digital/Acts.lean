/-
Grassroots Contracts: The Digital Sphere, Section 3: Definitions (Digital configurations,
projection) and (Digital acts), the acts of `𝒢^D` over `P^h`, the map `μ` on volitions, and the
runs of `𝒢^D` over `P^h`.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex.
-/
import Grassroots.Digital.Contracts

namespace Grassroots.Digital

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

/-! ## R1 to R4, of a head, a body, participants, guards and created agents

The reading of an act is not a ground instance of an implication, and D2 has R1 to R4 of it. -/

/-- R1 to R4 of the Calculus, of a contract with canonical text `T`, a head, a body, participants,
guards and created agents. -/
structure ReadyOf (W : World TS Ag) (𝒢 : Set (Contract TS)) (c : Config Ag) (T : String)
    (head : Set (GLit Ag)) (body : Set (PLit Ag)) (parts guards created : Set Ag) : Prop where
  /-- (R1) -/
  body : ∀ l ∈ body, (l.neg = false → TrueAt W (sig 𝒢) c l.agent l.atom) ∧
    (l.neg = true → ¬ TrueAt W (sig 𝒢) c l.agent l.atom)
  changes : ∀ l ∈ head, Changes c l
  /-- (R2) -/
  r2 : ∀ p ∈ parts, Undertaken c p T ∨ (⟨false, p, undertakeAtom T⟩ : GLit Ag) ∈ head
  /-- (R3) -/
  r3 : ∀ p ∈ created, ¬ W.person p ∧ c p = ∅
  /-- (R4) -/
  r4 : ∀ p T', (⟨false, p, undertakeAtom T'⟩ : GLit Ag) ∈ head → ∀ K ∈ 𝒢, K.text = T' →
    (∀ T'' ∈ K.supers, Undertaken c p T'' ∨ (⟨false, p, undertakeAtom T''⟩ : GLit Ag) ∈ head) ∧
    (p ∉ guards → p ∉ created → ¬ W.person p ∧ Undertaken c p T)

/-- An act is ready if and only if R1 to R4 hold of its head, its body, its participants, its
guards and the agents that it creates. -/
theorem ready_iff {W : World TS Ag} {𝒢 : Set (Contract TS)} {c : Config Ag} {a : Act TS Ag} :
    Ready W 𝒢 c a ↔ ReadyOf W 𝒢 c a.contract.text {l | l ∈ a.head W} {l | l ∈ a.body W}
      (a.participants W) (a.guards W) (a.created W) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩

/-- A literal with `f(p)` in place of each agent `p`. -/
def mapLit (f : Ag → Ag) (l : GLit Ag) : GLit Ag :=
  ⟨l.neg, f l.agent, ⟨l.atom.pred, l.atom.args.map (Tm.map f)⟩⟩

/-- A literal of a body with `f(p)` in place of each agent `p`. -/
def mapPLit (f : Ag → Ag) (l : PLit Ag) : PLit Ag :=
  ⟨l.neg, f l.agent, ⟨l.atom.pred, l.atom.args.map (Tm.map (Option.map f))⟩⟩

namespace Sphere
variable (X : Sphere TS Ag) (W : World TS Ag) (𝒢 : Set (Contract TS))

/-! ## Definition (Digital configurations, projection) -/

/-- The atom `proxy(m)`. -/
def proxyAtom (m : Ag) : GAtom Ag := ⟨X.proxyPred, [Tm.leaf m]⟩

/-- The atom `proxy_of(p)`. -/
def proxyOfAtom (p : Ag) : GAtom Ag := ⟨X.proxyOfPred, [Tm.leaf p]⟩

/-- "A person `p` of `P` is represented in `c` if `proxy(h(p)) ∈ c_p`."
Difference: none. -/
def Represented (c : Config Ag) (p : Ag) : Prop := X.proxyAtom (X.h p) ∈ c p

open Classical in
/-- "The reading of `c` is the configuration `c̃` over `P` with
`c̃_p = c_{h(p)} \ {proxy_of(p), undertake(T_P)}` for each person `p`, with `T_P` the canonical
text of Digital Proxy, and `c̃_p = c_p` for each other `p`."  The projection `α(c)` of `c`
is `μ` of the reading of `c`, `retextConf μ` of it (`DigitalG.lean`).
"Let `c` be a configuration over `P^h`."  "The projection `α(c)` of `c` is the configuration
`μ(c̃)` over `P`."
Difference: representation.  Decision 28. -/
noncomputable def read (c : Config Ag) : Config Ag := fun p =>
  if p ∈ X.P then
    if W.person p then c (X.h p) \ {X.proxyOfAtom p, undertakeAtom X.proxyText} else c p
  else ∅

open Classical in
/-- "The place of an agent `p` of `P` is `h(p)` if `p` is a person, and `p` otherwise."
Difference: none. -/
noncomputable def place (p : Ag) : Ag := if W.person p then X.h p else p

/-! ## Definition (Digital acts) -/

/-- "An act `g` of a contract of the digital sphere appoints a person `p` of `P` if it creates
`h(p)` and its head has `p:proxy(h(p))` and `h(p):proxy_of(p)`, and also `h(p):undertake(T)`, for
the canonical text `T` of Digital Identity."
Difference: none. -/
structure Appoints (a : Act TS Ag) (p : Ag) : Prop where
  mem : p ∈ X.P
  person : W.person p
  creates : X.h p ∈ a.created W
  proxy : (⟨false, p, X.proxyAtom (X.h p)⟩ : GLit Ag) ∈ a.head W
  proxyOf : (⟨false, X.h p, X.proxyOfAtom p⟩ : GLit Ag) ∈ a.head W
  undertake : (⟨false, X.h p, undertakeAtom X.ident.text⟩ : GLit Ag) ∈ a.head W

open Classical in
/-- `p` in place of `h(p)`, for each `p` that the act appoints. -/
noncomputable def back (a : Act TS Ag) (q : Ag) : Ag :=
  if h : ∃ p, X.Appoints W a p ∧ X.h p = q then Classical.choose h else q

/-- "The reading `g̃` of `g` is `g` without its literals of `proxy` and `proxy_of`, and with `p`
in place of `h(p)` in each other literal, for each `p` that it appoints": its head.
Difference: representation.  Decision 29. -/
def readHead (a : Act TS Ag) : Set (GLit Ag) :=
  {l' | ∃ l ∈ a.head W, ¬ X.IsProxyPred l.atom.pred ∧ l' = mapLit (X.back W a) l}

/-- The body of the reading of an act. -/
def readBody (a : Act TS Ag) : Set (PLit Ag) :=
  {l' | ∃ l ∈ a.body W, ¬ X.IsProxyPred l.atom.pred ∧ l' = mapPLit (X.back W a) l}

/-- (D1) "Each person among its participants is represented in `c` or appointed by `g`, and no
person that `g` appoints is represented in `c`."
Difference: none. -/
def D1 (c : Config Ag) (a : Act TS Ag) : Prop :=
  (∀ q ∈ a.participants W, W.person q → X.Represented c q ∨ X.Appoints W a q) ∧
  ∀ q, X.Appoints W a q → ¬ X.Represented c q

/-- "The act `g` is ready in a configuration `c` over `P^h`."
"Let the participants of `g` be agents of `P` and the agents `h(p)` of the persons `p` that it
appoints."  "R1 to R4 hold of `g̃` in `c̃`, with the contract and the implication of `g`, and R3
of the agents of `P` that `g` creates."
Difference: reading.  Decisions 30, 31. -/
structure DReady (c : Config Ag) (a : Act TS Ag) : Prop where
  /-- "Let the participants of `g` be agents of `P` and the agents `h(p)` of the persons `p`
  that it appoints." -/
  parts : ∀ q ∈ a.participants W, q ∈ X.P ∨ ∃ p, X.Appoints W a p ∧ q = X.h p
  /-- (D1) -/
  d1 : X.D1 W c a
  /-- (D2) "R1 to R4 hold of `g̃` in `c̃`, with the contract and the implication of `g`, and R3
  of the agents of `P` that `g` creates." -/
  d2 : ReadyOf W (X.digital 𝒢) (X.read W c) a.contract.text (X.readHead W a) (X.readBody W a)
    (X.back W a '' a.participants W) (X.back W a '' a.guards W) (a.created W ∩ X.P)

/-- "Then `c ⊙ g` is `c` with two changes.  For each `p` that `g` appoints, `proxy(h(p))` is
added to `c_p` and `proxy_of(p)` to `c_{h(p)}`.  For each `p:s` of the head of `g̃`, `s` is added
to the local state of the place of `p`, and for each `¬p:s` it is removed from it."
Difference: none. -/
def dproduce (c : Config Ag) (a : Act TS Ag) : Config Ag := fun q =>
  {s | (s ∈ c q ∧ ¬ ∃ l ∈ X.readHead W a, l.neg = true ∧ X.place W l.agent = q ∧ l.atom = s) ∨
    (∃ l ∈ X.readHead W a, l.neg = false ∧ X.place W l.agent = q ∧ l.atom = s) ∨
    ∃ p, X.Appoints W a p ∧
      ((q = p ∧ s = X.proxyAtom (X.h p)) ∨ (q = X.h p ∧ s = X.proxyOfAtom p))}

/-- "The signers of `g` are the places of its participants in `P` and the persons that it
appoints."
Difference: none. -/
def signers (a : Act TS Ag) : Set Ag :=
  {q | (∃ p ∈ a.participants W, p ∈ X.P ∧ q = X.place W p) ∨ X.Appoints W a q}

/-! ## The acts of `𝒢^D` over `P^h` -/

/-- "The Appoint of a person `p` of `P` is the act of Appoint with `p` for `x` and `h(p)` for
`m`."
Difference: reading.  Decision 32. -/
structure IsAppointOf (a : Act TS Ag) (p : Ag) : Prop where
  contract : a.contract = X.proxyContract
  imp : a.imp = X.appointIn
  valX : a.val Contract.undertaker = Tm.leaf p
  valM : a.val proxyVar = Tm.leaf (X.h p)
  wellTyped : a.WellTyped W

/-- An implied undertaking of Identity. -/
def IsIdentityUndertaking (a : Act TS Ag) : Prop :=
  a.contract = X.ident ∧ a.imp = X.ident.impliedUndertaking

/-- "The acts of `𝒢^D` over `P^h` are the Appoint of each person of `P`, and the acts of the
contracts Digital `G` whose volition is over `P`, other than the implied undertakings of Digital
Identity."
Difference: none. -/
def DAct (a : Act TS Ag) : Prop :=
  (∃ p ∈ X.P, W.person p ∧ X.IsAppointOf W a p) ∨
  (a.IsAct W 𝒢 ∧ (a.volition W).Over X.P ∧ ¬ X.IsIdentityUndertaking a)

open Classical in
/-- The act that corresponds to an act of `𝒢^D` over `P^h`.  "An act of Digital `G` whose
volition is over `P` and the act of `G` whose ground instance has the atoms that `μ` carries its
atoms to correspond.  The Appoint of `p` and the implied undertaking of Identity with `p` for `x`
correspond."
Difference: reading.  Decision 33. -/
noncomputable def bar (a : Act TS Ag) : Act TS Ag :=
  if a.contract = X.proxyContract then ⟨X.ident, X.ident.impliedUndertaking, a.val⟩ else a

/-- The volition of the Appoint of `p`, "with participants `p` and `h(p)`". -/
def appointVol (p : Ag) : Volition Ag :=
  ⟨{p, X.h p}, {⟨false, p, X.proxyAtom (X.h p)⟩, ⟨false, X.h p, X.proxyOfAtom p⟩,
    ⟨false, X.h p, undertakeAtom X.proxyText⟩, ⟨false, X.h p, undertakeAtom X.ident.text⟩}⟩

/-- The volition of the implied undertaking of Identity with `p` for `x`, "with the participant
`p`". -/
def undVol (p : Ag) : Volition Ag := ⟨{p}, {⟨false, p, undertakeAtom X.ident.text⟩}⟩

open Classical in
/-- "For a volition `i = ⟨A ⊢ η⟩` other than the volition of the Appoint of a person,
`μ(i) = ⟨A ⊢ μ(η)⟩`.  The map `μ` carries the volition of the Appoint of `p` … to the volition
of the implied undertaking of Identity that corresponds to it."
Difference: reading.  Decision 34. -/
noncomputable def mu (i : Volition Ag) : Volition Ag :=
  if h : ∃ p, p ∈ X.P ∧ W.person p ∧ i = X.appointVol p then X.undVol (Classical.choose h) else i

/-! ## The runs of `𝒢^D` over `P^h` -/

/-- An act of `𝒢^D` over `P^h` may be taken: the premises of Act, with ready "as in Definition
(Digital acts)". -/
structure DMayBeTaken (s : State Ag) (a : Act TS Ag) : Prop where
  isAct : X.DAct W 𝒢 a
  ready : X.DReady W 𝒢 s.conf a
  willed : ∀ q ∈ a.guards W, (q, a.volition W) ∈ s.wills

/-- "The runs of `𝒢^D` over `P^h` are from it by the rules Will, Unwill and Act of the Calculus.
Act is of the acts of `𝒢^D` over `P^h`; in it, ready is as in Definition (Digital acts), and
`c ⊙ g` is in place of `c ⊕ h`.  Will is of the volition `i` of an act of `𝒢^D` over `P^h`. …
So Will of `i` for a person `p` in a state `(c, W)` has a further premise: `p` is represented in
`c`, or an act of `𝒢^D` over `P^h` with the volition `i` appoints `p`."
Difference: reading.  Decision 35. -/
inductive DStep : State Ag → Label TS Ag → State Ag → Prop
  | will {c : Config Ag} {w : Set (Ag × Volition Ag)} {p : Ag} {i : Volition Ag} :
      (∃ a, X.DAct W 𝒢 a ∧ a.volition W = i) → p ∈ i.parts → W.person p → (p, i) ∉ w →
      (X.Represented c p ∨ ∃ a, X.DAct W 𝒢 a ∧ a.volition W = i ∧ X.Appoints W a p) →
      DStep ⟨c, w⟩ (.will p i) ⟨c, insert (p, i) w⟩
  | unwill {c : Config Ag} {w : Set (Ag × Volition Ag)} {p : Ag} {i : Volition Ag} :
      (p, i) ∈ w → DStep ⟨c, w⟩ (.unwill p i) ⟨c, w \ {(p, i)}⟩
  | act {s : State Ag} {a : Act TS Ag} : X.DMayBeTaken W 𝒢 s a →
      DStep s (.act a) ⟨X.dproduce W s.conf a, {x ∈ s.wills | x.2 ≠ a.volition W}⟩

/-- A volition is enabled in a state of a run of `𝒢^D` over `P^h`. -/
def DEnabled (s : State Ag) (i : Volition Ag) : Prop :=
  ∃ a : Act TS Ag, a.volition W = i ∧ X.DMayBeTaken W 𝒢 s a

/-- A run of `𝒢^D` over `P^h`: "In the initial state over `P^h` each local state is empty and
`W` is empty."  A finite run repeats its last state, as a run of the Calculus.
Difference: representation.  Decision 36. -/
structure DRun where
  state : ℕ → State Ag
  label : ℕ → Option (Label TS Ag)
  init : state 0 = State.initial
  step : ∀ n l, label n = some l → X.DStep W 𝒢 (state n) l (state (n + 1))
  stop : ∀ n, label n = none → state (n + 1) = state n ∧ label (n + 1) = none

variable {X W 𝒢}

/-- A run of `𝒢^D` over `P^h` is correct, as a run of the Calculus. -/
def DRun.Correct (r : X.DRun W 𝒢) : Prop :=
  ¬ ∃ i n, (∀ m, n ≤ m → X.DEnabled W 𝒢 (r.state m) i) ∧
    (∀ m, n ≤ m → ∀ a, r.label m = some (.act a) → a.volition W ≠ i)

variable (X W)

/-- "The projection of such a run is the sequence of the states `(α(c), μ(W))` of its states
`(c, W)`": the projection of a state.
Difference: none. -/
noncomputable def projState (s : State Ag) : State Ag :=
  ⟨X.read W s.conf, (fun x : Ag × Volition Ag => (x.1, X.mu W x.2)) '' s.wills⟩

/-- "Each act taken as the act that corresponds to it": the projection of a label.
Difference: none. -/
noncomputable def projLabel : Label TS Ag → Label TS Ag
  | .will p i => .will p (X.mu W i)
  | .unwill p i => .unwill p (X.mu W i)
  | .act a => .act (X.bar a)

end Sphere

end Grassroots.Digital
