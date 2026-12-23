/-
Grassroots Contracts: The Digital Sphere, Section 3: the example after Definition (Digital acts),
and a sphere with the Appoint of a person, as theorems.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex.
-/
import Grassroots.Digital.Appoint
import Grassroots.Calculus.ExampleRun

namespace Grassroots.Digital

open Grassroots.Calculus

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sphere
variable {TS : TypeSystem} {Ag : Type} {X : Sphere TS Ag} {W : World TS Ag}
  {𝒢 : Set (Contract TS)}

/-- "The signers of the Appoint of `p` are `h(p)` and `p`." -/
theorem IsAppointOf.signers {a : Act TS Ag} {p : Ag} (ha : X.IsAppointOf W a p)
    (hX : X.Valid W 𝒢) (hp : p ∈ X.P) (pers : W.person p) : X.signers W a = {X.h p, p} := by
  ext q
  simp only [Sphere.signers, Set.mem_ofPred_eq, ha.appoints_iff hp pers, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨p', hp', hP, rfl⟩ | rfl)
    · rcases ha.mem_participants.1 hp' with rfl | rfl
      · left; simp [place, pers]
      · exact absurd hP (hX.h_not_mem hp pers)
    · right; rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨p, ha.mem_participants.2 (Or.inl rfl), hp, by simp [place, pers]⟩
    · exact Or.inr rfl

/-- "The signers of an act of Acquaint of two persons `p` and `q` are `h(p)` and `h(q)`": of each
act with the participants `p` and `q`, persons of `P`, and with no literal of `proxy` in its
head. -/
theorem signers_two {a : Act TS Ag} {p q : Ag} (hparts : a.participants W = {p, q})
    (hp : p ∈ X.P) (hq : q ∈ X.P) (pp : W.person p) (pq : W.person q)
    (hno : ∀ l ∈ a.head W, l.atom.pred ≠ X.proxyPred) : X.signers W a = {X.h p, X.h q} := by
  ext z
  simp only [Sphere.signers, Set.mem_ofPred_eq, hparts, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨p', rfl | rfl, -, rfl⟩ | h)
    · left; simp [place, pp]
    · right; simp [place, pq]
    · exact absurd rfl (hno _ h.proxy)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨p, Or.inl rfl, hp, by simp [place, pp]⟩
    · exact Or.inl ⟨q, Or.inr rfl, hq, by simp [place, pq]⟩

end Sphere

/-! ## A sphere -/

namespace Examples

open Grassroots.Calculus.Examples

/-- A sphere of Identity, Acquaintance and Friendship: the proxy agents are the odd numbers, `P`
is the two persons 0 and 2, and `h(p)` is `p + 1`. -/
def X : Sphere Calculus.Examples.TS ℕ where
  ident := identity
  proxyText := "Digital Proxy"
  D := {n | n % 2 = 1}
  P := P
  h := fun p => p + 1

/-- What Section 3 assumes holds of the sphere. -/
theorem valid : X.Valid W 𝒢 where
  setting := setting
  ident_mem := mI
  ident_person := ⟨_, List.mem_singleton_self _, rfl⟩
  text_new := by
    intro G hG
    rcases mem_𝒢.1 hG with rfl | rfl | rfl <;> simp [X, identity, acquaintance, friendship, TI, TA, TF]
  proxy_not_person := by
    intro d hd hp
    have h1 : d % 2 = 1 := hd
    have h2 : d % 2 = 0 := hp
    omega
  disjoint := by
    rintro p (rfl | rfl) h <;> simp [X] at h
  h_mem := by
    rintro p (rfl | rfl) _ <;> simp [X]
  h_inj := by
    intro p _ _ q _ _ h
    simpa [X] using h

/-- "The Appoint of a person `p` of `P` is the act of Appoint with `p` for `x` and `h(p)` for
`m`." -/
noncomputable def appointAct (p : ℕ) : Act Calculus.Examples.TS ℕ :=
  ⟨X.proxyContract, X.appointIn, fun v => if v = Sphere.proxyVar then Tm.leaf (X.h p) else Tm.leaf p⟩

theorem appoint_is (p : ℕ) : X.IsAppointOf W (appointAct p) p := by
  refine ⟨rfl, rfl, by simp [appointAct, Sphere.proxyVar, Contract.undertaker], by simp [appointAct],
    ?_⟩
  intro v
  refine (W.over_iff _ Calculus.Examples.TS.agent_over _).2 ?_
  simp only [appointAct]
  split <;> exact ⟨_, rfl⟩

/-- The Appoint of the person 0 appoints 0. -/
theorem appoint_appoints : X.Appoints W (appointAct 0) 0 :=
  ((appoint_is 0).appoints_iff mem_P_0 person_0).2 rfl

/-- The Appoint of the person 0 is ready in the initial configuration. -/
theorem appoint_ready : X.DReady W 𝒢 (fun _ => ∅) (appointAct 0) := by
  refine ((appoint_is 0).dready_iff valid mem_P_0 person_0).2 ⟨fun h => h, ?_⟩
  intro h
  unfold Sphere.read at h
  split_ifs at h <;> simp at h

/-- "The signers of the Appoint of `p` are `h(p)` and `p`": here 1 and 0. -/
theorem appoint_signers : X.signers W (appointAct 0) = {1, 0} := by
  have := (appoint_is 0).signers valid mem_P_0 person_0
  simpa [X] using this

/-- "The signers of an act of Acquaint of two persons `p` and `q` are `h(p)` and `h(q)`": here 1
and 3. -/
theorem acquaint_signers : X.signers W (acqAct 0 2) = {1, 3} := by
  have := Sphere.signers_two (X := X) (acqAct_parts 0 2) mem_P_0 mem_P_2 person_0 person_2 (by
    intro l hl
    rw [acqAct_head] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [gAtom, knows, Sphere.proxyPred, X, TA])
  simpa [X] using this

end Examples

end Grassroots.Digital
