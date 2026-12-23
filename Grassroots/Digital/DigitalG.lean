/-
Grassroots Contracts: The Digital Sphere, Section 3: Definition (Digital contracts), Lemma
(Projection) and Theorem (Digital realisation), of the contracts Digital `G` with their own
canonical texts, and with the map `μ` on the terms.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex.

"Let `T` be the canonical text of Digital `G` and `T′` the canonical text of `G`, for `G ∈ 𝒢`. …
The map `μ` carries `T` to `T′` in each term of the type contract of each atom, also inside a
compound term."  Here `μ` is a one-to-one map of the strings onto the strings, and `ν` is such a
map of the names of contracts, which carries the name of Digital `G` to the name of `G`.
-/
import Grassroots.Digital.Realisation
import Grassroots.Digital.RetextSetting

namespace Grassroots.Digital

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

/-- "For each `G ∈ 𝒢`, Digital `G` has the predicate declarations and the implications of `G`,
and its supercontracts are Digital `G′` for each supercontract `G′` of `G`.  The origin of a
predicate or of an implication of Digital `G` is its origin in `G`, with Digital `G′` for each
contract `G′`."  Its canonical text is the `T` that `μ` carries to the canonical text of `G`.
"Let `T` be the canonical text of Digital `G` and `T′` the canonical text of `G`, for `G ∈ 𝒢`."
Difference: representation.  Decisions 39, 40, 41. -/
def digitalOf (μ ν : String ≃ String) (G : Contract TS) : Contract TS := G.retext μ.symm ν.symm

/-- The contracts Digital `G` for `G ∈ 𝒢`. -/
def digitalSet (μ ν : String ≃ String) (𝒢 : Set (Contract TS)) : Set (Contract TS) :=
  digitalOf μ ν '' 𝒢

/-- "In `𝒢^D` the values of the type contract are the canonical texts of the contracts Digital
`G`, for `G ∈ 𝒢`. …  We consider computable predicates such that a computable atom `s` is true of
an agent if and only if `μ(s)` is."  The world of `𝒢^D`: a term `t` is a well-typed value in it if
`μ(t)` is one in `W`, and a computable atom `s` is true of an agent in it if `μ(s)` is in `W`.
Difference: reading.  Decision 42. -/
def digitalWorld (W : World TS Ag) (μ : String ≃ String) : World TS Ag := W.pull μ

theorem retext_digitalSet (μ ν : String ≃ String) (𝒢 : Set (Contract TS)) :
    Contract.retext μ ν '' digitalSet μ ν 𝒢 = 𝒢 :=
  Contract.image_retext_cancel (e_cancel' μ) (e_cancel' ν) 𝒢

namespace Sphere
variable (X : Sphere TS Ag)

/-- What Section 3 assumes, of a set `𝒢` of contracts of the abstract sphere.  Identity of
`Sphere` is here Digital Identity.
Difference: reading.  Decision 43. -/
structure ValidOf (W : World TS Ag) (𝒢 : Set (Contract TS)) (μ ν : String ≃ String) : Prop where
  /-- "Let `𝒢` be a set of contracts of the abstract sphere, as in Definition Syntax of the
  Calculus." -/
  setting : Setting W 𝒢
  /-- "With Identity in `𝒢`"; Identity declares `person`. -/
  ident : ∃ I ∈ 𝒢, I.Declares Pred.person ∧ X.ident = digitalOf μ ν I
  /-- "The canonical text of Digital Proxy is a term of the head of Appoint only." -/
  text_new : ∀ G ∈ 𝒢, (digitalOf μ ν G).text ≠ X.proxyText
  /-- The proxy agents "are not persons". -/
  proxy_not_person : ∀ d ∈ X.D, ¬ W.person d
  /-- "`P ⊂ Π \ D`." -/
  disjoint : ∀ p ∈ X.P, p ∉ X.D
  /-- `h` is "from the persons of `P` to `D`". -/
  h_mem : ∀ p ∈ X.P, W.person p → X.h p ∈ X.D
  /-- `h` is "one-to-one". -/
  h_inj : ∀ p ∈ X.P, W.person p → ∀ q ∈ X.P, W.person q → X.h p = X.h q → p = q

variable {X} {W : World TS Ag} {𝒢 : Set (Contract TS)} {μ ν : String ≃ String}

/-- The contracts Digital `G`, for `G ∈ 𝒢`, are as Section 3 was formalised of a set of
contracts. -/
theorem ValidOf.valid (hX : X.ValidOf W 𝒢 μ ν) :
    X.Valid (digitalWorld W μ) (digitalSet μ ν 𝒢) where
  setting := Setting.pull μ ν hX.setting
  ident_mem := by
    obtain ⟨I, hI, _, hIX⟩ := hX.ident
    exact ⟨I, hI, hIX.symm⟩
  ident_person := by
    obtain ⟨I, _, hp, hIX⟩ := hX.ident
    rw [hIX]
    exact (Contract.declares_retext μ.symm ν.symm (φ := Pred.person)).2 hp
  text_new := by
    rintro _ ⟨G, hG, rfl⟩
    exact hX.text_new G hG
  proxy_not_person := hX.proxy_not_person
  disjoint := hX.disjoint
  h_mem := hX.h_mem
  h_inj := hX.h_inj

/-- Lemma (Projection) (1), of the contracts Digital `G`.  "A person `p` of `P` is represented in
`c` if and only if `undertake(T) ∈ c̃_p`, and `c̃_p` is empty otherwise", `T` the canonical text of
Digital Identity.
Difference: reading.  Decisions 36, 43.
Implies: `hX` is what Section 3 assumes, by decision 43.  `r` is a run of `𝒢^D` over `P^h`, by
decision 36, and `(r.state n).conf` is a configuration `c` of it.  `X.read (digitalWorld W μ) c`
is the reading `c̃`, and `X.ident.text` is the canonical text of Digital Identity.  The second
part is that `c̃_p` is empty if `p` is not represented in `c`. -/
theorem projection_represented_mu (hX : X.ValidOf W 𝒢 μ ν)
    (r : X.DRun (digitalWorld W μ) (digitalSet μ ν 𝒢)) (n : ℕ) {p : Ag} (hp : p ∈ X.P)
    (pers : W.person p) :
    (X.Represented (r.state n).conf p ↔
      undertakeAtom X.ident.text ∈ X.read (digitalWorld W μ) (r.state n).conf p) ∧
    (¬ X.Represented (r.state n).conf p → X.read (digitalWorld W μ) (r.state n).conf p = ∅) :=
  projection_represented hX.valid r n hp pers

/-- Lemma (Projection) (2), of the contracts Digital `G`.  "The act `g` is ready in `c` if and
only if D1 holds of it in `c` and `ḡ` is ready in `α(c)`, and then `α(c ⊙ g) = α(c) ⊕ h̄`."
Here `α(c)` is `μ` of the reading of `c`, and `ḡ` is an act of `𝒢`.
"Let `c` be a configuration of a run of `𝒢^D` over `P^h`, `T` the canonical text of Digital
Identity, `g` an act of `𝒢^D` over `P^h`, and `ḡ` the act that corresponds to it, with head `h̄`."
Difference: reading.  Decisions 30, 33, 36, 43.
Implies: `hX` is what Section 3 assumes, by decision 43.  `(r.state n).conf` is a configuration
`c` of the run `r` of `𝒢^D` over `P^h`, and `hg` is that `g` is an act of `𝒢^D` over `P^h`. 
`X.DReady … c g` is that `g` is ready in `c`, and `X.D1 … c g` that D1 holds of it in `c`. 
`retextConf μ (X.read … c)` is `α(c)`, and `(X.bar g).retext μ ν` is `ḡ`, an act of `𝒢`; `Ready W
𝒢` is ready of the Calculus.  `X.dproduce … c g` is `c ⊙ g`, and `produce` is `⊕`. -/
theorem projection_ready_mu (hX : X.ValidOf W 𝒢 μ ν)
    (r : X.DRun (digitalWorld W μ) (digitalSet μ ν 𝒢)) (n : ℕ) {g : Act TS Ag}
    (hg : X.DAct (digitalWorld W μ) (digitalSet μ ν 𝒢) g) :
    (X.DReady (digitalWorld W μ) (digitalSet μ ν 𝒢) (r.state n).conf g ↔
      X.D1 (digitalWorld W μ) (r.state n).conf g ∧
        Ready W 𝒢 (retextConf μ (X.read (digitalWorld W μ) (r.state n).conf))
          ((X.bar g).retext μ ν)) ∧
    (X.DReady (digitalWorld W μ) (digitalSet μ ν 𝒢) (r.state n).conf g →
      retextConf μ (X.read (digitalWorld W μ) (X.dproduce (digitalWorld W μ) (r.state n).conf g)) =
        produce (retextConf μ (X.read (digitalWorld W μ) (r.state n).conf))
          (((X.bar g).retext μ ν).head W)) := by
  obtain ⟨h1, h2⟩ := projection_ready hX.valid r n hg
  have h3 := ready_retext_iff μ ν (W := W) (𝒢 := digitalSet μ ν 𝒢)
    (c := X.read (digitalWorld W μ) (r.state n).conf) (a := X.bar g)
  rw [retext_digitalSet] at h3
  refine ⟨?_, ?_⟩
  · rw [h3]
    exact h1
  · intro hr
    rw [h2 hr, Act.retext_head, produce_retext]
    rfl

/-- Theorem (Digital realisation), of the contracts Digital `G`.  "The projection of a run of
`𝒢^D` over `P^h` is a run of `𝒢` over `P`, and the projection of a correct run is correct."
The projection has the states `(α(c), μ(W))`, with `α(c) = μ(c̃)`, "each act taken as the act that
corresponds to it", an act of `𝒢`.
Difference: reading.  Decisions 34, 36, 43.
Implies: `hX` is what Section 3 assumes, by decision 43, and `r` is a run of `𝒢^D` over `P^h`, by
decision 36.  `r'` is a run of `𝒢` over `P`.  Its states are the states `(α(c), μ(W))` of the
states `(c, W)` of `r`, and its labels are those of `r` with each act taken as the act that
corresponds to it.  So `r'` is the projection of `r`, and it is correct if `r` is. -/
theorem digital_realisation_mu (hX : X.ValidOf W 𝒢 μ ν)
    (r : X.DRun (digitalWorld W μ) (digitalSet μ ν 𝒢)) :
    ∃ r' : Run W 𝒢 X.P,
      (∀ n, r'.state n = (X.projState (digitalWorld W μ) (r.state n)).retext μ) ∧
      (∀ n, r'.label n =
        (r.label n).map (fun l => (X.projLabel (digitalWorld W μ) l).retext μ ν)) ∧
      (r.Correct → r'.Correct) := by
  obtain ⟨r1, hs, hl, hc⟩ := digital_realisation hX.valid r
  refine ⟨(r1.retext μ ν).cast (retext_digitalSet μ ν 𝒢), ?_, ?_, ?_⟩
  · intro n
    show (r1.state n).retext μ = _
    rw [hs n]
  · intro n
    show (r1.label n).map (Label.retext μ ν) = _
    rw [hl n, Option.map_map]
    rfl
  · intro hcr
    exact Run.cast_correct _ _ (Run.retext_correct μ ν r1 (hc hcr))

end Sphere

end Grassroots.Digital
