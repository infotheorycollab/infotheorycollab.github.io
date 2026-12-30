import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.DivisorProfiles
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Data.Sigma.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

open Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- Divisor degree descends to the class quotient because principal divisors
have degree zero. The target uses multiplicative notation for integer addition. -/
def principalClassDegree {G D : Type*} [Group G] [CommGroup D]
    (principal : G →* D) (degree : D →* Multiplicative ℤ)
    (hprincipal : ∀ f, degree (principal f) = 1) :
    D ⧸ principal.range →* Multiplicative ℤ :=
  QuotientGroup.lift principal.range degree (by
    rintro _ ⟨f, rfl⟩
    exact hprincipal f)

@[simp] theorem principalClassDegree_mk {G D : Type*} [Group G] [CommGroup D]
    (principal : G →* D) (degree : D →* Multiplicative ℤ)
    (hprincipal : ∀ f, degree (principal f) = 1) (d : D) :
    principalClassDegree principal degree hprincipal (d : D ⧸ principal.range) =
      degree d :=
  QuotientGroup.lift_mk principal.range _ d

/-- Translation by a single class of degree `m` identifies every class of
that degree with a unique degree-zero class. The two class sets have the
same cardinality. -/
theorem fixedDegreeClassNumber {Pic : Type*} [Group Pic]
    (degree : Pic →* Multiplicative ℤ) (m : ℤ) (reference : Pic)
    (hreference : degree reference = Multiplicative.ofAdd m) :
    Nat.card {c : Pic // degree c = Multiplicative.ofAdd m} = Nat.card degree.ker := by
  rw [← hreference]
  exact Nat.card_congr (degree.fiberEquivKer reference)

/-- A rational place supplies a degree-one class and hence a reference
class in every degree. -/
theorem fixedDegreeClassNumber_of_degreeOne {Pic : Type*} [Group Pic]
    (degree : Pic →* Multiplicative ℤ) (place : Pic)
    (hplace : degree place = Multiplicative.ofAdd (1 : ℤ)) (m : ℤ) :
    Nat.card {c : Pic // degree c = Multiplicative.ofAdd m} = Nat.card degree.ker := by
  apply fixedDegreeClassNumber degree m (place ^ m)
  rw [map_zpow, hplace, ← Int.ofAdd_mul, one_mul]

/-- Equality of divisor classes means that the difference of the chosen
divisors is principal. The multiplicative notation represents addition of
divisors and the quotient by the principal-divisor subgroup. -/
theorem divisorQuotient_eq_iff_principal {G D : Type*} [Group G] [CommGroup D]
    (principal : G →* D) (divisor representative : D) :
    (divisor : D ⧸ principal.range) = (representative : D ⧸ principal.range) ↔
      ∃ f, principal f * representative = divisor := by
  rw [QuotientGroup.eq_iff_div_mem]
  change (∃ f, principal f = divisor / representative) ↔ _
  exact exists_congr fun f => eq_div_iff_mul_eq'

/-- Prescribing the opposite local valuations by weak approximation gives
a representative whose support avoids the selected places. -/
theorem exists_classRepresentative_avoiding {G Place : Type*} [Group G] {n : ℕ}
    (place : Fin n ↪ Place)
    (principal : G →* Multiplicative (Place →₀ ℤ))
    (hApprox : ∀ v : Fin n → ℤ, ∃ f : G, ∀ i, (principal f).toAdd (place i) = v i)
    (D : Place →₀ ℤ) :
    ∃ A : Place →₀ ℤ,
      ((Multiplicative.ofAdd A : Multiplicative (Place →₀ ℤ)) : _ ⧸ principal.range) =
        ((Multiplicative.ofAdd D : Multiplicative (Place →₀ ℤ)) : _ ⧸ principal.range) ∧
      ∀ i, A (place i) = 0 := by
  obtain ⟨f, hf⟩ := hApprox (fun i => -D (place i))
  let A := (principal f).toAdd + D
  refine ⟨A, (divisorQuotient_eq_iff_principal principal
    (Multiplicative.ofAdd A) (Multiplicative.ofAdd D)).mpr ⟨f, rfl⟩, ?_⟩
  intro i
  simp only [A, Finsupp.add_apply, hf i, neg_add_cancel]

/-- Restricting divisor classes to a fixed degree preserves the principal
equation defining the fiber over each effective divisor. -/
theorem degreeClass_eq_iff_principal {G D Class Effective : Type*}
    [Group G] [CommGroup D] (principal : G →* D)
    (classOf : Effective → Class) (representative : Class → D) (divisor : Effective → D)
    (classEmbedding : Class ↪ D ⧸ principal.range)
    (hClass : ∀ d, classEmbedding (classOf d) = (divisor d : D ⧸ principal.range))
    (hRepresentative : ∀ c,
      classEmbedding c = (representative c : D ⧸ principal.range)) (d : Effective) (c : Class) :
    classOf d = c ↔ ∃ f, principal f * representative c = divisor d := by
  rw [← classEmbedding.injective.eq_iff, hClass d, hRepresentative c]
  exact divisorQuotient_eq_iff_principal principal (divisor d) (representative c)

/-- Nonzero functions with the prescribed divisor profile can be grouped by
their effective divisor. The divisor determines its class, and the defining
principal-divisor equation determines the available functions in that class. -/
noncomputable def groupFunctionsByDivisor {G D Class Effective : Type*} [Group G] [Group D]
    (principal : G →* D) (representative : Class → D) (classOf : Effective → Class)
    (divisor : Effective ↪ D) (compatible : Class → G → Prop)
    (hClass : ∀ d c, classOf d = c ↔ ∃ f, principal f * representative c = divisor d)
    (hCompatible : ∀ c f, compatible c f ↔ ∃ d, principal f * representative c = divisor d) :
    (Σ c, {f : G // compatible c f}) ≃
      (Σ d : Effective, {f : G // principal f * representative (classOf d) = divisor d}) := by
  let effective (x : Σ c, {f : G // compatible c f}) : Effective :=
    ((hCompatible x.1 x.2.1).mp x.2.2).choose
  have heffective (x : Σ c, {f : G // compatible c f}) :
      principal x.2.1 * representative x.1 = divisor (effective x) :=
    ((hCompatible x.1 x.2.1).mp x.2.2).choose_spec
  have hclass (x : Σ c, {f : G // compatible c f}) : classOf (effective x) = x.1 :=
    (hClass (effective x) x.1).mpr ⟨x.2.1, heffective x⟩
  let fromEffective
      (y : Σ d : Effective, {f : G // principal f * representative (classOf d) = divisor d}) :
      Σ c, {f : G // compatible c f} :=
    ⟨classOf y.1, ⟨y.2.1, (hCompatible _ _).mpr ⟨y.1, y.2.2⟩⟩⟩
  refine
    { toFun := fun x => ⟨effective x, ⟨x.2.1, by rw [hclass x, heffective x]⟩⟩
      invFun := fromEffective
      left_inv := fun x => Sigma.subtype_ext (hclass x) rfl
      right_inv := fun y => Sigma.subtype_ext ?_ rfl }
  apply divisor.injective
  exact (heffective (fromEffective y)).symm.trans y.2.2

/-- Averaging the number of nonzero compatible functions over the divisor
classes counts each compatible effective divisor once per nonzero constant.
Only the standard principal-divisor and representative properties are needed. -/
theorem divisorClassAverage_of_principalDivisor {G D K Class Effective : Type*}
    [Group G] [Group D] [Field K] [Fintype K] [DecidableEq K]
    [Fintype Class] [Fintype Effective]
    (principal : G →* D) (constants : principal.ker ≃ Kˣ)
    (representative : Class → D) (classOf : Effective → Class) (divisor : Effective ↪ D)
    (compatible : Class → G → Prop) [∀ c, Fintype {f : G // compatible c f}]
    (hClass : ∀ d c, classOf d = c ↔ ∃ f, principal f * representative c = divisor d)
    (hCompatible : ∀ c f, compatible c f ↔ ∃ d, principal f * representative c = divisor d) :
    (∑ c, (Fintype.card {f : G // compatible c f} : ℝ)) / Fintype.card Class =
      ((Fintype.card K - 1 : ℕ) : ℝ) / Fintype.card Class * Fintype.card Effective := by
  let Fiber (d : Effective) := {f : G // principal f * representative (classOf d) = divisor d}
  have efiber (d : Effective) : Fiber d ≃ Kˣ := by
    let f := ((hClass d (classOf d)).mp rfl).choose
    have hf : principal f * representative (classOf d) = divisor d :=
      ((hClass d (classOf d)).mp rfl).choose_spec
    let e : Fiber d ≃ {x : G // principal x = principal f} :=
      Equiv.subtypeEquivRight fun x => by
        rw [← hf]
        exact ⟨mul_right_cancel, fun h => by rw [h]⟩
    exact e.trans ((principal.fiberEquivKer f).trans constants)
  letI (d : Effective) : Fintype (Fiber d) := Fintype.ofEquiv Kˣ (efiber d).symm
  exact divisorClassAverage (fun c => {f : G // compatible c f}) Fiber
    (groupFunctionsByDivisor principal representative classOf divisor compatible hClass hCompatible)
    (Fintype.card K) (fun d => (Fintype.card_congr (efiber d)).trans (Fintype.card_units K))

open Lean in
run_cmd do
  for result in #[``principalClassDegree_mk, ``fixedDegreeClassNumber,
      ``fixedDegreeClassNumber_of_degreeOne, ``divisorQuotient_eq_iff_principal,
      ``degreeClass_eq_iff_principal, ``exists_classRepresentative_avoiding,
      ``divisorClassAverage_of_principalDivisor] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
