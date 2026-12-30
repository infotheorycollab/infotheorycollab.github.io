import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- Effective divisor of the prescribed truncated vanishing orders. -/
noncomputable def prescribedZeros {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (v : Fin n → ℕ) : Place →₀ ℕ :=
  ∑ i, Finsupp.single (place i) (v i)

theorem prescribedZeros_apply {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (v : Fin n → ℕ) (i : Fin n) :
    prescribedZeros place v (place i) = v i := by
  classical
  unfold prescribedZeros
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, place.injective.eq_iff]

theorem prescribedZeros_degree {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (v : Fin n → ℕ) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i m, degree (Finsupp.single (place i) m) = m) :
    degree (prescribedZeros place v) = ∑ i, v i := by
  rw [prescribedZeros, map_sum]
  exact sum_congr rfl fun i _ => hplace i (v i)

private theorem prescribedZeros_outside_range {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (v : Fin n → ℕ) {p : Place} (hp : p ∉ Set.range place) :
    prescribedZeros place v p = 0 := by
  classical
  unfold prescribedZeros
  rw [Finsupp.finsetSum_apply]
  exact sum_eq_zero fun i _ => by
    rw [Finsupp.single_apply, ite_eq_right (fun he => hp ⟨i, he⟩)]

private theorem prescribedZeros_le {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (v : Fin n → ℕ) (D : Place →₀ ℕ)
    (hv : ∀ i, v i ≤ D (place i)) : prescribedZeros place v ≤ D := by
  classical
  intro p
  by_cases hp : p ∈ Set.range place
  · obtain ⟨i, rfl⟩ := hp
    rw [prescribedZeros_apply]
    exact hv i
  · rw [prescribedZeros_outside_range place v hp]
    exact Nat.zero_le _

/-- An effective divisor separates uniquely into a divisor avoiding the
selected rational places and the vector of multiplicities at those places. -/
noncomputable def splitEffectiveDivisor {Place : Type*} {n : ℕ} (place : Fin n ↪ Place) :
    (Place →₀ ℕ) ≃ {D : Place →₀ ℕ // ∀ i, D (place i) = 0} × (Fin n → ℕ) := by
  classical
  refine
    { toFun := fun D => (⟨D.filter (fun p => p ∉ Set.range place), ?_⟩, fun i => D (place i))
      invFun := fun P => P.1.1 + prescribedZeros place P.2
      left_inv := ?_
      right_inv := ?_ }
  · intro i
    simp
  · intro D
    ext p
    by_cases hp : p ∈ Set.range place
    · obtain ⟨i, rfl⟩ := hp
      simp [Finsupp.add_apply, prescribedZeros_apply]
    · change (D.filter (fun q => q ∉ Set.range place) +
          prescribedZeros place (fun i => D (place i))) p = D p
      rw [Finsupp.add_apply, Finsupp.filter_apply_pos (fun q : Place => q ∉ Set.range place) D hp,
        prescribedZeros_outside_range place _ hp, add_zero]
  · rintro ⟨⟨D, hD⟩, v⟩
    apply Prod.ext
    · apply Subtype.ext
      ext p
      by_cases hp : p ∈ Set.range place
      · obtain ⟨i, rfl⟩ := hp
        simp [hD i]
      · change (D + prescribedZeros place v).filter (fun q => q ∉ Set.range place) p = D p
        rw [Finsupp.filter_apply_pos (fun q : Place => q ∉ Set.range place)
          (D + prescribedZeros place v) hp, Finsupp.add_apply,
          prescribedZeros_outside_range place v hp, add_zero]
    · funext i
      simp [Finsupp.add_apply, hD i, prescribedZeros_apply]

/-- A rational-place multiplicity contributes its value to the total degree. -/
theorem splitEffectiveDivisor_degree {Place : Type*} {n : ℕ} (place : Fin n ↪ Place)
    (degree : (Place →₀ ℕ) →+ ℕ) (hplace : ∀ i a, degree (Finsupp.single (place i) a) = a)
    (P : {D : Place →₀ ℕ // ∀ i, D (place i) = 0} × (Fin n → ℕ)) :
    degree ((splitEffectiveDivisor place).symm P) = degree P.1.1 + ∑ i, P.2 i := by
  change degree (P.1.1 + prescribedZeros place P.2) = _
  rw [map_add, prescribedZeros_degree place P.2 degree hplace]

/-- Removing exactly the prescribed vanishing multiplicities leaves an
effective divisor supported away from the rational places with prefix less
than two. This is the bijection in Lemma 1(a) when the prescribed degree
does not exceed the divisor degree. -/
noncomputable def residualDivisorEquiv {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (v : Fin n → ℕ) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i m, degree (Finsupp.single (place i) m) = m)
    (m : ℕ) (hm : (∑ i, v i) ≤ m) :
    {D : Place →₀ ℕ // degree D = m ∧
      (∀ i, v i ≤ D (place i)) ∧ (∀ i, v i < 2 → D (place i) = v i)}
      ≃ {D' : Place →₀ ℕ // degree D' = m - ∑ i, v i ∧
        ∀ i, v i < 2 → D' (place i) = 0} := by
  classical
  let P := prescribedZeros place v
  have hP := prescribedZeros_degree place v degree hplace
  change degree P = _ at hP
  have hPi (i : Fin n) : P (place i) = v i := prescribedZeros_apply place v i
  refine
    { toFun := fun D => ⟨D.1 - P, ?_⟩
      invFun := fun D => ⟨D.1 + P, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hle : P ≤ D.1 := prescribedZeros_le place v D.1 D.2.2.1
    have he := congrArg degree (tsub_add_cancel_of_le hle)
    rw [map_add, hP, D.2.1] at he
    refine ⟨by omega, fun i hi => ?_⟩
    rw [Finsupp.tsub_apply, hPi, D.2.2.2 i hi, tsub_self]
  · refine ⟨?_, ?_, ?_⟩
    · rw [map_add, hP, D.2.1, Nat.sub_add_cancel hm]
    · intro i
      rw [Finsupp.add_apply, hPi]
      omega
    · intro i hi
      rw [Finsupp.add_apply, hPi, D.2.2 i hi, zero_add]
  · intro D
    apply Subtype.ext
    exact tsub_add_cancel_of_le (prescribedZeros_le place v D.1 D.2.2.1)
  · intro D
    apply Subtype.ext
    exact add_tsub_cancel_right _ _

theorem prescribedProfile_degree_le {Place : Type*} {n : ℕ}
    (place : Fin n ↪ Place) (v : Fin n → ℕ) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i m, degree (Finsupp.single (place i) m) = m)
    (D : Place →₀ ℕ) (hv : ∀ i, v i ≤ D (place i)) :
    (∑ i, v i) ≤ degree D := by
  have he := congrArg degree
    (tsub_add_cancel_of_le (prescribedZeros_le place v D hv))
  rw [map_add, prescribedZeros_degree place v degree hplace] at he
  omega

/-- A nonempty fiber of the principal-divisor homomorphism has one
element for each nonzero constant, using the constant-field identification
of its kernel. -/
theorem principalDivisorFiber_card {G D K : Type*} [Group G] [Group D]
    [Field K] [Fintype K] [DecidableEq K] (principal : G →* D) (constants : principal.ker ≃ Kˣ)
    (divisor : D) (hprincipal : ∃ f, principal f = divisor) :
    Nat.card {f : G // principal f = divisor} = Fintype.card K - 1 := by
  obtain ⟨f, rfl⟩ := hprincipal
  let fiber : {g : G // principal g = principal f} ≃ principal.ker := principal.fiberEquivKer f
  rw [Nat.card_congr (fiber.trans constants), Nat.card_eq_fintype_card, Fintype.card_units]

/-- A profile whose total multiplicity exceeds the divisor degree has no
compatible nonzero difference in any class. -/
theorem divisorClassAverage_eq_zero_of_degree {Class : Type*} [Fintype Class]
    {m n : ℕ} (F : Class → Type*) [∀ c, Fintype (F c)] [∀ c, Zero (F c)]
    (profile : ∀ c, F c → Fin n → ℕ)
    (hDegree : ∀ c f, f ≠ 0 → (∑ i, profile c f i) ≤ m)
    (v : Fin n → ℕ) (hv : m < ∑ i, v i) :
    (∑ c, (Fintype.card {f : F c // f ≠ 0 ∧ ∀ i, profile c f i = v i} : ℝ)) /
      Fintype.card Class = 0 := by
  have hEmpty (c : Class) : IsEmpty {f : F c // f ≠ 0 ∧ ∀ i, profile c f i = v i} :=
    ⟨fun f => by
      have h := hDegree c f.1 f.2.1
      simp only [f.2.2] at h
      exact (not_lt_of_ge h) hv⟩
  have hCard (c : Class) : Fintype.card {f : F c // f ≠ 0 ∧ ∀ i, profile c f i = v i} = 0 :=
    Fintype.card_eq_zero_iff.mpr (hEmpty c)
  simp only [hCard, Nat.cast_zero, sum_const_zero, zero_div]

/-- The divisor-class average of the difference count. The equivalence
groups functions by their effective divisor, whose fiber consists of
the nonzero constant multiples. -/
theorem divisorClassAverage {Class Divisor : Type*} [Fintype Class] [Fintype Divisor]
    (Functions : Class → Type*) (Multiples : Divisor → Type*)
    [∀ c, Fintype (Functions c)] [∀ D, Fintype (Multiples D)]
    (e : (Σ c, Functions c) ≃ (Σ D, Multiples D)) (Q : ℕ)
    (hQ : ∀ D, Fintype.card (Multiples D) = Q - 1) :
    ((∑ c, (Fintype.card (Functions c) : ℝ)) / (Fintype.card Class : ℝ)) =
      ((Q - 1 : ℕ) : ℝ) / (Fintype.card Class : ℝ) * Fintype.card Divisor := by
  have htotal : (∑ c, Fintype.card (Functions c)) = Fintype.card Divisor * (Q - 1) := by
    calc
      _ = Fintype.card (Σ c, Functions c) := Fintype.card_sigma.symm
      _ = Fintype.card (Σ D, Multiples D) := Fintype.card_congr e
      _ = _ := by simp only [Fintype.card_sigma, hQ, sum_const, card_univ, Nat.nsmul_eq_mul]
  rw [← Nat.cast_sum, htotal, Nat.cast_mul]
  ring

/-- Counting the fibers over a profile reduces the average to the
number of effective residual divisors avoiding the unsaturated places. -/
theorem divisorClassAverage_residualCount {Class Place : Type*} [Fintype Class] {n : ℕ}
    (place : Fin n ↪ Place) (v : Fin n → ℕ) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i a, degree (Finsupp.single (place i) a) = a)
    (m Q : ℕ) (hm : (∑ i, v i) ≤ m)
    (Functions : Class → Type*) [∀ c, Fintype (Functions c)]
    {Divisor : Type*} [Fintype Divisor]
    (profileDivisors : Divisor ≃ {D : Place →₀ ℕ // degree D = m ∧
      (∀ i, v i ≤ D (place i)) ∧ (∀ i, v i < 2 → D (place i) = v i)})
    (Multiples : Divisor → Type*) [∀ D, Fintype (Multiples D)]
    (e : (Σ c, Functions c) ≃ (Σ D, Multiples D))
    (hQ : ∀ D, Fintype.card (Multiples D) = Q - 1) :
    ((∑ c, (Fintype.card (Functions c) : ℝ)) / (Fintype.card Class : ℝ)) =
      ((Q - 1 : ℕ) : ℝ) / (Fintype.card Class : ℝ) *
        Nat.card {D' : Place →₀ ℕ // degree D' = m - ∑ i, v i ∧
          ∀ i, v i < 2 → D' (place i) = 0} := by
  have hcard := Nat.card_congr (profileDivisors.trans (residualDivisorEquiv place v degree hplace m hm))
  rw [Nat.card_eq_fintype_card] at hcard
  rw [divisorClassAverage Functions Multiples e Q hQ, hcard]

/-- The profile average has the residual coefficient for feasible degrees
and is zero when the profile prescribes too many zeros. -/
theorem divisorClassAverage_of_profileFibers {Class Place : Type*} [Fintype Class] {n : ℕ}
    (place : Fin n ↪ Place) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i a, degree (Finsupp.single (place i) a) = a) (m Q : ℕ)
    (F : Class → Type*) [∀ c, Fintype (F c)] [∀ c, Zero (F c)]
    (profile : ∀ c, F c → Fin n → ℕ)
    (hDegree : ∀ c f, f ≠ 0 → (∑ i, profile c f i) ≤ m)
    (Divisor : (Fin n → ℕ) → Type*) [∀ v, Fintype (Divisor v)]
    (hDivisor : ∀ v, Divisor v ≃ {D : Place →₀ ℕ // degree D = m ∧
      (∀ i, v i ≤ D (place i)) ∧ (∀ i, v i < 2 → D (place i) = v i)})
    (Multiples : ∀ v, Divisor v → Type*) [∀ v D, Fintype (Multiples v D)]
    (hMultiplicity : ∀ v D, Fintype.card (Multiples v D) = Q - 1)
    (hFibers : ∀ v, (Σ c : Class, {f : F c // f ≠ 0 ∧ ∀ i, profile c f i = v i}) ≃
      (Σ D : Divisor v, Multiples v D))
    (A : (Fin n → ℕ) → ℕ → ℕ)
    (hCoeff : ∀ v, Nat.card {D' : Place →₀ ℕ // degree D' = m - ∑ i, v i ∧
      ∀ i, v i < 2 → D' (place i) = 0} = A v (m - ∑ i, v i)) :
    ∀ v, (∑ c, (Fintype.card {f : F c // f ≠ 0 ∧ ∀ i, profile c f i = v i} : ℝ)) /
      Fintype.card Class =
      ((Q - 1 : ℕ) : ℝ) / Fintype.card Class *
        (if (∑ i, v i) ≤ m then (A v (m - ∑ i, v i) : ℝ) else 0) := by
  intro v
  by_cases h : (∑ i, v i) ≤ m
  · rw [ite_eq_left h, divisorClassAverage_residualCount place v degree hplace m Q h
      (fun c => {f : F c // f ≠ 0 ∧ ∀ i, profile c f i = v i})
      (hDivisor v) (Multiples v) (hFibers v) (hMultiplicity v), hCoeff v]
  · rw [ite_eq_right h, mul_zero]
    exact divisorClassAverage_eq_zero_of_degree F profile hDegree v (Nat.lt_of_not_ge h)

/-- Multiplying the zeta series by `(1-X)^k` removes exactly `k`
degree-one Euler factors. -/
theorem stripDegreeOneFactors {R : Type*} [CommRing R] (Z A : PowerSeries R) (k : ℕ)
    (hEuler : Z = A * (PowerSeries.mk (fun _ => (1 : R))) ^ k) :
    Z * (1 - PowerSeries.X) ^ k = A := by
  let geometric : PowerSeries R := PowerSeries.mk (fun _ => 1)
  have hinv : geometric * (1 - PowerSeries.X) = 1 := by
    rw [mul_sub, mul_one]
    ext (_ | n)
    · simp [geometric, PowerSeries.coeff_zero_eq_constantCoeff]
    · simp [geometric, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one]
  change Z = A * geometric ^ k at hEuler
  rw [hEuler, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

open Lean in
run_cmd do
  for result in #[``prescribedZeros_apply, ``prescribedZeros_degree,
      ``splitEffectiveDivisor_degree, ``prescribedProfile_degree_le, ``principalDivisorFiber_card, ``divisorClassAverage_eq_zero_of_degree,
      ``divisorClassAverage,
      ``divisorClassAverage_residualCount, ``divisorClassAverage_of_profileFibers, ``stripDegreeOneFactors] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
