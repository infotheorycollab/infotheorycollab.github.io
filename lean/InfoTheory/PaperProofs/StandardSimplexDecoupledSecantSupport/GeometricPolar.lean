import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.IntegrabilityAndTail
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# 2D Polar Coordinates, Gaussian Noise Stability, and Regular Simplex Evaluation

Defines the core Gaussian noise stability objects matching Section I–II of `main.tex`,
packages the two genuinely cited external published theorems (Proposition 1 of
Heilman–Tarter 2021 and circular Riesz rearrangement of Baernstein–Taylor 1976) with
proved non-vacuity witnesses, and proves in Lean 4:
1. `gaussian_polar_marginal` and `angularFraction_balance_orth` (polar marginal & `(eq:balance)`),
2. `stabRho_two_polar` (2D polar change of variables for bivariate noise stability),
3. `stabRho_two_standardSimplex` (exact polar evaluation of the 2D regular simplex partition).
-/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set MeasureTheory Filter
open scoped BigOperators

/-! ### 1. Gaussian Noise Stability, Balanced Partitions, and Standard Simplex Partition -/

/-- Squared Euclidean norm on `ℝ^n`. -/
noncomputable def vecNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (x j) ^ 2

/-- Euclidean inner product on `ℝ^n`. -/
noncomputable def vecDot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j * y j

/-- Standard `n`-dimensional Gaussian density `(2π)^{-n/2} exp(-|x|² / 2)`. -/
noncomputable def gaussianDensity (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (2 * π) ^ (-(n : ℝ) / 2) * exp (-vecNormSq x / 2)

/-- Bivariate `ρ`-correlated `n`-dimensional Gaussian density
`(2π)^{-n} (1 - ρ²)^{-n/2} exp(-(|x|² + |y|² - 2 ρ ⟨x, y⟩) / (2 (1 - ρ²)))`. -/
noncomputable def bivariateGaussianDensity (n : ℕ) (ρ : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (2 * π) ^ (-(n : ℝ)) * (1 - ρ ^ 2) ^ (-(n : ℝ) / 2) *
    exp (-(vecNormSq x + vecNormSq y - 2 * ρ * vecDot x y) / (2 * (1 - ρ ^ 2)))

/-- Gaussian noise stability `Stab_ρ(A_1, A_2, A_3)` of a 3-partition of `ℝ^n`. -/
noncomputable def stabRho (n : ℕ) (ρ : ℝ) (A : Fin 3 → Set (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin 3, ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
    (A i).indicator (fun _ => (1 : ℝ)) p.1 * (A i).indicator (fun _ => (1 : ℝ)) p.2 *
      bivariateGaussianDensity n ρ p.1 p.2

/-- A balanced measurable 3-partition of `(ℝ^n, γ_n)`. -/
structure IsBalancedPartition (n : ℕ) (A : Fin 3 → Set (Fin n → ℝ)) : Prop where
  meas : ∀ i : Fin 3, MeasurableSet (A i)
  disjoint : Pairwise (Function.onFun Disjoint A)
  cover : (⋃ i : Fin 3, A i) = Set.univ
  balanced : ∀ i : Fin 3,
    ∫ x : Fin n → ℝ, (A i).indicator (fun _ => (1 : ℝ)) x * gaussianDensity n x = 1 / 3

/-- Voronoi cone cells of the centered regular simplex vertices
`z_0 = (1, 0)`, `z_1 = (-1/2, √3/2)`, `z_2 = (-1/2, -√3/2)` in `ℝ²`
(with canonical measure-zero boundary tie-breaking `0 < 1 < 2`). -/
def planarSimplexCell : Fin 3 → Set (ℝ × ℝ)
  | 0 => {p | -p.1 / 2 + sqrt 3 / 2 * p.2 ≤ p.1 ∧ -p.1 / 2 - sqrt 3 / 2 * p.2 ≤ p.1}
  | 1 => {p | p.1 < -p.1 / 2 + sqrt 3 / 2 * p.2 ∧
              -p.1 / 2 - sqrt 3 / 2 * p.2 ≤ -p.1 / 2 + sqrt 3 / 2 * p.2}
  | 2 => {p | p.1 < -p.1 / 2 - sqrt 3 / 2 * p.2 ∧
              -p.1 / 2 + sqrt 3 / 2 * p.2 < -p.1 / 2 - sqrt 3 / 2 * p.2}

/-- Cylindrical standard regular simplex 3-partition `(S_1, S_2, S_3)` of `ℝ^n` (`n ≥ 2`). -/
def standardSimplexPartition (n : ℕ) (hn : 2 ≤ n) : Fin 3 → Set (Fin n → ℝ) :=
  fun i => {x | (x ⟨0, by omega⟩, x ⟨1, by omega⟩) ∈ planarSimplexCell i}

/-! ### 2. Cited External Published Theorems (with Proved Non-Vacuity Witnesses) -/

/-- **Proposition 1 (Heilman–Tarter 2021, Theorem 1.9, *Forum Math. Sigma* 9, e65):**
Planar dimension reduction for balanced 3-partitions at correlation `ρ`. -/
def HeilmanTarterPlanarReduction (ρ : ℝ) : Prop :=
  (∀ A : Fin 3 → Set (Fin 2 → ℝ), IsBalancedPartition 2 A →
    stabRho 2 ρ A ≤ stabRho 2 ρ (standardSimplexPartition 2 (le_refl 2))) →
  ∀ (n : ℕ) (hn : 2 ≤ n) (A : Fin 3 → Set (Fin n → ℝ)), IsBalancedPartition n A →
    stabRho n ρ A ≤ stabRho n ρ (standardSimplexPartition n hn)

/-- **Circular Riesz Rearrangement on `S¹` (Baernstein–Taylor 1976, *Duke Math. J.* 43(2)):**
for every `a ≥ 0` and measurable subsets `E, F ⊆ (-π, π)` with normalized angular measures
`p, q ∈ [0, 1]`, `(2π)⁻² ∬_{E × F} exp(a cos(θ - φ)) dθ dφ ≤ L_{e^{ac}}(p, q)`. -/
def BaernsteinTaylorCircularRearrangement : Prop :=
  ∀ (a : ℝ), 0 ≤ a →
  ∀ (E F : Set ℝ), MeasurableSet E → MeasurableSet F → E ⊆ Ioo (-π) π → F ⊆ Ioo (-π) π →
    let p : ℝ := (∫ θ in Ioo (-π) π, E.indicator (fun _ => (1 : ℝ)) θ) / (2 * π)
    let q : ℝ := (∫ φ in Ioo (-π) π, F.indicator (fun _ => (1 : ℝ)) φ) / (2 * π)
    (1 / (2 * π)) * (1 / (2 * π)) *
      (∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
        E.indicator (fun _ => (1 : ℝ)) θ * F.indicator (fun _ => (1 : ℝ)) φ *
          exp (a * cos (θ - φ))) ≤
      arcIntegral (exponentialKernel a) p q

/-- Non-vacuity witness for `BaernsteinTaylorCircularRearrangement` at `a = 0` (exact equality). -/
theorem baernsteinTaylor_at_zero
    (E F : Set ℝ) (_hE : MeasurableSet E) (_hF : MeasurableSet F)
    (_hE_sub : E ⊆ Ioo (-π) π) (_hF_sub : F ⊆ Ioo (-π) π) :
    let p : ℝ := (∫ θ in Ioo (-π) π, E.indicator (fun _ => (1 : ℝ)) θ) / (2 * π)
    let q : ℝ := (∫ φ in Ioo (-π) π, F.indicator (fun _ => (1 : ℝ)) φ) / (2 * π)
    (1 / (2 * π)) * (1 / (2 * π)) *
      (∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
        E.indicator (fun _ => (1 : ℝ)) θ * F.indicator (fun _ => (1 : ℝ)) φ *
          exp (0 * cos (θ - φ))) =
      arcIntegral (exponentialKernel 0) p q := by
  intro p q
  have h1 : ∀ θ φ : ℝ, exp (0 * cos (θ - φ)) = 1 := fun _ _ => by simp
  simp_rw [h1, mul_one, integral_const_mul, integral_mul_const]
  unfold arcIntegral exponentialKernel
  simp only [zero_mul, exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hpi : (2 * π) ≠ 0 := by positivity
  dsimp only [p, q]
  field_simp [hpi]; ring

/-- Non-vacuity witness: at `ρ = 0`, `stabRho n 0 A = 1 / 3` for every balanced 3-partition. -/
theorem stabRho_zero_of_balanced {n : ℕ} {A : Fin 3 → Set (Fin n → ℝ)}
    (hA : IsBalancedPartition n A) :
    stabRho n 0 A = 1 / 3 := by
  unfold stabRho
  have hterm : ∀ i : Fin 3,
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        (A i).indicator (fun _ => (1 : ℝ)) p.1 * (A i).indicator (fun _ => (1 : ℝ)) p.2 *
          bivariateGaussianDensity n 0 p.1 p.2 = 1 / 9 := by
    intro i
    have hdens : ∀ x y : Fin n → ℝ,
        bivariateGaussianDensity n 0 x y = gaussianDensity n x * gaussianDensity n y := by
      intro x y
      unfold bivariateGaussianDensity gaussianDensity
      have h1 : (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
      rw [h1, one_rpow, mul_one, mul_one, mul_zero, zero_mul, sub_zero]
      have hpow : (2 * π) ^ (-(n : ℝ) / 2) * (2 * π) ^ (-(n : ℝ) / 2) = (2 * π) ^ (-(n : ℝ)) := by
        rw [← rpow_add (by positivity : (0 : ℝ) < 2 * π)]; congr 1; ring
      have hexp : exp (-vecNormSq x / 2) * exp (-vecNormSq y / 2) =
          exp (-(vecNormSq x + vecNormSq y) / 2) := by
        rw [← exp_add]; congr 1; ring
      calc (2 * π) ^ (-(n : ℝ)) * exp (-(vecNormSq x + vecNormSq y) / 2)
          = ((2 * π) ^ (-(n : ℝ) / 2) * (2 * π) ^ (-(n : ℝ) / 2)) *
              (exp (-vecNormSq x / 2) * exp (-vecNormSq y / 2)) := by rw [hpow, hexp]
        _ = (2 * π) ^ (-(n : ℝ) / 2) * exp (-vecNormSq x / 2) *
              ((2 * π) ^ (-(n : ℝ) / 2) * exp (-vecNormSq y / 2)) := by ring
    have hsplit : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (A i).indicator (fun _ => (1 : ℝ)) p.1 * (A i).indicator (fun _ => (1 : ℝ)) p.2 *
          bivariateGaussianDensity n 0 p.1 p.2) =
        fun p => ((A i).indicator (fun _ => (1 : ℝ)) p.1 * gaussianDensity n p.1) *
          ((A i).indicator (fun _ => (1 : ℝ)) p.2 * gaussianDensity n p.2) := by
      ext p; rw [hdens]; ring
    rw [hsplit, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul
        (f := fun x : Fin n → ℝ => (A i).indicator (fun _ => (1 : ℝ)) x * gaussianDensity n x)
        (g := fun y : Fin n → ℝ => (A i).indicator (fun _ => (1 : ℝ)) y * gaussianDensity n y),
      hA.balanced i]
    norm_num
  simp_rw [hterm, Fin.sum_univ_three]
  norm_num

/-! ### 3. 2D Polar Coordinates, Angular Fractions, and Balance Condition `(eq:balance)` -/

private lemma gaussianDensity_two_eq (u v : ℝ) :
    gaussianDensity 2 ![u, v] = (1 / (2 * π)) * exp (-(u ^ 2 + v ^ 2) / 2) := by
  unfold gaussianDensity vecNormSq
  simp only [Nat.cast_ofNat, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (-(2 : ℝ) / 2) = (-1 : ℝ) := by norm_num
  rw [h1, rpow_neg_one, one_div]

private lemma bivariateGaussianDensity_two_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (u₁ v₁ u₂ v₂ : ℝ) :
    bivariateGaussianDensity 2 ρ ![u₁, v₁] ![u₂, v₂] =
      (1 / ((2 * π) ^ 2 * (1 - ρ ^ 2))) *
        exp (-(u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2 - 2 * ρ * (u₁ * u₂ + v₁ * v₂)) /
          (2 * (1 - ρ ^ 2))) := by
  unfold bivariateGaussianDensity vecNormSq vecDot
  simp only [Nat.cast_ofNat, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1 : (-(2 : ℝ) / 2) = (-1 : ℝ) := by norm_num
  have h2 : (2 * π) ^ (-(2 : ℝ)) = ((2 * π) ^ 2)⁻¹ := by
    rw [rpow_neg (by positivity), rpow_two]
  rw [h1, rpow_neg_one, h2]
  have hne1 : (2 * π) ^ 2 ≠ 0 := by positivity
  have hne2 : 1 - ρ ^ 2 ≠ 0 := hd.ne'
  have hexp : -(u₁ ^ 2 + v₁ ^ 2 + (u₂ ^ 2 + v₂ ^ 2) - 2 * ρ * (u₁ * u₂ + v₁ * v₂)) / (2 * (1 - ρ ^ 2)) =
      -(u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2 - 2 * ρ * (u₁ * u₂ + v₁ * v₂)) / (2 * (1 - ρ ^ 2)) := by ring
  rw [hexp]; field_simp [hne1, hne2]

/-- Rescaled polar map `(x, θ) ↦ ![√(2d) x cos θ, √(2d) x sin θ]` for `d = 1 - ρ²`. -/
noncomputable def rescaledPolar (ρ : ℝ) (x θ : ℝ) : Fin 2 → ℝ :=
  ![sqrt (2 * (1 - ρ ^ 2)) * x * cos θ, sqrt (2 * (1 - ρ ^ 2)) * x * sin θ]

/-- Angular slice of a 2D cell `A` at rescaled radius `x` on `(-π, π)`. -/
def angularSlice (ρ : ℝ) (A : Set (Fin 2 → ℝ)) (x : ℝ) : Set ℝ :=
  {θ ∈ Ioo (-π) π | rescaledPolar ρ x θ ∈ A}

/-- Normalized angular fraction `p_A(x) = (2π)⁻¹ ∫_{-π}^{π} 1_A(√(2d) x (cos θ, sin θ)) dθ`. -/
noncomputable def angularFraction (ρ : ℝ) (A : Set (Fin 2 → ℝ)) (x : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in Ioo (-π) π, (A).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ)

lemma rescaledPolar_measurable (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ => rescaledPolar ρ p.1 p.2) := by
  unfold rescaledPolar
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact ((measurable_const.mul measurable_fst).mul (Real.continuous_cos.measurable.comp measurable_snd))
  · exact ((measurable_const.mul measurable_fst).mul (Real.continuous_sin.measurable.comp measurable_snd))

lemma angularSlice_measurable {ρ : ℝ} {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A) (x : ℝ) :
    MeasurableSet (angularSlice ρ A x) := by
  unfold angularSlice
  have hmeas : Measurable (fun θ : ℝ => rescaledPolar ρ x θ) := by
    refine Measurable.of_eval fun j => ?_
    unfold rescaledPolar
    fin_cases j
    · simp only [Matrix.cons_val_zero]; fun_prop
    · simp only [Matrix.cons_val_one]; fun_prop
  exact (measurableSet_Ioo (a := -π) (b := π)).inter (hmeas hA)

lemma angularSlice_indicator_eq (ρ : ℝ) (A : Set (Fin 2 → ℝ)) (x θ : ℝ)
    (hθ : θ ∈ Ioo (-π) π) :
    (angularSlice ρ A x).indicator (fun _ => (1 : ℝ)) θ =
      A.indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) := by
  by_cases h : rescaledPolar ρ x θ ∈ A
  · have hmem : θ ∈ angularSlice ρ A x := ⟨hθ, h⟩
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem h]
  · have hnot : θ ∉ angularSlice ρ A x := fun hmem => h hmem.2
    simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h]

lemma angularFraction_mem_Icc (ρ : ℝ) (A : Set (Fin 2 → ℝ)) (x : ℝ) :
    0 ≤ angularFraction ρ A x ∧ angularFraction ρ A x ≤ 1 := by
  unfold angularFraction
  have hnn : 0 ≤ ∫ θ in Ioo (-π) π, A.indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) :=
    setIntegral_nonneg measurableSet_Ioo fun θ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hle : ∫ θ in Ioo (-π) π, A.indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) ≤ 2 * π := by
    by_cases hint : IntegrableOn (fun θ => A.indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ)) (Ioo (-π) π) volume
    · have hdom : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      calc ∫ θ in Ioo (-π) π, A.indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ)
          ≤ ∫ _ in Ioo (-π) π, (1 : ℝ) :=
            setIntegral_mono_on hint hdom measurableSet_Ioo fun θ _ =>
              Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) _
        _ = 2 * π := by
            rw [setIntegral_const]; simp [Measure.real, Real.volume_Ioo]
            rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]; ring
    · rw [integral_undef hint]; positivity
  constructor
  · positivity
  · rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * π), mul_one]; exact hle

lemma angularFraction_mem_stdSimplex {ρ : ℝ} {A : Fin 3 → Set (Fin 2 → ℝ)}
    (hA : IsBalancedPartition 2 A) (x : ℝ) :
    (fun i => angularFraction ρ (A i) x) ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun i => (angularFraction_mem_Icc ρ (A i) x).1, ?_⟩
  unfold angularFraction
  rw [← Finset.mul_sum]
  have hint : ∀ i : Fin 3, IntegrableOn (fun θ => (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ))
      (Ioo (-π) π) volume := by
    intro i
    have hdom : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-π) π) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hdom.mono' ?_ ?_
    · have hmeas : Measurable (fun θ : ℝ => rescaledPolar ρ x θ) := by
        refine Measurable.of_eval fun j => ?_
        unfold rescaledPolar
        fin_cases j
        · simp only [Matrix.cons_val_zero]; fun_prop
        · simp only [Matrix.cons_val_one]; fun_prop
      exact ((measurable_const.indicator (hA.meas i)).comp hmeas).aestronglyMeasurable
    · filter_upwards with θ
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
      exact Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) _
  have hsum_int : ∑ i : Fin 3, ∫ θ in Ioo (-π) π, (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) =
      ∫ θ in Ioo (-π) π, ∑ i : Fin 3, (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) := by
    simp only [Fin.sum_univ_three]
    have h01 : IntegrableOn (fun θ => (A 0).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) +
        (A 1).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ)) (Ioo (-π) π) volume := (hint 0).add (hint 1)
    rw [← integral_add (hint 0) (hint 1), ← integral_add h01 (hint 2)]
  rw [hsum_int]
  have hpt : ∀ θ : ℝ, ∑ i : Fin 3, (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) = 1 := by
    intro θ
    have hcov : rescaledPolar ρ x θ ∈ ⋃ i : Fin 3, A i := by rw [hA.cover]; trivial
    rcases Set.mem_iUnion.mp hcov with ⟨i₀, hi₀⟩
    rw [Finset.sum_eq_single i₀]
    · exact Set.indicator_of_mem hi₀ _
    · intro j _ hj
      have hdisj : Disjoint (A j) (A i₀) := hA.disjoint hj
      exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hi₀) _
    · intro h; exact absurd (Finset.mem_univ i₀) h
  simp_rw [hpt]
  rw [setIntegral_const]; simp [Measure.real, Real.volume_Ioo]
  have hpi : 0 < π := pi_pos
  have h2pi : 2 * π ≠ 0 := by positivity
  rw [ENNReal.toReal_ofReal (by linarith)]
  field_simp [h2pi]; ring

lemma angularFraction_aestronglyMeasurable {ρ : ℝ} {A : Set (Fin 2 → ℝ)}
    (hA : MeasurableSet A) :
    AEStronglyMeasurable (angularFraction ρ A) (volume.restrict (Ioi (0 : ℝ))) := by
  unfold angularFraction
  have hmeas : Measurable (fun p : ℝ × ℝ => A.indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ p.1 p.2)) :=
    (measurable_const.indicator hA).comp (rescaledPolar_measurable ρ)
  have hint_prod : StronglyMeasurable (fun x : ℝ => ∫ θ in Ioo (-π) π,
      A.indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ)) :=
    hmeas.stronglyMeasurable.integral_prod_right'
  exact (hint_prod.const_mul (1 / (2 * π))).aestronglyMeasurable

private lemma setIntegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), g r = c * ∫ x in Ioi (0 : ℝ), g (c * x) := by
  have h := integral_comp_mul_left_Ioi g (0 : ℝ) hc
  rw [mul_zero, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- **2D Polar Change of Variables for Marginal Gaussian Measure:**
for any measurable `A ⊆ ℝ²` and `ρ ∈ (0, 1)`,
`∫ x : Fin 2 → ℝ, 1_A(x) γ₂(x) = (1 - ρ²) * ∫_0^∞ p_A(x) e^{ρ² x²} (2 x e^{-x²}) dx`. -/
theorem gaussian_polar_marginal {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A) :
    ∫ x : Fin 2 → ℝ, A.indicator (fun _ => (1 : ℝ)) x * gaussianDensity 2 x =
      (1 - ρ ^ 2) * ∫ x in Ioi (0 : ℝ),
        angularFraction ρ A x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) := by
  set d : ℝ := 1 - ρ ^ 2
  have hd : 0 < d := by dsimp only [d]; nlinarith
  set c : ℝ := sqrt (2 * d)
  have hc : 0 < c := sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = 2 * d := sq_sqrt (by positivity)
  have hvp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h2d : ∫ x : Fin 2 → ℝ, A.indicator (fun _ => (1 : ℝ)) x * gaussianDensity 2 x =
      ∫ p : ℝ × ℝ, A.indicator (fun _ => (1 : ℝ)) ![p.1, p.2] *
        ((1 / (2 * π)) * exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
    rw [← hvp.integral_comp' (g := fun x : Fin 2 → ℝ => A.indicator (fun _ => (1 : ℝ)) x * gaussianDensity 2 x)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    have hsymm : MeasurableEquiv.finTwoArrow.symm p = ![p.1, p.2] := by
      ext i; fin_cases i <;> rfl
    rw [hsymm, gaussianDensity_two_eq]
  rw [h2d, ← integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget]
  have htrig : ∀ r θ : ℝ, (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := fun r θ => by
    have := sin_sq_add_cos_sq θ; nlinarith
  have hpolar_simp : ∀ p : ℝ × ℝ,
      p.1 • (A.indicator (fun _ => (1 : ℝ)) ![(polarCoord.symm p).1, (polarCoord.symm p).2] *
        ((1 / (2 * π)) * exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2))) =
      (A.indicator (fun _ => (1 : ℝ)) ![p.1 * cos p.2, p.1 * sin p.2]) *
        ((1 / (2 * π)) * (p.1 * exp (-p.1 ^ 2 / 2))) := by
    intro p; simp only [polarCoord_symm_apply, smul_eq_mul, htrig]; ring
  simp_rw [hpolar_simp]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      A.indicator (fun _ => (1 : ℝ)) ![p.1 * cos p.2, p.1 * sin p.2] *
        ((1 / (2 * π)) * (p.1 * exp (-p.1 ^ 2 / 2))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
    have h1 : Integrable (fun r : ℝ => (1 / (2 * π)) * (r * exp (-(1 / 2 : ℝ) * r ^ 2)))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).integrableOn
    have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (-π) π)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hdom := h1.mul_prod h2
    refine hdom.mono' ?_ ?_
    · have hmeas_map : Measurable (fun p : ℝ × ℝ => (![p.1 * cos p.2, p.1 * sin p.2] : Fin 2 → ℝ)) := by
        refine Measurable.of_eval fun i => ?_
        fin_cases i
        · exact measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)
        · exact measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd)
      exact (((measurable_const.indicator hA).comp hmeas_map).mul
        (by fun_prop : Continuous fun p : ℝ × ℝ => (1 / (2 * π)) * (p.1 * exp (-p.1 ^ 2 / 2))).measurable).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
      have hr : 0 < p.1 := hp.1
      have hnn : 0 ≤ (1 / (2 * π)) * (p.1 * exp (-p.1 ^ 2 / 2)) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _),
        abs_of_nonneg hnn]
      have h1_le := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A) ![p.1 * cos p.2, p.1 * sin p.2]
      have hexp : exp (-p.1 ^ 2 / 2) = exp (-(1 / 2 : ℝ) * p.1 ^ 2) := by congr 1; ring
      rw [hexp, mul_one]
      exact (mul_le_mul_of_nonneg_right h1_le (by rw [← hexp]; exact hnn)).trans (by rw [one_mul])
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hint_prod]
  simp_rw [integral_mul_const]
  rw [setIntegral_Ioi_comp_mul_left hc, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  unfold angularFraction rescaledPolar
  have hexp : exp (-(c * x) ^ 2 / 2) = exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2) := by
    rw [mul_pow, hc2, ← exp_add]; congr 1; dsimp only [d]; ring
  have hmul : c * (c * x) = 2 * d * x := by
    rw [← mul_assoc]
    have h : c * c = c ^ 2 := by ring
    rw [h, hc2]
  rw [hexp]
  linear_combination
    ((∫ θ in Ioo (-π) π, A.indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ]) *
      (1 / (2 * π)) * (exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2))) * hmul

/-- **Exact Balance Condition `(eq:balance)`:**
for any balanced 3-partition `A` of `(ℝ², γ₂)` and `ρ ∈ (0, 1)`, each centered angular fraction
`f_i(x) = p_i(x) - 1/3` satisfies `∫_0^∞ f_i(x) e^{ρ² x²} (2 x e^{-x²}) dx = 0`. -/
theorem angularFraction_balance_orth {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {A : Fin 3 → Set (Fin 2 → ℝ)} (hA : IsBalancedPartition 2 A) (i : Fin 3) :
    ∫ x in Ioi (0 : ℝ), (angularFraction ρ (A i) x - 1 / 3) * exp (ρ ^ 2 * x ^ 2) *
      (2 * x * exp (-x ^ 2)) = 0 := by
  have hd : 0 < 1 - ρ ^ 2 := by nlinarith
  have hmarg := gaussian_polar_marginal hρ0 hρ1 (hA.meas i)
  rw [hA.balanced i] at hmarg
  have hpi_int : IntegrableOn (fun x => angularFraction ρ (A i) x * exp (ρ ^ 2 * x ^ 2) *
      (2 * x * exp (-x ^ 2))) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun x : ℝ => 2 * (x * exp (-(1 - ρ ^ 2) * x ^ 2))) (Ioi 0) volume :=
      ((integrable_mul_exp_neg_mul_sq hd).const_mul 2).integrableOn
    refine hdom.mono' ?_ ?_
    · exact (((angularFraction_aestronglyMeasurable (hA.meas i)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable).mul
        ((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp (continuous_id.pow 2).neg)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      have hp := angularFraction_mem_Icc ρ (A i) x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp.1 (exp_pos _).le) (by positivity))]
      have hexp : exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ ^ 2) * x ^ 2) := by
        rw [← exp_add]; congr 1; ring
      have h1 : angularFraction ρ (A i) x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) =
          angularFraction ρ (A i) x * (2 * (x * exp (-(1 - ρ ^ 2) * x ^ 2))) := by
        rw [← hexp]; ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hp.2 (by positivity)).trans (by rw [one_mul])
  have hc_int : IntegrableOn (fun x : ℝ => (1 / 3 : ℝ) * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)))
      (Ioi 0) volume := by
    have heq : (fun x : ℝ => (1 / 3 : ℝ) * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))) =
        fun x => (2 / 3 : ℝ) * (x * exp (-(1 - ρ ^ 2) * x ^ 2)) := by
      ext x
      have hexp : exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ ^ 2) * x ^ 2) := by
        rw [← exp_add]; congr 1; ring
      linear_combination (2 / 3 : ℝ) * x * hexp
    rw [heq]; exact ((integrable_mul_exp_neg_mul_sq hd).const_mul _).integrableOn
  have hc_val : ∫ x in Ioi (0 : ℝ), (1 / 3 : ℝ) * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) =
      1 / (3 * (1 - ρ ^ 2)) := by
    have heq : (fun x : ℝ => (1 / 3 : ℝ) * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))) =
        fun x => (2 / 3 : ℝ) * (x * exp (-(1 - ρ ^ 2) * x ^ 2)) := by
      ext x
      have hexp : exp (ρ ^ 2 * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ ^ 2) * x ^ 2) := by
        rw [← exp_add]; congr 1; ring
      linear_combination (2 / 3 : ℝ) * x * hexp
    rw [heq, integral_const_mul, integral_mul_exp_neg_mul_sq_Ioi hd]
    field_simp [hd.ne']
  have hsub : (fun x : ℝ => (angularFraction ρ (A i) x - 1 / 3) * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2))) =
      fun x => angularFraction ρ (A i) x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) -
        (1 / 3 : ℝ) * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) := by ext x; ring
  rw [hsub, integral_sub hpi_int hc_int, hc_val]
  have hval : ∫ x in Ioi (0 : ℝ), angularFraction ρ (A i) x * exp (ρ ^ 2 * x ^ 2) * (2 * x * exp (-x ^ 2)) =
      1 / (3 * (1 - ρ ^ 2)) := by
    have h1 := congr_arg (fun t => t / (1 - ρ ^ 2)) hmarg
    rw [mul_div_cancel_left₀ _ hd.ne'] at h1
    rw [← h1]; field_simp [hd.ne']
  linarith

/-! ### 4. 2D Polar Bivariate Stability and Exact Simplex Evaluation -/

set_option maxHeartbeats 800000 in
/-- **2D Polar Change of Variables for Bivariate Gaussian Noise Stability:** -/
theorem stabRho_two_polar {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {A : Fin 3 → Set (Fin 2 → ℝ)} (hA : ∀ i : Fin 3, MeasurableSet (A i)) :
    let dμ : ℝ → ℝ := fun x => 2 * x * exp (-x ^ 2)
    stabRho 2 ρ A = (1 - ρ ^ 2) * ∑ i : Fin 3,
      ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
            exp (2 * ρ * x * y * cos (θ - φ))) * dμ x * dμ y := by
  intro dμ
  set d : ℝ := 1 - ρ ^ 2
  have hd : 0 < d := by dsimp only [d]; nlinarith
  set c : ℝ := sqrt (2 * d)
  have hc : 0 < c := sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = 2 * d := sq_sqrt (by positivity)
  unfold stabRho
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hvp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hvp2 := hvp.prod hvp
  have h4d : ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      (A i).indicator (fun _ => (1 : ℝ)) p.1 * (A i).indicator (fun _ => (1 : ℝ)) p.2 *
        bivariateGaussianDensity 2 ρ p.1 p.2 =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
        (A i).indicator (fun _ => (1 : ℝ)) ![p.1.1, p.1.2] *
        (A i).indicator (fun _ => (1 : ℝ)) ![p.2.1, p.2.2] *
        bivariateGaussianDensity 2 ρ ![p.1.1, p.1.2] ![p.2.1, p.2.2] := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    let e2 := MeasurableEquiv.prodCongr
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
    have hvp2' : MeasurePreserving e2 (volume.prod volume) (volume.prod volume) := hvp2
    rw [← hvp2'.integral_comp' (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (A i).indicator (fun _ => (1 : ℝ)) p.1 * (A i).indicator (fun _ => (1 : ℝ)) p.2 *
        bivariateGaussianDensity 2 ρ p.1 p.2)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have h1 : MeasurableEquiv.finTwoArrow.symm p.1 = ![p.1.1, p.1.2] := by ext j; fin_cases j <;> rfl
    have h2 : MeasurableEquiv.finTwoArrow.symm p.2 = ![p.2.1, p.2.2] := by ext j; fin_cases j <;> rfl
    change (A i).indicator (fun _ => (1 : ℝ)) (MeasurableEquiv.finTwoArrow.symm p.1) *
        (A i).indicator (fun _ => (1 : ℝ)) (MeasurableEquiv.finTwoArrow.symm p.2) *
        bivariateGaussianDensity 2 ρ (MeasurableEquiv.finTwoArrow.symm p.1) (MeasurableEquiv.finTwoArrow.symm p.2) = _
    rw [h1, h2]
  rw [h4d]
  have hint_4d : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (A i).indicator (fun _ => (1 : ℝ)) ![p.1.1, p.1.2] *
      (A i).indicator (fun _ => (1 : ℝ)) ![p.2.1, p.2.2] *
      bivariateGaussianDensity 2 ρ ![p.1.1, p.1.2] ![p.2.1, p.2.2]) volume := by
    have h1mρ : 0 < (1 - ρ) / (2 * d) := by positivity
    have h1d : Integrable (fun u : ℝ => exp (-((1 - ρ) / (2 * d)) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq h1mρ
    have h2d_dom : Integrable (fun X : ℝ × ℝ =>
        exp (-((1 - ρ) / (2 * d)) * X.1 ^ 2) * exp (-((1 - ρ) / (2 * d)) * X.2 ^ 2)) volume := by
      rw [Measure.volume_eq_prod]; exact h1d.mul_prod h1d
    have h4d_dom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (1 / ((2 * π) ^ 2 * d)) *
          ((exp (-((1 - ρ) / (2 * d)) * p.1.1 ^ 2) * exp (-((1 - ρ) / (2 * d)) * p.1.2 ^ 2)) *
           (exp (-((1 - ρ) / (2 * d)) * p.2.1 ^ 2) * exp (-((1 - ρ) / (2 * d)) * p.2.2 ^ 2)))) volume := by
      rw [Measure.volume_eq_prod]; exact (h2d_dom.mul_prod h2d_dom).const_mul _
    refine h4d_dom.mono' ?_ ?_
    · have hm1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (![p.1.1, p.1.2] : Fin 2 → ℝ)) := by
        refine Measurable.of_eval fun j => ?_; fin_cases j <;> fun_prop
      have hm2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (![p.2.1, p.2.2] : Fin 2 → ℝ)) := by
        refine Measurable.of_eval fun j => ?_; fin_cases j <;> fun_prop
      have hmd : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          bivariateGaussianDensity 2 ρ ![p.1.1, p.1.2] ![p.2.1, p.2.2]) := by
        simp_rw [bivariateGaussianDensity_two_eq hρ0 hρ1]; fun_prop
      exact ((((measurable_const.indicator (hA i)).comp hm1).mul
        ((measurable_const.indicator (hA i)).comp hm2)).mul hmd.measurable).aestronglyMeasurable
    · filter_upwards with p
      rw [bivariateGaussianDensity_two_eq hρ0 hρ1]
      have hnn : 0 ≤ (1 / ((2 * π) ^ 2 * d)) *
          exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 2 * ρ * (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / (2 * d)) := by
        positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _),
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _),
        abs_of_nonneg hnn]
      have hi1 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) ![p.1.1, p.1.2]
      have hi2 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) ![p.2.1, p.2.2]
      have hprod_le : (A i).indicator (fun _ => (1 : ℝ)) ![p.1.1, p.1.2] *
          (A i).indicator (fun _ => (1 : ℝ)) ![p.2.1, p.2.2] ≤ 1 := by
        have := mul_le_mul hi1 hi2 (Set.indicator_nonneg (fun _ _ => zero_le_one) _) zero_le_one; linarith
      have hquad : -(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 2 * ρ * (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / (2 * d) ≤
          -((1 - ρ) / (2 * d)) * p.1.1 ^ 2 + -((1 - ρ) / (2 * d)) * p.1.2 ^ 2 +
          (-((1 - ρ) / (2 * d)) * p.2.1 ^ 2 + -((1 - ρ) / (2 * d)) * p.2.2 ^ 2) := by
        have hnum : 2 * ρ * (p.1.1 * p.2.1 + p.1.2 * p.2.2) ≤
            ρ * (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
          nlinarith [sq_nonneg (p.1.1 - p.2.1), sq_nonneg (p.1.2 - p.2.2)]
        have h2d_pos : 0 < 2 * d := by positivity
        rw [div_le_iff₀ h2d_pos]
        have hrhs : (-((1 - ρ) / (2 * d)) * p.1.1 ^ 2 + -((1 - ρ) / (2 * d)) * p.1.2 ^ 2 +
            (-((1 - ρ) / (2 * d)) * p.2.1 ^ 2 + -((1 - ρ) / (2 * d)) * p.2.2 ^ 2)) * (2 * d) =
            -(1 - ρ) * (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
          field_simp [h2d_pos.ne']; ring
        rw [hrhs]; nlinarith
      have hexp_le : exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 2 * ρ * (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / (2 * d)) ≤
          (exp (-((1 - ρ) / (2 * d)) * p.1.1 ^ 2) * exp (-((1 - ρ) / (2 * d)) * p.1.2 ^ 2)) *
          (exp (-((1 - ρ) / (2 * d)) * p.2.1 ^ 2) * exp (-((1 - ρ) / (2 * d)) * p.2.2 ^ 2)) := by
        rw [← exp_add, ← exp_add, ← exp_add]; exact exp_le_exp.mpr hquad
      calc (A i).indicator (fun _ => (1 : ℝ)) ![p.1.1, p.1.2] *
            (A i).indicator (fun _ => (1 : ℝ)) ![p.2.1, p.2.2] *
            ((1 / ((2 * π) ^ 2 * d)) *
              exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 2 * ρ * (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / (2 * d)))
          ≤ 1 * ((1 / ((2 * π) ^ 2 * d)) *
              exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 2 * ρ * (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / (2 * d))) :=
            mul_le_mul_of_nonneg_right hprod_le hnn
        _ ≤ (1 / ((2 * π) ^ 2 * d)) *
              ((exp (-((1 - ρ) / (2 * d)) * p.1.1 ^ 2) * exp (-((1 - ρ) / (2 * d)) * p.1.2 ^ 2)) *
               (exp (-((1 - ρ) / (2 * d)) * p.2.1 ^ 2) * exp (-((1 - ρ) / (2 * d)) * p.2.2 ^ 2))) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner_polar : ∀ X : ℝ × ℝ,
      ∫ Y : ℝ × ℝ, (A i).indicator (fun _ => (1 : ℝ)) ![X.1, X.2] *
        (A i).indicator (fun _ => (1 : ℝ)) ![Y.1, Y.2] *
        bivariateGaussianDensity 2 ρ ![X.1, X.2] ![Y.1, Y.2] =
      ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![X.1, X.2] *
          (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
          bivariateGaussianDensity 2 ρ ![X.1, X.2] ![q.1 * cos q.2, q.1 * sin q.2]) := fun X => by
    rw [← integral_comp_polarCoord_symm]; rfl
  simp_rw [hinner_polar]
  rw [← integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget]
  have hpolar_dens : ∀ r₁ θ r₂ φ : ℝ,
      bivariateGaussianDensity 2 ρ ![r₁ * cos θ, r₁ * sin θ] ![r₂ * cos φ, r₂ * sin φ] =
        (1 / ((2 * π) ^ 2 * d)) *
          exp (-(r₁ ^ 2 + r₂ ^ 2 - 2 * ρ * r₁ * r₂ * cos (θ - φ)) / (2 * d)) := fun r₁ θ r₂ φ => by
    rw [bivariateGaussianDensity_two_eq hρ0 hρ1]
    have h1 : (r₁ * cos θ) ^ 2 + (r₁ * sin θ) ^ 2 = r₁ ^ 2 := by nlinarith [sin_sq_add_cos_sq θ]
    have h2 : (r₂ * cos φ) ^ 2 + (r₂ * sin φ) ^ 2 = r₂ ^ 2 := by nlinarith [sin_sq_add_cos_sq φ]
    have h3 : r₁ * cos θ * (r₂ * cos φ) + r₁ * sin θ * (r₂ * sin φ) = r₁ * r₂ * cos (θ - φ) := by
      rw [cos_sub]; ring
    congr 2; congr 1
    linear_combination -h1 - h2 + 2 * ρ * h3
  set μr : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  set μθ : Measure ℝ := volume.restrict (Ioo (-π) π)
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq =>
    (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1.1 pq.1.2) *
    (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2.1 pq.2.2) *
    exp (2 * ρ * pq.1.1 * pq.2.1 * cos (pq.1.2 - pq.2.2)) *
    ((1 / (2 * π)) * (1 / (2 * π)) * dμ pq.1.1 * dμ pq.2.1)
  have hint_F : Integrable F ((μr.prod μθ).prod (μr.prod μθ)) := by
    have h1mρ : 0 < 1 - ρ := by linarith
    have hr_int : Integrable (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) μr := by
      have heq : (fun x : ℝ => exp (ρ * x ^ 2) * dμ x) = fun x => 2 * (x * exp (-(1 - ρ) * x ^ 2)) := by
        ext x; dsimp only [dμ]
        have : exp (ρ * x ^ 2) * exp (-x ^ 2) = exp (-(1 - ρ) * x ^ 2) := by rw [← exp_add]; congr 1; ring
        linear_combination 2 * x * this
      rw [heq]; exact ((integrable_mul_exp_neg_mul_sq h1mρ).const_mul 2).integrableOn
    have hθ_int : Integrable (fun _ : ℝ => (1 / (2 * π))) μθ :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hdom2 : Integrable (fun p : ℝ × ℝ => (exp (ρ * p.1 ^ 2) * dμ p.1) * (1 / (2 * π))) (μr.prod μθ) :=
      hr_int.mul_prod hθ_int
    have hdom4 := hdom2.mul_prod hdom2
    refine hdom4.mono' ?_ ?_
    · have hm1 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => rescaledPolar ρ pq.1.1 pq.1.2) :=
        (rescaledPolar_measurable ρ).comp measurable_fst
      have hm2 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => rescaledPolar ρ pq.2.1 pq.2.2) :=
        (rescaledPolar_measurable ρ).comp measurable_snd
      have hmc1 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
          exp (2 * ρ * pq.1.1 * pq.2.1 * cos (pq.1.2 - pq.2.2))) := by fun_prop
      have hmc2 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
          (1 / (2 * π)) * (1 / (2 * π)) * dμ pq.1.1 * dμ pq.2.1) := by dsimp only [dμ]; fun_prop
      exact (((((measurable_const.indicator (hA i)).comp hm1).mul
        ((measurable_const.indicator (hA i)).comp hm2)).mul hmc1.measurable).mul hmc2.measurable).aestronglyMeasurable
    · have hae : ∀ᵐ pq : (ℝ × ℝ) × (ℝ × ℝ) ∂((μr.prod μθ).prod (μr.prod μθ)),
          (pq.1.1 ∈ Ioi (0 : ℝ) ∧ pq.1.2 ∈ Ioo (-π) π) ∧
          (pq.2.1 ∈ Ioi (0 : ℝ) ∧ pq.2.2 ∈ Ioo (-π) π) := by
        dsimp only [μr, μθ]
        rw [Measure.prod_restrict, Measure.prod_restrict]
        exact ae_restrict_mem ((measurableSet_Ioi.prod measurableSet_Ioo).prod
          (measurableSet_Ioi.prod measurableSet_Ioo))
      filter_upwards [hae] with pq hpq
      have hx : 0 < pq.1.1 := hpq.1.1; have hy : 0 < pq.2.1 := hpq.2.1
      have hd1 : 0 ≤ dμ pq.1.1 := by dsimp only [dμ]; positivity
      have hd2 : 0 ≤ dμ pq.2.1 := by dsimp only [dμ]; positivity
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (exp_pos _).le) (by positivity))]
      have hi1 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) (rescaledPolar ρ pq.1.1 pq.1.2)
      have hi2 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) (rescaledPolar ρ pq.2.1 pq.2.2)
      have hprod_le : (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.1.1 pq.1.2) *
          (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ pq.2.1 pq.2.2) ≤ 1 := by
        have := mul_le_mul hi1 hi2 (Set.indicator_nonneg (fun _ _ => zero_le_one) _) zero_le_one; linarith
      have hcos : 2 * ρ * pq.1.1 * pq.2.1 * cos (pq.1.2 - pq.2.2) ≤ ρ * pq.1.1 ^ 2 + ρ * pq.2.1 ^ 2 := by
        have hc1 : cos (pq.1.2 - pq.2.2) ≤ 1 := cos_le_one _
        have h1 : 2 * ρ * pq.1.1 * pq.2.1 * cos (pq.1.2 - pq.2.2) ≤ 2 * ρ * pq.1.1 * pq.2.1 := by
          nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ρ) hx.le) hy.le]
        nlinarith [sq_nonneg (pq.1.1 - pq.2.1)]
      have hexp : exp (2 * ρ * pq.1.1 * pq.2.1 * cos (pq.1.2 - pq.2.2)) ≤
          exp (ρ * pq.1.1 ^ 2) * exp (ρ * pq.2.1 ^ 2) := by
        rw [← exp_add]; exact exp_le_exp.mpr hcos
      have h1 := mul_le_mul hprod_le hexp (exp_pos _).le zero_le_one
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 / (2 * π)) * (1 / (2 * π)) * dμ pq.1.1 * dμ pq.2.1)
      linarith
  have hstep_rescaled :
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 •
        ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![(polarCoord.symm p).1, (polarCoord.symm p).2] *
            (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
            bivariateGaussianDensity 2 ρ ![(polarCoord.symm p).1, (polarCoord.symm p).2]
              ![q.1 * cos q.2, q.1 * sin q.2]) =
      d * ∫ pq, F pq ∂((μr.prod μθ).prod (μr.prod μθ)) := by
    rw [MeasureTheory.integral_prod _ hint_F, ← integral_const_mul]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hint_outer_F : Integrable (fun p : ℝ × ℝ => d * ∫ q, F (p, q) ∂(μr.prod μθ)) (μr.prod μθ) :=
      (hint_F.integral_prod_left).const_mul d
    rw [MeasureTheory.integral_prod _ hint_outer_F]
    have hinner_eq : ∀ x θ : ℝ, 0 < x →
        c * ((c * x) • ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ] *
            (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
            bivariateGaussianDensity 2 ρ ![c * x * cos θ, c * x * sin θ]
              ![q.1 * cos q.2, q.1 * sin q.2])) =
        d * ∫ q, F ((x, θ), q) ∂(μr.prod μθ) := by
      intro x θ hx
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hF_x_int : Integrable (fun q : ℝ × ℝ => F ((x, θ), q)) (μr.prod μθ) := by
        have h1mρ : 0 < 1 - ρ := by linarith
        have hr_int : Integrable (fun y : ℝ => exp (ρ * y ^ 2) * dμ y) μr := by
          have heq : (fun y : ℝ => exp (ρ * y ^ 2) * dμ y) = fun y => 2 * (y * exp (-(1 - ρ) * y ^ 2)) := by
            ext y; dsimp only [dμ]
            have : exp (ρ * y ^ 2) * exp (-y ^ 2) = exp (-(1 - ρ) * y ^ 2) := by rw [← exp_add]; congr 1; ring
            linear_combination 2 * y * this
          rw [heq]; exact ((integrable_mul_exp_neg_mul_sq h1mρ).const_mul 2).integrableOn
        have hθ_int : Integrable (fun _ : ℝ => (1 : ℝ)) μθ := integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have hdom := (hr_int.mul_prod hθ_int).const_mul ((1 / (2 * π)) * (1 / (2 * π)) * exp (ρ * x ^ 2) * dμ x)
        refine hdom.mono' ?_ ?_
        · dsimp only [F]
          have hm2 : Measurable (fun q : ℝ × ℝ => rescaledPolar ρ q.1 q.2) := rescaledPolar_measurable ρ
          have hmc1 : Continuous (fun q : ℝ × ℝ => exp (2 * ρ * x * q.1 * cos (θ - q.2))) := by fun_prop
          have hmc2 : Continuous (fun q : ℝ × ℝ => (1 / (2 * π)) * (1 / (2 * π)) * dμ x * dμ q.1) := by
            dsimp only [dμ]; fun_prop
          exact ((((measurable_const.mul ((measurable_const.indicator (hA i)).comp hm2)).mul hmc1.measurable).mul
            hmc2.measurable)).aestronglyMeasurable
        · rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
          have hy : 0 < q.1 := hq.1
          have hd1 : 0 ≤ dμ x := by dsimp only [dμ]; positivity
          have hd2 : 0 ≤ dμ q.1 := by dsimp only [dμ]; positivity
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (exp_pos _).le) (by positivity))]
          have hi1 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) (rescaledPolar ρ x θ)
          have hi2 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) (rescaledPolar ρ q.1 q.2)
          have hprod_le : (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
              (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ q.1 q.2) ≤ 1 := by
            have := mul_le_mul hi1 hi2 (Set.indicator_nonneg (fun _ _ => zero_le_one) _) zero_le_one; linarith
          have hcos : 2 * ρ * x * q.1 * cos (θ - q.2) ≤ ρ * x ^ 2 + ρ * q.1 ^ 2 := by
            have hc1 : cos (θ - q.2) ≤ 1 := cos_le_one _
            have h1 : 2 * ρ * x * q.1 * cos (θ - q.2) ≤ 2 * ρ * x * q.1 := by
              nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ρ) hx.le) hy.le]
            nlinarith [sq_nonneg (x - q.1)]
          have hexp : exp (2 * ρ * x * q.1 * cos (θ - q.2)) ≤ exp (ρ * x ^ 2) * exp (ρ * q.1 ^ 2) := by
            rw [← exp_add]; exact exp_le_exp.mpr hcos
          have h1 := mul_le_mul hprod_le hexp (exp_pos _).le zero_le_one
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 / (2 * π)) * (1 / (2 * π)) * dμ x * dμ q.1)
          linarith
      have hint_q_lhs : Integrable (fun q : ℝ × ℝ =>
          q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ] *
            (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
            bivariateGaussianDensity 2 ρ ![c * x * cos θ, c * x * sin θ]
              ![q.1 * cos q.2, q.1 * sin q.2])) (μr.prod μθ) := by
        have h1mρ : 0 < (1 - ρ) / (2 * d) := by positivity
        have hr_int : Integrable (fun r : ℝ => r * exp (-((1 - ρ) / (2 * d)) * r ^ 2)) μr :=
          (integrable_mul_exp_neg_mul_sq h1mρ).integrableOn
        have hθ_int : Integrable (fun _ : ℝ => (1 : ℝ)) μθ := integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have hdom := (hr_int.mul_prod hθ_int).const_mul ((1 / ((2 * π) ^ 2 * d)) * exp (-((1 - ρ) / (2 * d)) * (c * x) ^ 2))
        refine hdom.mono' ?_ ?_
        · have hm2 : Measurable (fun q : ℝ × ℝ => (![q.1 * cos q.2, q.1 * sin q.2] : Fin 2 → ℝ)) := by
            refine Measurable.of_eval fun j => ?_
            fin_cases j
            · exact measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)
            · exact measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd)
          have hmc : Continuous (fun q : ℝ × ℝ =>
              bivariateGaussianDensity 2 ρ ![c * x * cos θ, c * x * sin θ] ![q.1 * cos q.2, q.1 * sin q.2]) := by
            simp_rw [hpolar_dens]; fun_prop
          exact (measurable_fst.mul ((measurable_const.mul ((measurable_const.indicator (hA i)).comp hm2)).mul hmc.measurable)).aestronglyMeasurable
        · rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
          have hr2 : 0 < q.1 := hq.1
          rw [hpolar_dens]
          have hnn : 0 ≤ q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ] *
              (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
              ((1 / ((2 * π) ^ 2 * d)) * exp (-((c * x) ^ 2 + q.1 ^ 2 - 2 * ρ * (c * x) * q.1 * cos (θ - q.2)) / (2 * d)))) :=
            mul_nonneg hr2.le (mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (by positivity))
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          have hi1 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) ![c * x * cos θ, c * x * sin θ]
          have hi2 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) ![q.1 * cos q.2, q.1 * sin q.2]
          have hprod_le : (A i).indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ] *
              (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] ≤ 1 := by
            have := mul_le_mul hi1 hi2 (Set.indicator_nonneg (fun _ _ => zero_le_one) _) zero_le_one; linarith
          have hcos : 2 * ρ * (c * x) * q.1 * cos (θ - q.2) ≤ ρ * ((c * x) ^ 2 + q.1 ^ 2) := by
            have hc1 : cos (θ - q.2) ≤ 1 := cos_le_one _
            have h1 : 2 * ρ * (c * x) * q.1 * cos (θ - q.2) ≤ 2 * ρ * (c * x) * q.1 := by
              nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ρ) (mul_nonneg hc.le hx.le)) hr2.le]
            nlinarith [sq_nonneg (c * x - q.1)]
          have hexp : exp (-((c * x) ^ 2 + q.1 ^ 2 - 2 * ρ * (c * x) * q.1 * cos (θ - q.2)) / (2 * d)) ≤
              exp (-((1 - ρ) / (2 * d)) * (c * x) ^ 2) * exp (-((1 - ρ) / (2 * d)) * q.1 ^ 2) := by
            rw [← exp_add]; apply exp_le_exp.mpr
            have h2d_pos : 0 < 2 * d := by positivity
            rw [div_le_iff₀ h2d_pos]
            have hrhs : (-((1 - ρ) / (2 * d)) * (c * x) ^ 2 + -((1 - ρ) / (2 * d)) * q.1 ^ 2) * (2 * d) =
                -(1 - ρ) * ((c * x) ^ 2 + q.1 ^ 2) := by field_simp [h2d_pos.ne']; ring
            rw [hrhs]; linarith
          have h1 := mul_le_mul_of_nonneg_right hprod_le (by positivity : 0 ≤ (1 / ((2 * π) ^ 2 * d)) *
            exp (-((c * x) ^ 2 + q.1 ^ 2 - 2 * ρ * (c * x) * q.1 * cos (θ - q.2)) / (2 * d)))
          have h2 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 / ((2 * π) ^ 2 * d))
          have h12 := (h1.trans_eq (one_mul _)).trans h2
          have h3 := mul_le_mul_of_nonneg_left h12 hr2.le
          exact h3.trans_eq (by ring)
      rw [MeasureTheory.integral_prod _ hint_q_lhs, MeasureTheory.integral_prod _ hF_x_int]
      rw [setIntegral_Ioi_comp_mul_left hc, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      dsimp only
      dsimp only [F, dμ, rescaledPolar]
      rw [hpolar_dens]
      have hexp : exp (-((c * x) ^ 2 + (c * y) ^ 2 - 2 * ρ * (c * x) * (c * y) * cos (θ - φ)) / (2 * d)) =
          exp (2 * ρ * x * y * cos (θ - φ)) * exp (-x ^ 2) * exp (-y ^ 2) := by
        rw [← exp_add, ← exp_add]; congr 1
        have h2d_ne : 2 * d ≠ 0 := by positivity
        have h1 : (c * x) ^ 2 = 2 * d * x ^ 2 := by rw [mul_pow, hc2]
        have h2 : (c * y) ^ 2 = 2 * d * y ^ 2 := by rw [mul_pow, hc2]
        have h3 : 2 * ρ * (c * x) * (c * y) = 2 * ρ * (2 * d * (x * y)) := by
          have : 2 * ρ * (c * x) * (c * y) = 2 * ρ * (c ^ 2 * (x * y)) := by ring
          rw [this, hc2]
        rw [h1, h2, h3]; field_simp [h2d_ne]; ring
      rw [hexp]
      have hc4 : c ^ 4 = 4 * d ^ 2 := by
        have : c ^ 4 = (c ^ 2) ^ 2 := by ring
        rw [this, hc2]; ring
      have h2pi_ne : (2 * π) ≠ 0 := by positivity
      have hd_ne : d ≠ 0 := hd.ne'
      set K : ℝ := (A i).indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ] *
        (A i).indicator (fun _ => (1 : ℝ)) ![c * y * cos φ, c * y * sin φ] *
        exp (2 * ρ * x * y * cos (θ - φ)) * exp (-x ^ 2) * exp (-y ^ 2)
      have hL : c * ((c * x) * (c * (c * y * ((A i).indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ] *
          (A i).indicator (fun _ => (1 : ℝ)) ![c * y * cos φ, c * y * sin φ] *
          (1 / ((2 * π) ^ 2 * d) * (exp (2 * ρ * x * y * cos (θ - φ)) * exp (-x ^ 2) * exp (-y ^ 2))))))) =
          (c ^ 4 / ((2 * π) ^ 2 * d)) * (x * y * K) := by dsimp only [K]; ring
      have hR : d * ((A i).indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ] *
          (A i).indicator (fun _ => (1 : ℝ)) ![c * y * cos φ, c * y * sin φ] *
          exp (2 * ρ * x * y * cos (θ - φ)) *
          (1 / (2 * π) * (1 / (2 * π)) * (2 * x * exp (-x ^ 2)) * (2 * y * exp (-y ^ 2)))) =
          (4 * d / (2 * π) ^ 2) * (x * y * K) := by dsimp only [K]; ring
      change c * ((c * x) * (c * (c * y * ((A i).indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ] *
          (A i).indicator (fun _ => (1 : ℝ)) ![c * y * cos φ, c * y * sin φ] *
          (1 / ((2 * π) ^ 2 * d) * (exp (2 * ρ * x * y * cos (θ - φ)) * exp (-x ^ 2) * exp (-y ^ 2))))))) =
        d * ((A i).indicator (fun _ => (1 : ℝ)) ![c * x * cos θ, c * x * sin θ] *
          (A i).indicator (fun _ => (1 : ℝ)) ![c * y * cos φ, c * y * sin φ] *
          exp (2 * ρ * x * y * cos (θ - φ)) *
          (1 / (2 * π) * (1 / (2 * π)) * (2 * x * exp (-x ^ 2)) * (2 * y * exp (-y ^ 2))))
      rw [hL, hR, hc4]
      congr 1; field_simp [h2pi_ne, hd_ne]
    have hint_lhs_outer : Integrable (fun p : ℝ × ℝ => p.1 •
        ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![(polarCoord.symm p).1, (polarCoord.symm p).2] *
            (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
            bivariateGaussianDensity 2 ρ ![(polarCoord.symm p).1, (polarCoord.symm p).2]
              ![q.1 * cos q.2, q.1 * sin q.2])) (μr.prod μθ) := by
      have h1mρ : 0 < (1 - ρ) / (2 * d) := by positivity
      have hr_int : Integrable (fun r : ℝ => r * exp (-((1 - ρ) / (2 * d)) * r ^ 2)) μr :=
        (integrable_mul_exp_neg_mul_sq h1mρ).integrableOn
      have hθ_int : Integrable (fun _ : ℝ => (1 : ℝ)) μθ := integrableOn_const (hs := measure_Ioo_lt_top.ne)
      set C_y : ℝ := ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, q.1 * ((1 / ((2 * π) ^ 2 * d)) * exp (-((1 - ρ) / (2 * d)) * q.1 ^ 2))
      have hdom := (hr_int.mul_prod hθ_int).const_mul C_y
      refine hdom.mono' ?_ ?_
      · have hjoint_meas : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
            pq.2.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![(polarCoord.symm pq.1).1, (polarCoord.symm pq.1).2] *
              (A i).indicator (fun _ => (1 : ℝ)) ![pq.2.1 * cos pq.2.2, pq.2.1 * sin pq.2.2] *
              bivariateGaussianDensity 2 ρ ![(polarCoord.symm pq.1).1, (polarCoord.symm pq.1).2]
                ![pq.2.1 * cos pq.2.2, pq.2.1 * sin pq.2.2])) := by
          have hm1 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
              (![(polarCoord.symm pq.1).1, (polarCoord.symm pq.1).2] : Fin 2 → ℝ)) := by
            refine Measurable.of_eval fun j => ?_
            simp only [polarCoord_symm_apply]
            fin_cases j
            · exact measurable_fst.fst.mul (Real.continuous_cos.measurable.comp measurable_fst.snd)
            · exact measurable_fst.fst.mul (Real.continuous_sin.measurable.comp measurable_fst.snd)
          have hm2 : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
              (![pq.2.1 * cos pq.2.2, pq.2.1 * sin pq.2.2] : Fin 2 → ℝ)) := by
            refine Measurable.of_eval fun j => ?_
            fin_cases j
            · exact measurable_snd.fst.mul (Real.continuous_cos.measurable.comp measurable_snd.snd)
            · exact measurable_snd.fst.mul (Real.continuous_sin.measurable.comp measurable_snd.snd)
          have hmc : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
              bivariateGaussianDensity 2 ρ ![(polarCoord.symm pq.1).1, (polarCoord.symm pq.1).2]
                ![pq.2.1 * cos pq.2.2, pq.2.1 * sin pq.2.2]) := by
            simp only [polarCoord_symm_apply]; simp_rw [hpolar_dens]; fun_prop
          exact (measurable_snd.fst.mul ((((measurable_const.indicator (hA i)).comp hm1).mul
            ((measurable_const.indicator (hA i)).comp hm2)).mul hmc.measurable))
        exact (measurable_fst.stronglyMeasurable.smul hjoint_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
        have hr1 : 0 < p.1 := hp.1
        simp only [polarCoord_symm_apply, smul_eq_mul]
        have hnn_int : 0 ≤ ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
            q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![p.1 * cos p.2, p.1 * sin p.2] *
              (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
              bivariateGaussianDensity 2 ρ ![p.1 * cos p.2, p.1 * sin p.2] ![q.1 * cos q.2, q.1 * sin q.2]) := by
          apply setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioo)
          intro q hq; have hr2 : 0 < q.1 := hq.1; rw [hpolar_dens]
          exact mul_nonneg hr2.le (mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (by positivity))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr1.le hnn_int)]
        have hdom_q : IntegrableOn (fun q : ℝ × ℝ =>
            q.1 * ((1 / ((2 * π) ^ 2 * d)) * exp (-((1 - ρ) / (2 * d)) * q.1 ^ 2)))
            (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          have h1 := (hr_int.const_mul (1 / ((2 * π) ^ 2 * d))).mul_prod hθ_int
          refine h1.congr (Eventually.of_forall fun q => by ring)
        have hdom_q_p := hdom_q.const_mul (exp (-((1 - ρ) / (2 * d)) * p.1 ^ 2))
        have hint_q_p : IntegrableOn (fun q : ℝ × ℝ =>
            q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![p.1 * cos p.2, p.1 * sin p.2] *
              (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
              bivariateGaussianDensity 2 ρ ![p.1 * cos p.2, p.1 * sin p.2] ![q.1 * cos q.2, q.1 * sin q.2]))
            (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
          refine hdom_q_p.mono' ?_ ?_
          · have hm2 : Measurable (fun q : ℝ × ℝ => (![q.1 * cos q.2, q.1 * sin q.2] : Fin 2 → ℝ)) := by
              refine Measurable.of_eval fun j => ?_
              fin_cases j
              · exact measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)
              · exact measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd)
            have hmc : Continuous (fun q : ℝ × ℝ =>
                bivariateGaussianDensity 2 ρ ![p.1 * cos p.2, p.1 * sin p.2] ![q.1 * cos q.2, q.1 * sin q.2]) := by
              simp_rw [hpolar_dens]; fun_prop
            exact (measurable_fst.mul ((measurable_const.mul ((measurable_const.indicator (hA i)).comp hm2)).mul hmc.measurable)).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
            have hr2 : 0 < q.1 := hq.1
            rw [hpolar_dens, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr2.le (mul_nonneg
              (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
                (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (by positivity)))]
            have hi1 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) ![p.1 * cos p.2, p.1 * sin p.2]
            have hi2 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) ![q.1 * cos q.2, q.1 * sin q.2]
            have hprod_le : (A i).indicator (fun _ => (1 : ℝ)) ![p.1 * cos p.2, p.1 * sin p.2] *
                (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] ≤ 1 := by
              have := mul_le_mul hi1 hi2 (Set.indicator_nonneg (fun _ _ => zero_le_one) _) zero_le_one; linarith
            have hcos : 2 * ρ * p.1 * q.1 * cos (p.2 - q.2) ≤ ρ * (p.1 ^ 2 + q.1 ^ 2) := by
              have hc1 : cos (p.2 - q.2) ≤ 1 := cos_le_one _
              have h1 : 2 * ρ * p.1 * q.1 * cos (p.2 - q.2) ≤ 2 * ρ * p.1 * q.1 := by
                nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ρ) hr1.le) hr2.le]
              nlinarith [sq_nonneg (p.1 - q.1)]
            have hexp : exp (-(p.1 ^ 2 + q.1 ^ 2 - 2 * ρ * p.1 * q.1 * cos (p.2 - q.2)) / (2 * d)) ≤
                exp (-((1 - ρ) / (2 * d)) * p.1 ^ 2) * exp (-((1 - ρ) / (2 * d)) * q.1 ^ 2) := by
              rw [← exp_add]; apply exp_le_exp.mpr
              have h2d_pos : 0 < 2 * d := by positivity
              rw [div_le_iff₀ h2d_pos]
              have hrhs : (-((1 - ρ) / (2 * d)) * p.1 ^ 2 + -((1 - ρ) / (2 * d)) * q.1 ^ 2) * (2 * d) =
                  -(1 - ρ) * (p.1 ^ 2 + q.1 ^ 2) := by field_simp [h2d_pos.ne']; ring
              rw [hrhs]; linarith
            have h1 := mul_le_mul_of_nonneg_right hprod_le (by positivity : 0 ≤ (1 / ((2 * π) ^ 2 * d)) *
              exp (-(p.1 ^ 2 + q.1 ^ 2 - 2 * ρ * p.1 * q.1 * cos (p.2 - q.2)) / (2 * d)))
            have h2 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 / ((2 * π) ^ 2 * d))
            have h12 := (h1.trans_eq (one_mul _)).trans h2
            have h3 := mul_le_mul_of_nonneg_left h12 hr2.le
            exact h3.trans_eq (by ring)
        have hle_q : ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
            q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![p.1 * cos p.2, p.1 * sin p.2] *
              (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
              bivariateGaussianDensity 2 ρ ![p.1 * cos p.2, p.1 * sin p.2] ![q.1 * cos q.2, q.1 * sin q.2]) ≤
            exp (-((1 - ρ) / (2 * d)) * p.1 ^ 2) * C_y := by
          rw [← integral_const_mul]
          apply setIntegral_mono_on hint_q_p hdom_q_p (measurableSet_Ioi.prod measurableSet_Ioo)
          intro q hq; have hr2 : 0 < q.1 := hq.1; rw [hpolar_dens]
          have hi1 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) ![p.1 * cos p.2, p.1 * sin p.2]
          have hi2 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) ![q.1 * cos q.2, q.1 * sin q.2]
          have hprod_le : (A i).indicator (fun _ => (1 : ℝ)) ![p.1 * cos p.2, p.1 * sin p.2] *
              (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] ≤ 1 := by
            have := mul_le_mul hi1 hi2 (Set.indicator_nonneg (fun _ _ => zero_le_one) _) zero_le_one; linarith
          have hcos : 2 * ρ * p.1 * q.1 * cos (p.2 - q.2) ≤ ρ * (p.1 ^ 2 + q.1 ^ 2) := by
            have hc1 : cos (p.2 - q.2) ≤ 1 := cos_le_one _
            have h1 : 2 * ρ * p.1 * q.1 * cos (p.2 - q.2) ≤ 2 * ρ * p.1 * q.1 := by
              nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ρ) hr1.le) hr2.le]
            nlinarith [sq_nonneg (p.1 - q.1)]
          have hexp : exp (-(p.1 ^ 2 + q.1 ^ 2 - 2 * ρ * p.1 * q.1 * cos (p.2 - q.2)) / (2 * d)) ≤
              exp (-((1 - ρ) / (2 * d)) * p.1 ^ 2) * exp (-((1 - ρ) / (2 * d)) * q.1 ^ 2) := by
            rw [← exp_add]; apply exp_le_exp.mpr
            have h2d_pos : 0 < 2 * d := by positivity
            rw [div_le_iff₀ h2d_pos]
            have hrhs : (-((1 - ρ) / (2 * d)) * p.1 ^ 2 + -((1 - ρ) / (2 * d)) * q.1 ^ 2) * (2 * d) =
                -(1 - ρ) * (p.1 ^ 2 + q.1 ^ 2) := by field_simp [h2d_pos.ne']; ring
            rw [hrhs]; linarith
          have h1 := mul_le_mul_of_nonneg_right hprod_le (by positivity : 0 ≤ (1 / ((2 * π) ^ 2 * d)) *
            exp (-(p.1 ^ 2 + q.1 ^ 2 - 2 * ρ * p.1 * q.1 * cos (p.2 - q.2)) / (2 * d)))
          have h2 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 / ((2 * π) ^ 2 * d))
          have h12 := (h1.trans_eq (one_mul _)).trans h2
          have h3 := mul_le_mul_of_nonneg_left h12 hr2.le
          exact h3.trans_eq (by ring)
        linarith [mul_le_mul_of_nonneg_left hle_q hr1.le]
    have hrew_lhs_outer : (fun p : ℝ × ℝ => p.1 •
        ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![(polarCoord.symm p).1, (polarCoord.symm p).2] *
            (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
            bivariateGaussianDensity 2 ρ ![(polarCoord.symm p).1, (polarCoord.symm p).2]
              ![q.1 * cos q.2, q.1 * sin q.2])) =
        fun p => p.1 •
        ∫ q, q.1 * ((A i).indicator (fun _ => (1 : ℝ)) ![(polarCoord.symm p).1, (polarCoord.symm p).2] *
            (A i).indicator (fun _ => (1 : ℝ)) ![q.1 * cos q.2, q.1 * sin q.2] *
            bivariateGaussianDensity 2 ρ ![(polarCoord.symm p).1, (polarCoord.symm p).2]
              ![q.1 * cos q.2, q.1 * sin q.2]) ∂(μr.prod μθ) := by
      ext p; dsimp only [μr, μθ]; rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [← hrew_lhs_outer, MeasureTheory.integral_prod _ hint_lhs_outer, setIntegral_Ioi_comp_mul_left hc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hpt := hinner_eq x θ hx
    simp only [polarCoord_symm_apply]
    exact hpt
  rw [hstep_rescaled]
  congr 1
  -- Expand `∫ pq, F pq ∂((μr.prod μθ).prod (μr.prod μθ))` into `∫ x, ∫ θ, ∫ y, ∫ φ, F ((x, θ), (y, φ))`
  -- and swap `(θ, y)` via `MeasureTheory.integral_integral_swap`:
  rw [MeasureTheory.integral_prod _ hint_F, MeasureTheory.integral_prod _ hint_F.integral_prod_left]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  have hd1 : 0 ≤ dμ x := by dsimp only [dμ]; positivity
  have h1mρ : 0 < 1 - ρ := by linarith
  have hF_x_int : Integrable (fun θq : ℝ × (ℝ × ℝ) => F ((x, θq.1), θq.2)) (μθ.prod (μr.prod μθ)) := by
    have hr_int : Integrable (fun y : ℝ => exp (ρ * y ^ 2) * dμ y) μr := by
      have heq : (fun y : ℝ => exp (ρ * y ^ 2) * dμ y) = fun y => 2 * (y * exp (-(1 - ρ) * y ^ 2)) := by
        ext y; dsimp only [dμ]
        have : exp (ρ * y ^ 2) * exp (-y ^ 2) = exp (-(1 - ρ) * y ^ 2) := by rw [← exp_add]; congr 1; ring
        linear_combination 2 * y * this
      rw [heq]; exact ((integrable_mul_exp_neg_mul_sq h1mρ).const_mul 2).integrableOn
    have hθ_int : Integrable (fun _ : ℝ => (1 : ℝ)) μθ := integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hdom := (hθ_int.mul_prod (hr_int.mul_prod hθ_int)).const_mul ((1 / (2 * π)) * (1 / (2 * π)) * exp (ρ * x ^ 2) * dμ x)
    refine hdom.mono' ?_ ?_
    · dsimp only [F]
      have hm1 : Measurable (fun z : ℝ × (ℝ × ℝ) => rescaledPolar ρ x z.1) := by
        refine Measurable.of_eval fun j => ?_
        unfold rescaledPolar
        fin_cases j
        · simp only [Matrix.cons_val_zero]; fun_prop
        · simp only [Matrix.cons_val_one]; fun_prop
      have hm2 : Measurable (fun z : ℝ × (ℝ × ℝ) => rescaledPolar ρ z.2.1 z.2.2) :=
        (rescaledPolar_measurable ρ).comp measurable_snd
      have hmc1 : Continuous (fun z : ℝ × (ℝ × ℝ) => exp (2 * ρ * x * z.2.1 * cos (z.1 - z.2.2))) := by fun_prop
      have hmc2 : Continuous (fun z : ℝ × (ℝ × ℝ) => (1 / (2 * π)) * (1 / (2 * π)) * dμ x * dμ z.2.1) := by
        dsimp only [dμ]; fun_prop
      exact (((((measurable_const.indicator (hA i)).comp hm1).mul
        ((measurable_const.indicator (hA i)).comp hm2)).mul hmc1.measurable).mul hmc2.measurable).aestronglyMeasurable
    · have hae : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μθ.prod (μr.prod μθ)),
          z.1 ∈ Ioo (-π) π ∧ (z.2.1 ∈ Ioi (0 : ℝ) ∧ z.2.2 ∈ Ioo (-π) π) := by
        dsimp only [μr, μθ]; rw [Measure.prod_restrict, Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioo))
      filter_upwards [hae] with z hz
      have hy : 0 < z.2.1 := hz.2.1
      have hd2 : 0 ≤ dμ z.2.1 := by dsimp only [dμ]; positivity
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (exp_pos _).le) (by positivity))]
      have hi1 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) (rescaledPolar ρ x z.1)
      have hi2 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) (rescaledPolar ρ z.2.1 z.2.2)
      have hprod_le : (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x z.1) *
          (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ z.2.1 z.2.2) ≤ 1 := by
        have := mul_le_mul hi1 hi2 (Set.indicator_nonneg (fun _ _ => zero_le_one) _) zero_le_one; linarith
      have hcos : 2 * ρ * x * z.2.1 * cos (z.1 - z.2.2) ≤ ρ * x ^ 2 + ρ * z.2.1 ^ 2 := by
        have hc1 : cos (z.1 - z.2.2) ≤ 1 := cos_le_one _
        have h1 : 2 * ρ * x * z.2.1 * cos (z.1 - z.2.2) ≤ 2 * ρ * x * z.2.1 := by
          nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ρ) hx'.le) hy.le]
        nlinarith [sq_nonneg (x - z.2.1)]
      have hexp : exp (2 * ρ * x * z.2.1 * cos (z.1 - z.2.2)) ≤ exp (ρ * x ^ 2) * exp (ρ * z.2.1 ^ 2) := by
        rw [← exp_add]; exact exp_le_exp.mpr hcos
      have h1 := mul_le_mul hprod_le hexp (exp_pos _).le zero_le_one
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 / (2 * π)) * (1 / (2 * π)) * dμ x * dμ z.2.1)
      linarith
  have hinner_split : ∀ θ ∈ Ioo (-π) π,
      ∫ q, F ((x, θ), q) ∂(μr.prod μθ) = ∫ y, (∫ φ, F ((x, θ), (y, φ)) ∂μθ) ∂μr := fun θ _ => by
    have hq_int : Integrable (fun q : ℝ × ℝ => F ((x, θ), q)) (μr.prod μθ) := by
      have hr_int : Integrable (fun y : ℝ => exp (ρ * y ^ 2) * dμ y) μr := by
        have heq : (fun y : ℝ => exp (ρ * y ^ 2) * dμ y) = fun y => 2 * (y * exp (-(1 - ρ) * y ^ 2)) := by
          ext y; dsimp only [dμ]
          have : exp (ρ * y ^ 2) * exp (-y ^ 2) = exp (-(1 - ρ) * y ^ 2) := by rw [← exp_add]; congr 1; ring
          linear_combination 2 * y * this
        rw [heq]; exact ((integrable_mul_exp_neg_mul_sq h1mρ).const_mul 2).integrableOn
      have hθ_int : Integrable (fun _ : ℝ => (1 : ℝ)) μθ := integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hdom := (hr_int.mul_prod hθ_int).const_mul ((1 / (2 * π)) * (1 / (2 * π)) * exp (ρ * x ^ 2) * dμ x)
      refine hdom.mono' ?_ ?_
      · dsimp only [F]
        have hm2 : Measurable (fun q : ℝ × ℝ => rescaledPolar ρ q.1 q.2) := rescaledPolar_measurable ρ
        have hmc1 : Continuous (fun q : ℝ × ℝ => exp (2 * ρ * x * q.1 * cos (θ - q.2))) := by fun_prop
        have hmc2 : Continuous (fun q : ℝ × ℝ => (1 / (2 * π)) * (1 / (2 * π)) * dμ x * dμ q.1) := by
          dsimp only [dμ]; fun_prop
        exact ((((measurable_const.mul ((measurable_const.indicator (hA i)).comp hm2)).mul hmc1.measurable).mul
          hmc2.measurable)).aestronglyMeasurable
      · dsimp only [μr, μθ]; rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
        have hy : 0 < q.1 := hq.1; have hd2 : 0 ≤ dμ q.1 := by dsimp only [dμ]; positivity
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (exp_pos _).le) (by positivity))]
        have hi1 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) (rescaledPolar ρ x θ)
        have hi2 := Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (s := A i) (rescaledPolar ρ q.1 q.2)
        have hprod_le : (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
            (A i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ q.1 q.2) ≤ 1 := by
          have := mul_le_mul hi1 hi2 (Set.indicator_nonneg (fun _ _ => zero_le_one) _) zero_le_one; linarith
        have hcos : 2 * ρ * x * q.1 * cos (θ - q.2) ≤ ρ * x ^ 2 + ρ * q.1 ^ 2 := by
          have hc1 : cos (θ - q.2) ≤ 1 := cos_le_one _
          have h1 : 2 * ρ * x * q.1 * cos (θ - q.2) ≤ 2 * ρ * x * q.1 := by
            nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ρ) hx'.le) hy.le]
          nlinarith [sq_nonneg (x - q.1)]
        have hexp : exp (2 * ρ * x * q.1 * cos (θ - q.2)) ≤ exp (ρ * x ^ 2) * exp (ρ * q.1 ^ 2) := by
          rw [← exp_add]; exact exp_le_exp.mpr hcos
        have h1 := mul_le_mul hprod_le hexp (exp_pos _).le zero_le_one
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 / (2 * π)) * (1 / (2 * π)) * dμ x * dμ q.1)
        have h3 : (1 : ℝ) * (exp (ρ * x ^ 2) * exp (ρ * q.1 ^ 2)) *
            ((1 / (2 * π)) * (1 / (2 * π)) * dμ x * dμ q.1) =
            (1 / (2 * π)) * (1 / (2 * π)) * exp (ρ * x ^ 2) * dμ x *
              (exp (ρ * q.1 ^ 2) * dμ q.1 * 1) := by ring
        exact h2.trans_eq h3
    exact MeasureTheory.integral_prod _ hq_int
  have hcongr_θ : ∫ θ in Ioo (-π) π, ∫ q, F ((x, θ), q) ∂(μr.prod μθ) =
      ∫ θ in Ioo (-π) π, ∫ y in Ioi (0 : ℝ), ∫ φ in Ioo (-π) π, F ((x, θ), (y, φ)) :=
    setIntegral_congr_fun measurableSet_Ioo hinner_split
  rw [hcongr_θ]
  have hswap_int : Integrable (fun θy : ℝ × ℝ => ∫ φ in Ioo (-π) π, F ((x, θy.1), (θy.2, φ))) (μθ.prod μr) := by
    have he := MeasureTheory.measurePreserving_prodAssoc μθ μr μθ
    have hint_assoc : Integrable (fun z : (ℝ × ℝ) × ℝ => F ((x, z.1.1), (z.1.2, z.2))) ((μθ.prod μr).prod μθ) :=
      (he.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hF_x_int
    exact hint_assoc.integral_prod_left
  rw [MeasureTheory.integral_integral_swap hswap_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  dsimp only [F]
  simp_rw [integral_mul_const]
  ring

private lemma standardSimplexPartition_two_meas (i : Fin 3) :
    MeasurableSet (standardSimplexPartition 2 (le_refl 2) i) := by
  unfold standardSimplexPartition planarSimplexCell
  have h0 : Measurable (fun x : Fin 2 → ℝ => x ⟨0, by omega⟩) := measurable_pi_apply _
  have h1 : Measurable (fun x : Fin 2 → ℝ => x ⟨1, by omega⟩) := measurable_pi_apply _
  have ha : Measurable (fun x : Fin 2 → ℝ => -(x ⟨0, by omega⟩) / 2 + sqrt 3 / 2 * x ⟨1, by omega⟩) := by fun_prop
  have hb : Measurable (fun x : Fin 2 → ℝ => -(x ⟨0, by omega⟩) / 2 - sqrt 3 / 2 * x ⟨1, by omega⟩) := by fun_prop
  fin_cases i
  · exact (measurableSet_le ha h0).inter (measurableSet_le hb h0)
  · exact (measurableSet_lt h0 ha).inter (measurableSet_le hb ha)
  · exact (measurableSet_lt h0 hb).inter (measurableSet_lt ha hb)

private lemma planarSimplex_polar_iff {ρ x θ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx : 0 < x)
    (hθ : θ ∈ Ioo (-π) π) (hne1 : θ ≠ -π / 3) (hne2 : θ ≠ π / 3) :
    (rescaledPolar ρ x θ ∈ standardSimplexPartition 2 (le_refl 2) 0 ↔ θ ∈ Ioo (-π / 3) (π / 3)) ∧
    (rescaledPolar ρ x θ ∈ standardSimplexPartition 2 (le_refl 2) 1 ↔ θ ∈ Ioo (π / 3) π) ∧
    (rescaledPolar ρ x θ ∈ standardSimplexPartition 2 (le_refl 2) 2 ↔ θ ∈ Ioo (-π) (-π / 3)) := by
  set r : ℝ := sqrt (2 * (1 - ρ ^ 2)) * x
  have hd : 0 < 1 - ρ ^ 2 := by nlinarith
  have hr : 0 < r := mul_pos (sqrt_pos.mpr (by positivity)) hx
  have hsq3 : 0 < sqrt 3 := sqrt_pos.mpr (by norm_num)
  have hsq3_sq : sqrt 3 * sqrt 3 = 3 := mul_self_sqrt (by norm_num)
  have hd01 : r * cos θ - (-(r * cos θ) / 2 + sqrt 3 / 2 * (r * sin θ)) =
      sqrt 3 * r * sin (π / 3 - θ) := by
    rw [sin_sub, sin_pi_div_three, cos_pi_div_three]
    linear_combination -(r * cos θ / 2) * hsq3_sq
  have hd02 : r * cos θ - (-(r * cos θ) / 2 - sqrt 3 / 2 * (r * sin θ)) =
      sqrt 3 * r * sin (π / 3 + θ) := by
    rw [sin_add, sin_pi_div_three, cos_pi_div_three]
    linear_combination -(r * cos θ / 2) * hsq3_sq
  have hd12 : (-(r * cos θ) / 2 + sqrt 3 / 2 * (r * sin θ)) -
      (-(r * cos θ) / 2 - sqrt 3 / 2 * (r * sin θ)) = sqrt 3 * r * sin θ := by ring
  have hmem0 : rescaledPolar ρ x θ ∈ standardSimplexPartition 2 (le_refl 2) 0 ↔
      0 ≤ sin (π / 3 - θ) ∧ 0 ≤ sin (π / 3 + θ) := by
    unfold standardSimplexPartition planarSimplexCell rescaledPolar
    change (-(r * cos θ) / 2 + sqrt 3 / 2 * (r * sin θ) ≤ r * cos θ ∧
        -(r * cos θ) / 2 - sqrt 3 / 2 * (r * sin θ) ≤ r * cos θ) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨nonneg_of_mul_nonneg_right (by linarith) (mul_pos hsq3 hr),
             nonneg_of_mul_nonneg_right (by linarith) (mul_pos hsq3 hr)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [mul_nonneg (mul_pos hsq3 hr).le h1],
             by linarith [mul_nonneg (mul_pos hsq3 hr).le h2]⟩
  have hmem1 : rescaledPolar ρ x θ ∈ standardSimplexPartition 2 (le_refl 2) 1 ↔
      sin (π / 3 - θ) < 0 ∧ 0 ≤ sin θ := by
    unfold standardSimplexPartition planarSimplexCell rescaledPolar
    change (r * cos θ < -(r * cos θ) / 2 + sqrt 3 / 2 * (r * sin θ) ∧
        -(r * cos θ) / 2 - sqrt 3 / 2 * (r * sin θ) ≤ -(r * cos θ) / 2 + sqrt 3 / 2 * (r * sin θ)) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith [mul_pos hsq3 hr], nonneg_of_mul_nonneg_right (by linarith) (mul_pos hsq3 hr)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [mul_neg_of_pos_of_neg (mul_pos hsq3 hr) h1],
             by linarith [mul_nonneg (mul_pos hsq3 hr).le h2]⟩
  have hmem2 : rescaledPolar ρ x θ ∈ standardSimplexPartition 2 (le_refl 2) 2 ↔
      sin (π / 3 + θ) < 0 ∧ sin θ < 0 := by
    unfold standardSimplexPartition planarSimplexCell rescaledPolar
    change (r * cos θ < -(r * cos θ) / 2 - sqrt 3 / 2 * (r * sin θ) ∧
        -(r * cos θ) / 2 + sqrt 3 / 2 * (r * sin θ) < -(r * cos θ) / 2 - sqrt 3 / 2 * (r * sin θ)) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith [mul_pos hsq3 hr], by nlinarith [mul_pos hsq3 hr]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [mul_neg_of_pos_of_neg (mul_pos hsq3 hr) h1],
             by linarith [mul_neg_of_pos_of_neg (mul_pos hsq3 hr) h2]⟩
  rw [hmem0, hmem1, hmem2]
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
  · have hs1 : sin (π / 3 + θ) < 0 := by
      have h3 := sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(π / 3 + θ)) (by linarith [hθ.1, pi_pos])
      rw [sin_neg] at h3; linarith
    have hs2 : sin θ < 0 := by
      have h3 := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos] : 0 < -θ) (by linarith [hθ.1])
      rw [sin_neg] at h3; linarith
    refine ⟨⟨fun h => absurd h.2 (not_le.mpr hs1), fun h => absurd h.1 (not_lt.mpr hlt1.le)⟩,
            ⟨fun h => absurd h.2 (not_le.mpr hs2), fun h => absurd h.1 (by linarith [pi_pos])⟩,
            ⟨fun _ => ⟨hθ.1, hlt1⟩, fun _ => ⟨hs1, hs2⟩⟩⟩
  · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
    · have hs1 : 0 < sin (π / 3 - θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
      have hs2 : 0 < sin (π / 3 + θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
      refine ⟨⟨fun _ => ⟨hgt1, hlt2⟩, fun _ => ⟨hs1.le, hs2.le⟩⟩,
              ⟨fun h => absurd h.1 (not_lt.mpr hs1.le), fun h => absurd h.1 (not_lt.mpr hlt2.le)⟩,
              ⟨fun h => absurd h.1 (not_lt.mpr hs2.le), fun h => absurd h.2 (not_lt.mpr hgt1.le)⟩⟩
    · have hs1 : sin (π / 3 - θ) < 0 := by
        have h3 := sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - π / 3) (by linarith [hθ.2, pi_pos])
        have h4 : sin (π / 3 - θ) = -sin (θ - π / 3) := by rw [← sin_neg]; congr 1; ring
        linarith
      have hs2 : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ.2
      refine ⟨⟨fun h => absurd h.1 (not_le.mpr hs1), fun h => absurd h.2 (not_lt.mpr hgt2.le)⟩,
              ⟨fun _ => ⟨hgt2, hθ.2⟩, fun _ => ⟨hs1, hs2.le⟩⟩,
              ⟨fun h => absurd h.2 (not_lt.mpr hs2.le), fun h => absurd h.2 (by linarith [pi_pos])⟩⟩

/-- Helper: shifted 120° arc double integral equals `arcIntegral (exponentialKernel a) (1/3) (1/3)`. -/
private lemma shifted_arc_double_integral_eq (a shift : ℝ) :
    (1 / (2 * π)) * (1 / (2 * π)) *
      ∫ θ in (-π / 3 + shift)..(π / 3 + shift), ∫ φ in (-π / 3 + shift)..(π / 3 + shift),
        exp (a * cos (θ - φ)) =
      arcIntegral (exponentialKernel a) (1 / 3) (1 / 3) := by
  have hshift : ∫ θ in (-π / 3 + shift)..(π / 3 + shift), ∫ φ in (-π / 3 + shift)..(π / 3 + shift),
        exp (a * cos (θ - φ)) =
      ∫ θ in (-π / 3)..(π / 3), ∫ φ in (-π / 3)..(π / 3), exp (a * cos (θ - φ)) := by
    have h1 := intervalIntegral.integral_comp_add_right
      (f := fun θ => ∫ φ in (-π / 3 + shift)..(π / 3 + shift), exp (a * cos (θ - φ)))
      shift (a := -π / 3) (b := π / 3)
    rw [← h1]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h2 := intervalIntegral.integral_comp_add_right
      (f := fun φ => exp (a * cos (θ + shift - φ))) shift (a := -π / 3) (b := π / 3)
    rw [← h2]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have heq : θ + shift - (φ + shift) = θ - φ := by ring
    rw [heq]
  rw [hshift]
  have hscale : ∫ θ in (-π / 3)..(π / 3), ∫ φ in (-π / 3)..(π / 3), exp (a * cos (θ - φ)) =
      π * π * ∫ u in (-(1 / 3 : ℝ))..(1 / 3), ∫ v in (-(1 / 3 : ℝ))..(1 / 3),
        exponentialKernel a (u - v) := by
    have h1 := intervalIntegral.integral_comp_mul_left
      (f := fun θ => ∫ φ in (-π / 3)..(π / 3), exp (a * cos (θ - φ)))
      (a := -(1 / 3 : ℝ)) (b := 1 / 3) pi_ne_zero
    have heq1 : π * -(1 / 3 : ℝ) = -π / 3 := by ring
    have heq2 : π * (1 / 3 : ℝ) = π / 3 := by ring
    rw [heq1, heq2, smul_eq_mul] at h1
    have h1' : ∫ θ in (-π / 3)..(π / 3), ∫ φ in (-π / 3)..(π / 3), exp (a * cos (θ - φ)) =
        π * ∫ u in (-(1 / 3 : ℝ))..(1 / 3), ∫ φ in (-π / 3)..(π / 3), exp (a * cos (π * u - φ)) := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ pi_ne_zero, one_mul]
    rw [h1']
    have hinner_s : ∀ u : ℝ, ∫ φ in (-π / 3)..(π / 3), exp (a * cos (π * u - φ)) =
        π * ∫ v in (-(1 / 3 : ℝ))..(1 / 3), exponentialKernel a (u - v) := fun u => by
      have h2 := intervalIntegral.integral_comp_mul_left
        (f := fun φ => exp (a * cos (π * u - φ)))
        (a := -(1 / 3 : ℝ)) (b := 1 / 3) pi_ne_zero
      rw [heq1, heq2, smul_eq_mul] at h2
      have h2' : ∫ φ in (-π / 3)..(π / 3), exp (a * cos (π * u - φ)) =
          π * ∫ v in (-(1 / 3 : ℝ))..(1 / 3), exp (a * cos (π * u - π * v)) := by
        rw [h2, ← mul_assoc, mul_inv_cancel₀ pi_ne_zero, one_mul]
      rw [h2']
      apply congr_arg (π * ·)
      refine intervalIntegral.integral_congr fun v _ => ?_
      unfold exponentialKernel cosineKernel
      have heq : π * u - π * v = π * (u - v) := by ring
      rw [heq]
    rw [show (∫ u in (-(1 / 3 : ℝ))..(1 / 3), ∫ φ in (-π / 3)..(π / 3), exp (a * cos (π * u - φ))) =
        ∫ u in (-(1 / 3 : ℝ))..(1 / 3), π * ∫ v in (-(1 / 3 : ℝ))..(1 / 3), exponentialKernel a (u - v) from
        intervalIntegral.integral_congr fun u _ => hinner_s u,
      intervalIntegral.integral_const_mul]
    ring
  rw [hscale]; unfold arcIntegral; field_simp [pi_ne_zero]; ring

private lemma simplex_sector_double_integral_eq {ρ x y a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx : 0 < x) (hy : 0 < y) (i : Fin 3) :
    (1 / (2 * π)) * (1 / (2 * π)) *
      ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
        (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
        (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
        exp (a * cos (θ - φ)) =
      arcIntegral (exponentialKernel a) (1 / 3) (1 / 3) := by
  have hgen : ∀ (shift : ℝ), (-π ≤ -π / 3 + shift) → (π / 3 + shift ≤ π) →
      (∀ (r : ℝ), 0 < r → ∀ t ∈ Ioo (-π) π, t ≠ -π / 3 → t ≠ π / 3 →
        (rescaledPolar ρ r t ∈ standardSimplexPartition 2 (le_refl 2) i ↔
          t ∈ Ioo (-π / 3 + shift) (π / 3 + shift))) →
      (1 / (2 * π)) * (1 / (2 * π)) *
        ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
          (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
          (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
          exp (a * cos (θ - φ)) =
        arcIntegral (exponentialKernel a) (1 / 3) (1 / 3) := by
    intro shift hlo hhi hiff
    set α : ℝ := -π / 3 + shift
    set β : ℝ := π / 3 + shift
    have hαβ : α ≤ β := by dsimp only [α, β]; linarith [pi_pos]
    have hsub : Ioo α β ⊆ Ioo (-π) π := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hind_ae : ∀ (r : ℝ), 0 < r →
        ∀ᵐ t ∂volume, t ∈ Ioo (-π) π →
          (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ r t) =
            (Ioo α β).indicator (fun _ => (1 : ℝ)) t := by
      intro r hr
      have hne1 : ∀ᵐ t ∂volume, t ≠ -π / 3 := by rw [ae_iff]; simp
      have hne2 : ∀ᵐ t ∂volume, t ≠ π / 3 := by rw [ae_iff]; simp
      filter_upwards [hne1, hne2] with t h1 h2 ht
      have hc := hiff r hr t ht h1 h2
      by_cases hmem : t ∈ Ioo α β
      · rw [Set.indicator_of_mem (hc.mpr hmem), Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (mt hc.mp hmem), Set.indicator_of_notMem hmem]
    have hinner : ∀ θ,
        ∫ φ in Ioo (-π) π,
          (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
          (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
          exp (a * cos (θ - φ)) =
        (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
          ∫ φ in α..β, exp (a * cos (θ - φ)) := by
      intro θ
      have hcongr : ∫ φ in Ioo (-π) π,
          (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
          (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
          exp (a * cos (θ - φ)) =
        ∫ φ in Ioo (-π) π,
          (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
          ((Ioo α β).indicator (fun _ => (1 : ℝ)) φ * exp (a * cos (θ - φ))) := by
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [hind_ae y hy] with φ hφ hmem
        rw [hφ hmem]; ring
      rw [hcongr, integral_const_mul]
      congr 1
      have hmul_ind : (fun φ : ℝ => (Ioo α β).indicator (fun _ => (1 : ℝ)) φ * exp (a * cos (θ - φ))) =
          (Ioo α β).indicator (fun φ => exp (a * cos (θ - φ))) := by
        ext φ; by_cases h : φ ∈ Ioo α β <;> simp [h]
      rw [hmul_ind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ]
    simp_rw [hinner]
    have hcongr2 : ∫ θ in Ioo (-π) π,
        (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
          ∫ φ in α..β, exp (a * cos (θ - φ)) =
      ∫ θ in Ioo (-π) π, (Ioo α β).indicator (fun θ => ∫ φ in α..β, exp (a * cos (θ - φ))) θ := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hind_ae x hx] with θ hθ hmem
      rw [hθ hmem]; by_cases h : θ ∈ Ioo α β <;> simp [h]
    rw [hcongr2, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ]
    exact shifted_arc_double_integral_eq a shift
  fin_cases i
  · exact hgen 0 (by linarith [pi_pos]) (by linarith [pi_pos]) fun r hr t ht h1 h2 => by
      simpa using (planarSimplex_polar_iff hρ0 hρ1 hr ht h1 h2).1
  · exact hgen (2 * π / 3) (by linarith [pi_pos]) (by linarith [pi_pos]) fun r hr t ht h1 h2 => by
      have ha : -π / 3 + 2 * π / 3 = π / 3 := by ring
      have hb : π / 3 + 2 * π / 3 = π := by ring
      rw [ha, hb]; exact (planarSimplex_polar_iff hρ0 hρ1 hr ht h1 h2).2.1
  · exact hgen (-(2 * π / 3)) (by linarith [pi_pos]) (by linarith [pi_pos]) fun r hr t ht h1 h2 => by
      have ha : -π / 3 + -(2 * π / 3) = -π := by ring
      have hb : π / 3 + -(2 * π / 3) = -π / 3 := by ring
      rw [ha, hb]; exact (planarSimplex_polar_iff hρ0 hρ1 hr ht h1 h2).2.2

/-- **Exact Polar Formula for `stabRho 2 ρ (standardSimplexPartition 2 _)`:** -/
theorem stabRho_two_standardSimplex {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let dμ : ℝ → ℝ := fun x => 2 * x * exp (-x ^ 2)
    stabRho 2 ρ (standardSimplexPartition 2 (le_refl 2)) =
      (1 - ρ ^ 2) * ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        (3 * arcIntegral (exponentialKernel (2 * ρ * x * y)) (1 / 3) (1 / 3)) * dμ x * dμ y := by
  intro dμ
  rw [stabRho_two_polar hρ0 hρ1 standardSimplexPartition_two_meas]
  congr 1
  have hterm : ∀ i : Fin 3,
      ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        ((1 / (2 * π)) * (1 / (2 * π)) *
          ∫ θ in Ioo (-π) π, ∫ φ in Ioo (-π) π,
            (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ x θ) *
            (standardSimplexPartition 2 (le_refl 2) i).indicator (fun _ => (1 : ℝ)) (rescaledPolar ρ y φ) *
            exp (2 * ρ * x * y * cos (θ - φ))) * dμ x * dμ y =
      ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        arcIntegral (exponentialKernel (2 * ρ * x * y)) (1 / 3) (1 / 3) * dμ x * dμ y := by
    intro i
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [simplex_sector_double_integral_eq hρ0 hρ1 hx hy i]
  rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
  have h3 : ∀ t : ℝ, t + t + t = 3 * t := fun t => by ring
  rw [h3, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
