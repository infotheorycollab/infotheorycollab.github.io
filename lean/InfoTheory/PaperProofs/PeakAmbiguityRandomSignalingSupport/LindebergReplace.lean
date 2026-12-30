import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.LindebergStep

/-!
# Lindeberg Single-Step Replacement and Telescoping Bound (Lemma 1, Step 1)

This module completes Step 1 of Lemma 1 (`lem:compare` in `main.tex`), proving
`lindeberg_smooth_diff`: for any `m ≥ 1` traceless Hermitian contractions `H_0, ..., H_{m-1}`
on `ℂ^N`, any `u : ℝ`, `δ > 0`, `β > 0`,
```
|E_s[Ψ(Q(s))] - E_ω[Ψ(gaussQuadForm v H ω)]|
  ≤ C(μ) * (1/δ³ + β/δ² + β²/δ) * (2 log(2m) + 2)^{3/2} / √N.
```
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Moment Matching for 3D Triples -/

lemma integral_gauss3_coord (r : Fin 3) :
    ∫ q : Fin 3 → ℝ, q r ∂(stdGaussPi (Fin 3)) = 0 := by
  have hrew : ∀ q : Fin 3 → ℝ, q r = ∏ i : Fin 3, (if i = r then q i else 1) := by
    intro q; simp
  simp_rw [hrew]
  unfold stdGaussPi
  rw [integral_fintype_prod_eq_prod (f := fun (i : Fin 3) (x : ℝ) => if i = r then x else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  simp

lemma integral_gauss3_coord_sq (r : Fin 3) :
    ∫ q : Fin 3 → ℝ, (q r) ^ 2 ∂(stdGaussPi (Fin 3)) = 1 := by
  have hrew : ∀ q : Fin 3 → ℝ, (q r) ^ 2 = ∏ i : Fin 3, (if i = r then (q i) ^ 2 else 1) := by
    intro q; simp
  simp_rw [hrew]
  unfold stdGaussPi
  rw [integral_fintype_prod_eq_prod (f := fun (i : Fin 3) (x : ℝ) => if i = r then x ^ 2 else 1)]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : i = r
  · simp [hi, integral_sq_stdGauss]
  · simp [hi]

lemma integral_gauss3_coord_mul {r s : Fin 3} (hrs : r ≠ s) :
    ∫ q : Fin 3 → ℝ, q r * q s ∂(stdGaussPi (Fin 3)) = 0 := by
  have hrew : ∀ q : Fin 3 → ℝ,
      q r * q s = ∏ i : Fin 3, (if i = r then q i else if i = s then q i else 1) := by
    intro q
    fin_cases r <;> fin_cases s <;> simp_all [Fin.prod_univ_three] <;> ring
  simp_rw [hrew]
  unfold stdGaussPi
  rw [integral_fintype_prod_eq_prod
    (f := fun (i : Fin 3) (x : ℝ) => if i = r then x else if i = s then x else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  simp

lemma integrable_gauss3_coord (r : Fin 3) :
    Integrable (fun q : Fin 3 → ℝ => q r) (stdGaussPi (Fin 3)) := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 1).integrable (le_refl 1)
  have hrew : (fun q : Fin 3 → ℝ => q r) =
      fun q => ∏ i : Fin 3, (if i = r then q i else (1 : ℝ)) := by
    funext q; simp
  rw [hrew]
  unfold stdGaussPi
  refine Integrable.fintype_prod (f := fun (i : Fin 3) (x : ℝ) => if i = r then x else (1 : ℝ))
    fun i => ?_
  by_cases hi : i = r
  · simpa [hi] using h1
  · simp [hi]

lemma integrable_gauss3_coord_sq (r : Fin 3) :
    Integrable (fun q : Fin 3 → ℝ => (q r) ^ 2) (stdGaussPi (Fin 3)) := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    simpa [pow_two] using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
  have hrew : (fun q : Fin 3 → ℝ => (q r) ^ 2) =
      fun q => ∏ i : Fin 3, (if i = r then (q i) ^ 2 else (1 : ℝ)) := by
    funext q; simp
  rw [hrew]
  unfold stdGaussPi
  refine Integrable.fintype_prod (f := fun (i : Fin 3) (x : ℝ) => if i = r then x ^ 2 else (1 : ℝ))
    fun i => ?_
  by_cases hi : i = r
  · simpa [hi] using h2
  · simp [hi]

lemma integrable_gauss3_coord_mul {r s : Fin 3} (hrs : r ≠ s) :
    Integrable (fun q : Fin 3 → ℝ => q r * q s) (stdGaussPi (Fin 3)) := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 1).integrable (le_refl 1)
  have hrew : (fun q : Fin 3 → ℝ => q r * q s) =
      fun q => ∏ i : Fin 3, (if i = r then q i else if i = s then q i else (1 : ℝ)) := by
    funext q
    fin_cases r <;> fin_cases s <;> simp_all [Fin.prod_univ_three] <;> ring
  rw [hrew]
  unfold stdGaussPi
  refine Integrable.fintype_prod
    (f := fun (i : Fin 3) (x : ℝ) => if i = r then x else if i = s then x else (1 : ℝ))
    fun i => ?_
  by_cases hi : i = r
  · simpa [hi] using h1
  · by_cases hs : i = s
    · simpa [hi, hs] using h1
    · simp [hi, hs]

lemma integral_gauss3_abs_cube (r : Fin 3) :
    ∫ q : Fin 3 → ℝ, |q r| ^ 3 ∂(stdGaussPi (Fin 3)) ≤ 2 := by
  have hrew : ∀ q : Fin 3 → ℝ, |q r| ^ 3 = ∏ i : Fin 3, (if i = r then |q i| ^ 3 else 1) := by
    intro q; simp
  simp_rw [hrew]
  unfold stdGaussPi
  rw [integral_fintype_prod_eq_prod (f := fun (i : Fin 3) (x : ℝ) => if i = r then |x| ^ 3 else 1)]
  have hprod : (∏ i : Fin 3, ∫ x : ℝ, (if i = r then |x| ^ 3 else (1 : ℝ)) ∂gaussianReal 0 1) =
      ∫ x : ℝ, |x| ^ 3 ∂gaussianReal 0 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hrest : ∏ i ∈ Finset.univ.erase r,
        ∫ x : ℝ, (if i = r then |x| ^ 3 else (1 : ℝ)) ∂gaussianReal 0 1 = 1 :=
      Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest, mul_one]; simp
  rw [hprod]
  exact integral_abs_cube_stdGauss_le

lemma integrable_gauss3_abs_cube (r : Fin 3) :
    Integrable (fun q : Fin 3 → ℝ => |q r| ^ 3) (stdGaussPi (Fin 3)) := by
  have h3 : Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) := by
    have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      simpa [pow_two] using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
    have h4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 4).integrable_norm_rpow
        (by norm_num) (by norm_num)
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      have h4eq : |x| ^ 4 = x ^ 4 := by
        have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        rw [this, sq_abs]; ring
      simp [Real.norm_eq_abs, h4eq]
    exact ((h2.add h4).div_const 2).mono' (continuous_abs.pow 3).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) 3)]
        dsimp only [Pi.add_apply]
        have h4eq : |x| ^ 4 = x ^ 4 := by
          have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          rw [this, sq_abs]; ring
        nlinarith [sq_abs x, h4eq, sq_nonneg (|x| * (1 - |x|))])
  have hrew : (fun q : Fin 3 → ℝ => |q r| ^ 3) =
      fun q => ∏ i : Fin 3, (if i = r then |q i| ^ 3 else (1 : ℝ)) := by
    funext q; simp
  rw [hrew]
  unfold stdGaussPi
  refine Integrable.fintype_prod
    (f := fun (i : Fin 3) (x : ℝ) => if i = r then |x| ^ 3 else (1 : ℝ)) fun i => ?_
  by_cases hi : i = r
  · simpa [hi] using h3
  · simp [hi]

lemma expect_gauss3_linear (v c₀ c₁ c₂ : ℝ) :
    ∫ q : Fin 3 → ℝ, (c₀ * (q 0 / Real.sqrt 2) + c₁ * (q 1 / Real.sqrt 2) +
      c₂ * (Real.sqrt v * q 2)) ∂(stdGaussPi (Fin 3)) = 0 := by
  have hrew : (fun q : Fin 3 → ℝ =>
      c₀ * (q 0 / Real.sqrt 2) + c₁ * (q 1 / Real.sqrt 2) + c₂ * (Real.sqrt v * q 2)) =
      fun q => (c₀ / Real.sqrt 2) * q 0 + (c₁ / Real.sqrt 2) * q 1 + (c₂ * Real.sqrt v) * q 2 := by
    funext q; ring
  rw [hrew]
  have i0 : Integrable (fun q : Fin 3 → ℝ => (c₀ / Real.sqrt 2) * q 0) (stdGaussPi (Fin 3)) :=
    (integrable_gauss3_coord 0).const_mul (c₀ / Real.sqrt 2)
  have i1 : Integrable (fun q : Fin 3 → ℝ => (c₁ / Real.sqrt 2) * q 1) (stdGaussPi (Fin 3)) :=
    (integrable_gauss3_coord 1).const_mul (c₁ / Real.sqrt 2)
  have i2 : Integrable (fun q : Fin 3 → ℝ => (c₂ * Real.sqrt v) * q 2) (stdGaussPi (Fin 3)) :=
    (integrable_gauss3_coord 2).const_mul (c₂ * Real.sqrt v)
  have i01 : Integrable (fun q : Fin 3 → ℝ => (c₀ / Real.sqrt 2) * q 0 + (c₁ / Real.sqrt 2) * q 1)
      (stdGaussPi (Fin 3)) := i0.add i1
  rw [integral_add i01 i2, integral_add i0 i1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_gauss3_coord 0, integral_gauss3_coord 1, integral_gauss3_coord 2]
  ring

lemma expect_gauss3_quad {v : ℝ} (hv : 0 ≤ v) (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ∫ q : Fin 3 → ℝ,
      (a₀ * (q 0 / Real.sqrt 2) + a₁ * (q 1 / Real.sqrt 2) + a₂ * (Real.sqrt v * q 2)) *
      (b₀ * (q 0 / Real.sqrt 2) + b₁ * (q 1 / Real.sqrt 2) + b₂ * (Real.sqrt v * q 2))
      ∂(stdGaussPi (Fin 3)) =
      a₀ * b₀ / 2 + a₁ * b₁ / 2 + v * a₂ * b₂ := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv2 : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv
  have hexp : ∀ q : Fin 3 → ℝ,
      (a₀ * (q 0 / Real.sqrt 2) + a₁ * (q 1 / Real.sqrt 2) + a₂ * (Real.sqrt v * q 2)) *
      (b₀ * (q 0 / Real.sqrt 2) + b₁ * (q 1 / Real.sqrt 2) + b₂ * (Real.sqrt v * q 2)) =
      (a₀ * b₀ / 2) * (q 0) ^ 2 + (a₁ * b₁ / 2) * (q 1) ^ 2 + (v * a₂ * b₂) * (q 2) ^ 2 +
      ((a₀ * b₁ + a₁ * b₀) / 2) * (q 0 * q 1) +
      ((a₀ * b₂ + a₂ * b₀) * Real.sqrt v / Real.sqrt 2) * (q 0 * q 2) +
      ((a₁ * b₂ + a₂ * b₁) * Real.sqrt v / Real.sqrt 2) * (q 1 * q 2) := by
    intro q
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq2 : (q 0 / Real.sqrt 2) * (q 0 / Real.sqrt 2) = (q 0) ^ 2 / 2 := by
      field_simp [hne]; rw [h2]
    have hsq1 : (q 1 / Real.sqrt 2) * (q 1 / Real.sqrt 2) = (q 1) ^ 2 / 2 := by
      field_simp [hne]; rw [h2]
    have h01 : (q 0 / Real.sqrt 2) * (q 1 / Real.sqrt 2) = (q 0 * q 1) / 2 := by
      field_simp [hne]; rw [h2]; ring
    have hv' : (Real.sqrt v * q 2) * (Real.sqrt v * q 2) = v * (q 2) ^ 2 := by
      calc (Real.sqrt v * q 2) * (Real.sqrt v * q 2) = (Real.sqrt v) ^ 2 * (q 2) ^ 2 := by ring
        _ = v * (q 2) ^ 2 := by rw [hv2]
    linear_combination (a₀ * b₀) * hsq2 + (a₁ * b₁) * hsq1 + (a₀ * b₁ + a₁ * b₀) * h01 + (a₂ * b₂) * hv'
  simp_rw [hexp]
  have i0 : Integrable (fun q : Fin 3 → ℝ => (a₀ * b₀ / 2) * (q 0) ^ 2) (stdGaussPi (Fin 3)) :=
    (integrable_gauss3_coord_sq 0).const_mul (a₀ * b₀ / 2)
  have i1 : Integrable (fun q : Fin 3 → ℝ => (a₁ * b₁ / 2) * (q 1) ^ 2) (stdGaussPi (Fin 3)) :=
    (integrable_gauss3_coord_sq 1).const_mul (a₁ * b₁ / 2)
  have i2 : Integrable (fun q : Fin 3 → ℝ => (v * a₂ * b₂) * (q 2) ^ 2) (stdGaussPi (Fin 3)) :=
    (integrable_gauss3_coord_sq 2).const_mul (v * a₂ * b₂)
  have i01 : Integrable (fun q : Fin 3 → ℝ => ((a₀ * b₁ + a₁ * b₀) / 2) * (q 0 * q 1)) (stdGaussPi (Fin 3)) :=
    (integrable_gauss3_coord_mul (by decide : (0 : Fin 3) ≠ 1)).const_mul ((a₀ * b₁ + a₁ * b₀) / 2)
  have i02 : Integrable (fun q : Fin 3 → ℝ => ((a₀ * b₂ + a₂ * b₀) * Real.sqrt v / Real.sqrt 2) * (q 0 * q 2))
      (stdGaussPi (Fin 3)) :=
    (integrable_gauss3_coord_mul (by decide : (0 : Fin 3) ≠ 2)).const_mul
      ((a₀ * b₂ + a₂ * b₀) * Real.sqrt v / Real.sqrt 2)
  have i12 : Integrable (fun q : Fin 3 → ℝ => ((a₁ * b₂ + a₂ * b₁) * Real.sqrt v / Real.sqrt 2) * (q 1 * q 2))
      (stdGaussPi (Fin 3)) :=
    (integrable_gauss3_coord_mul (by decide : (1 : Fin 3) ≠ 2)).const_mul
      ((a₁ * b₂ + a₂ * b₁) * Real.sqrt v / Real.sqrt 2)
  have s1 : Integrable (fun q : Fin 3 → ℝ => (a₀ * b₀ / 2) * (q 0) ^ 2 + (a₁ * b₁ / 2) * (q 1) ^ 2)
      (stdGaussPi (Fin 3)) := i0.add i1
  have s2 : Integrable (fun q : Fin 3 → ℝ => (a₀ * b₀ / 2) * (q 0) ^ 2 + (a₁ * b₁ / 2) * (q 1) ^ 2 +
      (v * a₂ * b₂) * (q 2) ^ 2) (stdGaussPi (Fin 3)) := s1.add i2
  have s3 : Integrable (fun q : Fin 3 → ℝ => (a₀ * b₀ / 2) * (q 0) ^ 2 + (a₁ * b₁ / 2) * (q 1) ^ 2 +
      (v * a₂ * b₂) * (q 2) ^ 2 + ((a₀ * b₁ + a₁ * b₀) / 2) * (q 0 * q 1))
      (stdGaussPi (Fin 3)) := s2.add i01
  have s4 : Integrable (fun q : Fin 3 → ℝ => (a₀ * b₀ / 2) * (q 0) ^ 2 + (a₁ * b₁ / 2) * (q 1) ^ 2 +
      (v * a₂ * b₂) * (q 2) ^ 2 + ((a₀ * b₁ + a₁ * b₀) / 2) * (q 0 * q 1) +
      ((a₀ * b₂ + a₂ * b₀) * Real.sqrt v / Real.sqrt 2) * (q 0 * q 2))
      (stdGaussPi (Fin 3)) := s3.add i02
  rw [integral_add s4 i12, integral_add s3 i02, integral_add s2 i01,
      integral_add s1 i2, integral_add i0 i1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_gauss3_coord_sq 0, integral_gauss3_coord_sq 1, integral_gauss3_coord_sq 2,
      integral_gauss3_coord_mul (by decide : (0 : Fin 3) ≠ 1),
      integral_gauss3_coord_mul (by decide : (0 : Fin 3) ≠ 2),
      integral_gauss3_coord_mul (by decide : (1 : Fin 3) ≠ 2)]
  ring

lemma sum_symbol_linear (μ : SymbolLaw) (c₀ c₁ c₂ : ℝ) :
    ∑ z ∈ μ.supp, μ.weight z * (c₀ * z.re + c₁ * z.im + c₂ * (‖z‖ ^ 2 - 1)) = 0 := by
  have hsplit : ∑ z ∈ μ.supp, μ.weight z * (c₀ * z.re + c₁ * z.im + c₂ * (‖z‖ ^ 2 - 1)) =
      c₀ * (∑ z ∈ μ.supp, μ.weight z * z.re) +
      c₁ * (∑ z ∈ μ.supp, μ.weight z * z.im) +
      c₂ * ((∑ z ∈ μ.supp, μ.weight z * ‖z‖ ^ 2) - ∑ z ∈ μ.supp, μ.weight z) := by
    rw [Finset.mul_sum, Finset.mul_sum, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hsplit, μ.expect_re_zero, μ.expect_im_zero, μ.unit_power, μ.sum_weight]
  ring

lemma sum_symbol_quad (μ : SymbolLaw) (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ∑ z ∈ μ.supp, μ.weight z *
      ((a₀ * z.re + a₁ * z.im + a₂ * (‖z‖ ^ 2 - 1)) *
       (b₀ * z.re + b₁ * z.im + b₂ * (‖z‖ ^ 2 - 1))) =
      a₀ * b₀ / 2 + a₁ * b₁ / 2 + μ.energyVar * a₂ * b₂ := by
  have hvar : ∑ z ∈ μ.supp, μ.weight z * (‖z‖ ^ 2 - 1) ^ 2 = μ.energyVar := by
    unfold SymbolLaw.energyVar
    have hexp : ∑ z ∈ μ.supp, μ.weight z * (‖z‖ ^ 2 - 1) ^ 2 =
        (∑ z ∈ μ.supp, μ.weight z * ‖z‖ ^ 4) -
        2 * (∑ z ∈ μ.supp, μ.weight z * ‖z‖ ^ 2) +
        ∑ z ∈ μ.supp, μ.weight z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hexp, μ.unit_power, μ.sum_weight]; ring
  have hsplit : ∑ z ∈ μ.supp, μ.weight z *
      ((a₀ * z.re + a₁ * z.im + a₂ * (‖z‖ ^ 2 - 1)) *
       (b₀ * z.re + b₁ * z.im + b₂ * (‖z‖ ^ 2 - 1))) =
      (a₀ * b₀) * (∑ z ∈ μ.supp, μ.weight z * z.re ^ 2) +
      (a₁ * b₁) * (∑ z ∈ μ.supp, μ.weight z * z.im ^ 2) +
      (a₂ * b₂) * (∑ z ∈ μ.supp, μ.weight z * (‖z‖ ^ 2 - 1) ^ 2) +
      (a₀ * b₁ + a₁ * b₀) * (∑ z ∈ μ.supp, μ.weight z * (z.re * z.im)) +
      (a₀ * b₂ + a₂ * b₀) * (∑ z ∈ μ.supp, μ.weight z * (z.re * (‖z‖ ^ 2 - 1))) +
      (a₁ * b₂ + a₂ * b₁) * (∑ z ∈ μ.supp, μ.weight z * (z.im * (‖z‖ ^ 2 - 1))) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hsplit, μ.expect_re_sq, μ.expect_im_sq, hvar,
      μ.expect_re_im_zero, μ.expect_re_energy_zero, μ.expect_im_energy_zero]
  ring

/-! ### 2. Leave-One-Out Decomposition of `hybridForm` -/

/-- Leave-one-out base vector at stage `k` with coordinate `i₀` zeroed out. -/
def baseForm {N m : ℕ} (v : ℝ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (i₀ : Fin N)
    (s : Fin N → ℂ) (ω : (Fin N × Fin 3) → ℝ) (j : Fin m) : ℝ :=
  (Real.sqrt (N : ℝ))⁻¹ *
    ((∑ a : Fin N, ∑ b : Fin N,
        if a = b ∨ a = i₀ ∨ b = i₀ then (0 : ℂ)
        else star (hybridSym k s ω a) * H j a b * hybridSym k s ω b).re +
      ∑ a : Fin N, if a = i₀ then (0 : ℝ) else (H j a a).re * hybridDiag v k s ω a)

/-- Leave-one-out linear coefficient `L_j = ∑_{l ≠ i₀} (H_j)_{i₀ l} w_l`. -/
def linCoeff {N m : ℕ} (H : Fin m → Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (i₀ : Fin N)
    (s : Fin N → ℂ) (ω : (Fin N × Fin 3) → ℝ) (j : Fin m) : ℂ :=
  ∑ l : Fin N, if l = i₀ then (0 : ℂ) else H j i₀ l * hybridSym k s ω l

/-- Coordinate-`i₀` increment for a triple `(z, d) : ℂ × ℝ`. -/
def incrVec {N m : ℕ} (H : Fin m → Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (i₀ : Fin N)
    (s : Fin N → ℂ) (ω : (Fin N × Fin 3) → ℝ) (z : ℂ) (d : ℝ) (j : Fin m) : ℝ :=
  (Real.sqrt (N : ℝ))⁻¹ *
    (2 * (linCoeff H k i₀ s ω j).re * z.re +
     2 * (linCoeff H k i₀ s ω j).im * z.im +
     (H j i₀ i₀).re * d)

lemma hybridForm_eq_base_add_incr {N m : ℕ} (v : ℝ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hH_herm : ∀ j, (H j).IsHermitian) {k : ℕ} (hk : k < N)
    (s : Fin N → ℂ) (ω : (Fin N × Fin 3) → ℝ) (j : Fin m) :
    let i₀ : Fin N := ⟨k, hk⟩
    hybridForm v H k s ω j =
      baseForm v H k i₀ s ω j + incrVec H k i₀ s ω (s i₀) (‖s i₀‖ ^ 2 - 1) j ∧
    hybridForm v H (k + 1) s ω j =
      baseForm v H k i₀ s ω j + incrVec H k i₀ s ω (gaussC ω i₀) (Real.sqrt v * ω (i₀, 2)) j := by
  intro i₀
  -- General identity for replacing coordinate i₀ of w and d
  have hgen : ∀ (w : Fin N → ℂ) (d : Fin N → ℝ),
      (∀ l, l ≠ i₀ → w l = hybridSym k s ω l ∧ d l = hybridDiag v k s ω l) →
      (Real.sqrt (N : ℝ))⁻¹ *
        ((∑ a : Fin N, ∑ b : Fin N,
            if a = b then (0 : ℂ) else star (w a) * H j a b * w b).re +
          ∑ a : Fin N, (H j a a).re * d a) =
        baseForm v H k i₀ s ω j + incrVec H k i₀ s ω (w i₀) (d i₀) j := by
    intro w d hagree
    unfold baseForm incrVec
    rw [← mul_add]
    congr 1
    -- Off-diagonal split
    have hoff : (∑ a : Fin N, ∑ b : Fin N,
        if a = b then (0 : ℂ) else star (w a) * H j a b * w b).re =
        (∑ a : Fin N, ∑ b : Fin N,
          if a = b ∨ a = i₀ ∨ b = i₀ then (0 : ℂ)
          else star (hybridSym k s ω a) * H j a b * hybridSym k s ω b).re +
        (2 * (linCoeff H k i₀ s ω j).re * (w i₀).re +
          2 * (linCoeff H k i₀ s ω j).im * (w i₀).im) := by
      have hterm : ∀ a b : Fin N,
          (if a = b then (0 : ℂ) else star (w a) * H j a b * w b) =
          (if a = b ∨ a = i₀ ∨ b = i₀ then (0 : ℂ)
            else star (hybridSym k s ω a) * H j a b * hybridSym k s ω b) +
          (if a = i₀ ∧ b ≠ i₀ then star (w i₀) * H j i₀ b * hybridSym k s ω b else 0) +
          (if b = i₀ ∧ a ≠ i₀ then star (hybridSym k s ω a) * H j a i₀ * w i₀ else 0) := by
        intro a b
        by_cases hab : a = b
        · simp [hab]
        · by_cases ha : a = i₀
          · subst ha
            have hb : b ≠ i₀ := Ne.symm hab
            simp [hab, hb, (hagree b hb).1]
          · by_cases hb : b = i₀
            · subst hb
              simp [hab, (hagree a ha).1]
            · simp [hab, ha, hb, (hagree a ha).1, (hagree b hb).1]
      simp_rw [hterm, Finset.sum_add_distrib, Complex.add_re]
      -- Evaluate the two cross sums
      have hrow : ∑ a : Fin N, ∑ b : Fin N,
          (if a = i₀ ∧ b ≠ i₀ then star (w i₀) * H j i₀ b * hybridSym k s ω b else 0) =
          star (w i₀) * linCoeff H k i₀ s ω j := by
        have h1 : ∀ a : Fin N, (∑ b : Fin N,
            if a = i₀ ∧ b ≠ i₀ then star (w i₀) * H j i₀ b * hybridSym k s ω b else 0) =
            if a = i₀ then star (w i₀) * linCoeff H k i₀ s ω j else 0 := by
          intro a
          by_cases ha : a = i₀
          · subst ha
            simp only [↓reduceIte, true_and, linCoeff, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : b = i₀ <;> simp [hb, mul_assoc]
          · simp [ha]
        simp_rw [h1]; simp
      have hcol : (∑ a : Fin N, ∑ b : Fin N,
          (if b = i₀ ∧ a ≠ i₀ then star (hybridSym k s ω a) * H j a i₀ * w i₀ else 0)).re =
          (star (w i₀) * linCoeff H k i₀ s ω j).re := by
        have h1 : ∑ a : Fin N, ∑ b : Fin N,
            (if b = i₀ ∧ a ≠ i₀ then star (hybridSym k s ω a) * H j a i₀ * w i₀ else 0) =
            star (star (w i₀) * linCoeff H k i₀ s ω j) := by
          have hinner : ∀ a : Fin N, (∑ b : Fin N,
              if b = i₀ ∧ a ≠ i₀ then star (hybridSym k s ω a) * H j a i₀ * w i₀ else 0) =
              if a = i₀ then 0 else star (hybridSym k s ω a) * H j a i₀ * w i₀ := by
            intro a
            by_cases ha : a = i₀
            · simp [ha]
            · simp only [ha, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
              rw [Finset.sum_ite_eq']; simp
          simp_rw [hinner]
          unfold linCoeff
          rw [star_mul, star_star, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a = i₀
          · simp [ha]
          · simp only [ha, ↓reduceIte]
            have hH : H j a i₀ = star (H j i₀ a) := by
              have h := congrFun (congrFun (hH_herm j) a) i₀
              simpa [Matrix.conjTranspose_apply] using h.symm
            rw [hH, star_mul]
        rw [h1, Complex.star_def, Complex.conj_re]
      rw [hrow, hcol]
      have hre : (star (w i₀) * linCoeff H k i₀ s ω j).re =
          (linCoeff H k i₀ s ω j).re * (w i₀).re + (linCoeff H k i₀ s ω j).im * (w i₀).im := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hre]; ring
    -- Diagonal split
    have hdiag : ∑ a : Fin N, (H j a a).re * d a =
        (∑ a : Fin N, if a = i₀ then (0 : ℝ) else (H j a a).re * hybridDiag v k s ω a) +
        (H j i₀ i₀).re * d i₀ := by
      have hterm : ∀ a : Fin N, (H j a a).re * d a =
          (if a = i₀ then (0 : ℝ) else (H j a a).re * hybridDiag v k s ω a) +
          (if a = i₀ then (H j i₀ i₀).re * d i₀ else 0) := by
        intro a; by_cases ha : a = i₀
        · subst ha; simp
        · simp [ha, (hagree a ha).2]
      rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hoff, hdiag]; ring
  constructor
  · have h := hgen (hybridSym k s ω) (hybridDiag v k s ω) (fun l _ => ⟨rfl, rfl⟩)
    unfold hybridForm
    rw [h]
    have h1 : hybridSym k s ω i₀ = s i₀ := by simp [hybridSym, i₀]
    have h2 : hybridDiag v k s ω i₀ = ‖s i₀‖ ^ 2 - 1 := by simp [hybridDiag, i₀]
    rw [h1, h2]
  · have h := hgen (hybridSym (k + 1) s ω) (hybridDiag v (k + 1) s ω) (fun l hl => by
      have hne : l.1 ≠ k := fun h => hl (Fin.ext h)
      have hiff : l.1 < k + 1 ↔ l.1 < k := by omega
      constructor <;> simp [hybridSym, hybridDiag, hiff])
    unfold hybridForm
    rw [h]
    have h1 : hybridSym (k + 1) s ω i₀ = gaussC ω i₀ := by simp [hybridSym, i₀]
    have h2 : hybridDiag v (k + 1) s ω i₀ = Real.sqrt v * ω (i₀, 2) := by simp [hybridDiag, i₀]
    rw [h1, h2]

/-! ### 3. Contraction Entry & Row Bounds -/

lemma contraction_row_sq_le {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH_herm : H.IsHermitian)
    (hH_op : ∀ v : Fin N → ℂ, ∑ i : Fin N, ‖(H.mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (i₀ : Fin N) :
    ∑ l : Fin N, ‖H i₀ l‖ ^ 2 ≤ 1 := by
  let e : Fin N → ℂ := fun i => if i = i₀ then 1 else 0
  have he_norm : ∑ i : Fin N, ‖e i‖ ^ 2 = 1 := by
    have : ∀ i : Fin N, ‖e i‖ ^ 2 = if i = i₀ then 1 else 0 := by
      intro i; by_cases hi : i = i₀ <;> simp [e, hi]
    simp_rw [this]; simp
  have hmul : ∀ l : Fin N, (H.mulVec e) l = H l i₀ := by
    intro l
    simp only [Matrix.mulVec, dotProduct, e, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrow : ∑ l : Fin N, ‖H i₀ l‖ ^ 2 = ∑ l : Fin N, ‖(H.mulVec e) l‖ ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hmul l]
    have h := congrFun (congrFun hH_herm l) i₀
    have h' : H l i₀ = star (H i₀ l) := by simpa [Matrix.conjTranspose_apply] using h.symm
    rw [h', norm_star]
  rw [hrow, ← he_norm]
  exact hH_op e

lemma contraction_diag_re_abs_le {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH_herm : H.IsHermitian)
    (hH_op : ∀ v : Fin N → ℂ, ∑ i : Fin N, ‖(H.mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (i₀ : Fin N) :
    |(H i₀ i₀).re| ≤ 1 := by
  have hsq : ‖H i₀ i₀‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun l : Fin N => ‖H i₀ l‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)).trans
      (contraction_row_sq_le H hH_herm hH_op i₀)
  have hnorm : ‖H i₀ i₀‖ ≤ 1 := by nlinarith [norm_nonneg (H i₀ i₀)]
  exact (Complex.abs_re_le_norm _).trans hnorm

/-! ### 4. Cube Moment of `max_j ‖linCoeff_j‖` -/

lemma expect_max_linCoeff_cube_le {μ : SymbolLaw} {N m : ℕ} (hm : 0 < m)
    (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hH_herm : ∀ j, (H j).IsHermitian)
    (hH_op : ∀ j (v : Fin N → ℂ), ∑ i : Fin N, ‖((H j).mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (k : ℕ) (i₀ : Fin N) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    Integrable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) =>
      (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ p.1 p.2 j‖)) ^ 3)
      (lindebergMeasure μ N) ∧
    ∫ p, (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ p.1 p.2 j‖)) ^ 3
      ∂(lindebergMeasure μ N) ≤
      224 * μ.maxModulus ^ 3 * (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) := by
  intro hne
  let Xre : Fin m → ((Fin N → ℂ) × ((Fin N × Fin 3) → ℝ)) → ℝ :=
    fun j p => (linCoeff H k i₀ p.1 p.2 j).re
  let Xim : Fin m → ((Fin N → ℂ) × ((Fin N × Fin 3) → ℝ)) → ℝ :=
    fun j p => (linCoeff H k i₀ p.1 p.2 j).im
  -- Measurability & integrability of exp(t * X)
  have hmeas_sym : ∀ l : Fin N,
      Measurable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) => hybridSym k p.1 p.2 l) := by
    intro l
    unfold hybridSym
    by_cases hl : l.1 < k
    · simp only [hl, ↓reduceIte]
      unfold gaussC
      have h0 : Measurable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) => p.2 (l, 0)) :=
        (measurable_pi_apply (l, 0)).comp measurable_snd
      have h1 : Measurable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) => p.2 (l, 1)) :=
        (measurable_pi_apply (l, 1)).comp measurable_snd
      exact (Complex.measurable_ofReal.comp (h0.div_const _)).add
        ((Complex.measurable_ofReal.comp (h1.div_const _)).mul measurable_const)
    · simp only [hl, ↓reduceIte]
      exact (measurable_pi_apply l).comp measurable_fst
  have hmeas_lin : ∀ j : Fin m,
      Measurable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) => linCoeff H k i₀ p.1 p.2 j) := by
    intro j
    unfold linCoeff
    exact Finset.measurable_sum Finset.univ fun l _ => by
      by_cases hl : l = i₀
      · simp [hl]
      · simp only [hl, ↓reduceIte]
        exact measurable_const.mul (hmeas_sym l)
  -- Helper: integrability of exp(t * ∑_l Re(a_l * hybridSym k s ω l))
  have hint_exp : ∀ (a : Fin N → ℂ) (t : ℝ),
      Integrable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) =>
        Real.exp (t * ∑ l : Fin N, (a l * hybridSym k p.1 p.2 l).re))
        (lindebergMeasure μ N) := by
    intro a t
    let fS : (Fin N → ℂ) → ℝ := fun s =>
      Real.exp (t * ∑ l : Fin N, if l.1 < k then 0 else (a l * s l).re)
    let fG : ((Fin N × Fin 3) → ℝ) → ℝ := fun ω =>
      Real.exp (t * ∑ l : Fin N, if l.1 < k then (a l * gaussC ω l).re else 0)
    have hfac : (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) =>
        Real.exp (t * ∑ l : Fin N, (a l * hybridSym k p.1 p.2 l).re)) =
        fun p => fS p.1 * fG p.2 := by
      funext ⟨s, ω⟩
      dsimp [fS, fG]
      rw [← Real.exp_add, ← mul_add, ← Finset.sum_add_distrib]
      congr 2
      refine Finset.sum_congr rfl fun l _ => by unfold hybridSym; split_ifs <;> ring
    rw [hfac]
    have hfS_int : Integrable fS (μ.payloadMeasure N) := by
      rw [payloadMeasure_eq_sum_dirac, Measure.sum_fintype]
      have hS : ∀ (S : Finset {s // s ∈ μ.payloadSupp N}),
          Integrable fS (∑ s ∈ S, ENNReal.ofReal (μ.payloadWeight N s.1) • Measure.dirac s.1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          exact ((integrable_dirac (a := a.1) (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih
      exact hS Finset.univ
    have hfG_int : Integrable fG (stdGaussPi (Fin N × Fin 3)) := by
      let aG : Fin N → ℂ := fun l => if l.1 < k then a l else 0
      let c : Fin N × Fin 3 → ℝ := fun ⟨l, r⟩ =>
        if r = 0 then t * (aG l).re / Real.sqrt 2
        else if r = 1 then -(t * (aG l).im / Real.sqrt 2)
        else 0
      have hrew : fG = fun ω => ∏ p : Fin N × Fin 3, Real.exp (c p * ω p) := by
        funext ω
        rw [← Real.exp_sum, Fintype.sum_prod_type]
        dsimp [fG]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l.1 < k
        · simp [Fin.sum_univ_three, c, aG, hl, gaussC, Complex.mul_re]; ring
        · simp [c, aG, hl]
      rw [hrew]
      unfold stdGaussPi
      refine Integrable.fintype_prod (f := fun (p : Fin N × Fin 3) (x : ℝ) => Real.exp (c p * x))
        fun p => integrable_exp_mul_gaussianReal (c p)
    exact hfS_int.mul_prod hfG_int
  -- MGF bounds for Xre and Xim
  have hmgf_re : ∀ j (t : ℝ),
      Integrable (fun p => Real.exp (t * Xre j p)) (lindebergMeasure μ N) ∧
      ∫ p, Real.exp (t * Xre j p) ∂(lindebergMeasure μ N) ≤
        Real.exp (t ^ 2 * μ.maxModulus ^ 2 / 2) := by
    intro j t
    let a : Fin N → ℂ := fun l => if l = i₀ then 0 else H j i₀ l
    have hXeq : ∀ p, Xre j p = ∑ l : Fin N, (a l * hybridSym k p.1 p.2 l).re := by
      intro p; dsimp [Xre, linCoeff, a]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
    simp_rw [hXeq]
    refine ⟨hint_exp a t, ?_⟩
    have ha_norm : ∑ l : Fin N, ‖a l‖ ^ 2 ≤ 1 := by
      calc ∑ l : Fin N, ‖a l‖ ^ 2
          ≤ ∑ l : Fin N, ‖H j i₀ l‖ ^ 2 := Finset.sum_le_sum fun l _ => by
            dsimp [a]; split_ifs <;> [simp; exact le_refl _]
        _ ≤ 1 := contraction_row_sq_le (H j) (hH_herm j) (hH_op j) i₀
    calc ∫ p, Real.exp (t * ∑ l : Fin N, (a l * hybridSym k p.1 p.2 l).re) ∂(lindebergMeasure μ N)
        ≤ Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ l : Fin N, ‖a l‖ ^ 2) / 2) :=
          mgf_hybrid_linear_sum_le k a t
      _ ≤ Real.exp (t ^ 2 * μ.maxModulus ^ 2 / 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ t ^ 2 * μ.maxModulus ^ 2 := by positivity
          nlinarith
  have hmgf_im : ∀ j (t : ℝ),
      Integrable (fun p => Real.exp (t * Xim j p)) (lindebergMeasure μ N) ∧
      ∫ p, Real.exp (t * Xim j p) ∂(lindebergMeasure μ N) ≤
        Real.exp (t ^ 2 * μ.maxModulus ^ 2 / 2) := by
    intro j t
    let a : Fin N → ℂ := fun l => if l = i₀ then 0 else (-Complex.I) * H j i₀ l
    have hXeq : ∀ p, Xim j p = ∑ l : Fin N, (a l * hybridSym k p.1 p.2 l).re := by
      intro p; dsimp [Xim, linCoeff, a]
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun l _ => by
        by_cases hl : l = i₀
        · simp [hl]
        · simp [hl, Complex.mul_re, Complex.mul_im]
    simp_rw [hXeq]
    refine ⟨hint_exp a t, ?_⟩
    have ha_norm : ∑ l : Fin N, ‖a l‖ ^ 2 ≤ 1 := by
      calc ∑ l : Fin N, ‖a l‖ ^ 2
          ≤ ∑ l : Fin N, ‖H j i₀ l‖ ^ 2 := Finset.sum_le_sum fun l _ => by
            dsimp [a]; split_ifs
            · simp
            · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        _ ≤ 1 := contraction_row_sq_le (H j) (hH_herm j) (hH_op j) i₀
    calc ∫ p, Real.exp (t * ∑ l : Fin N, (a l * hybridSym k p.1 p.2 l).re) ∂(lindebergMeasure μ N)
        ≤ Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ l : Fin N, ‖a l‖ ^ 2) / 2) :=
          mgf_hybrid_linear_sum_le k a t
      _ ≤ Real.exp (t ^ 2 * μ.maxModulus ^ 2 / 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ t ^ 2 * μ.maxModulus ^ 2 := by positivity
          nlinarith
  have hre_bound := expect_max_abs_cube_le_of_mgf hm μ.maxModulus_pos Xre
    (fun j => (Complex.measurable_re.comp (hmeas_lin j)).aestronglyMeasurable)
    (fun j t => (hmgf_re j t).1) (fun j t => (hmgf_re j t).2)
  have him_bound := expect_max_abs_cube_le_of_mgf hm μ.maxModulus_pos Xim
    (fun j => (Complex.measurable_im.comp (hmeas_lin j)).aestronglyMeasurable)
    (fun j t => (hmgf_im j t).1) (fun j t => (hmgf_im j t).2)
  -- Pointwise: (max_j ‖L_j‖)³ ≤ 4 * ((max_j |Re L_j|)³ + (max_j |Im L_j|)³)
  let Mre : ((Fin N → ℂ) × ((Fin N × Fin 3) → ℝ)) → ℝ :=
    fun p => Finset.univ.sup' hne (fun j => |Xre j p|)
  let Mim : ((Fin N → ℂ) × ((Fin N × Fin 3) → ℝ)) → ℝ :=
    fun p => Finset.univ.sup' hne (fun j => |Xim j p|)
  let Mnorm : ((Fin N → ℂ) × ((Fin N × Fin 3) → ℝ)) → ℝ :=
    fun p => Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ p.1 p.2 j‖)
  have hpt : ∀ p, (Mnorm p) ^ 3 ≤ 4 * ((Mre p) ^ 3 + (Mim p) ^ 3) := by
    intro p
    have hle : Mnorm p ≤ Mre p + Mim p := by
      refine Finset.sup'_le hne _ fun j _ => ?_
      have h1 : ‖linCoeff H k i₀ p.1 p.2 j‖ ≤ |Xre j p| + |Xim j p| := by
        have hsq : ‖linCoeff H k i₀ p.1 p.2 j‖ ^ 2 = (Xre j p) ^ 2 + (Xim j p) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [Xre, Xim]; ring
        have h2 : (|Xre j p| + |Xim j p|) ^ 2 =
            (Xre j p) ^ 2 + (Xim j p) ^ 2 + 2 * |Xre j p| * |Xim j p| := by
          rw [add_sq, sq_abs, sq_abs]; ring
        nlinarith [norm_nonneg (linCoeff H k i₀ p.1 p.2 j), abs_nonneg (Xre j p),
          abs_nonneg (Xim j p), mul_nonneg (abs_nonneg (Xre j p)) (abs_nonneg (Xim j p))]
      exact h1.trans (add_le_add (Finset.le_sup' (fun j => |Xre j p|) (Finset.mem_univ j))
        (Finset.le_sup' (fun j => |Xim j p|) (Finset.mem_univ j)))
    have hMnorm_nn : 0 ≤ Mnorm p :=
      (norm_nonneg _).trans (Finset.le_sup' (fun j => ‖linCoeff H k i₀ p.1 p.2 j‖) (Finset.mem_univ ⟨0, hm⟩))
    have hMre_nn : 0 ≤ Mre p :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j => |Xre j p|) (Finset.mem_univ ⟨0, hm⟩))
    have hMim_nn : 0 ≤ Mim p :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j => |Xim j p|) (Finset.mem_univ ⟨0, hm⟩))
    exact (pow_le_pow_left₀ hMnorm_nn hle 3).trans (add_cube_le_four_mul hMre_nn hMim_nn)
  -- Integrability of Mre³, Mim³, Mnorm³
  have hint_Mre : Integrable (fun p => (Mre p) ^ 3) (lindebergMeasure μ N) := by
    have hpt1 : ∀ p, (Mre p) ^ 3 ≤ 6 * ∑ j : Fin m, (Real.exp (Xre j p) + Real.exp ((-1 : ℝ) * Xre j p)) := by
      intro p
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j => |Xre j p|)
      have h1 : (Mre p) ^ 3 ≤ 6 * Real.exp (Mre p) := by
        have h := max_zero_cube_le_exp (by norm_num : (0 : ℝ) < 1) (Mre p)
        have hnn : 0 ≤ Mre p :=
          (abs_nonneg _).trans (Finset.le_sup' (fun j => |Xre j p|) (Finset.mem_univ ⟨0, hm⟩))
        simpa [max_eq_left hnn] using h
      have h2 : Real.exp (Mre p) ≤ Real.exp (Xre j₀ p) + Real.exp ((-1 : ℝ) * Xre j₀ p) := by
        have hMeq : Mre p = |Xre j₀ p| := hj₀
        rw [hMeq]
        rcases le_or_gt 0 (Xre j₀ p) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-1 : ℝ) * Xre j₀ p)]
        · rw [abs_of_neg h, show -Xre j₀ p = (-1 : ℝ) * Xre j₀ p by ring]
          linarith [Real.exp_pos (Xre j₀ p)]
      have h3 : Real.exp (Xre j₀ p) + Real.exp ((-1 : ℝ) * Xre j₀ p) ≤
          ∑ j : Fin m, (Real.exp (Xre j p) + Real.exp ((-1 : ℝ) * Xre j p)) :=
        Finset.single_le_sum (f := fun j => Real.exp (Xre j p) + Real.exp ((-1 : ℝ) * Xre j p))
          (fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ j₀)
      linarith
    have hdom : Integrable (fun p => 6 * ∑ j : Fin m,
        (Real.exp (Xre j p) + Real.exp ((-1 : ℝ) * Xre j p))) (lindebergMeasure μ N) :=
      (integrable_finsetSum Finset.univ fun j _ =>
        ((hmgf_re j 1).1.congr (Filter.Eventually.of_forall fun p => by dsimp only; rw [one_mul])).add
          (hmgf_re j (-1)).1).const_mul 6
    have hmeas_Mre : AEStronglyMeasurable (fun p => (Mre p) ^ 3) (lindebergMeasure μ N) := by
      have h' : ∀ j, AEStronglyMeasurable (fun p => |Xre j p|) (lindebergMeasure μ N) :=
        fun j => (Complex.measurable_re.comp (hmeas_lin j)).norm.aestronglyMeasurable
      have hsup : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
          AEStronglyMeasurable (fun p => s.sup' hs (fun j => |Xre j p|)) (lindebergMeasure μ N) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | insert a s ha ih =>
          intro _
          by_cases hs : s.Nonempty
          · have heq : (fun p => (insert a s).sup' (Finset.insert_nonempty a s) (fun j => |Xre j p|)) =
                (fun p => max |Xre a p| (s.sup' hs (fun j => |Xre j p|))) := by
              funext p; exact Finset.sup'_insert hs (fun j => |Xre j p|)
            rw [heq]; exact continuous_max.comp_aestronglyMeasurable ((h' a).prodMk (ih hs))
          · have heq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            subst heq; simpa using h' a
      exact (hsup Finset.univ hne).pow 3
    exact hdom.mono' hmeas_Mre (Filter.Eventually.of_forall fun p => by
      have hnn : 0 ≤ Mre p :=
        (abs_nonneg _).trans (Finset.le_sup' (fun j => |Xre j p|) (Finset.mem_univ ⟨0, hm⟩))
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 3)]
      exact hpt1 p)
  have hint_Mim : Integrable (fun p => (Mim p) ^ 3) (lindebergMeasure μ N) := by
    have hpt1 : ∀ p, (Mim p) ^ 3 ≤ 6 * ∑ j : Fin m, (Real.exp (Xim j p) + Real.exp ((-1 : ℝ) * Xim j p)) := by
      intro p
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j => |Xim j p|)
      have h1 : (Mim p) ^ 3 ≤ 6 * Real.exp (Mim p) := by
        have h := max_zero_cube_le_exp (by norm_num : (0 : ℝ) < 1) (Mim p)
        have hnn : 0 ≤ Mim p :=
          (abs_nonneg _).trans (Finset.le_sup' (fun j => |Xim j p|) (Finset.mem_univ ⟨0, hm⟩))
        simpa [max_eq_left hnn] using h
      have h2 : Real.exp (Mim p) ≤ Real.exp (Xim j₀ p) + Real.exp ((-1 : ℝ) * Xim j₀ p) := by
        have hMeq : Mim p = |Xim j₀ p| := hj₀
        rw [hMeq]
        rcases le_or_gt 0 (Xim j₀ p) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-1 : ℝ) * Xim j₀ p)]
        · rw [abs_of_neg h, show -Xim j₀ p = (-1 : ℝ) * Xim j₀ p by ring]
          linarith [Real.exp_pos (Xim j₀ p)]
      have h3 : Real.exp (Xim j₀ p) + Real.exp ((-1 : ℝ) * Xim j₀ p) ≤
          ∑ j : Fin m, (Real.exp (Xim j p) + Real.exp ((-1 : ℝ) * Xim j p)) :=
        Finset.single_le_sum (f := fun j => Real.exp (Xim j p) + Real.exp ((-1 : ℝ) * Xim j p))
          (fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ j₀)
      linarith
    have hdom : Integrable (fun p => 6 * ∑ j : Fin m,
        (Real.exp (Xim j p) + Real.exp ((-1 : ℝ) * Xim j p))) (lindebergMeasure μ N) :=
      (integrable_finsetSum Finset.univ fun j _ =>
        ((hmgf_im j 1).1.congr (Filter.Eventually.of_forall fun p => by dsimp only; rw [one_mul])).add
          (hmgf_im j (-1)).1).const_mul 6
    have hmeas_Mim : AEStronglyMeasurable (fun p => (Mim p) ^ 3) (lindebergMeasure μ N) := by
      have h' : ∀ j, AEStronglyMeasurable (fun p => |Xim j p|) (lindebergMeasure μ N) :=
        fun j => (Complex.measurable_im.comp (hmeas_lin j)).norm.aestronglyMeasurable
      have hsup : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
          AEStronglyMeasurable (fun p => s.sup' hs (fun j => |Xim j p|)) (lindebergMeasure μ N) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | insert a s ha ih =>
          intro _
          by_cases hs : s.Nonempty
          · have heq : (fun p => (insert a s).sup' (Finset.insert_nonempty a s) (fun j => |Xim j p|)) =
                (fun p => max |Xim a p| (s.sup' hs (fun j => |Xim j p|))) := by
              funext p; exact Finset.sup'_insert hs (fun j => |Xim j p|)
            rw [heq]; exact continuous_max.comp_aestronglyMeasurable ((h' a).prodMk (ih hs))
          · have heq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            subst heq; simpa using h' a
      exact (hsup Finset.univ hne).pow 3
    exact hdom.mono' hmeas_Mim (Filter.Eventually.of_forall fun p => by
      have hnn : 0 ≤ Mim p :=
        (abs_nonneg _).trans (Finset.le_sup' (fun j => |Xim j p|) (Finset.mem_univ ⟨0, hm⟩))
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 3)]
      exact hpt1 p)
  have hmeas_Mnorm : AEStronglyMeasurable (fun p => (Mnorm p) ^ 3) (lindebergMeasure μ N) := by
    have hsup : AEStronglyMeasurable Mnorm (lindebergMeasure μ N) := by
      have h' : ∀ j, AEStronglyMeasurable (fun p => ‖linCoeff H k i₀ p.1 p.2 j‖) (lindebergMeasure μ N) :=
        fun j => (hmeas_lin j).norm.aestronglyMeasurable
      have : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
          AEStronglyMeasurable (fun p => s.sup' hs (fun j => ‖linCoeff H k i₀ p.1 p.2 j‖))
            (lindebergMeasure μ N) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | insert a s ha ih =>
          intro _
          by_cases hs : s.Nonempty
          · have heq : (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) =>
                (insert a s).sup' (Finset.insert_nonempty a s)
                (fun j => ‖linCoeff H k i₀ p.1 p.2 j‖)) =
                (fun p => max ‖linCoeff H k i₀ p.1 p.2 a‖
                  (s.sup' hs (fun j => ‖linCoeff H k i₀ p.1 p.2 j‖))) := by
              funext p; exact Finset.sup'_insert hs (fun j => ‖linCoeff H k i₀ p.1 p.2 j‖)
            rw [heq]
            exact continuous_max.comp_aestronglyMeasurable ((h' a).prodMk (ih hs))
          · have heq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            subst heq; simpa using h' a
      exact this Finset.univ hne
    exact hsup.pow 3
  have hint_Mnorm : Integrable (fun p => (Mnorm p) ^ 3) (lindebergMeasure μ N) :=
    ((hint_Mre.add hint_Mim).const_mul 4).mono' hmeas_Mnorm (Filter.Eventually.of_forall fun p => by
      have hnn : 0 ≤ Mnorm p :=
        (norm_nonneg _).trans (Finset.le_sup' (fun j => ‖linCoeff H k i₀ p.1 p.2 j‖) (Finset.mem_univ ⟨0, hm⟩))
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 3)]
      exact hpt p)
  refine ⟨hint_Mnorm, ?_⟩
  calc ∫ p, (Mnorm p) ^ 3 ∂(lindebergMeasure μ N)
      ≤ ∫ p, 4 * ((Mre p) ^ 3 + (Mim p) ^ 3) ∂(lindebergMeasure μ N) :=
        integral_mono hint_Mnorm ((hint_Mre.add hint_Mim).const_mul 4) hpt
    _ = 4 * ((∫ p, (Mre p) ^ 3 ∂(lindebergMeasure μ N)) +
          ∫ p, (Mim p) ^ 3 ∂(lindebergMeasure μ N)) := by
        rw [integral_const_mul, integral_add hint_Mre hint_Mim]
    _ ≤ 4 * (28 * μ.maxModulus ^ 3 * (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) +
          28 * μ.maxModulus ^ 3 * (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hre_bound him_bound) (by norm_num)
    _ = 224 * μ.maxModulus ^ 3 * (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) := by ring

/-! ### 5. Single-Step Replacement & Full Lindeberg Bound -/

/-- Explicit constant in the Lindeberg replacement bound, depending only on `μ.maxModulus`. -/
def lindebergConst (μ : SymbolLaw) : ℝ :=
  40320 * (8 * (μ.maxModulus ^ 3 + 8) * (224 * μ.maxModulus ^ 3) +
    ((μ.maxModulus ^ 2 + 1) ^ 3 + 2))

lemma lindebergConst_nonneg (μ : SymbolLaw) : 0 ≤ lindebergConst μ := by
  unfold lindebergConst
  have hb := μ.maxModulus_pos.le
  positivity

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
