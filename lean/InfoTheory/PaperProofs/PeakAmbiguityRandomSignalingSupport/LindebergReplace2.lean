import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.LindebergReplace

/-!
# Lindeberg Single-Step Replacement and Telescoping Bound (Part 2)

This module proves `lindeberg_smooth_diff` (Step 1 of Lemma 1, `lem:compare` in `main.tex`),
factoring the conditional Taylor comparison (`lindeberg_cond_bound`) and coordinate-splitting
Fubini identity (`lindeberg_split_integral`) into small standalone lemmas.
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Conditional One-Coordinate Replacement Bound -/

private lemma lindeberg_cond_bound {μ : SymbolLaw} {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (u : ℝ) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (y : Fin m → ℝ) (L : Fin m → ℂ) (dDiag : Fin m → ℝ) (hd : ∀ j, |dDiag j| ≤ 1) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let wOf : ℂ → ℝ → Fin m → ℝ := fun z d j =>
      (Real.sqrt (N : ℝ))⁻¹ * (2 * (L j).re * z.re + 2 * (L j).im * z.im + dDiag j * d)
    let gOf : (Fin 3 → ℝ) → ℂ := fun q₁ =>
      ((q₁ 0 / Real.sqrt 2 : ℝ) : ℂ) + ((q₁ 1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
    |(∑ z ∈ μ.supp, μ.weight z * psiCutoff u δ β (fun j => y j + wOf z (‖z‖ ^ 2 - 1) j)) -
     (∫ q₁ : Fin 3 → ℝ,
        psiCutoff u δ β (fun j => y j + wOf (gOf q₁) (Real.sqrt μ.energyVar * q₁ 2) j)
        ∂(stdGaussPi (Fin 3)))| ≤
      40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
        (8 * (μ.maxModulus ^ 3 + 8) * (Finset.univ.sup' hne (fun j => ‖L j‖)) ^ 3 +
          ((μ.maxModulus ^ 2 + 1) ^ 3 + 2)) := by
  intro hne wOf gOf
  let C_T : ℝ := 10080 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ)
  have hCT_nn : 0 ≤ C_T := by dsimp [C_T]; positivity
  let M_L : ℝ := Finset.univ.sup' hne (fun j => ‖L j‖)
  have hML_nn : 0 ≤ M_L :=
    (norm_nonneg _).trans (Finset.le_sup' (fun j => ‖L j‖) (Finset.mem_univ ⟨0, hm⟩))
  let wS : ℂ → Fin m → ℝ := fun z => wOf z (‖z‖ ^ 2 - 1)
  let wG : (Fin 3 → ℝ) → Fin m → ℝ := fun q₁ => wOf (gOf q₁) (Real.sqrt μ.energyVar * q₁ 2)
  have hgOf_re : ∀ q₁ : Fin 3 → ℝ, (gOf q₁).re = q₁ 0 / Real.sqrt 2 := fun q₁ => by
    simp [gOf]
  have hgOf_im : ∀ q₁ : Fin 3 → ℝ, (gOf q₁).im = q₁ 1 / Real.sqrt 2 := fun q₁ => by
    simp [gOf]
  have hwG_eq : ∀ (q₁ : Fin 3 → ℝ) (j : Fin m), wG q₁ j =
      (Real.sqrt (N : ℝ))⁻¹ * (2 * (L j).re * (q₁ 0 / Real.sqrt 2) +
        2 * (L j).im * (q₁ 1 / Real.sqrt 2) + dDiag j * (Real.sqrt μ.energyVar * q₁ 2)) := by
    intro q₁ j; dsimp [wG, wOf]; rw [hgOf_re, hgOf_im]
  -- 0th order match
  have h0_eq : ∑ z ∈ μ.supp, μ.weight z * psiCutoff u δ β y =
      ∫ _q₁ : Fin 3 → ℝ, psiCutoff u δ β y ∂(stdGaussPi (Fin 3)) := by
    rw [← Finset.sum_mul, μ.sum_weight, one_mul, integral_const, probReal_univ, one_smul]
  -- 1st order match
  have h1_S : ∑ z ∈ μ.supp, μ.weight z * psiCutoff1 u δ β y (wS z) = 0 := by
    unfold psiCutoff1 smDir1
    have hrew : ∀ z : ℂ,
        smoothCutoff1 ((smoothMax β y - u) / δ) * ((∑ j : Fin m, softmaxW β y j * wS z j) / δ) =
        (smoothCutoff1 ((smoothMax β y - u) / δ) / (δ * Real.sqrt (N : ℝ))) *
          ((∑ j : Fin m, softmaxW β y j * (2 * (L j).re)) * z.re +
           (∑ j : Fin m, softmaxW β y j * (2 * (L j).im)) * z.im +
           (∑ j : Fin m, softmaxW β y j * dDiag j) * (‖z‖ ^ 2 - 1)) := by
      intro z; dsimp [wS, wOf]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew]
    have hpull : ∑ z ∈ μ.supp, μ.weight z *
        ((smoothCutoff1 ((smoothMax β y - u) / δ) / (δ * Real.sqrt (N : ℝ))) *
          ((∑ j : Fin m, softmaxW β y j * (2 * (L j).re)) * z.re +
           (∑ j : Fin m, softmaxW β y j * (2 * (L j).im)) * z.im +
           (∑ j : Fin m, softmaxW β y j * dDiag j) * (‖z‖ ^ 2 - 1))) =
        (smoothCutoff1 ((smoothMax β y - u) / δ) / (δ * Real.sqrt (N : ℝ))) *
        ∑ z ∈ μ.supp, μ.weight z *
          ((∑ j : Fin m, softmaxW β y j * (2 * (L j).re)) * z.re +
           (∑ j : Fin m, softmaxW β y j * (2 * (L j).im)) * z.im +
           (∑ j : Fin m, softmaxW β y j * dDiag j) * (‖z‖ ^ 2 - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    rw [hpull, sum_symbol_linear, mul_zero]
  have h1_G : ∫ q₁ : Fin 3 → ℝ, psiCutoff1 u δ β y (wG q₁) ∂(stdGaussPi (Fin 3)) = 0 := by
    unfold psiCutoff1 smDir1
    have hrew : ∀ q₁ : Fin 3 → ℝ,
        smoothCutoff1 ((smoothMax β y - u) / δ) * ((∑ j : Fin m, softmaxW β y j * wG q₁ j) / δ) =
        (smoothCutoff1 ((smoothMax β y - u) / δ) / (δ * Real.sqrt (N : ℝ))) *
          ((∑ j : Fin m, softmaxW β y j * (2 * (L j).re)) * (q₁ 0 / Real.sqrt 2) +
           (∑ j : Fin m, softmaxW β y j * (2 * (L j).im)) * (q₁ 1 / Real.sqrt 2) +
           (∑ j : Fin m, softmaxW β y j * dDiag j) * (Real.sqrt μ.energyVar * q₁ 2)) := by
      intro q₁; simp_rw [hwG_eq]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew]
    rw [integral_const_mul, expect_gauss3_linear, mul_zero]
  -- Integrability of each Hessian term in wG
  have hint_hess_G : ∀ j r : Fin m,
      Integrable (fun q₁ : Fin 3 → ℝ => psiHess u δ β y j r * wG q₁ j * wG q₁ r / 2)
        (stdGaussPi (Fin 3)) := by
    intro j r
    have hq : (fun q₁ : Fin 3 → ℝ => psiHess u δ β y j r * wG q₁ j * wG q₁ r / 2) =
        fun q₁ => (psiHess u δ β y j r / (2 * (N : ℝ))) *
          ((2 * (L j).re * (2 * (L r).re) / 2) * (q₁ 0) ^ 2 +
           (2 * (L j).im * (2 * (L r).im) / 2) * (q₁ 1) ^ 2 +
           (μ.energyVar * dDiag j * dDiag r) * (q₁ 2) ^ 2 +
           ((2 * (L j).re * (2 * (L r).im) + 2 * (L j).im * (2 * (L r).re)) / 2) * (q₁ 0 * q₁ 1) +
           ((2 * (L j).re * dDiag r + dDiag j * (2 * (L r).re)) * Real.sqrt μ.energyVar / Real.sqrt 2) * (q₁ 0 * q₁ 2) +
           ((2 * (L j).im * dDiag r + dDiag j * (2 * (L r).im)) * Real.sqrt μ.energyVar / Real.sqrt 2) * (q₁ 1 * q₁ 2)) := by
      funext q₁; rw [hwG_eq q₁ j, hwG_eq q₁ r]
      have hN' : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
        rw [← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg N)]
      have h2' : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
      have hv' : Real.sqrt μ.energyVar * Real.sqrt μ.energyVar = μ.energyVar := by
        rw [← sq, Real.sq_sqrt μ.energyVar_nonneg]
      simp only [div_eq_mul_inv]
      have hfactor : ∀ A B : ℝ,
          psiHess u δ β y j r * ((Real.sqrt (N : ℝ))⁻¹ * A) * ((Real.sqrt (N : ℝ))⁻¹ * B) * 2⁻¹ =
          psiHess u δ β y j r * (2 * (N : ℝ))⁻¹ * (A * B) := by
        intro A B
        calc psiHess u δ β y j r * ((Real.sqrt (N : ℝ))⁻¹ * A) * ((Real.sqrt (N : ℝ))⁻¹ * B) * 2⁻¹
            = psiHess u δ β y j r * 2⁻¹ * ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) * (A * B) := by ring
          _ = psiHess u δ β y j r * 2⁻¹ * (N : ℝ)⁻¹ * (A * B) := by rw [hN']
          _ = psiHess u δ β y j r * (2 * (N : ℝ))⁻¹ * (A * B) := by rw [mul_inv]; ring
      rw [hfactor]
      congr 1
      linear_combination
        (4 * (L j).re * (L r).re * (q₁ 0) ^ 2 +
         4 * (L j).im * (L r).im * (q₁ 1) ^ 2 +
         4 * ((L j).re * (L r).im + (L j).im * (L r).re) * q₁ 0 * q₁ 1) * h2' +
        (dDiag j * dDiag r * (q₁ 2) ^ 2) * hv'
    rw [hq]
    exact ((((((integrable_gauss3_coord_sq 0).const_mul _).add
      ((integrable_gauss3_coord_sq 1).const_mul _)).add
      ((integrable_gauss3_coord_sq 2).const_mul _)).add
      ((integrable_gauss3_coord_mul (by decide : (0 : Fin 3) ≠ 1)).const_mul _)).add
      ((integrable_gauss3_coord_mul (by decide : (0 : Fin 3) ≠ 2)).const_mul _)).add
      ((integrable_gauss3_coord_mul (by decide : (1 : Fin 3) ≠ 2)).const_mul _) |>.const_mul _
  -- 2nd order match
  have h2_eq : ∑ z ∈ μ.supp, μ.weight z * (psiCutoff2 u δ β y (wS z) / 2) =
      ∫ q₁ : Fin 3 → ℝ, (psiCutoff2 u δ β y (wG q₁) / 2) ∂(stdGaussPi (Fin 3)) := by
    simp_rw [psiCutoff2_eq_sum_psiHess hm u δ β y]
    have hS2 : ∑ z ∈ μ.supp, μ.weight z *
        ((∑ j : Fin m, ∑ r : Fin m, psiHess u δ β y j r * wS z j * wS z r) / 2) =
        ∑ j : Fin m, ∑ r : Fin m, (psiHess u δ β y j r / (2 * (N : ℝ))) *
          (4 * (L j).re * (L r).re / 2 + 4 * (L j).im * (L r).im / 2 +
            μ.energyVar * dDiag j * dDiag r) := by
      have hstep : ∀ z : ℂ, μ.weight z *
          ((∑ j : Fin m, ∑ r : Fin m, psiHess u δ β y j r * wS z j * wS z r) / 2) =
          ∑ j : Fin m, ∑ r : Fin m, (psiHess u δ β y j r / (2 * (N : ℝ))) *
            (μ.weight z * ((2 * (L j).re * z.re + 2 * (L j).im * z.im + dDiag j * (‖z‖ ^ 2 - 1)) *
              (2 * (L r).re * z.re + 2 * (L r).im * z.im + dDiag r * (‖z‖ ^ 2 - 1)))) := by
        intro z
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [wS, wOf]
        have hNsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
        have hNne : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
        field_simp [hNne]; rw [hNsq]; ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, sum_symbol_quad]
      ring
    have hG2 : ∫ q₁ : Fin 3 → ℝ,
        ((∑ j : Fin m, ∑ r : Fin m, psiHess u δ β y j r * wG q₁ j * wG q₁ r) / 2)
        ∂(stdGaussPi (Fin 3)) =
        ∑ j : Fin m, ∑ r : Fin m, (psiHess u δ β y j r / (2 * (N : ℝ))) *
          (4 * (L j).re * (L r).re / 2 + 4 * (L j).im * (L r).im / 2 +
            μ.energyVar * dDiag j * dDiag r) := by
      have hswap : (fun q₁ : Fin 3 → ℝ =>
          (∑ j : Fin m, ∑ r : Fin m, psiHess u δ β y j r * wG q₁ j * wG q₁ r) / 2) =
          fun q₁ => ∑ j : Fin m, ∑ r : Fin m, (psiHess u δ β y j r * wG q₁ j * wG q₁ r / 2) := by
        funext q₁; simp_rw [Finset.sum_div]
      rw [hswap, integral_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun r _ => hint_hess_G j r]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum Finset.univ fun r _ => hint_hess_G j r]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrew : (fun q₁ : Fin 3 → ℝ => psiHess u δ β y j r * wG q₁ j * wG q₁ r / 2) =
          fun q₁ => (psiHess u δ β y j r / (2 * (N : ℝ))) *
            ((2 * (L j).re * (q₁ 0 / Real.sqrt 2) + 2 * (L j).im * (q₁ 1 / Real.sqrt 2) +
              dDiag j * (Real.sqrt μ.energyVar * q₁ 2)) *
             (2 * (L r).re * (q₁ 0 / Real.sqrt 2) + 2 * (L r).im * (q₁ 1 / Real.sqrt 2) +
              dDiag r * (Real.sqrt μ.energyVar * q₁ 2))) := by
        funext q₁; rw [hwG_eq q₁ j, hwG_eq q₁ r]
        have hNsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
        have hNne : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
        field_simp [hNne]; rw [hNsq]; ring
      rw [hrew, integral_const_mul, expect_gauss3_quad μ.energyVar_nonneg]
      ring
    rw [hS2, hG2]
  -- Pointwise bound on |wOf z d j|
  have hw_bound : ∀ (z : ℂ) (d : ℝ) (j : Fin m),
      |wOf z d j| ≤ (Real.sqrt (N : ℝ))⁻¹ * (2 * ‖z‖ * M_L + |d|) := by
    intro z d j; dsimp [wOf]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hre_eq : 2 * (L j).re * z.re + 2 * (L j).im * z.im = 2 * (star z * L j).re := by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hre_eq]
    have h1 : |2 * (star z * L j).re| ≤ 2 * ‖z‖ * M_L := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcs : |(star z * L j).re| ≤ ‖z‖ * ‖L j‖ := by
        calc |(star z * L j).re| ≤ ‖star z * L j‖ := Complex.abs_re_le_norm _
          _ = ‖z‖ * ‖L j‖ := by rw [norm_mul, norm_star]
      have hLj : ‖L j‖ ≤ M_L := Finset.le_sup' (fun j => ‖L j‖) (Finset.mem_univ j)
      linarith [hcs.trans (mul_le_mul_of_nonneg_left hLj (norm_nonneg z))]
    have h2 : |dDiag j * d| ≤ |d| := by
      rw [abs_mul]
      calc |dDiag j| * |d| ≤ 1 * |d| := mul_le_mul_of_nonneg_right (hd j) (abs_nonneg d)
        _ = |d| := one_mul _
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hcube_N : ((Real.sqrt (N : ℝ))⁻¹) ^ 3 = ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ := by
    have hNsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    have hNne : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
    field_simp [hNne]
    exact hNsq.symm
  -- Remainder functions and bounds
  let ErrS : ℂ → ℝ := fun z =>
    psiCutoff u δ β (fun j => y j + wS z j) - psiCutoff u δ β y -
      psiCutoff1 u δ β y (wS z) - psiCutoff2 u δ β y (wS z) / 2
  let ErrG : (Fin 3 → ℝ) → ℝ := fun q₁ =>
    psiCutoff u δ β (fun j => y j + wG q₁ j) - psiCutoff u δ β y -
      psiCutoff1 u δ β y (wG q₁) - psiCutoff2 u δ β y (wG q₁) / 2
  have hErrS_le : ∀ z ∈ μ.supp, |ErrS z| ≤
      C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
        (8 * μ.maxModulus ^ 3 * M_L ^ 3 + (μ.maxModulus ^ 2 + 1) ^ 3) := by
    intro z hz
    let W : ℝ := (Real.sqrt (N : ℝ))⁻¹ * (2 * ‖z‖ * M_L + |‖z‖ ^ 2 - 1|)
    have hW_nn : 0 ≤ W := by dsimp [W]; positivity
    have ht := psiCutoff_taylor_bound hm u hδ hβ hW_nn y (wS z) (hw_bound z (‖z‖ ^ 2 - 1))
    have hW3 : W ^ 3 ≤ 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
        (8 * μ.maxModulus ^ 3 * M_L ^ 3 + (μ.maxModulus ^ 2 + 1) ^ 3) := by
      dsimp [W]; rw [mul_pow, hcube_N]
      have h1 := add_cube_le_four_mul (by positivity : 0 ≤ 2 * ‖z‖ * M_L) (abs_nonneg (‖z‖ ^ 2 - 1))
      have hz_le : ‖z‖ ≤ μ.maxModulus := μ.norm_le_maxModulus hz
      have h2 : (2 * ‖z‖ * M_L) ^ 3 ≤ 8 * μ.maxModulus ^ 3 * M_L ^ 3 := by
        rw [show (2 * ‖z‖ * M_L) ^ 3 = 8 * ‖z‖ ^ 3 * M_L ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le 3) (by norm_num))
          (pow_nonneg hML_nn 3)
      have h3 : |‖z‖ ^ 2 - 1| ≤ μ.maxModulus ^ 2 + 1 := by
        have hsq : ‖z‖ ^ 2 ≤ μ.maxModulus ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_le 2
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖z‖, sq_nonneg μ.maxModulus]
      have h4 : |‖z‖ ^ 2 - 1| ^ 3 ≤ (μ.maxModulus ^ 2 + 1) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) h3 3
      have h5 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h4) (by norm_num))
      have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹)
      linarith
    exact ht.trans (by
      have := mul_le_mul_of_nonneg_left hW3 hCT_nn
      dsimp [C_T] at this ⊢; linarith)
  have hErrG_le : ∀ q₁ : Fin 3 → ℝ, |ErrG q₁| ≤
      C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
        (8 * (2 * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3)) * M_L ^ 3 + |q₁ 2| ^ 3) := by
    intro q₁
    let W : ℝ := (Real.sqrt (N : ℝ))⁻¹ * (2 * ‖gOf q₁‖ * M_L + |Real.sqrt μ.energyVar * q₁ 2|)
    have hW_nn : 0 ≤ W := by dsimp [W]; positivity
    have ht := psiCutoff_taylor_bound hm u hδ hβ hW_nn y (wG q₁)
      (hw_bound (gOf q₁) (Real.sqrt μ.energyVar * q₁ 2))
    have hg_norm : ‖gOf q₁‖ ≤ |q₁ 0| / Real.sqrt 2 + |q₁ 1| / Real.sqrt 2 := by
      have hsq : ‖gOf q₁‖ ^ 2 = (q₁ 0 / Real.sqrt 2) ^ 2 + (q₁ 1 / Real.sqrt 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hgOf_re, hgOf_im]; ring
      have h2 : (|q₁ 0| / Real.sqrt 2 + |q₁ 1| / Real.sqrt 2) ^ 2 =
          (q₁ 0 / Real.sqrt 2) ^ 2 + (q₁ 1 / Real.sqrt 2) ^ 2 +
            2 * (|q₁ 0| / Real.sqrt 2) * (|q₁ 1| / Real.sqrt 2) := by
        rw [add_sq, div_pow, div_pow, sq_abs, sq_abs, ← div_pow, ← div_pow]; ring
      nlinarith [norm_nonneg (gOf q₁), div_nonneg (abs_nonneg (q₁ 0)) (Real.sqrt_nonneg 2),
        div_nonneg (abs_nonneg (q₁ 1)) (Real.sqrt_nonneg 2),
        mul_nonneg (div_nonneg (abs_nonneg (q₁ 0)) (Real.sqrt_nonneg 2))
          (div_nonneg (abs_nonneg (q₁ 1)) (Real.sqrt_nonneg 2))]
    have hg3 : ‖gOf q₁‖ ^ 3 ≤ 2 * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg (gOf q₁)) hg_norm 3
      have h2 := add_cube_le_four_mul (div_nonneg (abs_nonneg (q₁ 0)) (Real.sqrt_nonneg 2))
        (div_nonneg (abs_nonneg (q₁ 1)) (Real.sqrt_nonneg 2))
      have h2sqrt : (Real.sqrt 2) ^ 3 ≥ 2 := by
        have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hge1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        nlinarith [show (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring]
      have hdiv : 4 * ((|q₁ 0| / Real.sqrt 2) ^ 3 + (|q₁ 1| / Real.sqrt 2) ^ 3) ≤
          2 * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3) := by
        rw [div_pow, div_pow, ← add_div]
        have hnn : 0 ≤ |q₁ 0| ^ 3 + |q₁ 1| ^ 3 := by positivity
        have := div_le_div_of_nonneg_left hnn (by norm_num : (0 : ℝ) < 2) h2sqrt
        linarith
      exact (h1.trans h2).trans hdiv
    have hd3 : |Real.sqrt μ.energyVar * q₁ 2| ^ 3 ≤ |q₁ 2| ^ 3 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
      have hv1 : Real.sqrt μ.energyVar ≤ 1 := by
        rw [Real.sqrt_le_one]; exact μ.energyVar_le_one
      have hv3 : (Real.sqrt μ.energyVar) ^ 3 ≤ 1 :=
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hv1 3).trans (by norm_num)
      nlinarith [pow_nonneg (abs_nonneg (q₁ 2)) 3]
    have hW3 : W ^ 3 ≤ 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
        (8 * (2 * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3)) * M_L ^ 3 + |q₁ 2| ^ 3) := by
      dsimp [W]; rw [mul_pow, hcube_N]
      have h1 := add_cube_le_four_mul (by positivity : 0 ≤ 2 * ‖gOf q₁‖ * M_L)
        (abs_nonneg (Real.sqrt μ.energyVar * q₁ 2))
      have h2 : (2 * ‖gOf q₁‖ * M_L) ^ 3 ≤ 8 * (2 * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3)) * M_L ^ 3 := by
        rw [show (2 * ‖gOf q₁‖ * M_L) ^ 3 = 8 * ‖gOf q₁‖ ^ 3 * M_L ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg3 (by norm_num))
          (pow_nonneg hML_nn 3)
      have h5 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 hd3) (by norm_num))
      have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹)
      linarith
    exact ht.trans (by
      have := mul_le_mul_of_nonneg_left hW3 hCT_nn
      dsimp [C_T] at this ⊢; linarith)
  -- Integrability of psiG, psi1G, psi2G
  have hint_psiG : Integrable (fun q₁ : Fin 3 → ℝ => psiCutoff u δ β (fun j => y j + wG q₁ j))
      (stdGaussPi (Fin 3)) := by
    have hmeas : Measurable (fun q₁ : Fin 3 → ℝ => psiCutoff u δ β (fun j => y j + wG q₁ j)) := by
      refine (psiCutoff_continuous hm u δ β).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
      simp_rw [hwG_eq]
      have m0 : Measurable (fun q₁ : Fin 3 → ℝ => q₁ 0) := measurable_pi_apply 0
      have m1 : Measurable (fun q₁ : Fin 3 → ℝ => q₁ 1) := measurable_pi_apply 1
      have m2 : Measurable (fun q₁ : Fin 3 → ℝ => q₁ 2) := measurable_pi_apply 2
      fun_prop
    exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q₁ => by
        have hb := psiCutoff_mem_Icc u δ β (fun j => y j + wG q₁ j)
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  have hint_psi1G : Integrable (fun q₁ : Fin 3 → ℝ => psiCutoff1 u δ β y (wG q₁))
      (stdGaussPi (Fin 3)) := by
    unfold psiCutoff1 smDir1
    have hrew : (fun q₁ : Fin 3 → ℝ =>
        smoothCutoff1 ((smoothMax β y - u) / δ) * ((∑ j : Fin m, softmaxW β y j * wG q₁ j) / δ)) =
        fun q₁ => (smoothCutoff1 ((smoothMax β y - u) / δ) / (δ * Real.sqrt (N : ℝ))) *
          ((∑ j : Fin m, softmaxW β y j * (2 * (L j).re)) / Real.sqrt 2 * q₁ 0 +
           (∑ j : Fin m, softmaxW β y j * (2 * (L j).im)) / Real.sqrt 2 * q₁ 1 +
           (∑ j : Fin m, softmaxW β y j * dDiag j) * Real.sqrt μ.energyVar * q₁ 2) := by
      funext q₁; simp_rw [hwG_eq]
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.sum_div,
          Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    exact ((((integrable_gauss3_coord 0).const_mul _).add
      ((integrable_gauss3_coord 1).const_mul _)).add
      ((integrable_gauss3_coord 2).const_mul _)).const_mul _
  have hint_psi2G : Integrable (fun q₁ : Fin 3 → ℝ => psiCutoff2 u δ β y (wG q₁) / 2)
      (stdGaussPi (Fin 3)) := by
    have hrew : (fun q₁ : Fin 3 → ℝ => psiCutoff2 u δ β y (wG q₁) / 2) =
        fun q₁ => ∑ j : Fin m, ∑ r : Fin m, (psiHess u δ β y j r * wG q₁ j * wG q₁ r / 2) := by
      funext q₁; rw [psiCutoff2_eq_sum_psiHess hm u δ β y]; simp_rw [Finset.sum_div]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun r _ => hint_hess_G j r
  have hdiff_eq : (∑ z ∈ μ.supp, μ.weight z * psiCutoff u δ β (fun j => y j + wS z j)) -
      (∫ q₁ : Fin 3 → ℝ, psiCutoff u δ β (fun j => y j + wG q₁ j) ∂(stdGaussPi (Fin 3))) =
      (∑ z ∈ μ.supp, μ.weight z * ErrS z) -
      (∫ q₁ : Fin 3 → ℝ, ErrG q₁ ∂(stdGaussPi (Fin 3))) := by
    have hS_split : ∑ z ∈ μ.supp, μ.weight z * ErrS z =
        (∑ z ∈ μ.supp, μ.weight z * psiCutoff u δ β (fun j => y j + wS z j)) -
        (∑ z ∈ μ.supp, μ.weight z * psiCutoff u δ β y) -
        (∑ z ∈ μ.supp, μ.weight z * psiCutoff1 u δ β y (wS z)) -
        (∑ z ∈ μ.supp, μ.weight z * (psiCutoff2 u δ β y (wS z) / 2)) := by
      dsimp [ErrS]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hG_split : ∫ q₁ : Fin 3 → ℝ, ErrG q₁ ∂(stdGaussPi (Fin 3)) =
        (∫ q₁ : Fin 3 → ℝ, psiCutoff u δ β (fun j => y j + wG q₁ j) ∂(stdGaussPi (Fin 3))) -
        (∫ _q₁ : Fin 3 → ℝ, psiCutoff u δ β y ∂(stdGaussPi (Fin 3))) -
        (∫ q₁ : Fin 3 → ℝ, psiCutoff1 u δ β y (wG q₁) ∂(stdGaussPi (Fin 3))) -
        (∫ q₁ : Fin 3 → ℝ, (psiCutoff2 u δ β y (wG q₁) / 2) ∂(stdGaussPi (Fin 3))) := by
      dsimp [ErrG]
      have hA : Integrable (fun q₁ : Fin 3 → ℝ =>
          psiCutoff u δ β (fun j => y j + wG q₁ j) - psiCutoff u δ β y) (stdGaussPi (Fin 3)) :=
        hint_psiG.sub (integrable_const _)
      have hB : Integrable (fun q₁ : Fin 3 → ℝ =>
          psiCutoff u δ β (fun j => y j + wG q₁ j) - psiCutoff u δ β y -
            psiCutoff1 u δ β y (wG q₁)) (stdGaussPi (Fin 3)) :=
        hA.sub hint_psi1G
      rw [integral_sub hB hint_psi2G, integral_sub hA hint_psi1G,
          integral_sub hint_psiG (integrable_const _)]
    rw [hS_split, hG_split, h0_eq, h1_S, h1_G, h2_eq]; ring
  rw [hdiff_eq]
  have hErrS_int : |∑ z ∈ μ.supp, μ.weight z * ErrS z| ≤
      C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
        (8 * μ.maxModulus ^ 3 * M_L ^ 3 + (μ.maxModulus ^ 2 + 1) ^ 3) := by
    calc |∑ z ∈ μ.supp, μ.weight z * ErrS z|
        ≤ ∑ z ∈ μ.supp, |μ.weight z * ErrS z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ μ.supp, μ.weight z *
            (C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
              (8 * μ.maxModulus ^ 3 * M_L ^ 3 + (μ.maxModulus ^ 2 + 1) ^ 3)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          rw [abs_mul, abs_of_nonneg (μ.weight_nonneg z)]
          exact mul_le_mul_of_nonneg_left (hErrS_le z hz) (μ.weight_nonneg z)
      _ = C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
            (8 * μ.maxModulus ^ 3 * M_L ^ 3 + (μ.maxModulus ^ 2 + 1) ^ 3) := by
          rw [← Finset.sum_mul, μ.sum_weight, one_mul]
  have hErrG_int : |∫ q₁ : Fin 3 → ℝ, ErrG q₁ ∂(stdGaussPi (Fin 3))| ≤
      C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ * (8 * 8 * M_L ^ 3 + 2) := by
    have hint_ErrG : Integrable ErrG (stdGaussPi (Fin 3)) :=
      ((hint_psiG.sub (integrable_const _)).sub hint_psi1G).sub hint_psi2G
    have h1_int : Integrable (fun q₁ : Fin 3 → ℝ =>
        (16 * M_L ^ 3) * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3)) (stdGaussPi (Fin 3)) :=
      ((integrable_gauss3_abs_cube 0).add (integrable_gauss3_abs_cube 1)).const_mul _
    have h2_int : Integrable (fun q₁ : Fin 3 → ℝ =>
        (16 * M_L ^ 3) * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3) + |q₁ 2| ^ 3) (stdGaussPi (Fin 3)) :=
      h1_int.add (integrable_gauss3_abs_cube 2)
    have hint_dom : Integrable (fun q₁ : Fin 3 → ℝ =>
        C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
          (8 * (2 * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3)) * M_L ^ 3 + |q₁ 2| ^ 3))
        (stdGaussPi (Fin 3)) :=
      (h2_int.const_mul (C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹)).congr
        (Filter.Eventually.of_forall fun q₁ => by ring)
    calc |∫ q₁ : Fin 3 → ℝ, ErrG q₁ ∂(stdGaussPi (Fin 3))|
        ≤ ∫ q₁ : Fin 3 → ℝ, |ErrG q₁| ∂(stdGaussPi (Fin 3)) := abs_integral_le_integral_abs
      _ ≤ ∫ q₁ : Fin 3 → ℝ, C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
            (8 * (2 * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3)) * M_L ^ 3 + |q₁ 2| ^ 3) ∂(stdGaussPi (Fin 3)) :=
          integral_mono hint_ErrG.abs hint_dom hErrG_le
      _ = C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
            (16 * M_L ^ 3 * ((∫ q₁, |q₁ 0| ^ 3 ∂(stdGaussPi (Fin 3))) +
              ∫ q₁, |q₁ 1| ^ 3 ∂(stdGaussPi (Fin 3))) +
              ∫ q₁, |q₁ 2| ^ 3 ∂(stdGaussPi (Fin 3))) := by
          rw [integral_const_mul]; congr 1
          have hrew : (fun q₁ : Fin 3 → ℝ =>
              8 * (2 * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3)) * M_L ^ 3 + |q₁ 2| ^ 3) =
              fun q₁ => (16 * M_L ^ 3) * (|q₁ 0| ^ 3 + |q₁ 1| ^ 3) + |q₁ 2| ^ 3 := by
            funext q₁; ring
          rw [hrew, integral_add h1_int (integrable_gauss3_abs_cube 2), integral_const_mul,
              integral_add (integrable_gauss3_abs_cube 0) (integrable_gauss3_abs_cube 1)]
      _ ≤ C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ * (16 * M_L ^ 3 * (2 + 2) + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              (add_le_add (integral_gauss3_abs_cube 0) (integral_gauss3_abs_cube 1)) (by positivity))
            (integral_gauss3_abs_cube 2)
      _ = C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ * (8 * 8 * M_L ^ 3 + 2) := by ring
  calc |(∑ z ∈ μ.supp, μ.weight z * ErrS z) - ∫ q₁, ErrG q₁ ∂(stdGaussPi (Fin 3))|
      ≤ |∑ z ∈ μ.supp, μ.weight z * ErrS z| + |∫ q₁, ErrG q₁ ∂(stdGaussPi (Fin 3))| := abs_sub _ _
    _ ≤ C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
          (8 * μ.maxModulus ^ 3 * M_L ^ 3 + (μ.maxModulus ^ 2 + 1) ^ 3) +
        C_T * 4 * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ * (8 * 8 * M_L ^ 3 + 2) :=
        add_le_add hErrS_int hErrG_int
    _ = 40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
          (8 * (μ.maxModulus ^ 3 + 8) * M_L ^ 3 + ((μ.maxModulus ^ 2 + 1) ^ 3 + 2)) := by
        dsimp [C_T]; ring

/-! ### 2. Coordinate-Splitting Fubini Identity -/

/-- Payload coordinate-splitting equivalence at `i₀ : Fin N`. -/
def splitPayEquiv {N : ℕ} (i₀ : Fin N) :
    (Fin N → ℂ) ≃ ℂ × ({i : Fin N // i ≠ i₀} → ℂ) :=
  { toFun := fun s => (s i₀, fun i => s i.1)
    invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
    left_inv := fun s => by funext i; by_cases h : i = i₀ <;> simp [h]
    right_inv := fun ⟨z, s₂⟩ =>
      Prod.ext (by simp) (funext fun i => by simp [i.2]) }

private lemma integrable_section_of_mem_payloadSupp {μ : SymbolLaw} {N : ℕ}
    {F : (Fin N → ℂ) → ((Fin N × Fin 3) → ℝ) → ℝ}
    (hF : Integrable (fun p => F p.1 p.2) (lindebergMeasure μ N))
    {s : Fin N → ℂ} (hs : s ∈ μ.payloadSupp N) :
    Integrable (fun ω => F s ω) (stdGaussPi (Fin N × Fin 3)) := by
  have hpos : 0 < μ.payloadWeight N s := by
    unfold SymbolLaw.payloadWeight
    exact Finset.prod_pos fun i _ => μ.weight_pos_of_mem _ (Fintype.mem_piFinset.mp hs i)
  have hmeas_sing : (μ.payloadMeasure N) {s} ≠ 0 := by
    rw [payloadMeasure_eq_sum_dirac, Measure.sum_apply _ (measurableSet_singleton s)]
    intro h0
    have hle : ENNReal.ofReal (μ.payloadWeight N s) ≤
        ∑' t : {t // t ∈ μ.payloadSupp N}, (ENNReal.ofReal (μ.payloadWeight N t.1) • Measure.dirac t.1) {s} := by
      have hterm : (ENNReal.ofReal (μ.payloadWeight N s) • Measure.dirac s) {s} =
          ENNReal.ofReal (μ.payloadWeight N s) := by simp
      rw [← hterm]
      exact le_tsum (f := fun t : {t // t ∈ μ.payloadSupp N} =>
        (ENNReal.ofReal (μ.payloadWeight N t.1) • Measure.dirac t.1) {s}) ⟨s, hs⟩
    rw [h0] at hle
    exact absurd (le_antisymm hle (by positivity)) (ENNReal.ofReal_pos.mpr hpos).ne'
  by_contra hnot
  exact hmeas_sing (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hF.prod_right_ae)

private lemma lindeberg_split_integral {μ : SymbolLaw} {N : ℕ} (i₀ : Fin N)
    (F : (Fin N → ℂ) → ((Fin N × Fin 3) → ℝ) → ℝ)
    (hF : Integrable (fun p => F p.1 p.2) (lindebergMeasure μ N)) :
    let S₂ : Finset ({i : Fin N // i ≠ i₀} → ℂ) := Fintype.piFinset fun _ => μ.supp
    let P_rest : Measure (({i : Fin N // i ≠ i₀} × Fin 3) → ℝ) :=
      stdGaussPi ({i : Fin N // i ≠ i₀} × Fin 3)
    ∫ p, F p.1 p.2 ∂(lindebergMeasure μ N) =
      ∑ s₂ ∈ S₂, (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
        ∫ q₂, (∑ z ∈ μ.supp, μ.weight z *
          ∫ q₁, F ((splitPayEquiv i₀).symm (z, s₂)) ((splitGaussEquiv i₀).symm (q₁, q₂))
            ∂(stdGaussPi (Fin 3))) ∂P_rest := by
  intro S₂ P_rest
  rw [integral_prod _ hF, integral_payloadMeasure]
  have hsum_split : ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
        (∫ ω, F s ω ∂(stdGaussPi (Fin N × Fin 3))) =
      ∑ s₂ ∈ S₂, (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
        (∑ z ∈ μ.supp, μ.weight z *
          ∫ ω, F ((splitPayEquiv i₀).symm (z, s₂)) ω ∂(stdGaussPi (Fin N × Fin 3))) := by
    have hbij : ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s *
          (∫ ω, F s ω ∂(stdGaussPi (Fin N × Fin 3))) =
        ∑ p ∈ μ.supp ×ˢ S₂, (μ.weight p.1 * ∏ i : {i : Fin N // i ≠ i₀}, μ.weight (p.2 i)) *
          (∫ ω, F ((splitPayEquiv i₀).symm (p.1, p.2)) ω ∂(stdGaussPi (Fin N × Fin 3))) := by
      refine Finset.sum_equiv (splitPayEquiv i₀) (fun s => ?_) (fun s _ => ?_)
      · simp only [SymbolLaw.payloadSupp, S₂, Finset.mem_product, Fintype.mem_piFinset,
          splitPayEquiv, Equiv.coe_fn_mk]
        constructor
        · intro h; exact ⟨h i₀, fun i => h i.1⟩
        · rintro ⟨h1, h2⟩ i
          by_cases hi : i = i₀
          · subst hi; exact h1
          · exact h2 ⟨i, hi⟩
      · congr 1
        · unfold SymbolLaw.payloadWeight
          rw [← Finset.mul_prod_erase Finset.univ (fun i => μ.weight (s i)) (Finset.mem_univ i₀)]
          congr 1
          refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
            (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        · congr 1; funext ω; congr 1; exact ((splitPayEquiv i₀).left_inv s).symm
    rw [hbij, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hsum_split]
  refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
  congr 1
  have hmem_pair : ∀ z ∈ μ.supp, (splitPayEquiv i₀).symm (z, s₂) ∈ μ.payloadSupp N := by
    intro z hz
    simp only [SymbolLaw.payloadSupp, Fintype.mem_piFinset, splitPayEquiv, Equiv.coe_fn_symm_mk]
    intro i; by_cases hi : i = i₀
    · simp [hi, hz]
    · simp [hi]; exact (Fintype.mem_piFinset.mp hs₂) ⟨i, hi⟩
  have hmp := (measurePreserving_splitGaussEquiv i₀).symm
  have hcomp_int : ∀ z ∈ μ.supp,
      Integrable (fun p : (Fin 3 → ℝ) × (({i : Fin N // i ≠ i₀} × Fin 3) → ℝ) =>
        F ((splitPayEquiv i₀).symm (z, s₂)) ((splitGaussEquiv i₀).symm (p.1, p.2)))
        ((stdGaussPi (Fin 3)).prod P_rest) := fun z hz =>
    (hmp.integrable_comp_emb (splitGaussEquiv i₀).symm.measurableEmbedding).mpr
      (integrable_section_of_mem_payloadSupp hF (hmem_pair z hz))
  have hswap_z : ∀ z ∈ μ.supp,
      ∫ ω, F ((splitPayEquiv i₀).symm (z, s₂)) ω ∂(stdGaussPi (Fin N × Fin 3)) =
        ∫ q₂, (∫ q₁, F ((splitPayEquiv i₀).symm (z, s₂)) ((splitGaussEquiv i₀).symm (q₁, q₂))
          ∂(stdGaussPi (Fin 3))) ∂P_rest := fun z hz => by
    rw [← hmp.integral_comp']
    exact integral_prod_symm _ (hcomp_int z hz)
  calc ∑ z ∈ μ.supp, μ.weight z * ∫ ω, F ((splitPayEquiv i₀).symm (z, s₂)) ω ∂(stdGaussPi (Fin N × Fin 3))
      = ∑ z ∈ μ.supp, ∫ q₂, μ.weight z *
          (∫ q₁, F ((splitPayEquiv i₀).symm (z, s₂)) ((splitGaussEquiv i₀).symm (q₁, q₂))
            ∂(stdGaussPi (Fin 3))) ∂P_rest := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [hswap_z z hz, integral_const_mul]
    _ = ∫ q₂, (∑ z ∈ μ.supp, μ.weight z *
          ∫ q₁, F ((splitPayEquiv i₀).symm (z, s₂)) ((splitGaussEquiv i₀).symm (q₁, q₂))
            ∂(stdGaussPi (Fin 3))) ∂P_rest :=
        (integral_finsetSum μ.supp fun z hz => (hcomp_int z hz).integral_prod_right.const_mul _).symm

/-! ### 3. Single-Step Replacement & Full Lindeberg Bound -/

/-- Single-step Lindeberg bound: replacing coordinate `k` from payload symbol `s_k` to
matched Gaussian triple changes `E[Ψ(hybridForm k)]` by at most
`lindebergConst μ * (1/δ³ + β/δ² + β²/δ) * (2 log(2m) + 2)^{3/2} / N^{3/2}`. -/
lemma lindeberg_one_step {μ : SymbolLaw} {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hH_herm : ∀ j, (H j).IsHermitian)
    (hH_op : ∀ j (v : Fin N → ℂ), ∑ i : Fin N, ‖((H j).mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (u : ℝ) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) {k : ℕ} (hk : k < N) :
    |(∫ p, psiCutoff u δ β (hybridForm μ.energyVar H k p.1 p.2) ∂(lindebergMeasure μ N)) -
      (∫ p, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) p.1 p.2) ∂(lindebergMeasure μ N))| ≤
      lindebergConst μ * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) *
        (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
  let i₀ : Fin N := ⟨k, hk⟩
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let S₂ : Finset ({i : Fin N // i ≠ i₀} → ℂ) := Fintype.piFinset fun _ => μ.supp
  let P_rest : Measure (({i : Fin N // i ≠ i₀} × Fin 3) → ℝ) :=
    stdGaussPi ({i : Fin N // i ≠ i₀} × Fin 3)
  let mkS : ℂ → ({i : Fin N // i ≠ i₀} → ℂ) → (Fin N → ℂ) := fun z s₂ => (splitPayEquiv i₀).symm (z, s₂)
  let mkG : (Fin 3 → ℝ) → (({i : Fin N // i ≠ i₀} × Fin 3) → ℝ) → ((Fin N × Fin 3) → ℝ) :=
    fun q₁ q₂ => (splitGaussEquiv i₀).symm (q₁, q₂)
  let z₀ : ℂ := 0
  let q₀ : Fin 3 → ℝ := 0
  -- Independence of baseForm and linCoeff from coordinate i₀
  have hbase_indep : ∀ z q₁ s₂ q₂,
      baseForm μ.energyVar H k i₀ (mkS z s₂) (mkG q₁ q₂) =
      baseForm μ.energyVar H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) := by
    intro z q₁ s₂ q₂; funext j; unfold baseForm
    refine congrArg ((Real.sqrt (N : ℝ))⁻¹ * ·) (congrArg₂ Add.add (congrArg Complex.re ?_) ?_)
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b ∨ a = i₀ ∨ b = i₀
      · simp [hab]
      · have hcond : ¬ (a = b ∨ a = i₀ ∨ b = i₀) := hab
        have ha : a ≠ i₀ := fun h => hab (Or.inr (Or.inl h))
        have hb : b ≠ i₀ := fun h => hab (Or.inr (Or.inr h))
        simp only [hcond, ↓reduceIte]
        have hwa : hybridSym k (mkS z s₂) (mkG q₁ q₂) a = hybridSym k (mkS z₀ s₂) (mkG q₀ q₂) a := by
          unfold hybridSym gaussC; simp [mkS, mkG, splitPayEquiv, splitGaussEquiv, ha]
        have hwb : hybridSym k (mkS z s₂) (mkG q₁ q₂) b = hybridSym k (mkS z₀ s₂) (mkG q₀ q₂) b := by
          unfold hybridSym gaussC; simp [mkS, mkG, splitPayEquiv, splitGaussEquiv, hb]
        rw [hwa, hwb]
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = i₀
      · simp [ha]
      · simp only [ha, ↓reduceIte]
        have hd : hybridDiag μ.energyVar k (mkS z s₂) (mkG q₁ q₂) a =
            hybridDiag μ.energyVar k (mkS z₀ s₂) (mkG q₀ q₂) a := by
          unfold hybridDiag; simp [mkS, mkG, splitPayEquiv, splitGaussEquiv, ha]
        rw [hd]
  have hlin_indep : ∀ z q₁ s₂ q₂,
      linCoeff H k i₀ (mkS z s₂) (mkG q₁ q₂) =
      linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) := by
    intro z q₁ s₂ q₂; funext j; unfold linCoeff
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = i₀
    · simp [hl]
    · simp only [hl, ↓reduceIte]
      have hw : hybridSym k (mkS z s₂) (mkG q₁ q₂) l = hybridSym k (mkS z₀ s₂) (mkG q₀ q₂) l := by
        unfold hybridSym gaussC; simp [mkS, mkG, splitPayEquiv, splitGaussEquiv, hl]
      rw [hw]
  -- Integrability of bounded measurable Ψ(hybridForm r)
  have hint_psi : ∀ r : ℕ,
      Integrable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) =>
        psiCutoff u δ β (hybridForm μ.energyVar H r p.1 p.2)) (lindebergMeasure μ N) := by
    intro r
    have hmeas : Measurable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) =>
        psiCutoff u δ β (hybridForm μ.energyVar H r p.1 p.2)) := by
      refine (psiCutoff_continuous hm u δ β).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
      have hsym : ∀ a : Fin N,
          Measurable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) => hybridSym r p.1 p.2 a) := by
        intro a; unfold hybridSym
        by_cases ha : a.1 < r
        · simp only [ha, ↓reduceIte]; unfold gaussC
          have m0 : Measurable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) => p.2 (a, (0 : Fin 3))) :=
            (measurable_pi_apply (a, (0 : Fin 3))).comp measurable_snd
          have m1 : Measurable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) => p.2 (a, (1 : Fin 3))) :=
            (measurable_pi_apply (a, (1 : Fin 3))).comp measurable_snd
          exact (Complex.measurable_ofReal.comp (m0.div_const _)).add
            ((Complex.measurable_ofReal.comp (m1.div_const _)).mul measurable_const)
        · simp only [ha, ↓reduceIte]; exact (measurable_pi_apply a).comp measurable_fst
      have hdiag : ∀ a : Fin N,
          Measurable (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) => hybridDiag μ.energyVar r p.1 p.2 a) := by
        intro a; unfold hybridDiag
        by_cases ha : a.1 < r
        · simp only [ha, ↓reduceIte]
          exact measurable_const.mul ((measurable_pi_apply (a, (2 : Fin 3))).comp measurable_snd)
        · simp only [ha, ↓reduceIte]
          exact ((((measurable_pi_apply a).comp measurable_fst).norm).pow_const 2).sub measurable_const
      unfold hybridForm
      refine measurable_const.mul ((Complex.measurable_re.comp ?_).add ?_)
      · exact Finset.measurable_sum Finset.univ fun a _ =>
          Finset.measurable_sum Finset.univ fun b _ => by
            by_cases hab : a = b
            · simp [hab]
            · simp only [hab, ↓reduceIte]
              exact ((Complex.continuous_conj.measurable.comp (hsym a)).mul measurable_const).mul (hsym b)
      · exact Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul (hdiag a)
    exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        have hb := psiCutoff_mem_Icc u δ β (hybridForm μ.energyVar H r p.1 p.2)
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  have hML_all := expect_max_linCoeff_cube_le (μ := μ) hm H hH_herm hH_op k i₀
  let ML_fn : (Fin N → ℂ) → ((Fin N × Fin 3) → ℝ) → ℝ :=
    fun s ω => (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ s ω j‖)) ^ 3
  -- Split integrals for k, k+1, and ML_fn
  have hL := lindeberg_split_integral i₀ (fun s ω => psiCutoff u δ β (hybridForm μ.energyVar H k s ω)) (hint_psi k)
  have hR := lindeberg_split_integral i₀ (fun s ω => psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) s ω)) (hint_psi (k + 1))
  have hML := lindeberg_split_integral i₀ ML_fn hML_all.1
  -- Simplify inner integrals using independence from q₁ / z
  have hL_simp : ∀ s₂ q₂ z q₁,
      hybridForm μ.energyVar H k (mkS z s₂) (mkG q₁ q₂) =
      hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂) := fun s₂ q₂ z q₁ => by
    funext j
    have h1 := (hybridForm_eq_base_add_incr μ.energyVar H hH_herm hk (mkS z s₂) (mkG q₁ q₂) j).1
    have h2 := (hybridForm_eq_base_add_incr μ.energyVar H hH_herm hk (mkS z s₂) (mkG q₀ q₂) j).1
    change hybridForm μ.energyVar H k (mkS z s₂) (mkG q₁ q₂) j =
      baseForm μ.energyVar H k i₀ (mkS z s₂) (mkG q₁ q₂) j +
        incrVec H k i₀ (mkS z s₂) (mkG q₁ q₂) (mkS z s₂ i₀) (‖mkS z s₂ i₀‖ ^ 2 - 1) j at h1
    change hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂) j =
      baseForm μ.energyVar H k i₀ (mkS z s₂) (mkG q₀ q₂) j +
        incrVec H k i₀ (mkS z s₂) (mkG q₀ q₂) (mkS z s₂ i₀) (‖mkS z s₂ i₀‖ ^ 2 - 1) j at h2
    rw [h1, h2, hbase_indep z q₁, hbase_indep z q₀]
    unfold incrVec; rw [hlin_indep z q₁, hlin_indep z q₀]
  have hR_simp : ∀ s₂ q₂ z q₁,
      hybridForm μ.energyVar H (k + 1) (mkS z s₂) (mkG q₁ q₂) =
      hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂) := fun s₂ q₂ z q₁ => by
    funext j
    have h1 := (hybridForm_eq_base_add_incr μ.energyVar H hH_herm hk (mkS z s₂) (mkG q₁ q₂) j).2
    have h2 := (hybridForm_eq_base_add_incr μ.energyVar H hH_herm hk (mkS z₀ s₂) (mkG q₁ q₂) j).2
    change hybridForm μ.energyVar H (k + 1) (mkS z s₂) (mkG q₁ q₂) j =
      baseForm μ.energyVar H k i₀ (mkS z s₂) (mkG q₁ q₂) j +
        incrVec H k i₀ (mkS z s₂) (mkG q₁ q₂) (gaussC (mkG q₁ q₂) i₀) (Real.sqrt μ.energyVar * mkG q₁ q₂ (i₀, 2)) j at h1
    change hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂) j =
      baseForm μ.energyVar H k i₀ (mkS z₀ s₂) (mkG q₁ q₂) j +
        incrVec H k i₀ (mkS z₀ s₂) (mkG q₁ q₂) (gaussC (mkG q₁ q₂) i₀) (Real.sqrt μ.energyVar * mkG q₁ q₂ (i₀, 2)) j at h2
    rw [h1, h2, hbase_indep z q₁, hbase_indep z₀ q₁]
    unfold incrVec; rw [hlin_indep z q₁, hlin_indep z₀ q₁]
  have hL_eq : ∫ p, psiCutoff u δ β (hybridForm μ.energyVar H k p.1 p.2) ∂(lindebergMeasure μ N) =
      ∑ s₂ ∈ S₂, (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
        ∫ q₂, (∑ z ∈ μ.supp, μ.weight z *
          psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂))) ∂P_rest := by
    rw [hL]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun q₂ => ?_)
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    have hconst : ∀ q₁, psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₁ q₂)) =
        psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂)) :=
      fun q₁ => congrArg _ (hL_simp s₂ q₂ z q₁)
    change ∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₁ q₂)) ∂(stdGaussPi (Fin 3)) = _
    simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
  have hR_eq : ∫ p, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) p.1 p.2) ∂(lindebergMeasure μ N) =
      ∑ s₂ ∈ S₂, (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
        ∫ q₂, (∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂))
          ∂(stdGaussPi (Fin 3))) ∂P_rest := by
    rw [hR]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun q₂ => ?_)
    have hconst : ∀ z, ∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z s₂) (mkG q₁ q₂))
        ∂(stdGaussPi (Fin 3)) =
        ∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂))
          ∂(stdGaussPi (Fin 3)) := fun z =>
      integral_congr_ae (Filter.Eventually.of_forall fun q₁ => congrArg _ (hR_simp s₂ q₂ z q₁))
    change ∑ z ∈ μ.supp, μ.weight z *
        ∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z s₂) (mkG q₁ q₂))
          ∂(stdGaussPi (Fin 3)) = _
    simp_rw [hconst]; rw [← Finset.sum_mul, μ.sum_weight, one_mul]
  have hML_eq : ∫ p, ML_fn p.1 p.2 ∂(lindebergMeasure μ N) =
      ∑ s₂ ∈ S₂, (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
        ∫ q₂, (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 ∂P_rest := by
    rw [hML]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun q₂ => ?_)
    have hconst : ∀ z q₁, ML_fn (mkS z s₂) (mkG q₁ q₂) =
        (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 :=
      fun z q₁ => by dsimp [ML_fn]; rw [hlin_indep]
    change ∑ z ∈ μ.supp, μ.weight z * ∫ q₁, ML_fn (mkS z s₂) (mkG q₁ q₂) ∂(stdGaussPi (Fin 3)) = _
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
    rw [← Finset.sum_mul, μ.sum_weight, one_mul]
  -- Integrability in q₂ of the conditional expressions
  have hmp := (measurePreserving_splitGaussEquiv i₀).symm
  obtain ⟨z_mem, hz_mem⟩ := μ.supp_nonempty
  have hmem_s2 : ∀ (s₂ : {i : Fin N // i ≠ i₀} → ℂ), s₂ ∈ S₂ → ∀ z ∈ μ.supp,
      mkS z s₂ ∈ μ.payloadSupp N := fun s₂ hs₂ z hz => by
    simp only [SymbolLaw.payloadSupp, Fintype.mem_piFinset, mkS, splitPayEquiv, Equiv.coe_fn_symm_mk]
    intro i; by_cases hi : i = i₀
    · simp [hi, hz]
    · simp [hi]; exact (Fintype.mem_piFinset.mp hs₂) ⟨i, hi⟩
  have hint_q2_L : ∀ s₂ ∈ S₂, Integrable (fun q₂ =>
      ∑ z ∈ μ.supp, μ.weight z *
        psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂))) P_rest := by
    intro s₂ hs₂
    refine integrable_finsetSum μ.supp fun z hz => ?_
    have hcomp := (hmp.integrable_comp_emb (splitGaussEquiv i₀).symm.measurableEmbedding).mpr
      (integrable_section_of_mem_payloadSupp
        (F := fun s ω => psiCutoff u δ β (hybridForm μ.energyVar H k s ω))
        (hint_psi k) (hmem_s2 s₂ hs₂ z hz))
    refine (hcomp.integral_prod_right.const_mul (μ.weight z)).congr (Filter.Eventually.of_forall fun q₂ => ?_)
    dsimp only [Function.comp_apply]
    congr 1
    have hconst : ∀ q₁, psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₁ q₂)) =
        psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂)) :=
      fun q₁ => congrArg _ (hL_simp s₂ q₂ z q₁)
    change ∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₁ q₂)) ∂(stdGaussPi (Fin 3)) = _
    simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
  have hint_q2_R : ∀ s₂ ∈ S₂, Integrable (fun q₂ =>
      ∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂))
        ∂(stdGaussPi (Fin 3))) P_rest := by
    intro s₂ hs₂
    have hcomp := (hmp.integrable_comp_emb (splitGaussEquiv i₀).symm.measurableEmbedding).mpr
      (integrable_section_of_mem_payloadSupp
        (F := fun s ω => psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) s ω))
        (hint_psi (k + 1)) (hmem_s2 s₂ hs₂ z_mem hz_mem))
    refine hcomp.integral_prod_right.congr (Filter.Eventually.of_forall fun q₂ => ?_)
    dsimp only [Function.comp_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q₁ => ?_)
    exact congrArg _ (hR_simp s₂ q₂ z_mem q₁)
  have hint_q2_ML : ∀ s₂ ∈ S₂, Integrable (fun q₂ =>
      (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3) P_rest := by
    intro s₂ hs₂
    have hcomp := (hmp.integrable_comp_emb (splitGaussEquiv i₀).symm.measurableEmbedding).mpr
      (integrable_section_of_mem_payloadSupp (F := ML_fn) hML_all.1 (hmem_s2 s₂ hs₂ z_mem hz_mem))
    refine hcomp.integral_prod_right.congr (Filter.Eventually.of_forall fun q₂ => ?_)
    dsimp only [Function.comp_apply]
    have hconst : ∀ q₁, ML_fn (mkS z_mem s₂) (mkG q₁ q₂) =
        (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 :=
      fun q₁ => by dsimp [ML_fn]; rw [hlin_indep]
    change ∫ q₁, ML_fn (mkS z_mem s₂) (mkG q₁ q₂) ∂(stdGaussPi (Fin 3)) = _
    simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
  -- Apply lindeberg_cond_bound for each (s₂, q₂)
  have hcond : ∀ s₂ q₂,
      |(∑ z ∈ μ.supp, μ.weight z *
          psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂))) -
       (∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂))
          ∂(stdGaussPi (Fin 3)))| ≤
        40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
          (8 * (μ.maxModulus ^ 3 + 8) *
            (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 +
            ((μ.maxModulus ^ 2 + 1) ^ 3 + 2)) := by
    intro s₂ q₂
    have hb := lindeberg_cond_bound (μ := μ) hN hm u hδ hβ
      (baseForm μ.energyVar H k i₀ (mkS z₀ s₂) (mkG q₀ q₂))
      (linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂))
      (fun j => (H j i₀ i₀).re)
      (fun j => contraction_diag_re_abs_le (H j) (hH_herm j) (hH_op j) i₀)
    refine Eq.trans_le (congrArg abs (congrArg₂ Sub.sub ?_ ?_)) hb
    · refine Finset.sum_congr rfl fun z _ => ?_
      refine congrArg (μ.weight z * ·) (congrArg (psiCutoff u δ β) (funext fun j => ?_))
      have h1 := (hybridForm_eq_base_add_incr μ.energyVar H hH_herm hk (mkS z s₂) (mkG q₀ q₂) j).1
      change hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂) j =
        baseForm μ.energyVar H k i₀ (mkS z s₂) (mkG q₀ q₂) j +
          incrVec H k i₀ (mkS z s₂) (mkG q₀ q₂) (mkS z s₂ i₀) (‖mkS z s₂ i₀‖ ^ 2 - 1) j at h1
      rw [h1, hbase_indep]
      refine congrArg (baseForm μ.energyVar H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j + ·) ?_
      unfold incrVec; rw [hlin_indep]
      have hsz : mkS z s₂ i₀ = z := by simp [mkS, splitPayEquiv]
      rw [hsz]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun q₁ => ?_)
      refine congrArg (psiCutoff u δ β) (funext fun j => ?_)
      have h2 := (hybridForm_eq_base_add_incr μ.energyVar H hH_herm hk (mkS z₀ s₂) (mkG q₁ q₂) j).2
      change hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂) j =
        baseForm μ.energyVar H k i₀ (mkS z₀ s₂) (mkG q₁ q₂) j +
          incrVec H k i₀ (mkS z₀ s₂) (mkG q₁ q₂) (gaussC (mkG q₁ q₂) i₀) (Real.sqrt μ.energyVar * mkG q₁ q₂ (i₀, 2)) j at h2
      rw [h2, hbase_indep]
      refine congrArg (baseForm μ.energyVar H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j + ·) ?_
      unfold incrVec; rw [hlin_indep]
      have hg1 : gaussC (mkG q₁ q₂) i₀ =
          ((q₁ 0 / Real.sqrt 2 : ℝ) : ℂ) + ((q₁ 1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
        unfold gaussC; simp [mkG, splitGaussEquiv]
      have hg2 : mkG q₁ q₂ (i₀, 2) = q₁ 2 := by simp [mkG, splitGaussEquiv]
      rw [hg1, hg2]
  -- Combine over s₂ ∈ S₂ and q₂
  have hsum_S2 : ∑ s₂ ∈ S₂, (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) = 1 := by
    have h := Finset.prod_univ_sum (t := fun _ : {i : Fin N // i ≠ i₀} => μ.supp)
      (f := fun (_ : {i : Fin N // i ≠ i₀}) (z : ℂ) => μ.weight z)
    rw [← h]; simp [μ.sum_weight]
  have hA_ge1 : (1 : ℝ) ≤ (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) := by
    have h2m : (2 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith
    have hlog : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
    exact Real.one_le_rpow (by linarith) (by norm_num)
  rw [hL_eq, hR_eq, ← Finset.sum_sub_distrib]
  calc |∑ s₂ ∈ S₂, ((∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
            ∫ q₂, (∑ z ∈ μ.supp, μ.weight z *
              psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂))) ∂P_rest -
          (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
            ∫ q₂, (∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂))
              ∂(stdGaussPi (Fin 3))) ∂P_rest)|
      ≤ ∑ s₂ ∈ S₂, |(∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
            ∫ q₂, (∑ z ∈ μ.supp, μ.weight z *
              psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂))) ∂P_rest -
          (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
            ∫ q₂, (∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂))
              ∂(stdGaussPi (Fin 3))) ∂P_rest| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s₂ ∈ S₂, (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
          (40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
            (8 * (μ.maxModulus ^ 3 + 8) *
              (∫ q₂, (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 ∂P_rest) +
              ((μ.maxModulus ^ 2 + 1) ^ 3 + 2))) := by
        refine Finset.sum_le_sum fun s₂ hs₂ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => μ.weight_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => μ.weight_nonneg _)
        rw [← integral_sub (hint_q2_L s₂ hs₂) (hint_q2_R s₂ hs₂)]
        have hint_rhs : Integrable (fun q₂ =>
            40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
              (8 * (μ.maxModulus ^ 3 + 8) *
                (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 +
                ((μ.maxModulus ^ 2 + 1) ^ 3 + 2))) P_rest :=
          (((hint_q2_ML s₂ hs₂).const_mul _).add (integrable_const _)).const_mul _
        calc |∫ q₂, ((∑ z ∈ μ.supp, μ.weight z *
                  psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂))) -
                ∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂))
                  ∂(stdGaussPi (Fin 3))) ∂P_rest|
            ≤ ∫ q₂, |(∑ z ∈ μ.supp, μ.weight z *
                  psiCutoff u δ β (hybridForm μ.energyVar H k (mkS z s₂) (mkG q₀ q₂))) -
                ∫ q₁, psiCutoff u δ β (hybridForm μ.energyVar H (k + 1) (mkS z₀ s₂) (mkG q₁ q₂))
                  ∂(stdGaussPi (Fin 3))| ∂P_rest := abs_integral_le_integral_abs
          _ ≤ ∫ q₂, 40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
                (8 * (μ.maxModulus ^ 3 + 8) *
                  (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 +
                  ((μ.maxModulus ^ 2 + 1) ^ 3 + 2)) ∂P_rest :=
              integral_mono ((hint_q2_L s₂ hs₂).sub (hint_q2_R s₂ hs₂)).abs hint_rhs (hcond s₂)
          _ = 40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
                (8 * (μ.maxModulus ^ 3 + 8) *
                  (∫ q₂, (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 ∂P_rest) +
                  ((μ.maxModulus ^ 2 + 1) ^ 3 + 2)) := by
              rw [integral_const_mul, integral_add ((hint_q2_ML s₂ hs₂).const_mul _) (integrable_const _),
                  integral_const_mul, integral_const, probReal_univ, one_smul]
    _ = 40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
          (8 * (μ.maxModulus ^ 3 + 8) * (∫ p, ML_fn p.1 p.2 ∂(lindebergMeasure μ N)) +
            ((μ.maxModulus ^ 2 + 1) ^ 3 + 2)) := by
        rw [hML_eq]
        have hrew : ∀ s₂ ∈ S₂, (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
            (40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
              (8 * (μ.maxModulus ^ 3 + 8) *
                (∫ q₂, (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 ∂P_rest) +
                ((μ.maxModulus ^ 2 + 1) ^ 3 + 2))) =
            (40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
              (8 * (μ.maxModulus ^ 3 + 8))) *
              ((∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) *
                ∫ q₂, (Finset.univ.sup' hne (fun j => ‖linCoeff H k i₀ (mkS z₀ s₂) (mkG q₀ q₂) j‖)) ^ 3 ∂P_rest) +
            (40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
              ((μ.maxModulus ^ 2 + 1) ^ 3 + 2)) *
              (∏ i : {i : Fin N // i ≠ i₀}, μ.weight (s₂ i)) := fun s₂ _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hsum_S2, mul_one]
        ring
    _ ≤ 40320 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ *
          (8 * (μ.maxModulus ^ 3 + 8) *
            (224 * μ.maxModulus ^ 3 * (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ)) +
            ((μ.maxModulus ^ 2 + 1) ^ 3 + 2) * (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_left hML_all.2 (by have := μ.maxModulus_pos.le; positivity)
        · have hnn : 0 ≤ (μ.maxModulus ^ 2 + 1) ^ 3 + 2 := by have := μ.maxModulus_pos.le; positivity
          exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hA_ge1 hnn)
    _ = lindebergConst μ * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) *
          (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
        unfold lindebergConst; ring

/-- **Step 1 of Lemma 1 (Lindeberg replacement):**
For any `m ≥ 1` traceless Hermitian contractions `H_0, ..., H_{m-1}` on `ℂ^N` (`N ≥ 1`),
any `u : ℝ`, `δ > 0`, `β > 0`, replacing all `N` payload triples by matched Gaussian triples
changes `E[Ψ(Q)]` by at most
`lindebergConst μ * (1/δ³ + β/δ² + β²/δ) * (2 log(2m) + 2)^{3/2} / √N`. -/
theorem lindeberg_smooth_diff {μ : SymbolLaw} {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hH_herm : ∀ j, (H j).IsHermitian)
    (hH_tr : ∀ j, Matrix.trace (H j) = 0)
    (hH_op : ∀ j (v : Fin N → ℂ), ∑ i : Fin N, ‖((H j).mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (u : ℝ) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    |(∫ s, psiCutoff u δ β (fun j => (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re)
        ∂(μ.payloadMeasure N)) -
      (∫ ω, psiCutoff u δ β (gaussQuadForm μ.energyVar H ω) ∂(stdGaussPi (Fin N × Fin 3)))| ≤
      lindebergConst μ * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) *
        (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) / Real.sqrt (N : ℝ) := by
  let g : ℕ → ℝ := fun k =>
    ∫ p, psiCutoff u δ β (hybridForm μ.energyVar H k p.1 p.2) ∂(lindebergMeasure μ N)
  have hg0 : g 0 = ∫ s, psiCutoff u δ β
      (fun j => (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re)
      ∂(μ.payloadMeasure N) := by
    dsimp [g]
    let f₁ : (Fin N → ℂ) → ℝ := fun s =>
      psiCutoff u δ β (fun j => (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re)
    have hrew : (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) =>
        psiCutoff u δ β (hybridForm μ.energyVar H 0 p.1 p.2)) =
        fun p => f₁ p.1 * (1 : ℝ) := by
      funext ⟨s, ω⟩; dsimp [f₁]; rw [mul_one]; congr 1; funext j; exact hybridForm_zero μ.energyVar H hH_tr s ω j
    rw [hrew]
    unfold lindebergMeasure
    rw [integral_prod_mul (μ := μ.payloadMeasure N) (ν := stdGaussPi (Fin N × Fin 3))
      f₁ (fun _ => (1 : ℝ)), integral_const, probReal_univ, one_smul, mul_one]
  have hgN : g N = ∫ ω, psiCutoff u δ β (gaussQuadForm μ.energyVar H ω)
      ∂(stdGaussPi (Fin N × Fin 3)) := by
    dsimp [g]
    let f₂ : ((Fin N × Fin 3) → ℝ) → ℝ := fun ω =>
      psiCutoff u δ β (gaussQuadForm μ.energyVar H ω)
    have hrew : (fun p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ) =>
        psiCutoff u δ β (hybridForm μ.energyVar H N p.1 p.2)) =
        fun p => (1 : ℝ) * f₂ p.2 := by
      funext ⟨s, ω⟩; dsimp [f₂]; rw [one_mul]; congr 1; funext j; exact hybridForm_N μ.energyVar H s ω j
    rw [hrew]
    unfold lindebergMeasure
    rw [integral_prod_mul (μ := μ.payloadMeasure N) (ν := stdGaussPi (Fin N × Fin 3))
      (fun _ => (1 : ℝ)) f₂, integral_const, probReal_univ, one_smul, one_mul]
  rw [← hg0, ← hgN]
  have htele : g 0 - g N = ∑ k ∈ Finset.range N, (g k - g (k + 1)) :=
    (Finset.sum_range_sub' g N).symm
  rw [htele]
  calc |∑ k ∈ Finset.range N, (g k - g (k + 1))|
      ≤ ∑ k ∈ Finset.range N, |g k - g (k + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N,
          (lindebergConst μ * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) *
            (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ))) :=
        Finset.sum_le_sum fun k hk =>
          lindeberg_one_step hN hm H hH_herm hH_op u hδ hβ (Finset.mem_range.mp hk)
    _ = (N : ℝ) * (lindebergConst μ * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) *
          (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ))) := by
        simp
    _ = lindebergConst μ * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) *
          (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) / Real.sqrt (N : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hNne]

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
