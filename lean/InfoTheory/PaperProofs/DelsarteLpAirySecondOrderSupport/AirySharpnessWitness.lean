import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryDef
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryLaplace
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryZeros
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Sharpness Witnesses for the 1-D Airy Sign-Uncertainty Theorem (Theorem 1, Part II)

This module proves the sharpness direction of Theorem 1 (`thm:airy`):
for every sufficiently small `δ > 0`, the explicit entire function
`Φ_δ(τ) = (Ai(τ + a₁ + δ) - γ_δ Ai(τ + a₁ - δ))² / τ` (with `γ_δ = Ai(a₁ + δ) / Ai(a₁ - δ)`
and `a₁ = airyZero 0 < 0`) lies in `L¹(ℝ)`, satisfies `Φ_δ(τ) ≤ 0` for `τ ≤ 0`,
`Φ_δ(τ) ≥ 0` for `τ > 0`, `∫ Φ_δ = 2 δ + O(δ²) > 0`, and its bilateral Laplace transform
`H_δ(w) = ∫ e^{w τ} Φ_δ(τ) dτ` satisfies
`‖H_δ(w)‖ ≤ C_δ exp((|a₁| + δ) Re w + Re(w³) / 12)` for all `Re w ≥ 0`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped Real

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### 1. Definitions and Elementary Properties -/

/-- The ratio `γ_δ = Ai(a₁ + δ) / Ai(a₁ - δ)` in Theorem 1 Part II. -/
noncomputable def gammaWitness (δ : ℝ) : ℝ :=
  Ai (airyZero 0 + δ) / Ai (airyZero 0 - δ)

/-- The shifted Airy combination `ψ_δ(τ) = Ai(τ + a₁ + δ) - γ_δ Ai(τ + a₁ - δ)`. -/
noncomputable def psiWitness (δ τ : ℝ) : ℝ :=
  Ai (τ + airyZero 0 + δ) - gammaWitness δ * Ai (τ + airyZero 0 - δ)

/-- Complex entire extension of `ψ_δ`. -/
noncomputable def psiWitnessC (δ : ℝ) (ζ : ℂ) : ℂ :=
  AiC (ζ + ((airyZero 0 + δ : ℝ) : ℂ)) -
    (gammaWitness δ : ℂ) * AiC (ζ + ((airyZero 0 - δ : ℝ) : ℂ))

/-- The sharpness witness `Φ_δ(τ) = ψ_δ(τ)² / τ` (with removable singularity `Φ_δ(0) = 0`). -/
noncomputable def phiWitness (δ τ : ℝ) : ℝ :=
  if τ = 0 then 0 else (psiWitness δ τ) ^ 2 / τ

/-- Complex entire extension of `Φ_δ`. -/
noncomputable def phiWitnessC (δ : ℝ) (ζ : ℂ) : ℂ :=
  if ζ = 0 then 0 else (psiWitnessC δ ζ) ^ 2 / ζ

/-- Bilateral Laplace transform `H_δ(w) = ∫ e^{w τ} Φ_δ(τ) dτ`. -/
noncomputable def laplaceWitness (δ : ℝ) (w : ℂ) : ℂ :=
  ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (phiWitness δ τ : ℂ)

/-- Closed-form derivative `H_δ'(w)` on `Re w > 0`. -/
noncomputable def laplaceWitnessDeriv (δ : ℝ) (w : ℂ) : ℂ :=
  (1 / (2 * ((Real.pi : ℂ) * w) ^ (1 / 2 : ℂ))) *
    Complex.exp ((-(airyZero 0 : ℝ) : ℂ) * w + w ^ 3 / 12) *
      (Complex.exp (-(δ : ℂ) * w) +
        ((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * w) -
        2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / w))

lemma Ai_airyZero_sub_ne_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < airyZero 0 - airyZero 1) :
    Ai (airyZero 0 - δ) ≠ 0 := by
  intro hzero
  obtain ⟨k, hk⟩ := exists_airyZero_of_Ai_eq_zero hzero
  have hlt0 : airyZero 0 - δ < airyZero 0 := by linarith
  have hgt1 : airyZero 1 < airyZero 0 - δ := by linarith
  rcases k with _ | k
  · linarith
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · linarith
    · have hlt : 1 < k + 1 := Nat.succ_lt_succ hk
      have hle : airyZero (k + 1) ≤ airyZero 1 := (airyZero_strictAnti hlt).le
      linarith

lemma psiWitnessC_ofReal (δ τ : ℝ) :
    psiWitnessC δ (τ : ℂ) = (psiWitness δ τ : ℂ) := by
  unfold psiWitnessC psiWitness
  push_cast
  have h1 : (τ : ℂ) + ((airyZero 0 : ℂ) + (δ : ℂ)) = ((τ + airyZero 0 + δ : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : (τ : ℂ) + ((airyZero 0 : ℂ) - (δ : ℂ)) = ((τ + airyZero 0 - δ : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, ← ofReal_Ai, ← ofReal_Ai]

lemma phiWitnessC_ofReal (δ τ : ℝ) :
    phiWitnessC δ (τ : ℂ) = (phiWitness δ τ : ℂ) := by
  unfold phiWitnessC phiWitness
  by_cases hτ : τ = 0
  · subst hτ; simp
  · have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    rw [if_neg hτC, if_neg hτ, psiWitnessC_ofReal]
    push_cast; rfl

lemma psiWitnessC_zero {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0) :
    psiWitnessC δ 0 = 0 := by
  rw [← Complex.ofReal_zero, psiWitnessC_ofReal]
  unfold psiWitness gammaWitness
  simp only [zero_add]
  have h : Ai (airyZero 0 + δ) - Ai (airyZero 0 + δ) / Ai (airyZero 0 - δ) * Ai (airyZero 0 - δ) = 0 := by
    field_simp [hne]; ring
  exact_mod_cast h

lemma differentiable_psiWitnessC (δ : ℝ) : Differentiable ℂ (psiWitnessC δ) := by
  unfold psiWitnessC
  exact (differentiable_AiC.comp (differentiable_id.add (differentiable_const _))).sub
    ((differentiable_const _).mul (differentiable_AiC.comp (differentiable_id.add (differentiable_const _))))

/-- `Φ_δ` extends to an entire function on `ℂ`. -/
theorem differentiable_phiWitnessC {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0) :
    Differentiable ℂ (phiWitnessC δ) := by
  have hdiff_dslope : Differentiable ℂ (dslope (psiWitnessC δ) 0) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ 0))).mpr
        (differentiable_psiWitnessC δ).differentiableOn)
  have heq : phiWitnessC δ = fun ζ : ℂ => ζ * (dslope (psiWitnessC δ) 0 ζ) ^ 2 := by
    funext ζ
    unfold phiWitnessC
    by_cases hζ : ζ = 0
    · subst hζ; simp
    · rw [if_neg hζ, dslope_of_ne _ hζ, slope_def_field, psiWitnessC_zero hne, sub_zero, sub_zero]
      field_simp [hζ]
  rw [heq]
  exact differentiable_id.mul (hdiff_dslope.pow 2)

lemma continuous_phiWitness {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0) :
    Continuous (phiWitness δ) := by
  have h : (fun τ : ℝ => (phiWitness δ τ : ℂ)) = fun τ : ℝ => phiWitnessC δ (τ : ℂ) := by
    funext τ; exact (phiWitnessC_ofReal δ τ).symm
  have hc : Continuous (fun τ : ℝ => phiWitnessC δ (τ : ℂ)) :=
    (differentiable_phiWitnessC hne).continuous.comp Complex.continuous_ofReal
  rw [← h] at hc
  exact (Complex.continuous_re.comp hc).congr fun τ => by simp

lemma phiWitness_nonpos {δ τ : ℝ} (hτ : τ ≤ 0) : phiWitness δ τ ≤ 0 := by
  unfold phiWitness
  by_cases h0 : τ = 0
  · rw [if_pos h0]
  · rw [if_neg h0]
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hτ

lemma phiWitness_nonneg {δ τ : ℝ} (hτ : 0 < τ) : 0 ≤ phiWitness δ τ := by
  unfold phiWitness
  rw [if_neg hτ.ne']
  exact div_nonneg (sq_nonneg _) hτ.le

/-! ### 2. Global Exponential Integrability of `Φ_δ` -/

lemma abs_Ai_sq_le_of_le_neg_one :
    ∃ C > 0, ∀ t : ℝ, t ≤ -1 → Ai t ^ 2 ≤ C * (Real.sqrt (-t))⁻¹ := by
  obtain ⟨C, hC, hbd⟩ := airy_wkb_bound
  refine ⟨C, hC, fun t ht => ?_⟩
  have h1 : 1 ≤ -t := by linarith
  have h2 := (hbd (-t) h1).1
  simpa [neg_neg] using h2

lemma integrable_exp_mul_abs_phiWitness {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun τ : ℝ => Real.exp (u * τ) * |phiWitness δ τ|) volume := by
  have hcont : Continuous (fun τ : ℝ => Real.exp (u * τ) * |phiWitness δ τ|) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_phiWitness hne).abs
  -- Split ℝ into `(-∞, -R]`, `[-R, R]`, `[R, ∞)` for a large `R`
  let R : ℝ := max 2 (2 * (|airyZero 0| + |δ| + 1))
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_shift : 2 * (|airyZero 0| + |δ| + 1) ≤ R := le_max_right _ _
  -- 1. Integrable on `Iic (-R)`: bounded by `C * |τ|^{-3/2}`
  have hint_neg : IntegrableOn (fun τ : ℝ => Real.exp (u * τ) * |phiWitness δ τ|) (Iic (-R)) volume := by
    obtain ⟨Cw, hCw, hwkb⟩ := abs_Ai_sq_le_of_le_neg_one
    let C₁ : ℝ := 2 * (1 + (gammaWitness δ) ^ 2) * Cw * Real.sqrt 2
    have hdom : IntegrableOn (fun τ : ℝ => C₁ * (-τ) ^ (-(3 / 2 : ℝ))) (Iic (-R)) volume := by
      have h1 : IntegrableOn (fun x : ℝ => C₁ * x ^ (-(3 / 2 : ℝ))) (Ici R) volume := by
        have hIoi : IntegrableOn (fun x : ℝ => C₁ * x ^ (-(3 / 2 : ℝ))) (Ioi R) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num) hR_pos).const_mul C₁
        exact hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
      have hcomp : IntegrableOn (fun τ : ℝ => C₁ * (-τ) ^ (-(3 / 2 : ℝ))) (Neg.neg ⁻¹' Ici R) volume :=
        h1.comp_neg
      have hset : Neg.neg ⁻¹' Ici R = Iic (-R) := by ext x; simp [le_neg]
      rwa [hset] at hcomp
    refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
    have hτ_le : τ ≤ -R := hτ
    have hτ_neg : τ < 0 := by linarith
    have hnegτ : R ≤ -τ := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    have hexp : Real.exp (u * τ) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu hτ_neg.le)
    have hshift1 : τ + airyZero 0 + δ ≤ -1 := by
      have := neg_abs_le (airyZero 0); have := le_abs_self (airyZero 0)
      have := le_abs_self δ; linarith
    have hshift2 : τ + airyZero 0 - δ ≤ -1 := by
      have := le_abs_self (airyZero 0); have := neg_abs_le δ; linarith
    have hhalf1 : (-τ) / 2 ≤ -(τ + airyZero 0 + δ) := by
      have := le_abs_self (airyZero 0); have := le_abs_self δ; linarith
    have hhalf2 : (-τ) / 2 ≤ -(τ + airyZero 0 - δ) := by
      have := le_abs_self (airyZero 0); have := neg_abs_le δ; linarith
    have hsq1 : Ai (τ + airyZero 0 + δ) ^ 2 ≤ Cw * (Real.sqrt ((-τ) / 2))⁻¹ :=
      le_trans (hwkb _ hshift1) (mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hhalf1)) hCw.le)
    have hsq2 : Ai (τ + airyZero 0 - δ) ^ 2 ≤ Cw * (Real.sqrt ((-τ) / 2))⁻¹ :=
      le_trans (hwkb _ hshift2) (mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hhalf2)) hCw.le)
    have hpsi : (psiWitness δ τ) ^ 2 ≤ 2 * (1 + (gammaWitness δ) ^ 2) * Cw * (Real.sqrt ((-τ) / 2))⁻¹ := by
      unfold psiWitness
      have hcs : (Ai (τ + airyZero 0 + δ) - gammaWitness δ * Ai (τ + airyZero 0 - δ)) ^ 2 ≤
          2 * (Ai (τ + airyZero 0 + δ) ^ 2 + (gammaWitness δ) ^ 2 * Ai (τ + airyZero 0 - δ) ^ 2) := by
        nlinarith [sq_nonneg (Ai (τ + airyZero 0 + δ) + gammaWitness δ * Ai (τ + airyZero 0 - δ))]
      have h1 : Ai (τ + airyZero 0 + δ) ^ 2 + (gammaWitness δ) ^ 2 * Ai (τ + airyZero 0 - δ) ^ 2 ≤
          (1 + (gammaWitness δ) ^ 2) * (Cw * (Real.sqrt ((-τ) / 2))⁻¹) := by
        nlinarith [sq_nonneg (gammaWitness δ)]
      linarith
    have hphi : |phiWitness δ τ| = (psiWitness δ τ) ^ 2 / (-τ) := by
      unfold phiWitness
      rw [if_neg hτ_neg.ne, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_neg hτ_neg]
    have hsqrt_div : (Real.sqrt ((-τ) / 2))⁻¹ = Real.sqrt 2 * (Real.sqrt (-τ))⁻¹ := by
      rw [Real.sqrt_div (by linarith), inv_div, div_eq_mul_inv]
    have hrpow : (Real.sqrt (-τ))⁻¹ / (-τ) = (-τ) ^ (-(3 / 2 : ℝ)) := by
      have hpos : 0 < -τ := by linarith
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, div_eq_mul_inv,
        ← Real.rpow_neg_one (-τ), ← Real.rpow_add hpos]
      norm_num
    calc Real.exp (u * τ) * |phiWitness δ τ|
        ≤ 1 * ((psiWitness δ τ) ^ 2 / (-τ)) := by
          rw [hphi]; exact mul_le_mul_of_nonneg_right hexp (div_nonneg (sq_nonneg _) (by linarith))
      _ ≤ (2 * (1 + (gammaWitness δ) ^ 2) * Cw * (Real.sqrt ((-τ) / 2))⁻¹) / (-τ) := by
          rw [one_mul]; exact div_le_div_of_nonneg_right hpsi (by linarith)
      _ = C₁ * (-τ) ^ (-(3 / 2 : ℝ)) := by
          rw [hsqrt_div, ← hrpow]; dsimp only [C₁]; ring
  -- 2. Integrable on `Icc (-R) R` by continuity
  have hint_mid : IntegrableOn (fun τ : ℝ => Real.exp (u * τ) * |phiWitness δ τ|) (Icc (-R) R) volume :=
    hcont.continuousOn.integrableOn_Icc
  -- 3. Integrable on `Ici R`: super-exponential decay of `Ai` beats `e^{u τ}`
  have hint_pos : IntegrableOn (fun τ : ℝ => Real.exp (u * τ) * |phiWitness δ τ|) (Ici R) volume := by
    let c : ℝ := u + 1
    have hc : 0 < c := by dsimp only [c]; linarith
    have hint1 : Integrable (fun τ : ℝ => Real.exp (c * (τ + airyZero 0 + δ)) * |Ai (τ + airyZero 0 + δ)|) volume := by
      have h := (integrable_exp_mul_abs_Ai hc).comp_add_right (airyZero 0 + δ)
      simpa [add_assoc] using h
    have hint2 : Integrable (fun τ : ℝ => Real.exp (c * (τ + airyZero 0 - δ)) * |Ai (τ + airyZero 0 - δ)|) volume := by
      have h := (integrable_exp_mul_abs_Ai hc).comp_add_right (airyZero 0 - δ)
      simpa [sub_eq_add_neg, add_assoc] using h
    obtain ⟨MA, hMA_pos, hMA⟩ := exists_bound_abs_Ai
    let K₁ : ℝ := 2 * MA * Real.exp (-(c * (airyZero 0 + δ)))
    let K₂ : ℝ := 2 * (gammaWitness δ) ^ 2 * MA * Real.exp (-(c * (airyZero 0 - δ)))
    have hdom : IntegrableOn (fun τ : ℝ =>
        K₁ * (Real.exp (c * (τ + airyZero 0 + δ)) * |Ai (τ + airyZero 0 + δ)|) +
        K₂ * (Real.exp (c * (τ + airyZero 0 - δ)) * |Ai (τ + airyZero 0 - δ)|)) (Ici R) volume :=
      ((hint1.const_mul K₁).add (hint2.const_mul K₂)).integrableOn
    refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
    have hτR : R ≤ τ := hτ
    have hτ1 : 1 ≤ τ := by linarith
    have hτ_pos : 0 < τ := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    have hphi : |phiWitness δ τ| ≤ (psiWitness δ τ) ^ 2 := by
      unfold phiWitness
      rw [if_neg hτ_pos.ne', abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hτ_pos]
      exact div_le_self (sq_nonneg _) hτ1
    have hcs : (psiWitness δ τ) ^ 2 ≤
        2 * (Ai (τ + airyZero 0 + δ) ^ 2 + (gammaWitness δ) ^ 2 * Ai (τ + airyZero 0 - δ) ^ 2) := by
      unfold psiWitness
      nlinarith [sq_nonneg (Ai (τ + airyZero 0 + δ) + gammaWitness δ * Ai (τ + airyZero 0 - δ))]
    have h1 : Ai (τ + airyZero 0 + δ) ^ 2 ≤ MA * |Ai (τ + airyZero 0 + δ)| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hMA _) (abs_nonneg _)
    have h2 : Ai (τ + airyZero 0 - δ) ^ 2 ≤ MA * |Ai (τ + airyZero 0 - δ)| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hMA _) (abs_nonneg _)
    have hexp_le : Real.exp (u * τ) ≤ Real.exp (c * τ) :=
      Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith)
    have hterm1 : Real.exp (c * τ) * (2 * MA * |Ai (τ + airyZero 0 + δ)|) =
        K₁ * (Real.exp (c * (τ + airyZero 0 + δ)) * |Ai (τ + airyZero 0 + δ)|) := by
      dsimp only [K₁]
      have : Real.exp (-(c * (airyZero 0 + δ))) * Real.exp (c * (τ + airyZero 0 + δ)) = Real.exp (c * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (2 * MA * |Ai (τ + airyZero 0 + δ)|) * this.symm
    have hterm2 : Real.exp (c * τ) * (2 * (gammaWitness δ) ^ 2 * MA * |Ai (τ + airyZero 0 - δ)|) =
        K₂ * (Real.exp (c * (τ + airyZero 0 - δ)) * |Ai (τ + airyZero 0 - δ)|) := by
      dsimp only [K₂]
      have : Real.exp (-(c * (airyZero 0 - δ))) * Real.exp (c * (τ + airyZero 0 - δ)) = Real.exp (c * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (2 * (gammaWitness δ) ^ 2 * MA * |Ai (τ + airyZero 0 - δ)|) * this.symm
    calc Real.exp (u * τ) * |phiWitness δ τ|
        ≤ Real.exp (c * τ) * (psiWitness δ τ) ^ 2 :=
          mul_le_mul hexp_le hphi (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (c * τ) * (2 * MA * |Ai (τ + airyZero 0 + δ)| +
            2 * (gammaWitness δ) ^ 2 * MA * |Ai (τ + airyZero 0 - δ)|) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have : (gammaWitness δ) ^ 2 * Ai (τ + airyZero 0 - δ) ^ 2 ≤
              (gammaWitness δ) ^ 2 * (MA * |Ai (τ + airyZero 0 - δ)|) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          linarith
      _ = _ := by rw [mul_add, hterm1, hterm2]
  have hunion : (Iic (-R) ∪ Icc (-R) R) ∪ Ici R = (univ : Set ℝ) := by
    ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases h1 : x ≤ -R
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ R
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← integrableOn_univ, ← hunion]
  exact (hint_neg.union hint_mid).union hint_pos

lemma integrable_phiWitness {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0) :
    Integrable (phiWitness δ) volume := by
  have h := integrable_exp_mul_abs_phiWitness hne (le_refl 0)
  simp only [zero_mul, Real.exp_zero, one_mul] at h
  exact h.mono' (continuous_phiWitness hne).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => by rw [Real.norm_eq_abs])

lemma integrable_cexp_mul_phiWitness {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0)
    {w : ℂ} (hw : 0 ≤ w.re) :
    Integrable (fun τ : ℝ => Complex.exp (w * (τ : ℂ)) * (phiWitness δ τ : ℂ)) volume := by
  have h := integrable_exp_mul_abs_phiWitness hne hw
  refine h.mono' ?_ (Filter.Eventually.of_forall fun τ => ?_)
  · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_phiWitness hne))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (w * (τ : ℂ)).re = w.re * τ := by simp
    rw [hre]

lemma continuousOn_laplaceWitness {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0) :
    ContinuousOn (laplaceWitness δ) {w : ℂ | 0 ≤ w.re} := by
  intro w₀ hw₀
  rw [ContinuousWithinAt]
  let R : ℝ := w₀.re + 1
  have hR : 0 ≤ R := by dsimp only [R]; linarith [show 0 ≤ w₀.re from hw₀]
  have hbound : Integrable (fun τ : ℝ => (1 + Real.exp (R * τ)) * |phiWitness δ τ|) volume := by
    have h0 := integrable_exp_mul_abs_phiWitness hne (le_refl 0)
    simp only [zero_mul, Real.exp_zero, one_mul] at h0
    have hRint := integrable_exp_mul_abs_phiWitness hne hR
    exact (h0.add hRint).congr (Filter.Eventually.of_forall fun τ => by dsimp only [Pi.add_apply]; ring)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ => (1 + Real.exp (R * τ)) * |phiWitness δ τ|) ?_ ?_ hbound ?_
  · refine Filter.Eventually.of_forall fun w => ?_
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_phiWitness hne))).aestronglyMeasurable
  · have hnhds : {w : ℂ | w.re < R} ∈ nhds w₀ :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show w₀.re < R by dsimp only [R]; linarith)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with w hwR hw_nn
    refine Filter.Eventually.of_forall fun τ => ?_
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (w * (τ : ℂ)).re = w.re * τ := by simp
    rw [hre]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    by_cases hτ : 0 ≤ τ
    · have : Real.exp (w.re * τ) ≤ Real.exp (R * τ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt hwR) hτ)
      linarith
    · have : Real.exp (w.re * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw_nn (le_of_not_ge hτ))
      linarith [Real.exp_pos (R * τ)]
  · refine Filter.Eventually.of_forall fun τ => ?_
    have hc : Continuous (fun w : ℂ => Complex.exp (w * (τ : ℂ)) * (phiWitness δ τ : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).mul continuous_const
    exact (hc.tendsto w₀).mono_left nhdsWithin_le_nhds

/-! ### 3. Derivative `H_δ'(w)` on `Re w > 0` -/

lemma hasDerivAt_laplaceWitness {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0)
    {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (laplaceWitness δ) (laplaceWitnessDeriv δ w) w := by
  let ε : ℝ := w.re / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  -- Bound `|τ| * exp((w.re + ε) * τ) * |phiWitness δ τ|` by `C * (exp((w.re - ε) * τ) + exp((w.re + 2ε) * τ)) * |phiWitness δ τ|`
  -- Even simpler: `τ * phiWitness δ τ = (psiWitness δ τ)²` for all `τ : ℝ` (including `τ = 0` since `psiWitness δ 0 = 0`)!
  have hτ_phi : ∀ τ : ℝ, (τ : ℂ) * (phiWitness δ τ : ℂ) = ((psiWitness δ τ) ^ 2 : ℂ) := by
    intro τ
    by_cases hτ : τ = 0
    · subst hτ
      have h0 : psiWitness δ 0 = 0 := by
        have := psiWitnessC_zero hne
        rw [← Complex.ofReal_zero, psiWitnessC_ofReal] at this
        exact Complex.ofReal_eq_zero.mp this
      simp [phiWitness, h0]
    · unfold phiWitness; rw [if_neg hτ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hτ]
  -- Dominator for `‖τ * exp(z * τ) * phiWitness δ τ‖ = exp(z.re * τ) * (psiWitness δ τ)²` on `ball w ε`:
  -- On `ball w ε`, `z.re ∈ (w.re/2, 3*w.re/2)`, so `exp(z.re * τ) ≤ exp((w.re/2) * τ) + exp((3*w.re/2) * τ)`.
  have h_psi_int : ∀ u > (0 : ℝ),
      Integrable (fun τ : ℝ => Real.exp (u * τ) * (psiWitness δ τ) ^ 2) volume := by
    intro u hu
    have h1 := (integrable_cexp_mul_Ai_mul_Ai (w := (u : ℂ)) (by simpa) (airyZero 0 + δ) (airyZero 0 + δ)).norm
    have h2 := (integrable_cexp_mul_Ai_mul_Ai (w := (u : ℂ)) (by simpa) (airyZero 0 - δ) (airyZero 0 - δ)).norm
    have hdom := (h1.const_mul 2).add (h2.const_mul (2 * (gammaWitness δ) ^ 2))
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun τ => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (((continuous_Ai.comp (by fun_prop)).sub (continuous_const.mul (continuous_Ai.comp (by fun_prop)))).pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hcs : (psiWitness δ τ) ^ 2 ≤
          2 * (Ai (τ + airyZero 0 + δ) ^ 2 + (gammaWitness δ) ^ 2 * Ai (τ + airyZero 0 - δ) ^ 2) := by
        unfold psiWitness
        nlinarith [sq_nonneg (Ai (τ + airyZero 0 + δ) + gammaWitness δ * Ai (τ + airyZero 0 - δ))]
      have hn1 : ‖Complex.exp ((u : ℂ) * (τ : ℂ)) * (Ai (τ + (airyZero 0 + δ)) : ℂ) *
          (Ai (τ + (airyZero 0 + δ)) : ℂ)‖ = Real.exp (u * τ) * Ai (τ + airyZero 0 + δ) ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have : ((u : ℂ) * (τ : ℂ)).re = u * τ := by simp
        rw [this, mul_assoc, ← sq, sq_abs, add_assoc]
      have hn2 : ‖Complex.exp ((u : ℂ) * (τ : ℂ)) * (Ai (τ + (airyZero 0 - δ)) : ℂ) *
          (Ai (τ + (airyZero 0 - δ)) : ℂ)‖ = Real.exp (u * τ) * Ai (τ + airyZero 0 - δ) ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have : ((u : ℂ) * (τ : ℂ)).re = u * τ := by simp
        rw [this, mul_assoc, ← sq, sq_abs, add_sub_assoc]
      dsimp only [Pi.add_apply]
      rw [hn1, hn2]
      calc Real.exp (u * τ) * (psiWitness δ τ) ^ 2
          ≤ Real.exp (u * τ) * (2 * (Ai (τ + airyZero 0 + δ) ^ 2 +
              (gammaWitness δ) ^ 2 * Ai (τ + airyZero 0 - δ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
        _ = 2 * (Real.exp (u * τ) * Ai (τ + airyZero 0 + δ) ^ 2) +
            2 * (gammaWitness δ) ^ 2 * (Real.exp (u * τ) * Ai (τ + airyZero 0 - δ) ^ 2) := by ring
  let bound : ℝ → ℝ := fun τ =>
    Real.exp (ε * τ) * (psiWitness δ τ) ^ 2 + Real.exp ((3 * ε) * τ) * (psiWitness δ τ) ^ 2
  have hbound_int : Integrable bound volume :=
    (h_psi_int ε hε).add (h_psi_int (3 * ε) (by linarith))
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hε)
    (F := fun z τ => Complex.exp (z * (τ : ℂ)) * (phiWitness δ τ : ℂ))
    (F' := fun z τ => (τ : ℂ) * Complex.exp (z * (τ : ℂ)) * (phiWitness δ τ : ℂ))
    (bound := bound)
    (Filter.Eventually.of_forall fun z =>
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (continuous_phiWitness hne))).aestronglyMeasurable)
    (integrable_cexp_mul_phiWitness hne hw.le)
    ((Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.comp (continuous_phiWitness hne))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ z hz => by
      have hre_lo : ε < z.re := by
        have := abs_le.mp (Complex.abs_re_le_norm (z - w))
        have hz' : ‖z - w‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        simp only [Complex.sub_re] at this
        dsimp only [ε] at *; linarith
      have hre_hi : z.re < 3 * ε := by
        have := abs_le.mp (Complex.abs_re_le_norm (z - w))
        have hz' : ‖z - w‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        simp only [Complex.sub_re] at this
        dsimp only [ε] at *; linarith
      have hrew : (τ : ℂ) * Complex.exp (z * (τ : ℂ)) * (phiWitness δ τ : ℂ) =
          Complex.exp (z * (τ : ℂ)) * ((psiWitness δ τ) ^ 2 : ℂ) := by
        rw [← hτ_phi τ]; ring
      rw [hrew, norm_mul, Complex.norm_exp, show (z * (τ : ℂ)).re = z.re * τ by simp,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [bound]
      by_cases hτ : 0 ≤ τ
      · have : Real.exp (z.re * τ) ≤ Real.exp ((3 * ε) * τ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre_hi.le hτ)
        nlinarith [Real.exp_pos (ε * τ), sq_nonneg (psiWitness δ τ)]
      · have : Real.exp (z.re * τ) ≤ Real.exp (ε * τ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hre_lo.le (le_of_not_ge hτ))
        nlinarith [Real.exp_pos ((3 * ε) * τ), sq_nonneg (psiWitness δ τ)])
    hbound_int
    (Filter.Eventually.of_forall fun τ z _ => by
      have h1 : HasDerivAt (fun z : ℂ => Complex.exp (z * (τ : ℂ)))
          (Complex.exp (z * (τ : ℂ)) * (τ : ℂ)) z := by
        have h := (Complex.hasDerivAt_exp (z * (τ : ℂ))).comp z ((hasDerivAt_id z).mul_const (τ : ℂ))
        simpa [Function.comp_def] using h
      have h2 := h1.mul_const (phiWitness δ τ : ℂ)
      convert h2 using 1; ring)
  -- Now evaluate the integral `∫ τ, τ * exp(w * τ) * phiWitness δ τ` using `airy_sq_laplace`!
  have heval : (∫ τ : ℝ, (τ : ℂ) * Complex.exp (w * (τ : ℂ)) * (phiWitness δ τ : ℂ)) =
      laplaceWitnessDeriv δ w := by
    have h1 : (fun τ : ℝ => (τ : ℂ) * Complex.exp (w * (τ : ℂ)) * (phiWitness δ τ : ℂ)) =
        fun τ : ℝ =>
          (Complex.exp (w * (τ : ℂ)) * (Ai (τ + (airyZero 0 + δ)) : ℂ) * (Ai (τ + (airyZero 0 + δ)) : ℂ)) +
          ((gammaWitness δ : ℂ) ^ 2) *
            (Complex.exp (w * (τ : ℂ)) * (Ai (τ + (airyZero 0 - δ)) : ℂ) * (Ai (τ + (airyZero 0 - δ)) : ℂ)) -
          (2 * (gammaWitness δ : ℂ)) *
            (Complex.exp (w * (τ : ℂ)) * (Ai (τ + (airyZero 0 + δ)) : ℂ) * (Ai (τ + (airyZero 0 - δ)) : ℂ)) := by
      funext τ
      have hrew : (τ : ℂ) * Complex.exp (w * (τ : ℂ)) * (phiWitness δ τ : ℂ) =
          Complex.exp (w * (τ : ℂ)) * ((psiWitness δ τ) ^ 2 : ℂ) := by
        rw [← hτ_phi τ]; ring
      rw [hrew]
      unfold psiWitness
      push_cast
      have ha1 : τ + (airyZero 0 + δ) = τ + airyZero 0 + δ := by ring
      have ha2 : τ + (airyZero 0 - δ) = τ + airyZero 0 - δ := by ring
      rw [ha1, ha2]; ring
    rw [h1]
    have i1 := integrable_cexp_mul_Ai_mul_Ai hw (airyZero 0 + δ) (airyZero 0 + δ)
    have i2 := integrable_cexp_mul_Ai_mul_Ai hw (airyZero 0 - δ) (airyZero 0 - δ)
    have i3 := integrable_cexp_mul_Ai_mul_Ai hw (airyZero 0 + δ) (airyZero 0 - δ)
    have hsplit : (∫ τ : ℝ,
          ((Complex.exp (w * (τ : ℂ)) * (Ai (τ + (airyZero 0 + δ)) : ℂ) * (Ai (τ + (airyZero 0 + δ)) : ℂ)) +
          ((gammaWitness δ : ℂ) ^ 2) *
            (Complex.exp (w * (τ : ℂ)) * (Ai (τ + (airyZero 0 - δ)) : ℂ) * (Ai (τ + (airyZero 0 - δ)) : ℂ))) -
          (2 * (gammaWitness δ : ℂ)) *
            (Complex.exp (w * (τ : ℂ)) * (Ai (τ + (airyZero 0 + δ)) : ℂ) * (Ai (τ + (airyZero 0 - δ)) : ℂ))) =
        (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (Ai (τ + (airyZero 0 + δ)) : ℂ) * (Ai (τ + (airyZero 0 + δ)) : ℂ)) +
        ((gammaWitness δ : ℂ) ^ 2) *
          (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (Ai (τ + (airyZero 0 - δ)) : ℂ) * (Ai (τ + (airyZero 0 - δ)) : ℂ)) -
        (2 * (gammaWitness δ : ℂ)) *
          (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (Ai (τ + (airyZero 0 + δ)) : ℂ) * (Ai (τ + (airyZero 0 - δ)) : ℂ)) := by
      have hsub := integral_sub (i1.add (i2.const_mul ((gammaWitness δ : ℂ) ^ 2)))
        (i3.const_mul (2 * (gammaWitness δ : ℂ)))
      have hadd := integral_add i1 (i2.const_mul ((gammaWitness δ : ℂ) ^ 2))
      dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
      rw [hsub, hadd, integral_const_mul, integral_const_mul]
    rw [hsplit,
      airy_sq_laplace (airyZero 0 + δ) (airyZero 0 + δ) hw,
      airy_sq_laplace (airyZero 0 - δ) (airyZero 0 - δ) hw,
      airy_sq_laplace (airyZero 0 + δ) (airyZero 0 - δ) hw]
    unfold laplaceWitnessDeriv
    have hw_ne : w ≠ 0 := by intro h; subst h; simp at hw
    have hexp1 : Complex.exp (-(((airyZero 0 + δ + (airyZero 0 + δ) : ℝ) : ℂ) / 2) * w + w ^ 3 / 12 -
        (((airyZero 0 + δ - (airyZero 0 + δ) : ℝ) : ℂ) ^ 2) / (4 * w)) =
        Complex.exp ((-(airyZero 0 : ℝ) : ℂ) * w + w ^ 3 / 12) * Complex.exp (-(δ : ℂ) * w) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (-(((airyZero 0 - δ + (airyZero 0 - δ) : ℝ) : ℂ) / 2) * w + w ^ 3 / 12 -
        (((airyZero 0 - δ - (airyZero 0 - δ) : ℝ) : ℂ) ^ 2) / (4 * w)) =
        Complex.exp ((-(airyZero 0 : ℝ) : ℂ) * w + w ^ 3 / 12) * Complex.exp ((δ : ℂ) * w) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp3 : Complex.exp (-(((airyZero 0 + δ + (airyZero 0 - δ) : ℝ) : ℂ) / 2) * w + w ^ 3 / 12 -
        (((airyZero 0 + δ - (airyZero 0 - δ) : ℝ) : ℂ) ^ 2) / (4 * w)) =
        Complex.exp ((-(airyZero 0 : ℝ) : ℂ) * w + w ^ 3 / 12) * Complex.exp (-((δ : ℂ) ^ 2) / w) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hw_ne]; ring
    rw [hexp1, hexp2, hexp3]; ring
  rw [← heval]
  exact hderiv.2

/-! ### 4. Ray Integral Representation of `H_δ(w)` -/

/-- The unit ray direction `ω = e^{i π / 3} = 1/2 + i √3 / 2`. -/
noncomputable def omegaRay : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma omegaRay_re : omegaRay.re = 1 / 2 := rfl
lemma omegaRay_im : omegaRay.im = Real.sqrt 3 / 2 := rfl

lemma omegaRay_norm : ‖omegaRay‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [omegaRay_re, omegaRay_im]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : (1 / 2 : ℝ) * (1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 := by
    have : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      calc Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
        _ = 3 / 4 := by rw [h3]
    linarith
  rw [h1, Real.sqrt_one]

lemma omegaRay_ne_zero : omegaRay ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp [omegaRay_re] at this

lemma omegaRay_sq : omegaRay ^ 2 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
  apply Complex.ext
  · simp [sq, omegaRay_re, omegaRay_im]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [sq, omegaRay_re, omegaRay_im]; ring

lemma omegaRay_cube : omegaRay ^ 3 = -1 := by
  rw [pow_succ, omegaRay_sq]
  apply Complex.ext
  · simp [omegaRay_re, omegaRay_im]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [omegaRay_re, omegaRay_im]; ring

lemma norm_cpow_half_pi_mul {ζ : ℂ} (hζ : ζ ≠ 0) :
    ‖((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (Real.pi * ‖ζ‖) := by
  have hne : (Real.pi : ℂ) * ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hζ
  rw [Complex.norm_cpow_of_ne_zero hne, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
    show (1 / 2 : ℂ).im = 0 by norm_num, mul_zero, Real.exp_zero, div_one,
    ← Real.sqrt_eq_rpow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

lemma continuousAt_cpow_half_pi_mul {ζ : ℂ} (hζ : 0 < ζ.re) :
    ContinuousAt (fun z : ℂ => ((Real.pi : ℂ) * z) ^ (1 / 2 : ℂ)) ζ := by
  have hpi_re : 0 < ((Real.pi : ℂ) * ζ).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos Real.pi_pos hζ
  exact (((hasDerivAt_id ζ).const_mul (Real.pi : ℂ)).cpow_const (Or.inl hpi_re) (c := (1 / 2 : ℂ))).continuousAt

lemma cpow_half_pi_mul_ray {t : ℝ} (ht : 0 < t) :
    ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) * omegaRay ^ (1 / 2 : ℂ) := by
  have hmul : (Real.pi : ℂ) * ((t : ℂ) * omegaRay) = (((Real.pi * t : ℝ) : ℂ)) * omegaRay := by
    push_cast; ring
  have hpt : (0 : ℝ) < Real.pi * t := by positivity
  have hpt_ne : ((Real.pi * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpt.ne'
  have hne : ((Real.pi * t : ℝ) : ℂ) * omegaRay ≠ 0 := mul_ne_zero hpt_ne omegaRay_ne_zero
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hmul, Complex.cpow_def_of_ne_zero hne, Complex.log_ofReal_mul hpt omegaRay_ne_zero,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero omegaRay_ne_zero,
    h12, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hpt,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul]

private lemma continuousAt_airyJ_integrand_aux (m : ℕ) (x : ℝ) (C_den : ℂ) (hC : C_den ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ =>
      (-((s : ℂ) * omegaRay)) ^ m *
        (1 / (C_den * ((Real.sqrt s : ℝ) : ℂ))) *
        Complex.exp (-(x : ℂ) * ((s : ℂ) * omegaRay) + ((s : ℂ) * omegaRay) ^ 3 / 12) * omegaRay) t := by
  have hlin : Continuous (fun s : ℝ => (s : ℂ) * omegaRay) :=
    Complex.continuous_ofReal.mul continuous_const
  have hden_cont : Continuous (fun s : ℝ => C_den * ((Real.sqrt s : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt)
  have hden_ne : C_den * ((Real.sqrt t : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hC (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')
  have h1 : ContinuousAt (fun s : ℝ => (-((s : ℂ) * omegaRay)) ^ m) t := (hlin.neg.pow m).continuousAt
  have h2 : ContinuousAt (fun s : ℝ => (1 : ℂ) / (C_den * ((Real.sqrt s : ℝ) : ℂ))) t := by
    have hinv : ContinuousAt (fun s : ℝ => (C_den * ((Real.sqrt s : ℝ) : ℂ))⁻¹) t :=
      (continuousAt_inv₀ hden_ne).comp_of_eq hden_cont.continuousAt rfl
    exact hinv.congr (Filter.Eventually.of_forall fun s => (one_div _).symm)
  have h3 : ContinuousAt (fun s : ℝ =>
      Complex.exp (-(x : ℂ) * ((s : ℂ) * omegaRay) + ((s : ℂ) * omegaRay) ^ 3 / 12)) t :=
    (Complex.continuous_exp.comp ((continuous_const.mul hlin).add ((hlin.pow 3).div_const 12))).continuousAt
  exact ((h1.mul h2).mul h3).mul continuousAt_const

lemma continuousAt_airyJ_integrand (m : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ =>
      (-((s : ℂ) * omegaRay)) ^ m *
        (1 / (2 * ((Real.pi : ℂ) * ((s : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
        Complex.exp (-(x : ℂ) * ((s : ℂ) * omegaRay) + ((s : ℂ) * omegaRay) ^ 3 / 12) * omegaRay) t := by
  have hC : (2 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) * omegaRay ^ (1 / 2 : ℂ) ≠ 0 := by
    have hom_ne : omegaRay ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero omegaRay_ne_zero]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')) hom_ne
  refine (continuousAt_airyJ_integrand_aux m x _ hC ht).congr ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [cpow_half_pi_mul_ray hs]
  ring

lemma re_neg_div_nonpos {ζ : ℂ} (hζ : 0 < ζ.re) (c : ℝ) (hc : 0 ≤ c) :
    (-((c : ℂ)) / ζ).re ≤ 0 := by
  have hre : (-((c : ℂ)) / ζ).re = -c * ζ.re / Complex.normSq ζ := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.inv_re]
    ring
  rw [hre]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hζ.le)
    (Complex.normSq_nonneg ζ)

lemma norm_laplaceWitnessDeriv_le (δ : ℝ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    ‖laplaceWitnessDeriv δ ζ‖ ≤
      (1 + (gammaWitness δ) ^ 2 + 2 * |gammaWitness δ|) / (2 * Real.sqrt (Real.pi * ‖ζ‖)) *
        Real.exp ((|airyZero 0| + |δ|) * ζ.re + (ζ ^ 3).re / 12) := by
  have hζ_ne : ζ ≠ 0 := by intro h; subst h; simp at hζ
  unfold laplaceWitnessDeriv
  rw [norm_mul, norm_mul, norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    norm_cpow_half_pi_mul hζ_ne, Complex.norm_exp]
  have hre_exp : ((-(airyZero 0 : ℝ) : ℂ) * ζ + ζ ^ 3 / 12).re = |airyZero 0| * ζ.re + (ζ ^ 3).re / 12 := by
    have ha : -airyZero 0 = |airyZero 0| := (abs_of_neg (airyZero_neg 0)).symm
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.div_ofNat_re, Complex.neg_re, Complex.neg_im, neg_zero]
    rw [← ha]
  rw [hre_exp]
  have hbrack : ‖Complex.exp (-(δ : ℂ) * ζ) + ((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ) -
      2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)‖ ≤
      (1 + (gammaWitness δ) ^ 2 + 2 * |gammaWitness δ|) * Real.exp (|δ| * ζ.re) := by
    have h1 : ‖Complex.exp (-(δ : ℂ) * ζ)‖ ≤ Real.exp (|δ| * ζ.re) := by
      rw [Complex.norm_exp, show (-(δ : ℂ) * ζ).re = -δ * ζ.re by simp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs δ) hζ.le)
    have h2 : ‖((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ)‖ ≤
        (gammaWitness δ) ^ 2 * Real.exp (|δ| * ζ.re) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp,
        show ((δ : ℂ) * ζ).re = δ * ζ.re by simp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self δ) hζ.le)) (sq_nonneg _)
    have h3 : ‖2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)‖ ≤
        2 * |gammaWitness δ| * Real.exp (|δ| * ζ.re) := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      have hle1 : Real.exp ((-((δ : ℂ) ^ 2) / ζ).re) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hsq : -((δ : ℂ) ^ 2) / ζ = -(((δ ^ 2 : ℝ) : ℂ)) / ζ := by push_cast; rfl
        rw [hsq]
        exact re_neg_div_nonpos hζ (δ ^ 2) (sq_nonneg δ)
      have h1e : 1 ≤ Real.exp (|δ| * ζ.re) := Real.one_le_exp (mul_nonneg (abs_nonneg δ) hζ.le)
      nlinarith [abs_nonneg (gammaWitness δ)]
    have htri := norm_sub_le (Complex.exp (-(δ : ℂ) * ζ) + ((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ))
      (2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / ζ))
    have htri2 := norm_add_le (Complex.exp (-(δ : ℂ) * ζ)) (((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ))
    linarith
  have hden_pos : 0 < 2 * Real.sqrt (Real.pi * ‖ζ‖) := by positivity
  calc 1 / (2 * Real.sqrt (Real.pi * ‖ζ‖)) * Real.exp (|airyZero 0| * ζ.re + (ζ ^ 3).re / 12) *
        ‖Complex.exp (-(δ : ℂ) * ζ) + ((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ) -
          2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)‖
      ≤ 1 / (2 * Real.sqrt (Real.pi * ‖ζ‖)) * Real.exp (|airyZero 0| * ζ.re + (ζ ^ 3).re / 12) *
          ((1 + (gammaWitness δ) ^ 2 + 2 * |gammaWitness δ|) * Real.exp (|δ| * ζ.re)) :=
        mul_le_mul_of_nonneg_left hbrack (by positivity)
    _ = (1 + (gammaWitness δ) ^ 2 + 2 * |gammaWitness δ|) / (2 * Real.sqrt (Real.pi * ‖ζ‖)) *
          Real.exp ((|airyZero 0| + |δ|) * ζ.re + (ζ ^ 3).re / 12) := by
        have hexp : Real.exp (|airyZero 0| * ζ.re + (ζ ^ 3).re / 12) * Real.exp (|δ| * ζ.re) =
            Real.exp ((|airyZero 0| + |δ|) * ζ.re + (ζ ^ 3).re / 12) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination ((1 + (gammaWitness δ) ^ 2 + 2 * |gammaWitness δ|) /
          (2 * Real.sqrt (Real.pi * ‖ζ‖))) * hexp

lemma cube_re_add_ray (w : ℂ) (t : ℝ) :
    ((w + (t : ℂ) * omegaRay) ^ 3).re =
      (w ^ 3).re + 3 * t * (w ^ 2 * omegaRay).re + 3 * t ^ 2 * (w * omegaRay ^ 2).re - t ^ 3 := by
  have h : (w + (t : ℂ) * omegaRay) ^ 3 =
      w ^ 3 + ((3 * t : ℝ) : ℂ) * (w ^ 2 * omegaRay) + ((3 * t ^ 2 : ℝ) : ℂ) * (w * omegaRay ^ 2) - ((t ^ 3 : ℝ) : ℂ) := by
    have h3 : ((t : ℂ) * omegaRay) ^ 3 = -(t : ℂ) ^ 3 := by
      rw [mul_pow, omegaRay_cube]; ring
    push_cast
    linear_combination h3
  rw [h]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma integrableOn_inv_sqrt_mul_exp_neg_cube (A : ℝ) :
    IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 24)) (Ioi 0) volume := by
  -- Split into `(0, 1]` and `(1, ∞)`.
  have hcont : ContinuousOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 24)) (Ioi 0) :=
    ((Real.continuous_sqrt.continuousOn.inv₀ fun t ht => (Real.sqrt_pos.mpr ht).ne').mul
      (Real.continuous_exp.comp (by fun_prop)).continuousOn)
  have h1 : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 24)) (Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (|A|) * t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2))).1.const_mul _
    refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le]
    rw [hpow, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.1.le _)
    exact Real.exp_le_exp.mpr (by
      have h1 : A * t ≤ |A| * t := mul_le_mul_of_nonneg_right (le_abs_self A) ht.1.le
      have h2 : |A| * t ≤ |A| * 1 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg A)
      nlinarith [pow_nonneg ht.1.le 3])
  have h2 : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 24)) (Ioi 1) volume := by
    let B : ℝ := max 1 (Real.sqrt (24 * (|A| + 1)))
    have hB1 : 1 ≤ B := le_max_left _ _
    have hBsq : 24 * (|A| + 1) ≤ B ^ 2 := by
      have h0 : 0 ≤ 24 * (|A| + 1) := by positivity
      calc 24 * (|A| + 1) = (Real.sqrt (24 * (|A| + 1))) ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ B ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (24 * (|A| + 1)), le_max_right (1 : ℝ) (Real.sqrt (24 * (|A| + 1)))])
            (le_max_right _ _)
    have hdom0 : IntegrableOn (fun t : ℝ => Real.exp ((|A| + 1) * B) * Real.exp ((-1 : ℝ) * t)) (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 1).const_mul _
    have hdom : IntegrableOn (fun t : ℝ => Real.exp ((|A| + 1) * B) * Real.exp (-t)) (Ioi 1) volume :=
      hdom0.congr_fun (fun t _ => by simp) measurableSet_Ioi
    refine hdom.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq1 : (Real.sqrt t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1.le)
    have hexp : Real.exp (A * t - t ^ 3 / 24) ≤ Real.exp ((|A| + 1) * B) * Real.exp (-t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      by_cases htB : t ≤ B
      · have h1 : A * t ≤ |A| * t := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
        have h2 : (|A| + 1) * t ≤ (|A| + 1) * B := mul_le_mul_of_nonneg_left htB (by positivity)
        nlinarith [pow_nonneg (show 0 ≤ t by linarith) 3]
      · push Not at htB
        have h1 : A * t ≤ |A| * t := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
        have h2 : 24 * (|A| + 1) ≤ t ^ 2 := le_trans hBsq (sq_le_sq' (by linarith) htB.le)
        have h3 : (|A| + 1) * t ≤ t ^ 3 / 24 := by nlinarith
        have h4 : 0 ≤ (|A| + 1) * B := by positivity
        linarith
    calc (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 24)
        ≤ 1 * Real.exp (A * t - t ^ 3 / 24) := mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos _).le
      _ ≤ Real.exp ((|A| + 1) * B) * Real.exp (-t) := by linarith
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h1.union h2

/-- The ray integral `G_δ(w) = -∫₀^∞ H_δ'(w + t ω) ω dt` on `{Re w ≥ 0}`. -/
noncomputable def laplaceWitnessRay (δ : ℝ) (w : ℂ) : ℂ :=
  -(∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay) * omegaRay)

lemma integrableOn_laplaceWitnessDeriv_ray (δ : ℝ) {w : ℂ} (hw : 0 ≤ w.re) :
    IntegrableOn (fun t : ℝ => laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay) * omegaRay) (Ioi 0) volume := by
  let M : ℝ := 1 + (gammaWitness δ) ^ 2 + 2 * |gammaWitness δ|
  let A : ℝ := |airyZero 0| + |δ| + 1 + ‖w‖ ^ 2 + ‖w‖ + 1
  -- On `t > 0`, `Re((w + t ω)³) / 12 ≤ (w³).re / 12 + (‖w‖²/4) t + (‖w‖/4) t² - t³/12`.
  -- Since `(‖w‖/4) t² ≤ t³/24 + 6 ‖w‖³ / 4`, we get `(w + t ω)³.re / 12 ≤ C_w + A t - t³/24`.
  let Cw : ℝ := (|airyZero 0| + |δ|) * w.re + (w ^ 3).re / 12 + 9 * ‖w‖ ^ 3 + 1
  have hdom : IntegrableOn (fun t : ℝ =>
      (M * Real.exp Cw / (2 * Real.sqrt (Real.pi / 2))) *
        ((Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 24))) (Ioi 0) volume :=
    (integrableOn_inv_sqrt_mul_exp_neg_cube A).const_mul _
  have hcont : ContinuousOn (fun t : ℝ => laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay) * omegaRay) (Ioi 0) := by
    intro t ht
    have hre : 0 < (w + (t : ℂ) * omegaRay).re := by
      simp [omegaRay_re]; linarith [Set.mem_Ioi.mp ht]
    have hne : (w + (t : ℂ) * omegaRay) ≠ 0 := by intro h; rw [h] at hre; simp at hre
    have hpi_re : 0 < ((Real.pi : ℂ) * (w + (t : ℂ) * omegaRay)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos Real.pi_pos hre
    have hslit : (Real.pi : ℂ) * (w + (t : ℂ) * omegaRay) ∈ Complex.slitPlane := Or.inl hpi_re
    have h1 : ContinuousAt (fun s : ℝ => w + (s : ℂ) * omegaRay) t :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have h2 : ContinuousAt (fun ζ : ℂ => ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ)) (w + (t : ℂ) * omegaRay) :=
      continuousAt_cpow_half_pi_mul hre
    have h3 : ContinuousAt (laplaceWitnessDeriv δ) (w + (t : ℂ) * omegaRay) := by
      unfold laplaceWitnessDeriv
      refine (((continuousAt_const.div (continuousAt_const.mul h2) ?_).mul ?_).mul ?_)
      · apply mul_ne_zero (by norm_num)
        intro h0
        dsimp only at h0
        have hnv := norm_cpow_half_pi_mul hne
        rw [h0, norm_zero] at hnv
        exact (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (norm_pos_iff.mpr hne))).ne' hnv.symm
      · exact Complex.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id).add ((continuousAt_id.pow 3).div_const _))
      · refine (((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).add
          (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)))).sub
          (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.div continuousAt_id hne))))
    have hcomp : ContinuousAt (fun s : ℝ => laplaceWitnessDeriv δ (w + (s : ℂ) * omegaRay)) t :=
      h3.comp_of_eq h1 rfl
    exact (hcomp.mul continuousAt_const).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hre : 0 < (w + (t : ℂ) * omegaRay).re := by simp [omegaRay_re]; linarith
  have hnorm_ge : t / 2 ≤ ‖w + (t : ℂ) * omegaRay‖ := by
    calc t / 2 ≤ w.re + t / 2 := by linarith
      _ = (w + (t : ℂ) * omegaRay).re := by simp [omegaRay_re]; ring
      _ ≤ ‖w + (t : ℂ) * omegaRay‖ := Complex.re_le_norm _
  rw [norm_mul, omegaRay_norm, mul_one]
  have hbd := norm_laplaceWitnessDeriv_le δ hre
  have hsqrt_le : Real.sqrt (Real.pi / 2) * Real.sqrt t ≤ Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hdiv_le : M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖)) ≤
      (M / (2 * Real.sqrt (Real.pi / 2))) * (Real.sqrt t)⁻¹ := by
    have hden1 : 0 < 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt t) := by positivity
    have hden2 : 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt t) ≤ 2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖) := by
      linarith
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    calc M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖))
        ≤ M / (2 * (Real.sqrt (Real.pi / 2) * Real.sqrt t)) := div_le_div_of_nonneg_left hM hden1 hden2
      _ = M / (2 * Real.sqrt (Real.pi / 2)) * (Real.sqrt t)⁻¹ := by ring
  have hexp_le : (|airyZero 0| + |δ|) * (w + (t : ℂ) * omegaRay).re + ((w + (t : ℂ) * omegaRay) ^ 3).re / 12 ≤
      Cw + (A * t - t ^ 3 / 24) := by
    rw [cube_re_add_ray]
    have hre_eq : (w + (t : ℂ) * omegaRay).re = w.re + t / 2 := by simp [omegaRay_re]; ring
    rw [hre_eq]
    have h1 : (w ^ 2 * omegaRay).re ≤ ‖w‖ ^ 2 := by
      calc (w ^ 2 * omegaRay).re ≤ ‖w ^ 2 * omegaRay‖ := Complex.re_le_norm _
        _ = ‖w‖ ^ 2 := by rw [norm_mul, norm_pow, omegaRay_norm, mul_one]
    have h2 : (w * omegaRay ^ 2).re ≤ ‖w‖ := by
      calc (w * omegaRay ^ 2).re ≤ ‖w * omegaRay ^ 2‖ := Complex.re_le_norm _
        _ = ‖w‖ := by rw [norm_mul, norm_pow, omegaRay_norm, one_pow, mul_one]
    have h3 : (1 / 4 : ℝ) * t ^ 2 * ‖w‖ ≤ t ^ 3 / 24 + 9 * ‖w‖ ^ 3 := by
      by_cases htw : t ≤ 6 * ‖w‖
      · have : t ^ 2 ≤ 36 * ‖w‖ ^ 2 := by nlinarith
        nlinarith [pow_nonneg ht0.le 3, norm_nonneg w]
      · push Not at htw
        nlinarith [sq_nonneg t, norm_nonneg w]
    dsimp only [Cw, A]
    nlinarith [abs_nonneg (airyZero 0), abs_nonneg δ, norm_nonneg w]
  calc ‖laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay)‖
      ≤ M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖)) *
          Real.exp ((|airyZero 0| + |δ|) * (w + (t : ℂ) * omegaRay).re + ((w + (t : ℂ) * omegaRay) ^ 3).re / 12) := hbd
    _ ≤ (M / (2 * Real.sqrt (Real.pi / 2)) * (Real.sqrt t)⁻¹) * Real.exp (Cw + (A * t - t ^ 3 / 24)) :=
        mul_le_mul hdiv_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
    _ = M * Real.exp Cw / (2 * Real.sqrt (Real.pi / 2)) * ((Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 24)) := by
        rw [Real.exp_add]; ring

/-! ### 5. The Auxiliary Integral `J(x)` and `J(a₁) = 0` -/

/-- The auxiliary ray integral `J(x) = ∫₀^{∞ e^{iπ/3}} e^{-x ζ + ζ³/12} / (2 √(π ζ)) dζ`. -/
noncomputable def airyJ (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ),
    (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
      Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay

/-- `k`-th derivative of `airyJ` under the integral sign. -/
noncomputable def airyJDeriv (k : ℕ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ),
    (-((t : ℂ) * omegaRay)) ^ k *
      (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
      Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay

lemma airyJDeriv_zero (x : ℝ) : airyJDeriv 0 x = airyJ x := by
  unfold airyJDeriv airyJ; simp

lemma integrableOn_pow_mul_inv_sqrt_exp_cube (k : ℕ) (A : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ k * (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 12)) (Ioi 0) volume := by
  -- Bounded by `C * (Real.sqrt t)⁻¹ * Real.exp ((A + k) * t - t³ / 24)` since `t^k ≤ k! * e^t`!
  have hdom := (integrableOn_inv_sqrt_mul_exp_neg_cube (A + (k : ℝ))).const_mul ((k.factorial : ℝ))
  have hcont : ContinuousOn (fun t : ℝ => t ^ k * (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 12)) (Ioi 0) :=
    ((continuousOn_pow k).mul (Real.continuous_sqrt.continuousOn.inv₀ fun t ht => (Real.sqrt_pos.mpr ht).ne')).mul
      (Real.continuous_exp.comp (by fun_prop)).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htk : t ^ k ≤ (k.factorial : ℝ) * Real.exp ((k : ℝ) * t) := by
    have h1 : t ^ k / (k.factorial : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t ht0.le k
    have h2 : t ^ k ≤ (k.factorial : ℝ) * Real.exp t := by
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have := (div_le_iff₀ hfac).mp h1
      linarith
    rcases k with _ | k'
    · simp
    · have hk1 : (1 : ℝ) ≤ (k' + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k'
      have hexp : Real.exp t ≤ Real.exp (((k' + 1 : ℕ) : ℝ) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact le_trans h2 (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
  have hcube : A * t - t ^ 3 / 12 ≤ A * t - t ^ 3 / 24 := by
    have : 0 ≤ t ^ 3 := pow_nonneg ht0.le 3; linarith
  calc t ^ k * (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 12)
      ≤ ((k.factorial : ℝ) * Real.exp ((k : ℝ) * t)) * (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 24) :=
        mul_le_mul (mul_le_mul_of_nonneg_right htk (by positivity)) (Real.exp_le_exp.mpr hcube)
          (Real.exp_pos _).le (by positivity)
    _ = (k.factorial : ℝ) * ((Real.sqrt t)⁻¹ * Real.exp ((A + (k : ℝ)) * t - t ^ 3 / 24)) := by
        have : Real.exp ((k : ℝ) * t) * Real.exp (A * t - t ^ 3 / 24) =
            Real.exp ((A + (k : ℝ)) * t - t ^ 3 / 24) := by rw [← Real.exp_add]; congr 1; ring
        linear_combination (k.factorial : ℝ) * (Real.sqrt t)⁻¹ * this

lemma hasDerivAt_airyJDeriv (k : ℕ) (x : ℝ) :
    HasDerivAt (airyJDeriv k) (airyJDeriv (k + 1) x) x := by
  let F : ℝ → ℝ → ℂ := fun y t =>
    (-((t : ℂ) * omegaRay)) ^ k *
      (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
      Complex.exp (-(y : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay
  let F' : ℝ → ℝ → ℂ := fun y t =>
    (-((t : ℂ) * omegaRay)) ^ (k + 1) *
      (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
      Complex.exp (-(y : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay
  let A : ℝ := (|x| + 1) / 2
  let bound : ℝ → ℝ := fun t => (2 * Real.sqrt Real.pi)⁻¹ * (t ^ (k + 1) * (Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 12))
  have hnorm_F : ∀ (m : ℕ) (y t : ℝ), 0 < t →
      ‖(-((t : ℂ) * omegaRay)) ^ m *
        (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
        Complex.exp (-(y : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay‖ =
      (2 * Real.sqrt Real.pi)⁻¹ * (t ^ m * (Real.sqrt t)⁻¹ * Real.exp (-(y / 2) * t - t ^ 3 / 12)) := by
    intro m y t ht
    have hne : (t : ℂ) * omegaRay ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') omegaRay_ne_zero
    rw [norm_mul, norm_mul, norm_mul, omegaRay_norm, mul_one, norm_pow, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, omegaRay_norm, mul_one,
      norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hne,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, omegaRay_norm, mul_one,
      Complex.norm_exp, Real.sqrt_mul Real.pi_pos.le]
    have hre : (-(y : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12).re = -(y / 2) * t - t ^ 3 / 12 := by
      have h3 : ((t : ℂ) * omegaRay) ^ 3 = -(t : ℂ) ^ 3 := by rw [mul_pow, omegaRay_cube]; ring
      have ht3 : ((t : ℂ) ^ 3).re = t ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h3]
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_im, neg_zero, zero_mul, mul_zero, sub_zero, omegaRay_re, Complex.div_ofNat_re, ht3]
      ring
    rw [hre]; ring
  have hmeas : ∀ (m : ℕ) (y : ℝ), AEStronglyMeasurable (fun t : ℝ =>
      (-((t : ℂ) * omegaRay)) ^ m *
        (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
        Complex.exp (-(y : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay)
      (volume.restrict (Ioi 0)) := fun m y =>
    ContinuousOn.aestronglyMeasurable (fun _ ht => (continuousAt_airyJ_integrand m y ht).continuousWithinAt) measurableSet_Ioi
  have hF_int : IntegrableOn (F x) (Ioi 0) volume := by
    have hdom := (integrableOn_pow_mul_inv_sqrt_exp_cube k (-(x / 2))).const_mul (2 * Real.sqrt Real.pi)⁻¹
    refine hdom.mono' (hmeas k x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hnorm_F k x t ht]
  have hbound_int : IntegrableOn bound (Ioi 0) volume :=
    (integrableOn_pow_mul_inv_sqrt_exp_cube (k + 1) A).const_mul (2 * Real.sqrt Real.pi)⁻¹
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
    (F := F) (F' := F') (bound := bound) (μ := volume.restrict (Ioi 0))
    (Filter.Eventually.of_forall fun y => hmeas k y)
    hF_int
    (hmeas (k + 1) x)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      have ht0 : 0 < t := ht
      have hy_bd : -(y / 2) ≤ A := by
        have hdist : |y - x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
        have := (abs_lt.mp hdist).1
        dsimp only [A]; linarith [neg_abs_le x]
      rw [hnorm_F (k + 1) y t ht0]
      dsimp only [bound]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
        (by positivity))
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ y _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun z : ℝ => Complex.exp (-(z : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12))
          (Complex.exp (-(y : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) *
            (-((t : ℂ) * omegaRay))) y := by
        have hin : HasDerivAt (fun z : ℝ => -(z : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12)
            (-((t : ℂ) * omegaRay)) y := by
          have h := ((Complex.ofRealCLM.hasDerivAt (x := y)).neg.mul_const ((t : ℂ) * omegaRay)).add_const
            (((t : ℂ) * omegaRay) ^ 3 / 12)
          simpa using h
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp y hin
      have h2 := (h1.const_mul ((-((t : ℂ) * omegaRay)) ^ k *
        (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))))).mul_const omegaRay
      convert h2 using 1; rw [pow_succ]; ring)
  exact hderiv.2

lemma airyJ_ode (x : ℝ) :
    airyJDeriv 3 x - 4 * (x : ℂ) * airyJDeriv 1 x - 2 * airyJDeriv 0 x = 0 := by
  -- Express the LHS as the integral of a total derivative `d/dt (g(t))` vanishing at `0⁺` and `+∞`!
  let c₀ : ℂ := omegaRay ^ (1 / 2 : ℂ) / ((Real.sqrt Real.pi : ℝ) : ℂ)
  let g : ℝ → ℂ := fun t => -2 * c₀ * ((Real.sqrt t : ℝ) : ℂ) *
    Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) - ((t : ℂ) ^ 3) / 12)
  have hcpow_split : ∀ t : ℝ, 0 < t →
      ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) * omegaRay ^ (1 / 2 : ℂ) := by
    intro t ht
    have hmul : (Real.pi : ℂ) * ((t : ℂ) * omegaRay) = (((Real.pi * t : ℝ) : ℂ)) * omegaRay := by
      push_cast; ring
    have hpt : (0 : ℝ) < Real.pi * t := by positivity
    have hpt_ne : ((Real.pi * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpt.ne'
    have hne : ((Real.pi * t : ℝ) : ℂ) * omegaRay ≠ 0 := mul_ne_zero hpt_ne omegaRay_ne_zero
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hmul, Complex.cpow_def_of_ne_zero hne, Complex.log_ofReal_mul hpt omegaRay_ne_zero,
      add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero omegaRay_ne_zero,
      h12, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hpt,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul]
  have hom_sq : omegaRay ^ (1 / 2 : ℂ) * omegaRay ^ (1 / 2 : ℂ) = omegaRay := by
    rw [← Complex.cpow_add _ _ omegaRay_ne_zero]; norm_num
  have hom_ne : omegaRay ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hom_sq; exact omegaRay_ne_zero hom_sq.symm
  -- Rewrite integrand of `airyJDeriv 3 x - 4 x airyJDeriv 1 x - 2 airyJDeriv 0 x` as `g'(t)`!
  have hderiv_g : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g
      (((-((t : ℂ) * omegaRay)) ^ 3 - 4 * (x : ℂ) * (-((t : ℂ) * omegaRay)) ^ 1 - 2) *
        (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
        Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsq_d : HasDerivAt (fun s : ℝ => ((Real.sqrt s : ℝ) : ℂ))
        (((1 / (2 * Real.sqrt t) : ℝ) : ℂ)) t := by
      have h := (Real.hasDerivAt_sqrt ht0.ne').ofReal_comp
      exact h
    have hexp_d : HasDerivAt (fun s : ℝ => Complex.exp (-(x : ℂ) * ((s : ℂ) * omegaRay) - (s : ℂ) ^ 3 / 12))
        (Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) - (t : ℂ) ^ 3 / 12) *
          (-(x : ℂ) * omegaRay - (t : ℂ) ^ 2 / 4)) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(x : ℂ) * ((s : ℂ) * omegaRay) - (s : ℂ) ^ 3 / 12)
          (-(x : ℂ) * omegaRay - (t : ℂ) ^ 2 / 4) t := by
        have ha : HasDerivAt (fun s : ℝ => -(x : ℂ) * ((s : ℂ) * omegaRay)) (-(x : ℂ) * omegaRay) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const omegaRay).const_mul (-(x : ℂ))
        have hb : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 3 / 12) ((t : ℂ) ^ 2 / 4) t := by
          have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow 3).div_const (12 : ℂ)
          refine h.congr_deriv ?_; simp; ring
        exact ha.sub hb
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp t h1
    have hprod := (hsq_d.const_mul (-2 * c₀)).mul hexp_d
    refine hprod.congr_deriv ?_
    have h3 : ((t : ℂ) * omegaRay) ^ 3 = -(t : ℂ) ^ 3 := by rw [mul_pow, omegaRay_cube]; ring
    have hneg3 : (-((t : ℂ) * omegaRay)) ^ 3 = (t : ℂ) ^ 3 := by
      rw [show (-((t : ℂ) * omegaRay)) ^ 3 = -(((t : ℂ) * omegaRay) ^ 3) by ring, h3, neg_neg]
    rw [hneg3, h3, hcpow_split t ht0]
    have hsqrt_t_ne : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht0).ne'
    have hsqrt_pi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have htsq : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0.le]
    dsimp only [c₀]
    have hsub : -(x : ℂ) * ((t : ℂ) * omegaRay) + -(t : ℂ) ^ 3 / 12 =
        -(x : ℂ) * ((t : ℂ) * omegaRay) - (t : ℂ) ^ 3 / 12 := by ring
    rw [hsub]
    have hom_sq2 : (omegaRay ^ (1 / 2 : ℂ)) ^ 2 = omegaRay := by rw [sq, hom_sq]
    have htsq2 : ((Real.sqrt t : ℝ) : ℂ) ^ 2 = (t : ℂ) := by rw [sq, htsq]
    push_cast
    field_simp [hsqrt_t_ne, hsqrt_pi_ne, hom_ne]
    rw [hom_sq2, htsq2]; ring
  -- Integrability of the three pieces:
  have hint : ∀ m : ℕ, IntegrableOn (fun t : ℝ =>
      (-((t : ℂ) * omegaRay)) ^ m *
        (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
        Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay) (Ioi 0) volume := by
    intro m
    have hdom := (integrableOn_pow_mul_inv_sqrt_exp_cube m (-(x / 2))).const_mul (2 * Real.sqrt Real.pi)⁻¹
    refine hdom.mono' (ContinuousOn.aestronglyMeasurable
      (fun _ ht => (continuousAt_airyJ_integrand m x ht).continuousWithinAt) measurableSet_Ioi) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hne : (t : ℂ) * omegaRay ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') omegaRay_ne_zero
      rw [norm_mul, norm_mul, norm_mul, omegaRay_norm, mul_one, norm_pow, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one,
        norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hne,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one,
        Complex.norm_exp, Real.sqrt_mul Real.pi_pos.le]
      have hre : (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12).re = -(x / 2) * t - t ^ 3 / 12 := by
        have h3 : ((t : ℂ) * omegaRay) ^ 3 = -(t : ℂ) ^ 3 := by rw [mul_pow, omegaRay_cube]; ring
        have ht3 : ((t : ℂ) ^ 3).re = t ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [h3]
        simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.neg_im, neg_zero, zero_mul, mul_zero, sub_zero, omegaRay_re, Complex.div_ofNat_re, ht3]
        ring
      rw [hre]; exact le_of_eq (by ring)
  have hcomb_int : IntegrableOn (fun t : ℝ =>
      (((-((t : ℂ) * omegaRay)) ^ 3 - 4 * (x : ℂ) * (-((t : ℂ) * omegaRay)) ^ 1 - 2) *
        (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
        Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay)) (Ioi 0) volume := by
    have h := ((hint 3).sub ((hint 1).const_mul (4 * (x : ℂ)))).sub ((hint 0).const_mul (2 : ℂ))
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]; ring
  have hg_zero : Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous g := by
      unfold g
      exact (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt)).mul (by fun_prop)
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hg_inf : Tendsto g atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => 2 * ‖c₀‖ * Real.sqrt t * Real.exp (-(x / 2) * t - t ^ 3 / 12)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t), Complex.norm_exp]
      have hre : (-(x : ℂ) * ((t : ℂ) * omegaRay) - (t : ℂ) ^ 3 / 12).re = -(x / 2) * t - t ^ 3 / 12 := by
        have ht3 : ((t : ℂ) ^ 3).re = t ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.neg_im, neg_zero, zero_mul, mul_zero, sub_zero, omegaRay_re, Complex.div_ofNat_re, ht3]
        ring
      rw [hre]
    · have h1 : Tendsto (fun t : ℝ => Real.sqrt t * Real.exp (-(x / 2) * t - t ^ 3 / 12)) atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun t : ℝ => Real.exp (-t)) ?_ ?_
        · filter_upwards [eventually_gt_atTop (max 1 (Real.sqrt (12 * (|x| + 2))))] with t ht
          have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
          have ht2 : Real.sqrt (12 * (|x| + 2)) < t := lt_of_le_of_lt (le_max_right _ _) ht
          have hsq : 12 * (|x| + 2) ≤ t ^ 2 := by
            have h0 : 0 ≤ 12 * (|x| + 2) := by positivity
            calc 12 * (|x| + 2) = (Real.sqrt (12 * (|x| + 2))) ^ 2 := (Real.sq_sqrt h0).symm
              _ ≤ t ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (12 * (|x| + 2))]) ht2.le
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hst : Real.sqrt t ≤ Real.exp t := by
            have h1 : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
            have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
            linarith
          calc Real.sqrt t * Real.exp (-(x / 2) * t - t ^ 3 / 12)
              ≤ Real.exp t * Real.exp (-(x / 2) * t - t ^ 3 / 12) :=
                mul_le_mul_of_nonneg_right hst (Real.exp_pos _).le
            _ = Real.exp ((1 - x / 2) * t - t ^ 3 / 12) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by
                have hax : -(x / 2) ≤ |x| := by linarith [neg_abs_le x, le_abs_self x]
                nlinarith [sq_nonneg t])
        · exact (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).congr fun _ => rfl
      have hm := tendsto_const_nhds (x := 2 * ‖c₀‖).mul h1
      simp only [mul_zero] at hm
      exact hm.congr fun t => by ring
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    have hc : Continuous g := by
      unfold g
      exact (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt)).mul (by fun_prop)
    exact hc.continuousWithinAt
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hderiv_g hcomb_int hg_inf
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have hlhs : airyJDeriv 3 x - 4 * (x : ℂ) * airyJDeriv 1 x - 2 * airyJDeriv 0 x =
      ∫ t in Ioi (0 : ℝ),
        (((-((t : ℂ) * omegaRay)) ^ 3 - 4 * (x : ℂ) * (-((t : ℂ) * omegaRay)) ^ 1 - 2) *
          (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
          Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay) := by
    unfold airyJDeriv
    rw [← integral_const_mul, ← integral_const_mul]
    have hsub1 := integral_sub (hint 3) ((hint 1).const_mul (4 * (x : ℂ)))
    have hsub2 := integral_sub ((hint 3).sub ((hint 1).const_mul (4 * (x : ℂ)))) ((hint 0).const_mul (2 : ℂ))
    dsimp only [Pi.sub_apply] at hsub1 hsub2
    rw [← hsub1, ← hsub2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  rw [hlhs, hftc]

/-- **`J(a₁) = 0`** proved via the exact first integral
`Q(x) = J''(x) Ai(x)² - 2 J'(x) Ai(x) Ai'(x) + 2 J(x) (Ai'(x)² - x Ai(x)²)`,
which satisfies `Q'(x) = (J''' - 4 x J' - 2 J) Ai(x)² = 0` and `Q(x) → 0` as `x → +∞`. -/
theorem airyJ_airyZero_zero : airyJ (airyZero 0) = 0 := by
  let Q : ℝ → ℂ := fun x =>
    airyJDeriv 2 x * (Ai x : ℂ) ^ 2 -
    2 * airyJDeriv 1 x * (Ai x : ℂ) * (Ai' x : ℂ) +
    2 * airyJDeriv 0 x * (airyEnergy x : ℂ)
  have hQ_deriv : ∀ x : ℝ, HasDerivAt Q 0 x := by
    intro x
    have hAi : HasDerivAt (fun y : ℝ => (Ai y : ℂ)) (Ai' x : ℂ) x := (hasDerivAt_Ai x).ofReal_comp
    have hAi' : HasDerivAt (fun y : ℝ => (Ai' y : ℂ)) ((x * Ai x : ℝ) : ℂ) x := (hasDerivAt_Ai' x).ofReal_comp
    have hE : HasDerivAt (fun y : ℝ => (airyEnergy y : ℂ)) (-(Ai x ^ 2 : ℝ) : ℂ) x :=
      (hasDerivAt_airyEnergy x).ofReal_comp
    have hJ0 := hasDerivAt_airyJDeriv 0 x
    have hJ1 := hasDerivAt_airyJDeriv 1 x
    have hJ2 := hasDerivAt_airyJDeriv 2 x
    have h1 := hJ2.mul (hAi.pow 2)
    have h2 := ((hJ1.const_mul (2 : ℂ)).mul hAi).mul hAi'
    have h3 := (hJ0.const_mul (2 : ℂ)).mul hE
    have hsum := (h1.sub h2).add h3
    refine hsum.congr_deriv ?_
    have hE_def : (airyEnergy x : ℂ) = (Ai' x : ℂ) ^ 2 - (x : ℂ) * (Ai x : ℂ) ^ 2 := by
      unfold airyEnergy; push_cast; ring
    have hode := airyJ_ode x
    dsimp only [Pi.pow_apply, Pi.mul_apply]
    push_cast
    linear_combination (Ai x : ℂ) ^ 2 * hode + 2 * airyJDeriv 1 x * hE_def
  have hQ_const : ∀ x y : ℝ, Q x = Q y := fun x y =>
    is_const_of_deriv_eq_zero (fun z => (hQ_deriv z).differentiableAt) (fun z => (hQ_deriv z).deriv) x y
  -- Uniform bound on `‖airyJDeriv m x‖` for `x ≥ 0`:
  have hJ_bdd : ∀ m : ℕ, ∃ C > 0, ∀ x ≥ (0 : ℝ), ‖airyJDeriv m x‖ ≤ C := by
    intro m
    let I : ℝ := (2 * Real.sqrt Real.pi)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ m * (Real.sqrt t)⁻¹ * Real.exp (0 * t - t ^ 3 / 12)
    refine ⟨max I 1, by positivity, fun x hx => ?_⟩
    refine le_trans ?_ (le_max_left I 1)
    unfold airyJDeriv
    calc ‖∫ t in Ioi (0 : ℝ),
            (-((t : ℂ) * omegaRay)) ^ m *
              (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
              Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay‖
        ≤ ∫ t in Ioi (0 : ℝ),
            ‖(-((t : ℂ) * omegaRay)) ^ m *
              (1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
              Complex.exp (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12) * omegaRay‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), (2 * Real.sqrt Real.pi)⁻¹ * (t ^ m * (Real.sqrt t)⁻¹ * Real.exp (0 * t - t ^ 3 / 12)) := by
          refine setIntegral_mono_on ?_ ((integrableOn_pow_mul_inv_sqrt_exp_cube m 0).const_mul _) measurableSet_Ioi fun t ht => ?_
          · have hdom := (integrableOn_pow_mul_inv_sqrt_exp_cube m 0).const_mul (2 * Real.sqrt Real.pi)⁻¹
            refine hdom.mono' (ContinuousOn.aestronglyMeasurable
              (fun _ ht => (continuousAt_airyJ_integrand m x ht).norm.continuousWithinAt) measurableSet_Ioi) ?_
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              have ht0 : 0 < t := ht
              have hne : (t : ℂ) * omegaRay ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') omegaRay_ne_zero
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
                norm_mul, norm_mul, norm_mul, omegaRay_norm, mul_one, norm_pow, norm_neg, norm_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one,
                norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hne,
                norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one,
                Complex.norm_exp, Real.sqrt_mul Real.pi_pos.le]
              have hre : (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12).re = -(x / 2) * t - t ^ 3 / 12 := by
                have h3 : ((t : ℂ) * omegaRay) ^ 3 = -(t : ℂ) ^ 3 := by rw [mul_pow, omegaRay_cube]; ring
                have ht3 : ((t : ℂ) ^ 3).re = t ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
                rw [h3]
                simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
                  Complex.neg_im, neg_zero, zero_mul, mul_zero, sub_zero, omegaRay_re, Complex.div_ofNat_re, ht3]
                ring
              rw [hre]
              have hexp : Real.exp (-(x / 2) * t - t ^ 3 / 12) ≤ Real.exp (0 * t - t ^ 3 / 12) :=
                Real.exp_le_exp.mpr (by nlinarith)
              calc t ^ m * (1 / (2 * (Real.sqrt Real.pi * Real.sqrt t))) * Real.exp (-(x / 2) * t - t ^ 3 / 12)
                  = (2 * Real.sqrt Real.pi)⁻¹ * (t ^ m * (Real.sqrt t)⁻¹ * Real.exp (-(x / 2) * t - t ^ 3 / 12)) := by ring
                _ ≤ (2 * Real.sqrt Real.pi)⁻¹ * (t ^ m * (Real.sqrt t)⁻¹ * Real.exp (0 * t - t ^ 3 / 12)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
          · have ht0 : 0 < t := ht
            have hne : (t : ℂ) * omegaRay ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') omegaRay_ne_zero
            rw [norm_mul, norm_mul, norm_mul, omegaRay_norm, mul_one, norm_pow, norm_neg, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one,
              norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hne,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one,
              Complex.norm_exp, Real.sqrt_mul Real.pi_pos.le]
            have hre : (-(x : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12).re = -(x / 2) * t - t ^ 3 / 12 := by
              have h3 : ((t : ℂ) * omegaRay) ^ 3 = -(t : ℂ) ^ 3 := by rw [mul_pow, omegaRay_cube]; ring
              have ht3 : ((t : ℂ) ^ 3).re = t ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
              rw [h3]
              simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.neg_im, neg_zero, zero_mul, mul_zero, sub_zero, omegaRay_re, Complex.div_ofNat_re, ht3]
              ring
            rw [hre]
            have hexp : Real.exp (-(x / 2) * t - t ^ 3 / 12) ≤ Real.exp (0 * t - t ^ 3 / 12) :=
              Real.exp_le_exp.mpr (by nlinarith)
            calc t ^ m * (1 / (2 * (Real.sqrt Real.pi * Real.sqrt t))) * Real.exp (-(x / 2) * t - t ^ 3 / 12)
                = (2 * Real.sqrt Real.pi)⁻¹ * (t ^ m * (Real.sqrt t)⁻¹ * Real.exp (-(x / 2) * t - t ^ 3 / 12)) := by ring
              _ ≤ (2 * Real.sqrt Real.pi)⁻¹ * (t ^ m * (Real.sqrt t)⁻¹ * Real.exp (0 * t - t ^ 3 / 12)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
      _ = I := by rw [integral_const_mul]
  obtain ⟨C0, hC0, hJ0_bdd⟩ := hJ_bdd 0
  obtain ⟨C1, hC1, hJ1_bdd⟩ := hJ_bdd 1
  obtain ⟨C2, hC2, hJ2_bdd⟩ := hJ_bdd 2
  -- Show `Q x → 0` as `x → +∞`:
  have hQ_lim : Tendsto Q atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => C2 * Ai x ^ 2 + 2 * C1 * |Ai x| * |Ai' x| + 2 * C0 * |airyEnergy x|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      dsimp only [Q]
      have h1 : ‖airyJDeriv 2 x * (Ai x : ℂ) ^ 2‖ ≤ C2 * Ai x ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (hJ2_bdd x hx) (sq_nonneg _)
      have h2 : ‖2 * airyJDeriv 1 x * (Ai x : ℂ) * (Ai' x : ℂ)‖ ≤ 2 * C1 * |Ai x| * |Ai' x| := by
        rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hJ1_bdd x hx) (by norm_num)) (abs_nonneg _)) (abs_nonneg _)
      have h3 : ‖2 * airyJDeriv 0 x * (airyEnergy x : ℂ)‖ ≤ 2 * C0 * |airyEnergy x| := by
        rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hJ0_bdd x hx) (by norm_num)) (abs_nonneg _)
      have htri := norm_add_le (airyJDeriv 2 x * (Ai x : ℂ) ^ 2 - 2 * airyJDeriv 1 x * (Ai x : ℂ) * (Ai' x : ℂ))
        (2 * airyJDeriv 0 x * (airyEnergy x : ℂ))
      have htri2 := norm_sub_le (airyJDeriv 2 x * (Ai x : ℂ) ^ 2) (2 * airyJDeriv 1 x * (Ai x : ℂ) * (Ai' x : ℂ))
      linarith
    · have h1 : Tendsto (fun x : ℝ => C2 * Ai x ^ 2) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_Ai_atTop.pow 2)
      have h2 : Tendsto (fun x : ℝ => 2 * C1 * |Ai x| * |Ai' x|) atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds.mul tendsto_Ai_atTop.abs).mul tendsto_Ai'_atTop.abs)
      have h3 : Tendsto (fun x : ℝ => 2 * C0 * |airyEnergy x|) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul tendsto_airyEnergy_atTop.abs
      simpa using (h1.add h2).add h3
  have hQ_a1 : Q (airyZero 0) = 0 := by
    have hconst_lim : Tendsto (fun _ : ℝ => Q (airyZero 0)) atTop (nhds 0) :=
      hQ_lim.congr fun x => (hQ_const (airyZero 0) x).symm
    exact tendsto_nhds_unique tendsto_const_nhds hconst_lim
  -- Evaluate `Q (airyZero 0)`: since `Ai (airyZero 0) = 0`, `Q (airyZero 0) = 2 * airyJ (airyZero 0) * Ai'(a₁)²`!
  have hQa1_eval : Q (airyZero 0) = 2 * airyJ (airyZero 0) * (Ai' (airyZero 0) : ℂ) ^ 2 := by
    dsimp only [Q]
    rw [airyJDeriv_zero, Ai_airyZero 0, airyEnergy, Ai_airyZero 0]
    simp
  rw [hQa1_eval] at hQ_a1
  have hne : (2 : ℂ) * (Ai' (airyZero 0) : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (Ai'_airyZero_ne_zero 0)))
  have hmul0 : airyJ (airyZero 0) * ((2 : ℂ) * (Ai' (airyZero 0) : ℂ) ^ 2) = 0 := by
    linear_combination hQ_a1
  exact (mul_eq_zero.mp hmul0).resolve_right hne

/-! ### 6. Ray Representations of `H_δ(w)` on `Re w ≥ 0` -/

lemma tendsto_laplaceWitness_vertical {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0)
    {w : ℂ} (hw : 0 ≤ w.re) :
    Tendsto (fun t : ℝ => laplaceWitness δ (w + (t : ℂ) * Complex.I)) atTop (nhds 0) := by
  let f : ℝ → ℂ := fun τ => Complex.exp (w * (τ : ℂ)) * (phiWitness δ τ : ℂ)
  have hrl := Real.tendsto_integral_exp_smul_cocompact f
  have hmap : Tendsto (fun t : ℝ => -(t / (2 * Real.pi))) atTop (cocompact ℝ) := by
    have hbot : Tendsto (fun t : ℝ => -(t / (2 * Real.pi))) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ => t / (2 * Real.pi)) atTop atTop :=
        tendsto_id.atTop_div_const (by positivity)
      exact tendsto_neg_atTop_atBot.comp h1
    exact hbot.mono_right atBot_le_cocompact
  refine (hrl.comp hmap).congr fun t => ?_
  dsimp only [Function.comp_apply, laplaceWitness, f]
  congr 1
  ext τ
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hpi]
  ring

lemma cube_re_add_vertical (w : ℂ) (t : ℝ) :
    ((w + (t : ℂ) * Complex.I) ^ 3).re = (w ^ 3).re - 3 * w.re * (2 * w.im * t + t ^ 2) := by
  have hre : (w + (t : ℂ) * Complex.I).re = w.re := by simp
  have him : (w + (t : ℂ) * Complex.I).im = w.im + t := by simp
  have hcube : ∀ z : ℂ, (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := fun z => by
    have : z ^ 3 = z * z * z := by ring
    rw [this]; simp [Complex.mul_re, Complex.mul_im]; ring
  rw [hcube (w + (t : ℂ) * Complex.I), hcube w, hre, him]
  ring

lemma laplaceWitness_eq_vertical_ray {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0)
    {w : ℂ} (hw : 0 < w.re) (hwi : 0 ≤ w.im) :
    laplaceWitness δ w =
      -∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv δ (w + (t : ℂ) * Complex.I) * Complex.I := by
  let f : ℝ → ℂ := fun t => laplaceWitness δ (w + (t : ℂ) * Complex.I)
  let f' : ℝ → ℂ := fun t => laplaceWitnessDeriv δ (w + (t : ℂ) * Complex.I) * Complex.I
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t _
    have hre : 0 < (w + (t : ℂ) * Complex.I).re := by simpa using hw
    have h1 := hasDerivAt_laplaceWitness hne hre
    have h2 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * Complex.I) Complex.I t := by
      have ha : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      simpa using ha.const_add w
    exact h1.comp t h2
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    have hre : 0 < (w + ((0 : ℝ) : ℂ) * Complex.I).re := by simpa using hw
    have h1 := hasDerivAt_laplaceWitness hne hre
    have h2 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * Complex.I) Complex.I 0 := by
      have ha : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
      simpa using ha.const_add w
    exact (h1.comp (0 : ℝ) h2).continuousAt.continuousWithinAt
  have hint : IntegrableOn f' (Ioi 0) volume := by
    let M : ℝ := 1 + gammaWitness δ ^ 2 + 2 * |gammaWitness δ|
    let C0 : ℝ := M / (2 * Real.sqrt (Real.pi * w.re)) *
      Real.exp ((|airyZero 0| + |δ|) * w.re + (w ^ 3).re / 12)
    have hdom : IntegrableOn (fun t : ℝ => C0 * Real.exp (-(w.re / 4) * t ^ 2)) (Ioi 0) volume :=
      ((integrable_exp_neg_mul_sq (by linarith : 0 < w.re / 4)).const_mul C0).integrableOn
    have hmeas : AEStronglyMeasurable f' (volume.restrict (Ioi 0)) := by
      have hm : Measurable f' := by unfold f' laplaceWitnessDeriv; fun_prop
      exact hm.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hre : 0 < (w + (t : ℂ) * Complex.I).re := by simpa using hw
    dsimp only [f']
    rw [norm_mul, Complex.norm_I, mul_one]
    have hbd := norm_laplaceWitnessDeriv_le δ hre
    have hnorm_ge : w.re ≤ ‖w + (t : ℂ) * Complex.I‖ := by
      have := Complex.re_le_norm (w + (t : ℂ) * Complex.I)
      simpa using this
    have hdiv : M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * Complex.I‖)) ≤
        M / (2 * Real.sqrt (Real.pi * w.re)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnorm_ge Real.pi_pos.le))
      norm_num
    have hexp : (|airyZero 0| + |δ|) * (w + (t : ℂ) * Complex.I).re +
        ((w + (t : ℂ) * Complex.I) ^ 3).re / 12 ≤
        (|airyZero 0| + |δ|) * w.re + (w ^ 3).re / 12 - (w.re / 4) * t ^ 2 := by
      rw [cube_re_add_vertical]
      have hre_eq : (w + (t : ℂ) * Complex.I).re = w.re := by simp
      rw [hre_eq]
      nlinarith [mul_nonneg hwi ht0.le]
    calc ‖laplaceWitnessDeriv δ (w + (t : ℂ) * Complex.I)‖
        ≤ M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * Complex.I‖)) *
            Real.exp ((|airyZero 0| + |δ|) * (w + (t : ℂ) * Complex.I).re +
              ((w + (t : ℂ) * Complex.I) ^ 3).re / 12) := hbd
      _ ≤ M / (2 * Real.sqrt (Real.pi * w.re)) *
            Real.exp ((|airyZero 0| + |δ|) * w.re + (w ^ 3).re / 12 - (w.re / 4) * t ^ 2) :=
          mul_le_mul hdiv (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
      _ = C0 * Real.exp (-(w.re / 4) * t ^ 2) := by
          dsimp only [C0]
          rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
          ring
  have hlim : Tendsto f atTop (nhds 0) := tendsto_laplaceWitness_vertical hne hw.le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  have hf0 : f 0 = laplaceWitness δ w := by simp [f]
  rw [hf0, zero_sub] at hftc
  exact (neg_eq_iff_eq_neg.mp hftc.symm)

/-- Explicit second derivative of `H_δ` on `Re ζ > 0`. -/
noncomputable def laplaceWitnessDeriv2 (δ : ℝ) (ζ : ℂ) : ℂ :=
  let P := 1 / (2 * ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ))
  let E := Complex.exp ((-(airyZero 0 : ℝ) : ℂ) * ζ + ζ ^ 3 / 12)
  let B := Complex.exp (-(δ : ℂ) * ζ) + ((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ) -
      2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)
  let P' := -(1 / (2 * ζ)) * P
  let E' := ((-(airyZero 0 : ℝ) : ℂ) + ζ ^ 2 / 4) * E
  let B' := -(δ : ℂ) * Complex.exp (-(δ : ℂ) * ζ) +
      ((gammaWitness δ : ℂ) ^ 2) * (δ : ℂ) * Complex.exp ((δ : ℂ) * ζ) -
      2 * (gammaWitness δ : ℂ) * (((δ : ℂ) ^ 2) / ζ ^ 2) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)
  (P' * E + P * E') * B + (P * E) * B'

lemma hasDerivAt_laplaceWitnessDeriv (δ : ℝ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    HasDerivAt (laplaceWitnessDeriv δ) (laplaceWitnessDeriv2 δ ζ) ζ := by
  have hζne : ζ ≠ 0 := fun h => by rw [h] at hζ; simp at hζ
  have hpiζ_re : 0 < ((Real.pi : ℂ) * ζ).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos Real.pi_pos hζ
  have hpiζ_ne : (Real.pi : ℂ) * ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hζne
  have hcp_ne : ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpiζ_ne]; exact Complex.exp_ne_zero _
  have hP : HasDerivAt (fun z : ℂ => 1 / (2 * ((Real.pi : ℂ) * z) ^ (1 / 2 : ℂ)))
      (-(1 / (2 * ζ)) * (1 / (2 * ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ)))) ζ := by
    have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (Real.pi : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => ((Real.pi : ℂ) * z) ^ (1 / 2 : ℂ))
        ((1 / 2 : ℂ) * ((Real.pi : ℂ) * ζ) ^ ((1 / 2 : ℂ) - 1) * (Real.pi : ℂ)) ζ :=
      h1.cpow_const (Or.inl hpiζ_re)
    have h3 : HasDerivAt (fun z : ℂ => (2 : ℂ) * ((Real.pi : ℂ) * z) ^ (1 / 2 : ℂ))
        ((2 : ℂ) * ((1 / 2 : ℂ) * ((Real.pi : ℂ) * ζ) ^ ((1 / 2 : ℂ) - 1) * (Real.pi : ℂ))) ζ :=
      h2.const_mul 2
    have h4 := h3.inv (mul_ne_zero (by norm_num) hcp_ne)
    have h4' : HasDerivAt (fun z : ℂ => 1 / (2 * ((Real.pi : ℂ) * z) ^ (1 / 2 : ℂ)))
        (-((2 : ℂ) * ((1 / 2 : ℂ) * ((Real.pi : ℂ) * ζ) ^ ((1 / 2 : ℂ) - 1) * (Real.pi : ℂ))) /
          ((2 : ℂ) * ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ)) ^ 2) ζ := by
      refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => one_div _)
    convert h4' using 1
    have hpow_sub : ((Real.pi : ℂ) * ζ) ^ ((1 / 2 : ℂ) - 1) * ((Real.pi : ℂ) * ζ) =
        ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ) := by
      have h := Complex.cpow_add ((1 / 2 : ℂ) - 1) (1 : ℂ) hpiζ_ne
      rw [Complex.cpow_one] at h
      rw [← h]; congr 1; ring
    have hsub : ((Real.pi : ℂ) * ζ) ^ ((1 / 2 : ℂ) - 1) =
        ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ) / ((Real.pi : ℂ) * ζ) :=
      eq_div_of_mul_eq hpiζ_ne hpow_sub
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hsub]
    field_simp [hζne, hcp_ne, hpi_ne]
  have hE : HasDerivAt (fun z : ℂ => Complex.exp ((-(airyZero 0 : ℝ) : ℂ) * z + z ^ 3 / 12))
      (((-(airyZero 0 : ℝ) : ℂ) + ζ ^ 2 / 4) *
        Complex.exp ((-(airyZero 0 : ℝ) : ℂ) * ζ + ζ ^ 3 / 12)) ζ := by
    have harg : HasDerivAt (fun z : ℂ => (-(airyZero 0 : ℝ) : ℂ) * z + z ^ 3 / 12)
        ((-(airyZero 0 : ℝ) : ℂ) + ζ ^ 2 / 4) ζ := by
      have h1 : HasDerivAt (fun z : ℂ => (-(airyZero 0 : ℝ) : ℂ) * z) (-(airyZero 0 : ℝ) : ℂ) ζ := by
        simpa using (hasDerivAt_id ζ).const_mul (-(airyZero 0 : ℝ) : ℂ)
      have h2 : HasDerivAt (fun z : ℂ => z ^ 3 / 12) (3 * ζ ^ 2 / 12) ζ := by
        simpa using ((hasDerivAt_pow 3 ζ).div_const (12 : ℂ))
      convert h1.add h2 using 1; ring
    simpa [mul_comm] using harg.cexp
  have hB : HasDerivAt (fun z : ℂ =>
      Complex.exp (-(δ : ℂ) * z) + ((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * z) -
        2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / z))
      (-(δ : ℂ) * Complex.exp (-(δ : ℂ) * ζ) +
        ((gammaWitness δ : ℂ) ^ 2) * (δ : ℂ) * Complex.exp ((δ : ℂ) * ζ) -
        2 * (gammaWitness δ : ℂ) * (((δ : ℂ) ^ 2) / ζ ^ 2) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)) ζ := by
    have hb1 : HasDerivAt (fun z : ℂ => Complex.exp (-(δ : ℂ) * z))
        (-(δ : ℂ) * Complex.exp (-(δ : ℂ) * ζ)) ζ := by
      have h1 : HasDerivAt (fun z : ℂ => -(δ : ℂ) * z) (-(δ : ℂ)) ζ := by
        simpa using (hasDerivAt_id ζ).const_mul (-(δ : ℂ))
      simpa [mul_comm] using h1.cexp
    have hb2 : HasDerivAt (fun z : ℂ => ((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * z))
        (((gammaWitness δ : ℂ) ^ 2) * (δ : ℂ) * Complex.exp ((δ : ℂ) * ζ)) ζ := by
      have h1 : HasDerivAt (fun z : ℂ => (δ : ℂ) * z) (δ : ℂ) ζ := by
        simpa using (hasDerivAt_id ζ).const_mul (δ : ℂ)
      convert (h1.cexp.const_mul ((gammaWitness δ : ℂ) ^ 2)) using 1; ring
    have hb3 : HasDerivAt (fun z : ℂ => 2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / z))
        (2 * (gammaWitness δ : ℂ) * (((δ : ℂ) ^ 2) / ζ ^ 2) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)) ζ := by
      have h1 : HasDerivAt (fun z : ℂ => -((δ : ℂ) ^ 2) / z) (((δ : ℂ) ^ 2) / ζ ^ 2) ζ := by
        have hi := (hasDerivAt_inv hζne).const_mul (-((δ : ℂ) ^ 2))
        convert hi using 1
        · ext z; rw [div_eq_mul_inv]
        · ring
      convert (h1.cexp.const_mul (2 * (gammaWitness δ : ℂ))) using 1; ring
    exact (hb1.add hb2).sub hb3
  unfold laplaceWitnessDeriv laplaceWitnessDeriv2
  exact (hP.mul hE).mul hB

lemma norm_laplaceWitnessDeriv2_le (δ : ℝ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    ‖laplaceWitnessDeriv2 δ ζ‖ ≤
      (1 + gammaWitness δ ^ 2 + 2 * |gammaWitness δ|) *
        (1 / (2 * Real.sqrt (Real.pi * ‖ζ‖))) *
        ((1 / (2 * ‖ζ‖) + |airyZero 0| + ‖ζ‖ ^ 2 / 4) + (|δ| + δ ^ 2 / ‖ζ‖ ^ 2)) *
        Real.exp ((|airyZero 0| + |δ|) * ζ.re + (ζ ^ 3).re / 12) := by
  have hζne : ζ ≠ 0 := fun h => by rw [h] at hζ; simp at hζ
  have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζne
  let P := 1 / (2 * ((Real.pi : ℂ) * ζ) ^ (1 / 2 : ℂ))
  let E := Complex.exp ((-(airyZero 0 : ℝ) : ℂ) * ζ + ζ ^ 3 / 12)
  let B := Complex.exp (-(δ : ℂ) * ζ) + ((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ) -
      2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)
  let P' := -(1 / (2 * ζ)) * P
  let E' := ((-(airyZero 0 : ℝ) : ℂ) + ζ ^ 2 / 4) * E
  let B' := -(δ : ℂ) * Complex.exp (-(δ : ℂ) * ζ) +
      ((gammaWitness δ : ℂ) ^ 2) * (δ : ℂ) * Complex.exp ((δ : ℂ) * ζ) -
      2 * (gammaWitness δ : ℂ) * (((δ : ℂ) ^ 2) / ζ ^ 2) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)
  let M := 1 + gammaWitness δ ^ 2 + 2 * |gammaWitness δ|
  have hPnorm : ‖P‖ = 1 / (2 * Real.sqrt (Real.pi * ‖ζ‖)) := by
    dsimp only [P]
    rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hζne]
  have hEnorm : ‖E‖ ≤ Real.exp (|airyZero 0| * ζ.re + (ζ ^ 3).re / 12) := by
    dsimp only [E]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((-(airyZero 0 : ℝ) : ℂ) * ζ + ζ ^ 3 / 12).re = -(airyZero 0) * ζ.re + (ζ ^ 3).re / 12 := by
      simp [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re]
    rw [hre]
    nlinarith [neg_le_abs (airyZero 0), hζ]
  have hBnorm : ‖B‖ ≤ M * Real.exp (|δ| * ζ.re) := by
    dsimp only [B, M]
    have h1 : ‖Complex.exp (-(δ : ℂ) * ζ)‖ ≤ Real.exp (|δ| * ζ.re) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : (-(δ : ℂ) * ζ).re = -δ * ζ.re := by simp
      rw [this]; nlinarith [neg_le_abs δ, hζ]
    have h2 : ‖((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ)‖ ≤
        gammaWitness δ ^ 2 * Real.exp (|δ| * ζ.re) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (sq_nonneg _)
      have : ((δ : ℂ) * ζ).re = δ * ζ.re := by simp
      rw [this]; nlinarith [le_abs_self δ, hζ]
    have h3 : ‖2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)‖ ≤
        2 * |gammaWitness δ| * Real.exp (|δ| * ζ.re) := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hre : (-((δ : ℂ) ^ 2) / ζ).re ≤ 0 := by
        simpa [Complex.ofReal_pow] using re_neg_div_nonpos hζ (δ ^ 2) (sq_nonneg δ)
      exact (Real.exp_le_one_iff.mpr hre).trans (Real.one_le_exp (mul_nonneg (abs_nonneg δ) hζ.le))
    have htri := norm_sub_le (Complex.exp (-(δ : ℂ) * ζ) + ((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ))
      (2 * (gammaWitness δ : ℂ) * Complex.exp (-((δ : ℂ) ^ 2) / ζ))
    have htri2 := norm_add_le (Complex.exp (-(δ : ℂ) * ζ)) (((gammaWitness δ : ℂ) ^ 2) * Complex.exp ((δ : ℂ) * ζ))
    linarith
  have hB'norm : ‖B'‖ ≤ M * (|δ| + δ ^ 2 / ‖ζ‖ ^ 2) * Real.exp (|δ| * ζ.re) := by
    dsimp only [B', M]
    have h1 : ‖-(δ : ℂ) * Complex.exp (-(δ : ℂ) * ζ)‖ ≤ |δ| * Real.exp (|δ| * ζ.re) := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (abs_nonneg _)
      have : (-(δ : ℂ) * ζ).re = -δ * ζ.re := by simp
      rw [this]; nlinarith [neg_le_abs δ, hζ]
    have h2 : ‖((gammaWitness δ : ℂ) ^ 2) * (δ : ℂ) * Complex.exp ((δ : ℂ) * ζ)‖ ≤
        gammaWitness δ ^ 2 * |δ| * Real.exp (|δ| * ζ.re) := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      have : ((δ : ℂ) * ζ).re = δ * ζ.re := by simp
      rw [this]; nlinarith [le_abs_self δ, hζ]
    have h3 : ‖2 * (gammaWitness δ : ℂ) * (((δ : ℂ) ^ 2) / ζ ^ 2) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)‖ ≤
        2 * |gammaWitness δ| * (δ ^ 2 / ‖ζ‖ ^ 2) * Real.exp (|δ| * ζ.re) := by
      rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
        Real.norm_eq_abs, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hre : (-((δ : ℂ) ^ 2) / ζ).re ≤ 0 := by
        simpa [Complex.ofReal_pow] using re_neg_div_nonpos hζ (δ ^ 2) (sq_nonneg δ)
      exact (Real.exp_le_one_iff.mpr hre).trans (Real.one_le_exp (mul_nonneg (abs_nonneg δ) hζ.le))
    have htri := norm_sub_le (-(δ : ℂ) * Complex.exp (-(δ : ℂ) * ζ) +
      ((gammaWitness δ : ℂ) ^ 2) * (δ : ℂ) * Complex.exp ((δ : ℂ) * ζ))
      (2 * (gammaWitness δ : ℂ) * (((δ : ℂ) ^ 2) / ζ ^ 2) * Complex.exp (-((δ : ℂ) ^ 2) / ζ))
    have htri2 := norm_add_le (-(δ : ℂ) * Complex.exp (-(δ : ℂ) * ζ))
      (((gammaWitness δ : ℂ) ^ 2) * (δ : ℂ) * Complex.exp ((δ : ℂ) * ζ))
    have hnn1 : 0 ≤ δ ^ 2 / ‖ζ‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ |δ| := abs_nonneg _
    have hnnE : 0 ≤ Real.exp (|δ| * ζ.re) := (Real.exp_pos _).le
    calc ‖-(δ : ℂ) * Complex.exp (-(δ : ℂ) * ζ) +
            ((gammaWitness δ : ℂ) ^ 2) * (δ : ℂ) * Complex.exp ((δ : ℂ) * ζ) -
            2 * (gammaWitness δ : ℂ) * (((δ : ℂ) ^ 2) / ζ ^ 2) * Complex.exp (-((δ : ℂ) ^ 2) / ζ)‖
        ≤ (|δ| + gammaWitness δ ^ 2 * |δ| + 2 * |gammaWitness δ| * (δ ^ 2 / ‖ζ‖ ^ 2)) *
            Real.exp (|δ| * ζ.re) := by linarith
      _ ≤ (1 + gammaWitness δ ^ 2 + 2 * |gammaWitness δ|) * (|δ| + δ ^ 2 / ‖ζ‖ ^ 2) *
            Real.exp (|δ| * ζ.re) := by
          apply mul_le_mul_of_nonneg_right _ hnnE
          nlinarith [sq_nonneg (gammaWitness δ), abs_nonneg (gammaWitness δ)]
  have hPE' : ‖P' * E + P * E'‖ ≤ ‖P‖ * (1 / (2 * ‖ζ‖) + |airyZero 0| + ‖ζ‖ ^ 2 / 4) * ‖E‖ := by
    have h1 : ‖P' * E‖ = ‖P‖ * (1 / (2 * ‖ζ‖)) * ‖E‖ := by
      dsimp only [P']
      rw [norm_mul, norm_mul, norm_neg, norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      ring
    have h2 : ‖P * E'‖ ≤ ‖P‖ * (|airyZero 0| + ‖ζ‖ ^ 2 / 4) * ‖E‖ := by
      dsimp only [E']
      rw [norm_mul, norm_mul]
      have hfac : ‖(-(airyZero 0 : ℝ) : ℂ) + ζ ^ 2 / 4‖ ≤ |airyZero 0| + ‖ζ‖ ^ 2 / 4 := by
        calc ‖(-(airyZero 0 : ℝ) : ℂ) + ζ ^ 2 / 4‖
            ≤ ‖(-(airyZero 0 : ℝ) : ℂ)‖ + ‖ζ ^ 2 / 4‖ := norm_add_le _ _
          _ = |airyZero 0| + ‖ζ‖ ^ 2 / 4 := by
              rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
      calc ‖P‖ * (‖(-(airyZero 0 : ℝ) : ℂ) + ζ ^ 2 / 4‖ * ‖E‖)
          ≤ ‖P‖ * ((|airyZero 0| + ‖ζ‖ ^ 2 / 4) * ‖E‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)) (norm_nonneg _)
        _ = ‖P‖ * (|airyZero 0| + ‖ζ‖ ^ 2 / 4) * ‖E‖ := by ring
    calc ‖P' * E + P * E'‖ ≤ ‖P' * E‖ + ‖P * E'‖ := norm_add_le _ _
      _ ≤ ‖P‖ * (1 / (2 * ‖ζ‖)) * ‖E‖ + ‖P‖ * (|airyZero 0| + ‖ζ‖ ^ 2 / 4) * ‖E‖ := by linarith
      _ = ‖P‖ * (1 / (2 * ‖ζ‖) + |airyZero 0| + ‖ζ‖ ^ 2 / 4) * ‖E‖ := by ring
  show ‖(P' * E + P * E') * B + (P * E) * B'‖ ≤ _
  have hcomb : Real.exp (|airyZero 0| * ζ.re + (ζ ^ 3).re / 12) * Real.exp (|δ| * ζ.re) =
      Real.exp ((|airyZero 0| + |δ|) * ζ.re + (ζ ^ 3).re / 12) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖(P' * E + P * E') * B + (P * E) * B'‖
      ≤ ‖P' * E + P * E'‖ * ‖B‖ + ‖P‖ * ‖E‖ * ‖B'‖ := by
        have := norm_add_le ((P' * E + P * E') * B) ((P * E) * B')
        rw [norm_mul, norm_mul, norm_mul] at this; exact this
    _ ≤ (‖P‖ * (1 / (2 * ‖ζ‖) + |airyZero 0| + ‖ζ‖ ^ 2 / 4) * ‖E‖) * (M * Real.exp (|δ| * ζ.re)) +
        ‖P‖ * ‖E‖ * (M * (|δ| + δ ^ 2 / ‖ζ‖ ^ 2) * Real.exp (|δ| * ζ.re)) := by
        apply add_le_add
        · exact mul_le_mul hPE' hBnorm (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_left hB'norm (by positivity)
    _ = M * ‖P‖ * ((1 / (2 * ‖ζ‖) + |airyZero 0| + ‖ζ‖ ^ 2 / 4) + (|δ| + δ ^ 2 / ‖ζ‖ ^ 2)) *
        (‖E‖ * Real.exp (|δ| * ζ.re)) := by ring
    _ ≤ M * (1 / (2 * Real.sqrt (Real.pi * ‖ζ‖))) *
        ((1 / (2 * ‖ζ‖) + |airyZero 0| + ‖ζ‖ ^ 2 / 4) + (|δ| + δ ^ 2 / ‖ζ‖ ^ 2)) *
        Real.exp ((|airyZero 0| + |δ|) * ζ.re + (ζ ^ 3).re / 12) := by
        rw [hPnorm, ← hcomb]
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEnorm (Real.exp_pos _).le)
        positivity

/-- The `e^{iπ/3}` ray integral `G_δ(w) = -∫₀^∞ H_δ'(w + t ω) ω dt`. -/
noncomputable def rayLaplaceWitness (δ : ℝ) (w : ℂ) : ℂ :=
  -∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay) * omegaRay

private lemma hasDerivAt_comp_add_mul_real {f : ℂ → ℂ} {f' w v : ℂ} {t : ℝ}
    (h1 : HasDerivAt f f' (w + (t : ℂ) * v)) :
    HasDerivAt (fun s : ℝ => f (w + (s : ℂ) * v)) (f' * v) t := by
  have h2 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * v) v t := by
    have ha : HasDerivAt (fun s : ℝ => (s : ℂ) * v) v t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v
    simpa using ha.const_add w
  have h3 := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h2
  have h4 : (f ∘ fun s : ℝ => w + (s : ℂ) * v) = (fun s : ℝ => f (w + (s : ℂ) * v)) := rfl
  rw [h4] at h3
  simpa [mul_comm] using h3

set_option maxHeartbeats 800000 in
lemma hasDerivAt_rayLaplaceWitness (δ : ℝ) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (rayLaplaceWitness δ) (laplaceWitnessDeriv δ w) w := by
  let r : ℝ := w.re / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  let M : ℝ := 1 + gammaWitness δ ^ 2 + 2 * |gammaWitness δ|
  let Rw : ℝ := ‖w‖ + r
  let C_poly : ℝ := 1 / (2 * r) + |airyZero 0| + |δ| + δ ^ 2 / r ^ 2 + Rw ^ 2 / 2
  let C_exp : ℝ := (|airyZero 0| + |δ|) * Rw + Rw ^ 3 / 12 + 3 * Rw ^ 2 / 4 + 3 * Rw / 4
  let A_lin : ℝ := (|airyZero 0| + |δ|) / 2 + 13 * Rw ^ 2 + 12 * Rw + 1
  let K : ℝ := M * (1 / (2 * Real.sqrt (Real.pi * r))) * (C_poly + 1 / 2) * Real.exp C_exp
  let bound : ℝ → ℝ := fun t => K * (1 + t ^ 2) * Real.exp (A_lin * t - t ^ 3 / 24)
  have hbound_int : IntegrableOn bound (Ioi 0) volume := by
    have h0 := integrableOn_pow_mul_inv_sqrt_exp_cube 0 (A_lin + 1)
    have h1 := integrableOn_pow_mul_inv_sqrt_exp_cube 1 (A_lin + 1)
    have h3 := integrableOn_pow_mul_inv_sqrt_exp_cube 3 (A_lin + 1)
    -- Bound `(1 + t²) * exp(A_lin * t - t³ / 24)` using `integrableOn_inv_sqrt_mul_exp_neg_cube`!
    -- Even simpler: on `Ioi 0`, `1 + t² ≤ (1 + t^3) ≤ 2 * (1 + t^3) * (√t)⁻¹`? Wait: at `t → 0`, `√t ≤ 1`,
    -- and for `t ≥ 1`, `1 + t² ≤ 2 t² ≤ 2 t^{5/2} / √t ≤ 2 (1 + t^3) / √t`!
    -- Wait: `integrableOn_inv_sqrt_mul_exp_neg_cube` has `exp(A * t - t^3 / 24)`!
    -- For `t > 0`, `1 + t² ≤ 2 * (t^{-1/2} * exp(t) + t^{-1/2} * exp(2 * t))`? YES!
    -- Because for `t > 0`, `√t ≤ 1 + t ≤ exp(t)`, and `t² √t ≤ 1 + t^3 ≤ 6 * exp(t)`!
    have hdom := (integrableOn_inv_sqrt_mul_exp_neg_cube (A_lin + 1)).const_mul (K * 8)
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    dsimp only [bound]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsq : Real.sqrt t * (1 + t ^ 2) ≤ 8 * Real.exp t := by
      have hexp1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hexp3 : t ^ 3 / 6 ≤ Real.exp t := by
        have h := Real.sum_le_exp_of_nonneg ht0.le 4
        simp [Finset.sum_range_succ, Nat.factorial] at h
        nlinarith [sq_nonneg t]
      by_cases ht1 : t ≤ 1
      · have hrt : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
        have h1e : 1 ≤ Real.exp t := Real.one_le_exp ht0.le
        nlinarith [Real.sqrt_nonneg t]
      · push Not at ht1
        have hrt : Real.sqrt t ≤ t := by
          have : t ≤ t ^ 2 := by nlinarith
          exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq ht0.le])
        nlinarith [Real.sqrt_nonneg t, Real.exp_pos t]
    have h1 : (1 + t ^ 2) ≤ 8 * (Real.sqrt t)⁻¹ * Real.exp t := by
      rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr ht0)]
      nlinarith
    calc K * (1 + t ^ 2) * Real.exp (A_lin * t - t ^ 3 / 24)
        ≤ K * (8 * (Real.sqrt t)⁻¹ * Real.exp t) * Real.exp (A_lin * t - t ^ 3 / 24) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.exp_pos _).le
      _ = K * 8 * ((Real.sqrt t)⁻¹ * Real.exp ((A_lin + 1) * t - t ^ 3 / 24)) := by
          have hex : t + (A_lin * t - t ^ 3 / 24) = (A_lin + 1) * t - t ^ 3 / 24 := by ring
          rw [← hex, Real.exp_add]; ring
  -- Pointwise derivative bound on `ball w r`:
  have hpoint : ∀ z ∈ Metric.ball w r, ∀ t : ℝ, 0 < t →
      ‖laplaceWitnessDeriv2 δ (z + (t : ℂ) * omegaRay) * omegaRay‖ ≤ bound t := by
    intro z hz t ht0
    have hdist : ‖z - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzre : r < z.re := by
      have := abs_le.mp (Complex.abs_re_le_norm (z - w))
      simp only [Complex.sub_re] at this
      dsimp only [r] at hdist ⊢; linarith
    have hznorm : ‖z‖ ≤ Rw := by
      have : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa using norm_add_le w (z - w)
      dsimp only [Rw]; linarith
    have hζre : r < (z + (t : ℂ) * omegaRay).re := by
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        omegaRay_re]
      linarith
    have hζre_pos : 0 < (z + (t : ℂ) * omegaRay).re := lt_trans hr hζre
    have hζnorm_ge : r ≤ ‖z + (t : ℂ) * omegaRay‖ := le_trans hζre.le (Complex.re_le_norm _)
    have hζnorm_le : ‖z + (t : ℂ) * omegaRay‖ ≤ Rw + t := by
      calc ‖z + (t : ℂ) * omegaRay‖
          ≤ ‖z‖ + ‖(t : ℂ) * omegaRay‖ := norm_add_le _ _
        _ = ‖z‖ + t := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one]
        _ ≤ Rw + t := by linarith
    rw [norm_mul, omegaRay_norm, mul_one]
    have hbd := norm_laplaceWitnessDeriv2_le δ hζre_pos
    have h1 : 1 / (2 * Real.sqrt (Real.pi * ‖z + (t : ℂ) * omegaRay‖)) ≤
        1 / (2 * Real.sqrt (Real.pi * r)) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hζnorm_ge Real.pi_pos.le)) (by norm_num)
    have h2 : (1 / (2 * ‖z + (t : ℂ) * omegaRay‖) + |airyZero 0| + ‖z + (t : ℂ) * omegaRay‖ ^ 2 / 4) +
        (|δ| + δ ^ 2 / ‖z + (t : ℂ) * omegaRay‖ ^ 2) ≤ (C_poly + 1 / 2) * (1 + t ^ 2) := by
      have ha : 1 / (2 * ‖z + (t : ℂ) * omegaRay‖) ≤ 1 / (2 * r) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hb : δ ^ 2 / ‖z + (t : ℂ) * omegaRay‖ ^ 2 ≤ δ ^ 2 / r ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      have hc : ‖z + (t : ℂ) * omegaRay‖ ^ 2 / 4 ≤ Rw ^ 2 / 2 + t ^ 2 / 2 := by
        have hsq : ‖z + (t : ℂ) * omegaRay‖ ^ 2 ≤ (Rw + t) ^ 2 := by nlinarith [norm_nonneg (z + (t : ℂ) * omegaRay)]
        nlinarith [sq_nonneg (Rw - t)]
      dsimp only [C_poly]
      have hCnn : 0 ≤ 1 / (2 * r) + |airyZero 0| + |δ| + δ ^ 2 / r ^ 2 + Rw ^ 2 / 2 := by positivity
      nlinarith [sq_nonneg t]
    have h3 : (|airyZero 0| + |δ|) * (z + (t : ℂ) * omegaRay).re +
        ((z + (t : ℂ) * omegaRay) ^ 3).re / 12 ≤ C_exp + (A_lin * t - t ^ 3 / 24) := by
      have hre_eq : (z + (t : ℂ) * omegaRay).re = z.re + t / 2 := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]; ring
      have hcube_le : ((z + (t : ℂ) * omegaRay) ^ 3).re ≤ Rw ^ 3 + 3 * Rw ^ 2 * t + 3 * Rw * t ^ 2 - t ^ 3 := by
        rw [cube_re_add_ray]
        have hz3 : (z ^ 3).re ≤ Rw ^ 3 := by
          have := Complex.re_le_norm (z ^ 3); rw [norm_pow] at this
          exact this.trans (pow_le_pow_left₀ (norm_nonneg z) hznorm 3)
        have hz2 : (z ^ 2 * omegaRay).re ≤ Rw ^ 2 := by
          have := Complex.re_le_norm (z ^ 2 * omegaRay); rw [norm_mul, norm_pow, omegaRay_norm, mul_one] at this
          exact this.trans (pow_le_pow_left₀ (norm_nonneg z) hznorm 2)
        have hz1 : (z * omegaRay ^ 2).re ≤ Rw := by
          have := Complex.re_le_norm (z * omegaRay ^ 2); rw [norm_mul, norm_pow, omegaRay_norm, one_pow, mul_one] at this
          exact this.trans hznorm
        nlinarith [sq_nonneg t, ht0]
      have hquad : 3 * Rw * t ^ 2 / 12 ≤ 12 * Rw ^ 2 * t + t ^ 3 / 24 := by
        have hRw_nn : 0 ≤ Rw := by positivity
        by_cases htw : t ≤ 6 * Rw
        · have h1 : Rw * t ^ 2 ≤ Rw * (6 * Rw * t) :=
            mul_le_mul_of_nonneg_left (by nlinarith [ht0]) hRw_nn
          nlinarith [pow_nonneg ht0.le 3]
        · push Not at htw
          have h1 : 6 * Rw * t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
          nlinarith [mul_nonneg (sq_nonneg Rw) ht0.le]
      have hzre_le : z.re ≤ Rw := (Complex.re_le_norm z).trans hznorm
      rw [hre_eq]
      dsimp only [C_exp, A_lin]
      nlinarith [abs_nonneg (airyZero 0), abs_nonneg δ, sq_nonneg Rw, show 0 ≤ Rw by positivity]
    calc ‖laplaceWitnessDeriv2 δ (z + (t : ℂ) * omegaRay)‖
        ≤ M * (1 / (2 * Real.sqrt (Real.pi * ‖z + (t : ℂ) * omegaRay‖))) *
            ((1 / (2 * ‖z + (t : ℂ) * omegaRay‖) + |airyZero 0| + ‖z + (t : ℂ) * omegaRay‖ ^ 2 / 4) +
              (|δ| + δ ^ 2 / ‖z + (t : ℂ) * omegaRay‖ ^ 2)) *
            Real.exp ((|airyZero 0| + |δ|) * (z + (t : ℂ) * omegaRay).re +
              ((z + (t : ℂ) * omegaRay) ^ 3).re / 12) := hbd
      _ ≤ M * (1 / (2 * Real.sqrt (Real.pi * r))) * ((C_poly + 1 / 2) * (1 + t ^ 2)) *
            Real.exp (C_exp + (A_lin * t - t ^ 3 / 24)) := by
          apply mul_le_mul _ (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
      _ = bound t := by
          dsimp only [bound, K]; rw [Real.exp_add]; ring
  -- Differentiate under the integral sign on `Ioi 0`:
  have hdiff_int : HasDerivAt
      (fun z : ℂ => ∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv δ (z + (t : ℂ) * omegaRay) * omegaRay)
      (∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv2 δ (w + (t : ℂ) * omegaRay) * omegaRay) w := by
    have hball : Metric.ball w r ∈ nhds w := Metric.ball_mem_nhds w hr
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun z t => laplaceWitnessDeriv δ (z + (t : ℂ) * omegaRay) * omegaRay)
      (F' := fun z t => laplaceWitnessDeriv2 δ (z + (t : ℂ) * omegaRay) * omegaRay)
      (bound := bound)
      hball ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.Eventually.of_forall fun z => ?_
      have hmeas : Measurable (fun t : ℝ => laplaceWitnessDeriv δ (z + (t : ℂ) * omegaRay) * omegaRay) := by
        unfold laplaceWitnessDeriv
        fun_prop
      exact hmeas.aestronglyMeasurable
    · exact integrableOn_laplaceWitnessDeriv_ray δ hw.le
    · have hmeas : Measurable (fun t : ℝ => laplaceWitnessDeriv2 δ (w + (t : ℂ) * omegaRay) * omegaRay) := by
        unfold laplaceWitnessDeriv2
        fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      exact hpoint z hz t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have hdist : ‖z - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hzre : 0 < (z + (t : ℂ) * omegaRay).re := by
        have := abs_le.mp (Complex.abs_re_le_norm (z - w))
        simp only [Complex.sub_re] at this
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]
        dsimp only [r] at hdist; linarith [show (0 : ℝ) < t from ht]
      have hd1 := hasDerivAt_laplaceWitnessDeriv δ hzre
      exact (hd1.comp_add_const z ((t : ℂ) * omegaRay)).mul_const omegaRay
  -- Now evaluate `∫ t in Ioi 0, laplaceWitnessDeriv2 δ (w + t ω) * ω = -laplaceWitnessDeriv δ w` by FTC!
  have hftc : ∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv2 δ (w + (t : ℂ) * omegaRay) * omegaRay =
      -laplaceWitnessDeriv δ w := by
    let g : ℝ → ℂ := fun t => laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay)
    have hgd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (laplaceWitnessDeriv2 δ (w + (t : ℂ) * omegaRay) * omegaRay) t := by
      intro t ht
      have hre : 0 < (w + (t : ℂ) * omegaRay).re := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]
        linarith [show (0 : ℝ) < t from ht]
      have h1 := hasDerivAt_laplaceWitnessDeriv δ hre
      exact hasDerivAt_comp_add_mul_real h1
    have hgcont : ContinuousWithinAt g (Ici 0) 0 := by
      have h1 := hasDerivAt_laplaceWitnessDeriv δ (by simpa using hw : 0 < (w + ((0 : ℝ) : ℂ) * omegaRay).re)
      exact (hasDerivAt_comp_add_mul_real h1).continuousAt.continuousWithinAt
    have hgint : IntegrableOn (fun t : ℝ => laplaceWitnessDeriv2 δ (w + (t : ℂ) * omegaRay) * omegaRay)
        (Ioi 0) volume := by
      have hmeas : Measurable (fun t : ℝ => laplaceWitnessDeriv2 δ (w + (t : ℂ) * omegaRay) * omegaRay) := by
        unfold laplaceWitnessDeriv2; fun_prop
      refine hbound_int.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpoint w (Metric.mem_ball_self hr) t ht
    have hglim : Tendsto g atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ => M / (2 * Real.sqrt (Real.pi * r)) *
          Real.exp (C_exp + (A_lin * t - t ^ 3 / 24))) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
        dsimp only [g]
        have hre : r < (w + (t : ℂ) * omegaRay).re := by
          rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]
          dsimp only [r]; linarith
        have hbd := norm_laplaceWitnessDeriv_le δ (lt_trans hr hre)
        have hnorm_ge : r ≤ ‖w + (t : ℂ) * omegaRay‖ := le_trans hre.le (Complex.re_le_norm _)
        have hdiv : M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖)) ≤
            M / (2 * Real.sqrt (Real.pi * r)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnorm_ge Real.pi_pos.le)) (by norm_num)
        have h3 : (|airyZero 0| + |δ|) * (w + (t : ℂ) * omegaRay).re +
            ((w + (t : ℂ) * omegaRay) ^ 3).re / 12 ≤ C_exp + (A_lin * t - t ^ 3 / 24) := by
          have hre_eq : (w + (t : ℂ) * omegaRay).re = w.re + t / 2 := by
            rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]; ring
          have hwnorm : ‖w‖ ≤ Rw := by dsimp only [Rw]; linarith
          have hcube_le : ((w + (t : ℂ) * omegaRay) ^ 3).re ≤ Rw ^ 3 + 3 * Rw ^ 2 * t + 3 * Rw * t ^ 2 - t ^ 3 := by
            rw [cube_re_add_ray]
            have hz3 : (w ^ 3).re ≤ Rw ^ 3 :=
              (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hwnorm 3)
            have hz2 : (w ^ 2 * omegaRay).re ≤ Rw ^ 2 :=
              (Complex.re_le_norm _).trans (by rw [norm_mul, norm_pow, omegaRay_norm, mul_one]; exact pow_le_pow_left₀ (norm_nonneg w) hwnorm 2)
            have hz1 : (w * omegaRay ^ 2).re ≤ Rw :=
              (Complex.re_le_norm _).trans (by rw [norm_mul, norm_pow, omegaRay_norm, one_pow, mul_one]; exact hwnorm)
            nlinarith [sq_nonneg t, ht0]
          have hquad : 3 * Rw * t ^ 2 / 12 ≤ 12 * Rw ^ 2 * t + t ^ 3 / 24 := by
            have hRw_nn : 0 ≤ Rw := by positivity
            by_cases htw : t ≤ 6 * Rw
            · have h1 : Rw * t ^ 2 ≤ Rw * (6 * Rw * t) :=
                mul_le_mul_of_nonneg_left (by nlinarith [ht0]) hRw_nn
              nlinarith [pow_nonneg ht0.le 3]
            · push Not at htw
              have h1 : 6 * Rw * t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
              nlinarith [mul_nonneg (sq_nonneg Rw) ht0.le]
          have hwre_le : w.re ≤ Rw := (Complex.re_le_norm w).trans hwnorm
          rw [hre_eq]; dsimp only [C_exp, A_lin]
          nlinarith [abs_nonneg (airyZero 0), abs_nonneg δ, sq_nonneg Rw, show 0 ≤ Rw by positivity]
        exact hbd.trans (mul_le_mul hdiv (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (by positivity))
      · have hlin_neg : Tendsto (fun t : ℝ => C_exp + (A_lin * t - t ^ 3 / 24)) atTop atBot := by
          have h1 : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
          refine tendsto_atBot_mono' atTop ?_ h1
          filter_upwards [eventually_ge_atTop (max 1 (Real.sqrt (24 * (A_lin + 1 + |C_exp| + 1))))] with t ht
          have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
          have htsq : 24 * (A_lin + 1 + |C_exp| + 1) ≤ t ^ 2 := by
            have h2 := le_trans (le_max_right _ _) ht
            have hnn : 0 ≤ 24 * (A_lin + 1 + |C_exp| + 1) := by positivity
            calc 24 * (A_lin + 1 + |C_exp| + 1)
                = Real.sqrt (24 * (A_lin + 1 + |C_exp| + 1)) ^ 2 := (Real.sq_sqrt hnn).symm
              _ ≤ t ^ 2 := by nlinarith [Real.sqrt_nonneg (24 * (A_lin + 1 + |C_exp| + 1))]
          have hcub : 24 * (A_lin + 1 + |C_exp| + 1) * t ≤ t ^ 3 := by nlinarith
          have hC_le : C_exp ≤ |C_exp| * t := by nlinarith [le_abs_self C_exp, abs_nonneg C_exp]
          nlinarith
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin_neg)
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto hgcont hgd hgint hglim
    simpa [g] using hres
  unfold rayLaplaceWitness
  have hneg := hdiff_int.neg
  rw [hftc, neg_neg] at hneg
  exact hneg

lemma continuousOn_rayLaplaceWitness (δ : ℝ) :
    ContinuousOn (rayLaplaceWitness δ) {w : ℂ | 0 ≤ w.re} := by
  intro w₀ hw₀
  rw [ContinuousWithinAt]
  unfold rayLaplaceWitness
  apply Filter.Tendsto.neg
  let M : ℝ := 1 + gammaWitness δ ^ 2 + 2 * |gammaWitness δ|
  let R0 : ℝ := ‖w₀‖ + 1
  let Cw : ℝ := (|airyZero 0| + |δ|) * R0 + R0 ^ 3 / 12
  let A : ℝ := (|airyZero 0| + |δ|) / 2 + 13 * R0 ^ 2 + 1
  let bound : ℝ → ℝ := fun t => M * Real.exp Cw / (2 * Real.sqrt (Real.pi / 2)) *
      ((Real.sqrt t)⁻¹ * Real.exp (A * t - t ^ 3 / 24))
  have hbound_int : IntegrableOn bound (Ioi 0) volume :=
    (integrableOn_inv_sqrt_mul_exp_neg_cube A).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun w => ?_
    have hmeas : Measurable (fun t : ℝ => laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay) * omegaRay) := by
      unfold laplaceWitnessDeriv; fun_prop
    exact hmeas.aestronglyMeasurable
  · have hnhds : Metric.ball w₀ 1 ∈ nhds w₀ := Metric.ball_mem_nhds w₀ zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with w hw1 hw_re
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hwnorm : ‖w‖ ≤ R0 := by
      have hdist : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw1
      have : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := by simpa using norm_add_le w₀ (w - w₀)
      dsimp only [R0]; linarith
    have hre_pos : 0 < (w + (t : ℂ) * omegaRay).re := by
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]
      linarith [show 0 ≤ w.re from hw_re]
    rw [norm_mul, omegaRay_norm, mul_one]
    have hbd := norm_laplaceWitnessDeriv_le δ hre_pos
    have hnorm_ge : t / 2 ≤ ‖w + (t : ℂ) * omegaRay‖ := by
      have h1 := Complex.re_le_norm (w + (t : ℂ) * omegaRay)
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re] at h1
      linarith [show 0 ≤ w.re from hw_re]
    have hdiv_le : M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖)) ≤
        M / (2 * Real.sqrt (Real.pi / 2)) * (Real.sqrt t)⁻¹ := by
      have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt t ≤ Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖) := by
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        have : Real.pi / 2 * t = Real.pi * (t / 2) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hnorm_ge Real.pi_pos.le
      rw [mul_comm (M / _) _, ← div_eq_inv_mul, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    have hexp_le : (|airyZero 0| + |δ|) * (w + (t : ℂ) * omegaRay).re +
        ((w + (t : ℂ) * omegaRay) ^ 3).re / 12 ≤ Cw + (A * t - t ^ 3 / 24) := by
      have hre_eq : (w + (t : ℂ) * omegaRay).re = w.re + t / 2 := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]; ring
      have hwre_le : w.re ≤ R0 := (Complex.re_le_norm w).trans hwnorm
      have hcube_le : ((w + (t : ℂ) * omegaRay) ^ 3).re ≤ R0 ^ 3 + 3 * R0 ^ 2 * t + 3 * R0 * t ^ 2 - t ^ 3 := by
        rw [cube_re_add_ray]
        have hz3 : (w ^ 3).re ≤ R0 ^ 3 :=
          (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hwnorm 3)
        have hz2 : (w ^ 2 * omegaRay).re ≤ R0 ^ 2 :=
          (Complex.re_le_norm _).trans (by rw [norm_mul, norm_pow, omegaRay_norm, mul_one]; exact pow_le_pow_left₀ (norm_nonneg w) hwnorm 2)
        have hz1 : (w * omegaRay ^ 2).re ≤ R0 :=
          (Complex.re_le_norm _).trans (by rw [norm_mul, norm_pow, omegaRay_norm, one_pow, mul_one]; exact hwnorm)
        nlinarith [sq_nonneg t, ht0]
      have hquad : 3 * R0 * t ^ 2 / 12 ≤ 12 * R0 ^ 2 * t + t ^ 3 / 24 := by
        have hR0_nn : 0 ≤ R0 := by positivity
        by_cases htw : t ≤ 6 * R0
        · have h1 : R0 * t ^ 2 ≤ R0 * (6 * R0 * t) :=
            mul_le_mul_of_nonneg_left (by nlinarith [ht0]) hR0_nn
          nlinarith [pow_nonneg ht0.le 3]
        · push Not at htw
          have h1 : 6 * R0 * t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
          nlinarith [mul_nonneg (sq_nonneg R0) ht0.le]
      rw [hre_eq]; dsimp only [Cw, A]
      nlinarith [abs_nonneg (airyZero 0), abs_nonneg δ, show 0 ≤ R0 by positivity]
    calc ‖laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay)‖
        ≤ M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖)) *
            Real.exp ((|airyZero 0| + |δ|) * (w + (t : ℂ) * omegaRay).re +
              ((w + (t : ℂ) * omegaRay) ^ 3).re / 12) := hbd
      _ ≤ (M / (2 * Real.sqrt (Real.pi / 2)) * (Real.sqrt t)⁻¹) * Real.exp (Cw + (A * t - t ^ 3 / 24)) :=
          mul_le_mul hdiv_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
      _ = bound t := by dsimp only [bound]; rw [Real.exp_add]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hre0 : 0 < (w₀ + (t : ℂ) * omegaRay).re := by
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]
      linarith [show 0 ≤ w₀.re from hw₀, show (0 : ℝ) < t from ht]
    have hcont_d : ContinuousAt (laplaceWitnessDeriv δ) (w₀ + (t : ℂ) * omegaRay) :=
      (hasDerivAt_laplaceWitnessDeriv δ hre0).continuousAt
    have hlin : ContinuousAt (fun w : ℂ => w + (t : ℂ) * omegaRay) w₀ :=
      (continuous_id.add continuous_const).continuousAt
    exact ((hcont_d.comp_of_eq hlin rfl).mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds

private lemma eq_const_of_hasDerivAt_zero_rightHalfPlane {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → HasDerivAt f 0 z) {z₁ z₂ : ℂ} (h1 : 0 < z₁.re) (h2 : 0 < z₂.re) :
    f z₁ = f z₂ := by
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    show 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · nlinarith [show 0 < x.re from hx, show 0 < y.re from hy]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfd_zero : ∀ u ∈ {z : ℂ | 0 < z.re}, HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) u := by
    intro u hu
    have h0 := (hf u hu).hasFDerivAt.restrictScalars ℝ
    have hzero : ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (0 : ℂ)) = (0 : ℂ →L[ℝ] ℂ) := by
      ext x; simp
    rwa [hzero] at h0
  exact hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := f)
    (fun u hu => (hfd_zero u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [fderivWithin_of_isOpen hopen hu, (hfd_zero u hu).fderiv])
    h1 h2

theorem laplaceWitness_eq_ray {δ : ℝ} (hne : Ai (airyZero 0 - δ) ≠ 0)
    {w : ℂ} (hw : 0 ≤ w.re) :
    laplaceWitness δ w = rayLaplaceWitness δ w := by
  -- Step 1: On `{z : ℂ | 0 < z.re}`, `laplaceWitness δ - rayLaplaceWitness δ` has derivative `0`, hence is constant!
  have hconst : ∀ z₁ : ℂ, 0 < z₁.re → ∀ z₂ : ℂ, 0 < z₂.re →
      laplaceWitness δ z₁ - rayLaplaceWitness δ z₁ =
        laplaceWitness δ z₂ - rayLaplaceWitness δ z₂ := by
    intro z₁ hz₁ z₂ hz₂
    exact eq_const_of_hasDerivAt_zero_rightHalfPlane (f := fun u => laplaceWitness δ u - rayLaplaceWitness δ u)
      (fun z hz => by
        have h1 := (hasDerivAt_laplaceWitness hne hz).sub (hasDerivAt_rayLaplaceWitness δ hz)
        rw [sub_self] at h1; exact h1) hz₁ hz₂
  -- Step 2: Evaluate the constant by letting `v → +∞` along `1 + i v`:
  have hG_lim : Tendsto (fun v : ℝ => rayLaplaceWitness δ (1 + (v : ℂ) * Complex.I)) atTop (nhds 0) := by
    let M : ℝ := 1 + gammaWitness δ ^ 2 + 2 * |gammaWitness δ|
    let C_int : ℝ := ∫ t in Ioi (0 : ℝ),
      M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + |δ|) * (1 + t / 2) + (1 + 3 * t / 2 - t ^ 3) / 12)
    have hdom_t : IntegrableOn (fun t : ℝ =>
        M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + |δ|) * (1 + t / 2) + (1 + 3 * t / 2 - t ^ 3) / 12))
        (Ioi 0) volume := by
      -- Bounded by `K * (√t)⁻¹ * exp(A * t - t³ / 24)` since `1 ≤ √t * exp(t) / √t`? Even simpler:
      -- `exp(a * t - t³ / 12) = exp(a * t - t³ / 24) * exp(-t³ / 24)` and on `Ioi 0`, `1 ≤ exp(t) / √t`!
      let A1 : ℝ := (|airyZero 0| + |δ|) / 2 + 1 / 8 + 1
      let K1 : ℝ := M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + |δ|) + 1 / 12)
      have hbase := (integrableOn_inv_sqrt_mul_exp_neg_cube A1).const_mul K1
      refine hbase.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hrt : Real.sqrt t ≤ Real.exp t := by
        have h1 : Real.sqrt t ≤ 1 + t := by
          have : t ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg t]
          exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by linarith)])
        exact h1.trans (by linarith [Real.add_one_le_exp t])
      have hinv : (1 : ℝ) ≤ (Real.sqrt t)⁻¹ * Real.exp t := by
        rw [← div_eq_inv_mul, one_le_div (Real.sqrt_pos.mpr ht0)]; exact hrt
      have hexp_le : (|airyZero 0| + |δ|) * (1 + t / 2) + (1 + 3 * t / 2 - t ^ 3) / 12 ≤
          ((|airyZero 0| + |δ|) + 1 / 12) + ((A1 - 1) * t - t ^ 3 / 24) := by
        dsimp only [A1]; nlinarith [pow_nonneg ht0.le 3]
      calc M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + |δ|) * (1 + t / 2) + (1 + 3 * t / 2 - t ^ 3) / 12)
          ≤ M / (2 * Real.sqrt Real.pi) *
              Real.exp (((|airyZero 0| + |δ|) + 1 / 12) + ((A1 - 1) * t - t ^ 3 / 24)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
        _ = K1 * (1 * Real.exp ((A1 - 1) * t - t ^ 3 / 24)) := by
            dsimp only [K1]; rw [Real.exp_add]; ring
        _ ≤ K1 * (((Real.sqrt t)⁻¹ * Real.exp t) * Real.exp ((A1 - 1) * t - t ^ 3 / 24)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le) (by positivity)
        _ = K1 * ((Real.sqrt t)⁻¹ * Real.exp (A1 * t - t ^ 3 / 24)) := by
            have hex : t + ((A1 - 1) * t - t ^ 3 / 24) = A1 * t - t ^ 3 / 24 := by ring
            rw [← hex, Real.exp_add]; dsimp only [K1]; ring
    refine squeeze_zero_norm' (a := fun v : ℝ => Real.exp (-(v ^ 2 / 4)) * C_int) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
      unfold rayLaplaceWitness
      rw [norm_neg]
      calc ‖∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv δ ((1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay) * omegaRay‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖laplaceWitnessDeriv δ ((1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay) * omegaRay‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(v ^ 2 / 4)) *
              (M / (2 * Real.sqrt Real.pi) *
                Real.exp ((|airyZero 0| + |δ|) * (1 + t / 2) + (1 + 3 * t / 2 - t ^ 3) / 12)) := by
            refine setIntegral_mono_on ?_ (hdom_t.const_mul _) measurableSet_Ioi fun t ht => ?_
            · exact (integrableOn_laplaceWitnessDeriv_ray δ (by simp)).norm
            · have ht0 : 0 < t := ht
              have hre_eq : ((1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay).re = 1 + t / 2 := by
                simp [omegaRay_re]; ring
              have him_eq : ((1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay).im = v + Real.sqrt 3 / 2 * t := by
                simp [omegaRay_im]; ring
              have hre_pos : 0 < ((1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay).re := by linarith
              rw [norm_mul, omegaRay_norm, mul_one]
              have hbd := norm_laplaceWitnessDeriv_le δ hre_pos
              have hnorm_ge : 1 ≤ ‖(1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay‖ := by
                have := Complex.re_le_norm ((1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay)
                linarith
              have hdiv : M / (2 * Real.sqrt (Real.pi * ‖(1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay‖)) ≤
                  M / (2 * Real.sqrt Real.pi) := by
                apply div_le_div_of_nonneg_left (by positivity) (by positivity)
                have : Real.pi * 1 ≤ Real.pi * ‖(1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay‖ :=
                  mul_le_mul_of_nonneg_left hnorm_ge Real.pi_pos.le
                simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt this) (by norm_num : (0 : ℝ) ≤ 2)
              have hcube : (((1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay) ^ 3).re ≤
                  1 - 3 * v ^ 2 + 3 * t / 2 - t ^ 3 := by
                have hcb : ∀ z : ℂ, (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := fun z => by
                  have : z ^ 3 = z * z * z := by ring
                  rw [this]; simp [Complex.mul_re, Complex.mul_im]; ring
                rw [hcb, hre_eq, him_eq]
                have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
                have hvt : 0 ≤ Real.sqrt 3 * v * t := by positivity
                have htv2 : 0 ≤ t * v ^ 2 := mul_nonneg ht0.le (sq_nonneg v)
                have hvt2 : 0 ≤ Real.sqrt 3 * v * t ^ 2 := by positivity
                have hexp : (1 + t / 2) ^ 3 - 3 * (1 + t / 2) * (v + Real.sqrt 3 / 2 * t) ^ 2 =
                    1 - 3 * v ^ 2 + 3 * t / 2 - t ^ 3 - (3 / 2) * t * v ^ 2 - (3 / 2) * t ^ 2 -
                      3 * Real.sqrt 3 * v * t - (3 / 2) * Real.sqrt 3 * v * t ^ 2 := by
                  linear_combination -(3 / 4) * t ^ 2 * (1 + t / 2) * hsq3
                linarith [sq_nonneg t]
              calc ‖laplaceWitnessDeriv δ ((1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay)‖
                  ≤ M / (2 * Real.sqrt (Real.pi * ‖(1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay‖)) *
                      Real.exp ((|airyZero 0| + |δ|) * (1 + t / 2) +
                        (((1 + (v : ℂ) * Complex.I) + (t : ℂ) * omegaRay) ^ 3).re / 12) := by
                      rwa [hre_eq] at hbd
                _ ≤ M / (2 * Real.sqrt Real.pi) *
                      Real.exp ((|airyZero 0| + |δ|) * (1 + t / 2) + (1 - 3 * v ^ 2 + 3 * t / 2 - t ^ 3) / 12) :=
                      mul_le_mul hdiv (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
                _ = Real.exp (-(v ^ 2 / 4)) * (M / (2 * Real.sqrt Real.pi) *
                      Real.exp ((|airyZero 0| + |δ|) * (1 + t / 2) + (1 + 3 * t / 2 - t ^ 3) / 12)) := by
                      rw [← mul_assoc, mul_comm (Real.exp (-(v ^ 2 / 4))) _, mul_assoc, ← Real.exp_add]
                      congr 2; ring
        _ = Real.exp (-(v ^ 2 / 4)) * C_int := by
            dsimp only [C_int]; rw [integral_const_mul]
    · have hsq : Tendsto (fun v : ℝ => -(v ^ 2 / 4)) atTop atBot := by
        have h1 : Tendsto (fun v : ℝ => v ^ 2 / 4) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
        exact tendsto_neg_atTop_atBot.comp h1
      simpa using (Real.tendsto_exp_atBot.comp hsq).mul_const C_int
  have hH_lim : Tendsto (fun v : ℝ => laplaceWitness δ (1 + (v : ℂ) * Complex.I)) atTop (nhds 0) :=
    tendsto_laplaceWitness_vertical hne (by simp)
  have hdiff_lim : Tendsto (fun v : ℝ =>
      laplaceWitness δ (1 + (v : ℂ) * Complex.I) - rayLaplaceWitness δ (1 + (v : ℂ) * Complex.I))
      atTop (nhds 0) := by
    simpa using hH_lim.sub hG_lim
  have heq_pos : ∀ z : ℂ, 0 < z.re → laplaceWitness δ z = rayLaplaceWitness δ z := by
    intro z hz
    have hconst_lim : Tendsto (fun _ : ℝ => laplaceWitness δ z - rayLaplaceWitness δ z) atTop (nhds 0) :=
      hdiff_lim.congr fun v => (hconst z hz (1 + (v : ℂ) * Complex.I) (by simp)).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst_lim)
  -- Step 3: Extend from `{0 < z.re}` to `{0 ≤ z.re}` by continuity!
  let seq : ℕ → ℂ := fun n => w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (nhdsWithin w {z : ℂ | 0 ≤ z.re}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0 |>.comp h1)
    · refine Filter.Eventually.of_forall fun n => ?_
      show 0 ≤ (w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re
      simp only [Complex.add_re, Complex.ofReal_re]
      have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
  have hL := (continuousOn_laplaceWitness hne w hw).tendsto.comp hseq_tend
  have hR := (continuousOn_rayLaplaceWitness δ w hw).tendsto.comp hseq_tend
  have hR' : Tendsto (fun n => laplaceWitness δ (seq n)) atTop (nhds (rayLaplaceWitness δ w)) :=
    hR.congr fun n => (heq_pos (seq n) (by
      show 0 < (w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re
      simp only [Complex.add_re, Complex.ofReal_re]
      have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith)).symm
  exact tendsto_nhds_unique hL hR'

/-! ### 7. Asymptotics of `∫ Φ_δ`, Global Bound, and Theorem 1 Part II -/

lemma norm_cexp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hftc : ∫ s in (0 : ℝ)..1, z * Complex.exp ((s : ℂ) * z) = Complex.exp z - 1 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z)) (z * Complex.exp ((s : ℂ) * z)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
      simpa [mul_comm] using h1.cexp
    have hint : IntervalIntegrable (fun s : ℝ => z * Complex.exp ((s : ℂ) * z)) volume 0 1 :=
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa using h
  rw [← hftc]
  calc ‖∫ s in (0 : ℝ)..1, z * Complex.exp ((s : ℂ) * z)‖
      ≤ ∫ s in (0 : ℝ)..1, ‖z * Complex.exp ((s : ℂ) * z)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, ‖z‖ * Real.exp ‖z‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun s hs => ?_
        · exact (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).norm.intervalIntegrable _ _
        · rw [norm_mul, Complex.norm_exp]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg z)
          calc ((s : ℂ) * z).re ≤ ‖(s : ℂ) * z‖ := Complex.re_le_norm _
            _ = s * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
            _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)
            _ = ‖z‖ := one_mul _
    _ = ‖z‖ * Real.exp ‖z‖ := by simp

lemma norm_one_sub_cexp_le_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) : ‖1 - Complex.exp z‖ ≤ ‖z‖ := by
  have hftc : ∫ s in (0 : ℝ)..1, z * Complex.exp ((s : ℂ) * z) = Complex.exp z - 1 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z)) (z * Complex.exp ((s : ℂ) * z)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
      simpa [mul_comm] using h1.cexp
    have hint : IntervalIntegrable (fun s : ℝ => z * Complex.exp ((s : ℂ) * z)) volume 0 1 :=
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [norm_sub_rev, ← hftc]
  calc ‖∫ s in (0 : ℝ)..1, z * Complex.exp ((s : ℂ) * z)‖
      ≤ ∫ s in (0 : ℝ)..1, ‖z * Complex.exp ((s : ℂ) * z)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, ‖z‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun s hs => ?_
        · exact (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).norm.intervalIntegrable _ _
        · rw [norm_mul, Complex.norm_exp]
          have hre : ((s : ℂ) * z).re = s * z.re := by simp
          rw [hre]
          have hle : Real.exp (s * z.re) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 hz)
          nlinarith [norm_nonneg z]
    _ = ‖z‖ := by simp

lemma norm_cosh_sub_one_le (z : ℂ) :
    ‖Complex.exp z + Complex.exp (-z) - 2‖ ≤ ‖z‖ ^ 2 * Real.exp (3 * ‖z‖) := by
  have hid : Complex.exp z + Complex.exp (-z) - 2 = Complex.exp (-z) * (Complex.exp z - 1) ^ 2 := by
    have h1 : Complex.exp (-z) * Complex.exp z = 1 := by rw [← Complex.exp_add]; simp
    have h2 : Complex.exp (-z) * (Complex.exp z * Complex.exp z) = Complex.exp z := by
      rw [← mul_assoc, h1, one_mul]
    linear_combination -h2 + 2 * h1
  rw [hid, norm_mul, norm_pow, Complex.norm_exp]
  have h1 : Real.exp (-z).re ≤ Real.exp ‖z‖ :=
    Real.exp_le_exp.mpr ((Complex.re_le_norm (-z)).trans (by rw [norm_neg]))
  have h2 : ‖Complex.exp z - 1‖ ^ 2 ≤ (‖z‖ * Real.exp ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_cexp_sub_one_le z) 2
  calc Real.exp (-z).re * ‖Complex.exp z - 1‖ ^ 2
      ≤ Real.exp ‖z‖ * (‖z‖ * Real.exp ‖z‖) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (Real.exp_pos _).le
    _ = ‖z‖ ^ 2 * (Real.exp ‖z‖ * (Real.exp ‖z‖ * Real.exp ‖z‖)) := by ring
    _ = ‖z‖ ^ 2 * Real.exp (3 * ‖z‖) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

lemma gammaWitness_add_one_O_delta :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ min 1 ((airyZero 0 - airyZero 1) / 2) →
      |gammaWitness δ + 1| ≤ C * δ := by
  let δ₀ : ℝ := min 1 ((airyZero 0 - airyZero 1) / 2)
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    exact lt_min zero_lt_one (by linarith [airyZero_strictAnti (show 0 < 1 by norm_num)])
  -- Step 1: Bound `g(t) = Ai(a₁ + t) + Ai(a₁ - t)` by `M₂ * t²` on `[0, δ₀]` via MVT twice.
  let g : ℝ → ℝ := fun t => Ai (airyZero 0 + t) + Ai (airyZero 0 - t)
  let g' : ℝ → ℝ := fun t => Ai' (airyZero 0 + t) - Ai' (airyZero 0 - t)
  let g'' : ℝ → ℝ := fun t => (airyZero 0 + t) * Ai (airyZero 0 + t) + (airyZero 0 - t) * Ai (airyZero 0 - t)
  have hAi_cont : Continuous Ai := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Ai x).continuousAt
  have hAi'_cont : Continuous Ai' := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Ai' x).continuousAt
  have hg''_cont : Continuous g'' := by
    unfold g''
    exact ((continuous_const.add continuous_id).mul (hAi_cont.comp (continuous_const.add continuous_id))).add
      ((continuous_const.sub continuous_id).mul (hAi_cont.comp (continuous_const.sub continuous_id)))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg''_cont.continuousOn (s := Set.Icc 0 δ₀))
  let M₂' : ℝ := max M₂ 1
  have hM₂'_pos : 0 < M₂' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg'_bd : ∀ t ∈ Set.Icc (0 : ℝ) δ₀, |g' t| ≤ M₂' * t := by
    intro t ht
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g' (g'' s) s := by
      intro s _
      have h1 := (hasDerivAt_Ai' (airyZero 0 + s)).comp s ((hasDerivAt_id s).const_add (airyZero 0))
      have h2 := (hasDerivAt_Ai' (airyZero 0 - s)).comp s ((hasDerivAt_id s).const_sub (airyZero 0))
      convert h1.sub h2 using 1
      · ext x; rfl
      · dsimp only [g'']; ring
    have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖g'' s‖ ≤ M₂' := fun s hs =>
      (hM₂ s ⟨hs.1, hs.2.trans ht.2⟩).trans (le_max_left _ _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := g'')
      (fun s hs => (hderiv s hs).hasDerivWithinAt) hbound (convex_Icc 0 t)
      ⟨le_refl 0, ht.1⟩ ⟨ht.1, le_refl t⟩
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [hg'0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
    exact hmvt
  have hg_bd' : ∀ t ∈ Set.Icc (0 : ℝ) δ₀, |g t| ≤ M₂' * t ^ 2 := by
    intro t ht
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (g' s) s := by
      intro s _
      have h1 := (hasDerivAt_Ai (airyZero 0 + s)).comp s ((hasDerivAt_id s).const_add (airyZero 0))
      have h2 := (hasDerivAt_Ai (airyZero 0 - s)).comp s ((hasDerivAt_id s).const_sub (airyZero 0))
      convert h1.add h2 using 1
      · ext x; rfl
      · dsimp only [g']; ring
    have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖g' s‖ ≤ M₂' * t := fun s hs => by
      rw [Real.norm_eq_abs]
      exact (hg'_bd s ⟨hs.1, hs.2.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left hs.2 hM₂'_pos.le)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (fun s hs => (hderiv s hs).hasDerivWithinAt) hbound (convex_Icc 0 t)
      ⟨le_refl 0, ht.1⟩ ⟨ht.1, le_refl t⟩
    have hg0 : g 0 = 0 := by simp [g, Ai_airyZero 0]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
    linarith
  -- Step 2: Lower bound `|Ai(a₁ - δ)| ≥ c₀ * δ` on `(0, δ₀]`:
  have hAi'_pos : 0 < |Ai' (airyZero 0)| := abs_pos.mpr (Ai'_airyZero_ne_zero 0)
  have hcont_Ai' : ContinuousAt (fun t : ℝ => Ai' (airyZero 0 - t)) 0 :=
    (hAi'_cont.comp (continuous_const.sub continuous_id)).continuousAt
  rw [Metric.continuousAt_iff] at hcont_Ai'
  obtain ⟨δ₁_raw, hδ₁_raw, hδ₁_ball⟩ := hcont_Ai' (|Ai' (airyZero 0)| / 2) (by positivity)
  let δ₁ : ℝ := min (δ₁_raw / 2) δ₀
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) hδ₀_pos
  have hδ₁_le : δ₁ ≤ δ₀ := min_le_right _ _
  have hlo_small : ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → |Ai' (airyZero 0)| / 2 * δ ≤ |Ai (airyZero 0 - δ)| := by
    intro δ hδ0 hδ1
    let r : ℝ → ℝ := fun t => Ai (airyZero 0 - t) + Ai' (airyZero 0) * t
    have hr_deriv : ∀ s ∈ Set.Icc (0 : ℝ) δ, HasDerivAt r (Ai' (airyZero 0) - Ai' (airyZero 0 - s)) s := by
      intro s _
      have h1 := (hasDerivAt_Ai (airyZero 0 - s)).comp s ((hasDerivAt_id s).const_sub (airyZero 0))
      have h2 := (hasDerivAt_id s).const_mul (Ai' (airyZero 0))
      convert h1.add h2 using 1
      · ext x; rfl
      · ring
    have hr_bd : ∀ s ∈ Set.Icc (0 : ℝ) δ, ‖Ai' (airyZero 0) - Ai' (airyZero 0 - s)‖ ≤ |Ai' (airyZero 0)| / 2 := by
      intro s hs
      have hdist : dist s 0 < δ₁_raw := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        have : δ₁ ≤ δ₁_raw / 2 := min_le_left _ _
        linarith [hs.2]
      have hlt := hδ₁_ball hdist
      rw [sub_zero, Real.dist_eq, abs_sub_comm] at hlt
      rw [Real.norm_eq_abs]; exact hlt.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := r)
      (f' := fun s => Ai' (airyZero 0) - Ai' (airyZero 0 - s))
      (fun s hs => (hr_deriv s hs).hasDerivWithinAt) hr_bd (convex_Icc 0 δ)
      ⟨le_refl 0, hδ0.le⟩ ⟨hδ0.le, le_refl δ⟩
    have hr0 : r 0 = 0 := by simp [r, Ai_airyZero 0]
    rw [hr0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ0] at hmvt
    dsimp only [r] at hmvt
    have htri : |Ai' (airyZero 0) * δ| - |Ai (airyZero 0 - δ)| ≤ |Ai (airyZero 0 - δ) + Ai' (airyZero 0) * δ| := by
      have := abs_sub_abs_le_abs_sub (Ai' (airyZero 0) * δ) (-Ai (airyZero 0 - δ))
      rw [abs_neg, sub_neg_eq_add, add_comm] at this; exact this
    rw [abs_mul, abs_of_pos hδ0] at htri
    linarith
  have hlo_big : ∃ m > 0, ∀ δ ∈ Set.Icc δ₁ δ₀, m ≤ |Ai (airyZero 0 - δ)| := by
    have hcont : ContinuousOn (fun δ : ℝ => |Ai (airyZero 0 - δ)|) (Set.Icc δ₁ δ₀) :=
      (hAi_cont.comp (continuous_const.sub continuous_id)).abs.continuousOn
    obtain ⟨δ_min, hδ_min_mem, hδ_min⟩ := isCompact_Icc.exists_isMinOn ⟨δ₁, le_refl δ₁, hδ₁_le⟩ hcont
    have hne : Ai (airyZero 0 - δ_min) ≠ 0 :=
      Ai_airyZero_sub_ne_zero (lt_of_lt_of_le hδ₁_pos hδ_min_mem.1)
        (lt_of_le_of_lt hδ_min_mem.2 (lt_of_le_of_lt (min_le_right _ _)
          (by linarith [airyZero_strictAnti (show 0 < 1 by norm_num)])))
    exact ⟨|Ai (airyZero 0 - δ_min)|, abs_pos.mpr hne, fun δ hδ => hδ_min hδ⟩
  obtain ⟨m, hm_pos, hm_bd⟩ := hlo_big
  let c₀ : ℝ := min (|Ai' (airyZero 0)| / 2) (m / δ₀)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨M₂' / c₀, by positivity, fun δ hδ0 hδ1 => ?_⟩
  have hne : Ai (airyZero 0 - δ) ≠ 0 :=
    Ai_airyZero_sub_ne_zero hδ0 (lt_of_le_of_lt hδ1 (lt_of_le_of_lt (min_le_right _ _)
      (by linarith [airyZero_strictAnti (show 0 < 1 by norm_num)])))
  have hlo : c₀ * δ ≤ |Ai (airyZero 0 - δ)| := by
    by_cases hle : δ ≤ δ₁
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ0.le).trans (hlo_small δ hδ0 hle)
    · push Not at hle
      calc c₀ * δ ≤ (m / δ₀) * δ := mul_le_mul_of_nonneg_right (min_le_right _ _) hδ0.le
        _ ≤ (m / δ₀) * δ₀ := mul_le_mul_of_nonneg_left hδ1 (by positivity)
        _ = m := div_mul_cancel₀ m hδ₀_pos.ne'
        _ ≤ |Ai (airyZero 0 - δ)| := hm_bd δ ⟨hle.le, hδ1⟩
  have hgamma : gammaWitness δ + 1 = g δ / Ai (airyZero 0 - δ) := by
    unfold gammaWitness g; field_simp [hne]
  rw [hgamma, abs_div]
  calc |g δ| / |Ai (airyZero 0 - δ)|
      ≤ (M₂' * δ ^ 2) / (c₀ * δ) := by
        apply div_le_div₀ (by positivity) (hg_bd' δ ⟨hδ0.le, hδ1⟩) (by positivity) hlo
    _ = (M₂' / c₀) * δ := by field_simp [hc₀_pos.ne', hδ0.ne']

lemma integral_real_inv_sqrt_one_sub_exp_neg_inv :
    ∫ u in Ioi (0 : ℝ), (1 / (2 * Real.sqrt (Real.pi * u))) * (1 - Real.exp (-1 / u)) = 1 := by
  -- Step 1: FTC on `h(u) = (√u / √π) * (1 - exp(-1/u))` (with `h(0) = 0`):
  let h : ℝ → ℝ := fun u => if u ≤ 0 then 0 else (Real.sqrt u / Real.sqrt Real.pi) * (1 - Real.exp (-1 / u))
  let h' : ℝ → ℝ := fun u =>
    (1 / (2 * Real.sqrt (Real.pi * u))) * (1 - Real.exp (-1 / u)) -
      (1 / Real.sqrt Real.pi) * (u ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / u))
  have hh_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt h (h' u) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have heq : h =ᶠ[nhds u] fun s => (Real.sqrt s / Real.sqrt Real.pi) * (1 - Real.exp (-1 / s)) := by
      filter_upwards [Ioi_mem_nhds hu0] with s hs
      simp [h, not_le.mpr (show 0 < s from hs)]
    refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
    have h1 : HasDerivAt (fun s : ℝ => Real.sqrt s / Real.sqrt Real.pi)
        ((1 / (2 * Real.sqrt u)) / Real.sqrt Real.pi) u := by
      simpa using (Real.hasDerivAt_sqrt hu0.ne').div_const (Real.sqrt Real.pi)
    have h2 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-1 / s)) (-(1 / u ^ 2) * Real.exp (-1 / u)) u := by
      have ha : HasDerivAt (fun s : ℝ => (-1 : ℝ) / s) (1 / u ^ 2) u := by
        have hi := (hasDerivAt_inv hu0.ne').const_mul (-1 : ℝ)
        convert hi using 1
        · ext s; rw [div_eq_mul_inv]
        · ring
      have hb := ha.exp
      convert (hasDerivAt_const u (1 : ℝ)).sub hb using 1; ring
    convert h1.mul h2 using 1
    dsimp only [h']
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hru : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
    have hpow : u ^ (-(3 / 2 : ℝ)) = Real.sqrt u / u ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 2, ← Real.rpow_sub hu0]
      congr 1; norm_num
    rw [Real.sqrt_mul Real.pi_pos.le, hpow]
    field_simp [hpi, hru, hu0.ne']
    ring
  have hh_cont : ContinuousWithinAt h (Ici 0) 0 := by
    rw [ContinuousWithinAt, show h 0 = 0 by simp [h]]
    refine squeeze_zero_norm' (a := fun u : ℝ => Real.sqrt u / Real.sqrt Real.pi) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      by_cases hu0 : u ≤ 0
      · simp [h, hu0]; positivity
      · push Not at hu0
        simp only [h, not_le.mpr hu0, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          abs_of_pos (div_pos (Real.sqrt_pos.mpr hu0) (Real.sqrt_pos.mpr Real.pi_pos))]
        have hle1 : |1 - Real.exp (-1 / u)| ≤ 1 := by
          have h1 : 0 < Real.exp (-1 / u) := Real.exp_pos _
          have h2 : Real.exp (-1 / u) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hu0.le)
          rw [abs_of_nonneg (by linarith)]; linarith
        nlinarith [div_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg Real.pi)]
    · have h0 : Tendsto (fun u : ℝ => Real.sqrt u / Real.sqrt Real.pi) (nhds 0) (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0).div_const (Real.sqrt Real.pi)
      exact h0.mono_left nhdsWithin_le_nhds
  have hh_lim : Tendsto h atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun u : ℝ => (Real.sqrt Real.pi * Real.sqrt u)⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu0
      simp only [h, not_le.mpr hu0, ↓reduceIte, Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos (Real.sqrt_pos.mpr hu0) (Real.sqrt_pos.mpr Real.pi_pos))]
      have h1 : 1 - Real.exp (-1 / u) ≤ 1 / u := by
        have := Real.add_one_le_exp (-1 / u)
        linarith [show (-1 : ℝ) / u = -(1 / u) by ring]
      have h0 : 0 ≤ 1 - Real.exp (-1 / u) := by
        have : Real.exp (-1 / u) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hu0.le)
        linarith
      rw [abs_of_nonneg h0]
      calc Real.sqrt u / Real.sqrt Real.pi * (1 - Real.exp (-1 / u))
          ≤ Real.sqrt u / Real.sqrt Real.pi * (1 / u) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.sqrt Real.pi * Real.sqrt u)⁻¹ := by
            have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
            have hru : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
            have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            field_simp [hru, hpi, hu0.ne']; linarith
    · have h1 : Tendsto (fun u : ℝ => Real.sqrt Real.pi * Real.sqrt u) atTop atTop :=
        Tendsto.const_mul_atTop (Real.sqrt_pos.mpr Real.pi_pos) (Real.tendsto_sqrt_atTop)
      exact tendsto_inv_atTop_zero.comp h1
  -- Integrability of both pieces of `h'` on `Ioi 0`:
  have hint_piece2 : IntegrableOn (fun u : ℝ => (1 / Real.sqrt Real.pi) * (u ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / u)))
      (Ioi 0) volume := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, integrableOn_union]
    constructor
    · -- On `(0, 1]`, `u^(-3/2) * exp(-1/u) ≤ 6 * u^(1/2) ≤ 6`:
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 / Real.sqrt Real.pi) * 6)).mono'
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hexp : (1 / u) ^ 2 / 2 ≤ Real.exp (1 / u) := by
        have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 1 / u by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        rw [one_div, inv_pow]; nlinarith [inv_pos.mpr hu0]
      have hneg : Real.exp (-1 / u) = (Real.exp (1 / u))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg]
      have hle : (Real.exp (1 / u))⁻¹ ≤ 2 * u ^ 2 := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        calc (2 * u ^ 2)⁻¹ = (1 / u) ^ 2 / 2 := by field_simp [hu0.ne']
          _ ≤ Real.exp (1 / u) := hexp
      have hpow : u ^ (-(3 / 2 : ℝ)) * u ^ 2 = Real.sqrt u := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 2, ← Real.rpow_add hu0]
        congr 1; norm_num
      calc u ^ (-(3 / 2 : ℝ)) * (Real.exp (1 / u))⁻¹
          ≤ u ^ (-(3 / 2 : ℝ)) * (2 * u ^ 2) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * (u ^ (-(3 / 2 : ℝ)) * u ^ 2) := by ring
        _ = 2 * Real.sqrt u := by rw [hpow]
        _ ≤ 6 := by linarith [Real.sqrt_le_one.mpr hu.2]
    · -- On `(1, ∞)`, `u^(-3/2) * exp(-1/u) ≤ u^(-3/2)`:
      have hbase := (integrableOn_Ioi_rpow_of_lt (show (-(3 / 2 : ℝ)) < -1 by norm_num) zero_lt_one).const_mul (1 / Real.sqrt Real.pi)
      refine hbase.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : Real.exp (-1 / u) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hu0.le)
      nlinarith [Real.rpow_pos_of_pos hu0 (-(3 / 2 : ℝ))]
  have hint_piece1 : IntegrableOn (fun u : ℝ => (1 / (2 * Real.sqrt (Real.pi * u))) * (1 - Real.exp (-1 / u)))
      (Ioi 0) volume := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, integrableOn_union]
    constructor
    · have hbase := (intervalIntegral.intervalIntegrable_rpow' (show (-1 : ℝ) < -(1 / 2 : ℝ) by norm_num) (a := 0) (b := 1)).1.const_mul (1 / (2 * Real.sqrt Real.pi))
      refine hbase.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have h0 : 0 ≤ 1 - Real.exp (-1 / u) := by
        linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hu0.le)]
      have h1 : 1 - Real.exp (-1 / u) ≤ 1 := by linarith [Real.exp_pos (-1 / u)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_mul Real.pi_pos.le]
      have hpow : (Real.sqrt u)⁻¹ = u ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu0.le]
      calc 1 / (2 * (Real.sqrt Real.pi * Real.sqrt u)) * (1 - Real.exp (-1 / u))
          ≤ 1 / (2 * (Real.sqrt Real.pi * Real.sqrt u)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / (2 * Real.sqrt Real.pi) * (Real.sqrt u)⁻¹ := by ring
        _ = 1 / (2 * Real.sqrt Real.pi) * u ^ (-(1 / 2 : ℝ)) := by rw [hpow]
    · have hbase := (integrableOn_Ioi_rpow_of_lt (show (-(3 / 2 : ℝ)) < -1 by norm_num) zero_lt_one).const_mul (1 / (2 * Real.sqrt Real.pi))
      refine hbase.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have h0 : 0 ≤ 1 - Real.exp (-1 / u) := by
        linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hu0.le)]
      have h1 : 1 - Real.exp (-1 / u) ≤ 1 / u := by
        linarith [Real.add_one_le_exp (-1 / u), show (-1 : ℝ) / u = -(1 / u) by ring]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_mul Real.pi_pos.le]
      have hpow : (Real.sqrt u)⁻¹ * (1 / u) = u ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu0.le,
          show (1 : ℝ) / u = u ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add hu0]
        congr 1; norm_num
      calc 1 / (2 * (Real.sqrt Real.pi * Real.sqrt u)) * (1 - Real.exp (-1 / u))
          ≤ 1 / (2 * (Real.sqrt Real.pi * Real.sqrt u)) * (1 / u) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / (2 * Real.sqrt Real.pi) * ((Real.sqrt u)⁻¹ * (1 / u)) := by ring
        _ = 1 / (2 * Real.sqrt Real.pi) * u ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hh_cont hh_deriv (hint_piece1.sub hint_piece2) hh_lim
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, integral_sub hint_piece1 hint_piece2] at hftc
  have heq : ∫ u in Ioi (0 : ℝ), (1 / (2 * Real.sqrt (Real.pi * u))) * (1 - Real.exp (-1 / u)) =
      (1 / Real.sqrt Real.pi) * ∫ u in Ioi (0 : ℝ), u ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / u) := by
    rw [← integral_const_mul]; linarith
  rw [heq]
  -- Step 2: Evaluate `∫ u in Ioi 0, u^(-3/2) * exp(-1/u) = √π` via `u = 1 / s²`:
  have hgauss : ∫ u in Ioi (0 : ℝ), u ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / u) = Real.sqrt Real.pi := by
    have hcov := integral_image_eq_integral_abs_deriv_smul (f := fun s : ℝ => (1 : ℝ) / s ^ 2)
      (f' := fun s : ℝ => -(2 : ℝ) / s ^ 3) (s := Ioi (0 : ℝ))
      (g := fun u : ℝ => u ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / u))
      measurableSet_Ioi
      (fun s hs => by
        have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hs
        have h1 := ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => one_div (x ^ 2))
        refine h1.hasDerivWithinAt.congr_deriv ?_
        field_simp [hs0]; ring)
      (fun x hx y hy hxy => by
        have hx0 : 0 < x := hx
        have hy0 : 0 < y := hy
        have hsq : x ^ 2 = y ^ 2 := by
          have := congr_arg Inv.inv hxy; simpa [one_div] using this
        nlinarith)
    have himg : (fun s : ℝ => (1 : ℝ) / s ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨s, hs, rfl⟩; positivity
      · intro hu
        refine ⟨1 / Real.sqrt u, by positivity, ?_⟩
        rw [div_pow, one_pow, Real.sq_sqrt hu.le, one_div_one_div]
    rw [himg] at hcov
    rw [hcov]
    have hsimp : ∫ s in Ioi (0 : ℝ), |-(2 : ℝ) / s ^ 3| •
        ((1 / s ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-1 / (1 / s ^ 2))) =
        2 * ∫ s in Ioi (0 : ℝ), Real.exp (-1 * s ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hs
      rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity)]
      have hpow : (1 / s ^ 2) ^ (-(3 / 2 : ℝ)) = s ^ 3 := by
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
          ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le]
        norm_num
      have hexp : -1 / (1 / s ^ 2) = -1 * s ^ 2 := by field_simp [hs0.ne']
      rw [hpow, hexp]; field_simp [hs0.ne']
    rw [hsimp, integral_gaussian_Ioi 1]
    simp; ring
  rw [hgauss, one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']

set_option maxHeartbeats 1600000 in
lemma integral_rot_one_sub_exp_inv :
    ∫ u in Ioi (0 : ℝ),
      (1 / (2 * ((Real.pi : ℂ) * ((u : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
        (1 - Complex.exp (-1 / ((u : ℂ) * omegaRay))) * omegaRay = 1 := by
  let eθ : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
  let F : ℝ → ℝ → ℂ := fun θ u =>
    (1 / (2 * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ))) *
      (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))) * eθ θ
  let I : ℝ → ℂ := fun θ => ∫ u in Ioi (0 : ℝ), F θ u
  have heθ_re : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 3), (1 / 2 : ℝ) ≤ (eθ θ).re := by
    intro θ hθ
    dsimp only [eθ]; rw [Complex.exp_ofReal_mul_I_re]
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos]) hθ.2
    rw [Real.cos_pi_div_three] at hcos; exact hcos
  have heθ_norm : ∀ θ : ℝ, ‖eθ θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have heθ_ne : ∀ θ : ℝ, eθ θ ≠ 0 := fun θ => Complex.exp_ne_zero _
  -- Derivative of `F θ u` wrt `θ` equals `I * ∂/∂u [u eθ θ * g(u eθ θ)]`:
  let F' : ℝ → ℝ → ℂ := fun θ u =>
    Complex.I * (1 / (2 * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ))) *
      ((1 / 2 : ℂ) * (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))) -
        (1 / ((u : ℂ) * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ))) * eθ θ
  -- Uniform integrable bound for `‖F' θ u‖` when `1 / 4 ≤ (eθ θ).re`:
  let boundU : ℝ → ℝ := fun u =>
    if u ≤ 1 then (5 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ))
    else (1 / Real.sqrt Real.pi) * u ^ (-(3 / 2 : ℝ))
  have hboundU_int : IntegrableOn boundU (Ioi 0) volume := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, integrableOn_union]
    constructor
    · have h1 : IntegrableOn (fun u : ℝ => (5 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (show (-1 : ℝ) < -(1 / 2 : ℝ) by norm_num) (a := 0) (b := 1)).1.const_mul (5 / (2 * Real.sqrt Real.pi))
      refine IntegrableOn.congr_fun h1 (fun u hu => ?_) measurableSet_Ioc
      simp [boundU, hu.2]
    · have h1 : IntegrableOn (fun u : ℝ => (1 / Real.sqrt Real.pi) * u ^ (-(3 / 2 : ℝ))) (Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (show (-(3 / 2 : ℝ)) < -1 by norm_num) zero_lt_one).const_mul (1 / Real.sqrt Real.pi)
      refine IntegrableOn.congr_fun h1 (fun u hu => ?_) measurableSet_Ioi
      have hnot : ¬ (u ≤ 1) := not_le.mpr hu
      simp only [boundU, hnot, ↓reduceIte]
  -- Bound `‖F' θ u‖ ≤ boundU u` whenever `1 / 4 ≤ (eθ θ).re`:
  have hF'_bd : ∀ θ : ℝ, (1 / 4 : ℝ) ≤ (eθ θ).re → ∀ u : ℝ, 0 < u → ‖F' θ u‖ ≤ boundU u := by
    intro θ hre_ge u hu0
    have hζne : (u : ℂ) * eθ θ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne') (heθ_ne θ)
    have hζnorm : ‖(u : ℂ) * eθ θ‖ = u := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, heθ_norm, mul_one]
    have hre_neg : (-1 / ((u : ℂ) * eθ θ)).re = -(eθ θ).re / u := by
      have h1 : -1 / ((u : ℂ) * eθ θ) = -((u : ℂ)⁻¹ * (eθ θ)⁻¹) := by field_simp [hζne]
      rw [h1, Complex.neg_re, Complex.mul_re]
      have hinvu : ((u : ℂ)⁻¹).re = u⁻¹ ∧ ((u : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_inv]; simp
      have hinve : ((eθ θ)⁻¹).re = (eθ θ).re := by
        rw [Complex.inv_re, Complex.normSq_eq_norm_sq, heθ_norm]; simp
      rw [hinvu.1, hinvu.2, hinve]; ring
    have hexp_norm : ‖Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ Real.exp (-(1 / (4 * u))) := by
      rw [Complex.norm_exp, hre_neg]
      apply Real.exp_le_exp.mpr
      have : -(eθ θ).re / u ≤ -(1 / 4) / u := div_le_div_of_nonneg_right (by linarith) hu0.le
      linarith [show -(1 / 4 : ℝ) / u = -(1 / (4 * u)) by ring]
    have hPnorm : ‖(1 : ℂ) / (2 * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ))‖ =
        (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) := by
      rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hζne,
        hζnorm, Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, heθ_norm, mul_one, hPnorm]
    have htri := norm_sub_le ((1 / 2 : ℂ) * (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))))
      ((1 / ((u : ℂ) * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ)))
    by_cases hu1 : u ≤ 1
    · simp only [boundU, hu1, ↓reduceIte]
      have hterm1 : ‖(1 / 2 : ℂ) * (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ)))‖ ≤ 1 := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hsub : ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 2 := by
          calc ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ := norm_sub_le _ _
            _ ≤ 1 + Real.exp (-(1 / (4 * u))) := by rw [norm_one]; linarith
            _ ≤ 2 := by
                have hle : -(1 / (4 * u)) ≤ 0 := by linarith [show 0 < 1 / (4 * u) by positivity]
                linarith [Real.exp_le_one_iff.mpr hle]
        linarith
      have hterm2 : ‖(1 / ((u : ℂ) * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 4 := by
        rw [norm_mul, norm_div, norm_one, hζnorm]
        have hexp_inv : Real.exp (-(1 / (4 * u))) ≤ 4 * u := by
          have h1 : 1 / (4 * u) ≤ Real.exp (1 / (4 * u)) := by linarith [Real.add_one_le_exp (1 / (4 * u))]
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
          calc (4 * u)⁻¹ = 1 / (4 * u) := by rw [one_div]
            _ ≤ Real.exp (1 / (4 * u)) := h1
        calc 1 / u * ‖Complex.exp (-1 / ((u : ℂ) * eθ θ))‖
            ≤ 1 / u * (4 * u) := mul_le_mul_of_nonneg_left (hexp_norm.trans hexp_inv) (by positivity)
          _ = 4 := by field_simp [hu0.ne']
      have hsum : ‖(1 / 2 : ℂ) * (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))) -
          (1 / ((u : ℂ) * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 5 := by linarith
      calc (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) *
            ‖(1 / 2 : ℂ) * (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))) -
              (1 / ((u : ℂ) * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ))‖
          ≤ (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) * 5 :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (5 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) := by ring
    · simp only [boundU, hu1, ↓reduceIte]
      have hterm1 : ‖(1 / 2 : ℂ) * (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ)))‖ ≤ 1 / u := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hre_le : (-1 / ((u : ℂ) * eθ θ)).re ≤ 0 := by
          rw [hre_neg]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le
        have hsub : ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 1 / u := by
          have := norm_one_sub_cexp_le_of_re_nonpos hre_le
          simpa only [norm_div, norm_neg, norm_one, hζnorm] using this
        linarith [show 0 ≤ 1 / u by positivity]
      have hterm2 : ‖(1 / ((u : ℂ) * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 1 / u := by
        rw [norm_mul, norm_div, norm_one, hζnorm]
        have hle1 : Real.exp (-(1 / (4 * u))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [show 0 < 1 / (4 * u) by positivity])
        nlinarith [show 0 ≤ 1 / u by positivity, hexp_norm]
      have hsum : ‖(1 / 2 : ℂ) * (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))) -
          (1 / ((u : ℂ) * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 2 / u := by
        linarith [show (2 : ℝ) / u = 1 / u + 1 / u by ring]
      have hpow : u ^ (-(1 / 2 : ℝ)) * (1 / u) = u ^ (-(3 / 2 : ℝ)) := by
        rw [show (1 : ℝ) / u = u ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add hu0]; congr 1; norm_num
      calc (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) *
            ‖(1 / 2 : ℂ) * (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))) -
              (1 / ((u : ℂ) * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ))‖
          ≤ (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) * (2 / u) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (1 / Real.sqrt Real.pi) * (u ^ (-(1 / 2 : ℝ)) * (1 / u)) := by ring
        _ = (1 / Real.sqrt Real.pi) * u ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  -- Integrability of `F θ` when `1 / 4 ≤ (eθ θ).re`:
  have hF_int : ∀ θ : ℝ, (1 / 4 : ℝ) ≤ (eθ θ).re → IntegrableOn (F θ) (Ioi 0) volume := by
    intro θ hre_ge
    have hmeas : Measurable (F θ) := by unfold F eθ; fun_prop
    refine hboundU_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hζne : (u : ℂ) * eθ θ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne') (heθ_ne θ)
    have hζnorm : ‖(u : ℂ) * eθ θ‖ = u := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, heθ_norm, mul_one]
    have hre_neg : (-1 / ((u : ℂ) * eθ θ)).re = -(eθ θ).re / u := by
      have h1 : -1 / ((u : ℂ) * eθ θ) = -((u : ℂ)⁻¹ * (eθ θ)⁻¹) := by field_simp [hζne]
      rw [h1, Complex.neg_re, Complex.mul_re]
      have hinvu : ((u : ℂ)⁻¹).re = u⁻¹ ∧ ((u : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_inv]; simp
      have hinve : ((eθ θ)⁻¹).re = (eθ θ).re := by
        rw [Complex.inv_re, Complex.normSq_eq_norm_sq, heθ_norm]; simp
      rw [hinvu.1, hinvu.2, hinve]; ring
    have hre_le : (-1 / ((u : ℂ) * eθ θ)).re ≤ 0 := by
      rw [hre_neg]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le
    have hPnorm : ‖(1 : ℂ) / (2 * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ))‖ =
        (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) := by
      rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hζne,
        hζnorm, Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    dsimp only [F]
    rw [norm_mul, norm_mul, heθ_norm, mul_one, hPnorm]
    by_cases hu1 : u ≤ 1
    · simp only [boundU, hu1, ↓reduceIte]
      have hsub : ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 2 := by
        calc ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ := norm_sub_le _ _
          _ = 1 + Real.exp (-1 / ((u : ℂ) * eθ θ)).re := by rw [norm_one, Complex.norm_exp]
          _ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr hre_le]
      calc (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) * ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖
          ≤ (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ ≤ (5 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) := by
            have hnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) / (2 * Real.sqrt Real.pi) := by positivity
            linarith [show (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) * 2 =
              2 * (u ^ (-(1 / 2 : ℝ)) / (2 * Real.sqrt Real.pi)) by ring,
              show (5 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) =
              5 * (u ^ (-(1 / 2 : ℝ)) / (2 * Real.sqrt Real.pi)) by ring]
    · simp only [boundU, hu1, ↓reduceIte]
      have hsub : ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 1 / u := by
        have := norm_one_sub_cexp_le_of_re_nonpos hre_le
        simpa only [norm_div, norm_neg, norm_one, hζnorm] using this
      have hpow : u ^ (-(1 / 2 : ℝ)) * (1 / u) = u ^ (-(3 / 2 : ℝ)) := by
        rw [show (1 : ℝ) / u = u ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add hu0]; congr 1; norm_num
      calc (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) * ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖
          ≤ (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(1 / 2 : ℝ)) * (1 / u) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(3 / 2 : ℝ)) := by rw [mul_assoc, hpow]
        _ ≤ (1 / Real.sqrt Real.pi) * u ^ (-(3 / 2 : ℝ)) := by
            have hnn : 0 ≤ u ^ (-(3 / 2 : ℝ)) / Real.sqrt Real.pi := by positivity
            linarith [show (1 / (2 * Real.sqrt Real.pi)) * u ^ (-(3 / 2 : ℝ)) =
              (1 / 2) * (u ^ (-(3 / 2 : ℝ)) / Real.sqrt Real.pi) by ring,
              show (1 / Real.sqrt Real.pi) * u ^ (-(3 / 2 : ℝ)) =
              u ^ (-(3 / 2 : ℝ)) / Real.sqrt Real.pi by ring]
  -- Pointwise derivative `HasDerivAt (fun θ => F θ u) (F' θ u) θ` when `0 < (eθ θ).re`:
  have hF_deriv : ∀ θ : ℝ, 0 < (eθ θ).re → ∀ u : ℝ, 0 < u → HasDerivAt (fun s => F s u) (F' θ u) θ := by
    intro θ hre_pos u hu0
    have hζne : (u : ℂ) * eθ θ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne') (heθ_ne θ)
    have hpiζ_re : 0 < ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)).re := by
      have h1 : ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)).re = Real.pi * u * (eθ θ).re := by
        simp [Complex.mul_re]; ring
      rw [h1]; positivity
    have hpiζ_ne : (Real.pi : ℂ) * ((u : ℂ) * eθ θ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hζne
    have hcp_ne : ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hpiζ_ne]; exact Complex.exp_ne_zero _
    have heθ_d : HasDerivAt eθ (Complex.I * eθ θ) θ := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
      simpa [eθ, mul_comm] using h1.cexp
    have hζ_d : HasDerivAt (fun s : ℝ => (u : ℂ) * eθ s) (Complex.I * ((u : ℂ) * eθ θ)) θ := by
      convert heθ_d.const_mul (u : ℂ) using 1; ring
    have hP_d : HasDerivAt (fun s : ℝ => (1 : ℂ) / (2 * ((Real.pi : ℂ) * ((u : ℂ) * eθ s)) ^ (1 / 2 : ℂ)))
        (-(Complex.I / 2) * (1 / (2 * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ)))) θ := by
      have h1 : HasDerivAt (fun s : ℝ => (Real.pi : ℂ) * ((u : ℂ) * eθ s))
          ((Real.pi : ℂ) * (Complex.I * ((u : ℂ) * eθ θ))) θ := hζ_d.const_mul (Real.pi : ℂ)
      have h2 : HasDerivAt (fun s : ℝ => ((Real.pi : ℂ) * ((u : ℂ) * eθ s)) ^ (1 / 2 : ℂ))
          ((1 / 2 : ℂ) * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ ((1 / 2 : ℂ) - 1) *
            ((Real.pi : ℂ) * (Complex.I * ((u : ℂ) * eθ θ)))) θ := by
        have hc := ((hasDerivAt_id ((Real.pi : ℂ) * ((u : ℂ) * eθ θ))).cpow_const (Or.inl hpiζ_re) (c := (1 / 2 : ℂ)))
        have hcomp := (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h1
        have hfun : ((fun x : ℂ => id x ^ (1 / 2 : ℂ)) ∘ fun s : ℝ => (Real.pi : ℂ) * ((u : ℂ) * eθ s)) =
            (fun s : ℝ => ((Real.pi : ℂ) * ((u : ℂ) * eθ s)) ^ (1 / 2 : ℂ)) := rfl
        rw [hfun] at hcomp
        simpa [mul_comm, mul_assoc, mul_left_comm] using hcomp
      have h3 := (h2.const_mul (2 : ℂ)).inv (mul_ne_zero (by norm_num) hcp_ne)
      have h4 := h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => one_div _)
      convert h4 using 1
      have hpow_sub : ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ ((1 / 2 : ℂ) - 1) * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) =
          ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ) := by
        have h := Complex.cpow_add ((1 / 2 : ℂ) - 1) (1 : ℂ) hpiζ_ne
        rw [Complex.cpow_one] at h; rw [← h]; congr 1; ring
      have hsub := eq_div_of_mul_eq hpiζ_ne hpow_sub
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
      rw [hsub]; field_simp [hζne, hcp_ne, hpi_ne, hu_ne, heθ_ne θ]
    have hE_d : HasDerivAt (fun s : ℝ => 1 - Complex.exp (-1 / ((u : ℂ) * eθ s)))
        (-(Complex.I / ((u : ℂ) * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ))) θ := by
      have hinv := (hζ_d.inv hζne).const_mul (-1 : ℂ)
      have hdiv : HasDerivAt (fun s : ℝ => -1 / ((u : ℂ) * eθ s)) (Complex.I / ((u : ℂ) * eθ θ)) θ := by
        refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (div_eq_mul_inv _ _).symm)).congr_deriv ?_
        field_simp [hζne]
      convert (hasDerivAt_const θ (1 : ℂ)).sub hdiv.cexp using 1; ring
    have hprod := (hP_d.mul hE_d).mul heθ_d
    convert hprod using 1
    dsimp only [F']; simp only [Pi.mul_apply]; ring
  -- For every `θ ∈ [0, π/3]`, `∫ u in Ioi 0, F' θ u = 0` by FTC in `u`!
  have hint_F'_zero : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 3), ∫ u in Ioi (0 : ℝ), F' θ u = 0 := by
    intro θ hθ
    have hre_ge : (1 / 4 : ℝ) ≤ (eθ θ).re := le_trans (by norm_num) (heθ_re θ hθ)
    have hre_pos : 0 < (eθ θ).re := lt_of_lt_of_le (by norm_num) hre_ge
    let h : ℝ → ℂ := fun u =>
      if u ≤ 0 then 0 else Complex.I * ((u : ℂ) * eθ θ) *
        ((1 / (2 * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ))) *
          (1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))))
    have hh_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt h (F' θ u) u := by
      intro u hu
      have hu0 : 0 < u := hu
      have heq : h =ᶠ[nhds u] fun s => Complex.I * ((s : ℂ) * eθ θ) *
          ((1 / (2 * ((Real.pi : ℂ) * ((s : ℂ) * eθ θ)) ^ (1 / 2 : ℂ))) *
            (1 - Complex.exp (-1 / ((s : ℂ) * eθ θ)))) := by
        filter_upwards [Ioi_mem_nhds hu0] with s hs; simp [h, not_le.mpr (show 0 < s from hs)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have hζne : (u : ℂ) * eθ θ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne') (heθ_ne θ)
      have hpiζ_re : 0 < ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)).re := by
        have h1 : ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)).re = Real.pi * u * (eθ θ).re := by
          simp [Complex.mul_re]; ring
        rw [h1]; positivity
      have hpiζ_ne : (Real.pi : ℂ) * ((u : ℂ) * eθ θ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hζne
      have hcp_ne : ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hpiζ_ne]; exact Complex.exp_ne_zero _
      have hζ_d : HasDerivAt (fun s : ℝ => (s : ℂ) * eθ θ) (eθ θ) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (eθ θ)
      have hP_d : HasDerivAt (fun s : ℝ => (1 : ℂ) / (2 * ((Real.pi : ℂ) * ((s : ℂ) * eθ θ)) ^ (1 / 2 : ℂ)))
          (-(1 / (2 * (u : ℂ))) * (1 / (2 * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ)))) u := by
        have h1 := hζ_d.const_mul (Real.pi : ℂ)
        have h2 : HasDerivAt (fun s : ℝ => ((Real.pi : ℂ) * ((s : ℂ) * eθ θ)) ^ (1 / 2 : ℂ))
            ((1 / 2 : ℂ) * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ ((1 / 2 : ℂ) - 1) *
              ((Real.pi : ℂ) * eθ θ)) u := by
          have hc := ((hasDerivAt_id ((Real.pi : ℂ) * ((u : ℂ) * eθ θ))).cpow_const (Or.inl hpiζ_re) (c := (1 / 2 : ℂ)))
          have hcomp := (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u h1
          have hfun : ((fun x : ℂ => id x ^ (1 / 2 : ℂ)) ∘ fun s : ℝ => (Real.pi : ℂ) * ((s : ℂ) * eθ θ)) =
              (fun s : ℝ => ((Real.pi : ℂ) * ((s : ℂ) * eθ θ)) ^ (1 / 2 : ℂ)) := rfl
          rw [hfun] at hcomp
          simpa [mul_comm, mul_assoc, mul_left_comm] using hcomp
        have h3 := (h2.const_mul (2 : ℂ)).inv (mul_ne_zero (by norm_num) hcp_ne)
        have h4 := h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => one_div _)
        convert h4 using 1
        have hpow_sub : ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ ((1 / 2 : ℂ) - 1) * ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) =
            ((Real.pi : ℂ) * ((u : ℂ) * eθ θ)) ^ (1 / 2 : ℂ) := by
          have h := Complex.cpow_add ((1 / 2 : ℂ) - 1) (1 : ℂ) hpiζ_ne
          rw [Complex.cpow_one] at h; rw [← h]; congr 1; ring
        have hsub := eq_div_of_mul_eq hpiζ_ne hpow_sub
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
        rw [hsub]; field_simp [hζne, hcp_ne, hpi_ne, hu_ne, heθ_ne θ]
      have hE_d : HasDerivAt (fun s : ℝ => 1 - Complex.exp (-1 / ((s : ℂ) * eθ θ)))
          (-(1 / ((u : ℂ) ^ 2 * eθ θ)) * Complex.exp (-1 / ((u : ℂ) * eθ θ))) u := by
        have hinv := (hζ_d.inv hζne).const_mul (-1 : ℂ)
        have hdiv : HasDerivAt (fun s : ℝ => -1 / ((s : ℂ) * eθ θ)) (1 / ((u : ℂ) ^ 2 * eθ θ)) u := by
          refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (div_eq_mul_inv _ _).symm)).congr_deriv ?_
          have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
          field_simp [hζne, hu_ne, heθ_ne θ]
        convert (hasDerivAt_const u (1 : ℂ)).sub hdiv.cexp using 1; ring
      have hprod := (hζ_d.const_mul Complex.I).mul (hP_d.mul hE_d)
      convert hprod using 1
      dsimp only [F']
      simp only [Pi.mul_apply]
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
      field_simp [hu_ne, heθ_ne θ]; ring
    have hh_cont : ContinuousWithinAt h (Ici 0) 0 := by
      rw [ContinuousWithinAt, show h 0 = 0 by simp [h]]
      refine squeeze_zero_norm' (a := fun u : ℝ => Real.sqrt u / Real.sqrt Real.pi) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u _
        by_cases hu0 : u ≤ 0
        · simp [h, hu0]; positivity
        · push Not at hu0
          simp only [h, not_le.mpr hu0, ↓reduceIte]
          have hζne : (u : ℂ) * eθ θ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne') (heθ_ne θ)
          have hζnorm : ‖(u : ℂ) * eθ θ‖ = u := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, heθ_norm, mul_one]
          have hre_le : (-1 / ((u : ℂ) * eθ θ)).re ≤ 0 := by
            have h1 : -1 / ((u : ℂ) * eθ θ) = -((u : ℂ)⁻¹ * (eθ θ)⁻¹) := by field_simp [hζne]
            rw [h1, Complex.neg_re, Complex.mul_re]
            have hinvu : ((u : ℂ)⁻¹).re = u⁻¹ ∧ ((u : ℂ)⁻¹).im = 0 := by rw [← Complex.ofReal_inv]; simp
            have hinve : ((eθ θ)⁻¹).re = (eθ θ).re := by rw [Complex.inv_re, Complex.normSq_eq_norm_sq, heθ_norm]; simp
            rw [hinvu.1, hinvu.2, hinve]; nlinarith [inv_pos.mpr hu0]
          have hsub : ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 2 := by
            calc ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖
                ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ := norm_sub_le _ _
              _ = 1 + Real.exp (-1 / ((u : ℂ) * eθ θ)).re := by rw [norm_one, Complex.norm_exp]
              _ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr hre_le]
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hζnorm, norm_mul,
            norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hζne,
            hζnorm, Real.sqrt_mul Real.pi_pos.le]
          calc u * (1 / (2 * (Real.sqrt Real.pi * Real.sqrt u)) * ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖)
              ≤ u * (1 / (2 * (Real.sqrt Real.pi * Real.sqrt u)) * 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by positivity)) hu0.le
            _ = Real.sqrt u / Real.sqrt Real.pi := by
                have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
                have hru : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
                have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
                field_simp [hru, hpi]; linarith
      · have h0 : Tendsto (fun u : ℝ => Real.sqrt u / Real.sqrt Real.pi) (nhds 0) (nhds 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0).div_const (Real.sqrt Real.pi)
        exact h0.mono_left nhdsWithin_le_nhds
    have hh_lim : Tendsto h atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun u : ℝ => (2 * Real.sqrt Real.pi * Real.sqrt u)⁻¹) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu0
        simp only [h, not_le.mpr hu0, ↓reduceIte]
        have hζne : (u : ℂ) * eθ θ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne') (heθ_ne θ)
        have hζnorm : ‖(u : ℂ) * eθ θ‖ = u := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, heθ_norm, mul_one]
        have hre_le : (-1 / ((u : ℂ) * eθ θ)).re ≤ 0 := by
          have h1 : -1 / ((u : ℂ) * eθ θ) = -((u : ℂ)⁻¹ * (eθ θ)⁻¹) := by field_simp [hζne]
          rw [h1, Complex.neg_re, Complex.mul_re]
          have hinvu : ((u : ℂ)⁻¹).re = u⁻¹ ∧ ((u : ℂ)⁻¹).im = 0 := by rw [← Complex.ofReal_inv]; simp
          have hinve : ((eθ θ)⁻¹).re = (eθ θ).re := by rw [Complex.inv_re, Complex.normSq_eq_norm_sq, heθ_norm]; simp
          rw [hinvu.1, hinvu.2, hinve]; nlinarith [inv_pos.mpr hu0]
        have hsub : ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖ ≤ 1 / u := by
          have := norm_one_sub_cexp_le_of_re_nonpos hre_le
          simpa only [norm_div, norm_neg, norm_one, hζnorm] using this
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hζnorm, norm_mul,
          norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hζne,
          hζnorm, Real.sqrt_mul Real.pi_pos.le]
        calc u * (1 / (2 * (Real.sqrt Real.pi * Real.sqrt u)) * ‖1 - Complex.exp (-1 / ((u : ℂ) * eθ θ))‖)
            ≤ u * (1 / (2 * (Real.sqrt Real.pi * Real.sqrt u)) * (1 / u)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by positivity)) hu0.le
          _ = (2 * Real.sqrt Real.pi * Real.sqrt u)⁻¹ := by
              have hru : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
              have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
              field_simp [hu0.ne', hru, hpi]
      · have h1 : Tendsto (fun u : ℝ => (2 * Real.sqrt Real.pi) * Real.sqrt u) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) Real.tendsto_sqrt_atTop
        exact tendsto_inv_atTop_zero.comp h1
    have hF'_int : IntegrableOn (F' θ) (Ioi 0) volume := by
      have hm : Measurable (F' θ) := by unfold F' eθ; fun_prop
      refine hboundU_int.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hF'_bd θ hre_ge u hu
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hh_cont hh_deriv hF'_int hh_lim
    have hh0 : h 0 = 0 := by simp [h]
    rw [hh0, sub_zero] at hftc
    exact hftc
  -- Differentiate `I` on `[0, π/3]` and conclude `I'(θ) = 0`:
  have hI_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 3), HasDerivAt I 0 θ := by
    intro θ hθ
    have hre_ge : (1 / 2 : ℝ) ≤ (eθ θ).re := heθ_re θ hθ
    have hcont_re : Continuous (fun s : ℝ => (eθ s).re) := Complex.continuous_re.comp (by unfold eθ; fun_prop)
    have hnhds : {s : ℝ | (1 / 4 : ℝ) < (eθ s).re} ∈ nhds θ :=
      (isOpen_lt continuous_const hcont_re).mem_nhds (show (1 / 4 : ℝ) < (eθ θ).re by linarith)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := F) (F' := F') (bound := boundU) hnhds ?_ ?_ ?_ ?_ hboundU_int ?_).2
    · rwa [hint_F'_zero θ hθ] at hd
    · refine Filter.Eventually.of_forall fun s => ?_
      have hm : Measurable (F s) := by unfold F eθ; fun_prop
      exact hm.aestronglyMeasurable
    · exact hF_int θ (by linarith)
    · have hm : Measurable (F' θ) := by unfold F' eθ; fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
      exact hF'_bd s (le_of_lt hs) u hu
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
      exact hF_deriv s (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hs) u hu
  have hI_eq : I (Real.pi / 3) = I 0 := by
    have h0 := (convex_Icc (0 : ℝ) (Real.pi / 3)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := I)
      (fun θ hθ => (hI_deriv θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ => by
        -- Use `HasDerivAt.hasDerivWithinAt` + `hasDerivWithinAt_iff_hasFDerivWithinAt`
        have hfd : HasFDerivWithinAt I (0 : ℝ →L[ℝ] ℂ) (Set.Icc 0 (Real.pi / 3)) θ := by
          simpa using (hI_deriv θ hθ).hasFDerivAt.hasFDerivWithinAt
        exact hfd.fderivWithin (uniqueDiffOn_Icc (by positivity) θ hθ))
      ⟨by positivity, le_refl _⟩ ⟨le_refl 0, by positivity⟩
    exact h0
  -- Identify `I (π / 3)` with our target integral and `I 0` with `1`:
  have heθ_pi3 : eθ (Real.pi / 3) = omegaRay := by
    dsimp only [eθ, omegaRay]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  have heθ_0 : eθ 0 = 1 := by simp [eθ]
  have hI0 : I 0 = 1 := by
    dsimp only [I, F]
    simp_rw [heθ_0, mul_one]
    have hcongr : ∫ u in Ioi (0 : ℝ),
        (1 / (2 * ((Real.pi : ℂ) * (u : ℂ)) ^ (1 / 2 : ℂ))) * (1 - Complex.exp (-1 / (u : ℂ))) =
        ((∫ u in Ioi (0 : ℝ), (1 / (2 * Real.sqrt (Real.pi * u))) * (1 - Real.exp (-1 / u)) : ℝ) : ℂ) := by
      trans ∫ u in Ioi (0 : ℝ), (((1 / (2 * Real.sqrt (Real.pi * u))) * (1 - Real.exp (-1 / u)) : ℝ) : ℂ)
      · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu0 : 0 < u := hu
        have hcp : ((Real.pi : ℂ) * (u : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi * u) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos Real.pi_pos hu0).ne'),
            ← Complex.ofReal_log (mul_pos Real.pi_pos hu0).le, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
            ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (mul_pos Real.pi_pos hu0),
            ← Real.sqrt_eq_rpow]
        rw [hcp]
        push_cast; rfl
      · exact integral_ofReal
    rw [hcongr, integral_real_inv_sqrt_one_sub_exp_neg_inv]; simp
  calc ∫ u in Ioi (0 : ℝ),
        (1 / (2 * ((Real.pi : ℂ) * ((u : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
          (1 - Complex.exp (-1 / ((u : ℂ) * omegaRay))) * omegaRay
      = I (Real.pi / 3) := by dsimp only [I, F]; simp_rw [heθ_pi3]
    _ = I 0 := hI_eq
    _ = 1 := hI0

set_option maxHeartbeats 800000 in
lemma laplaceWitness_zero_asymptotic :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ min 1 ((airyZero 0 - airyZero 1) / 2) →
      |(∫ τ : ℝ, phiWitness δ τ) - 2 * δ| ≤ C * δ ^ 2 := by
  let δ₀ : ℝ := min 1 ((airyZero 0 - airyZero 1) / 2)
  obtain ⟨Cγ, hCγ_pos, hCγ⟩ := gammaWitness_add_one_O_delta
  have hγ_bdd : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → |gammaWitness δ| ≤ 1 + Cγ := by
    intro δ hδ0 hδ1
    have h1 := hCγ δ hδ0 hδ1
    have hδle1 : δ ≤ 1 := hδ1.trans (min_le_left _ _)
    have := abs_sub_abs_le_abs_sub (gammaWitness δ) (-1)
    rw [sub_neg_eq_add, abs_neg, abs_one] at this
    nlinarith
  -- Fixed integrable constants along `t ∈ Ioi 0`:
  let A₀ : ℝ := |airyZero 0| / 2 + 3
  let I0 := ∫ t in Ioi (0 : ℝ), (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)
  let I1 := ∫ t in Ioi (0 : ℝ), t ^ 1 * (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)
  let I2 := ∫ t in Ioi (0 : ℝ), t ^ 2 * (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)
  have hI0_int : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)) (Ioi 0) volume := by
    simpa using integrableOn_pow_mul_inv_sqrt_exp_cube 0 A₀
  have hI1_int := integrableOn_pow_mul_inv_sqrt_exp_cube 1 A₀
  have hI2_int := integrableOn_pow_mul_inv_sqrt_exp_cube 2 A₀
  let K_E : ℝ := (|airyZero 0| + 1 / 12) * Real.exp (|airyZero 0| + 1 / 12)
  let boundB1 : ℝ → ℝ := fun t =>
    if t ≤ 1 then (1 / Real.sqrt Real.pi) * (1 + Cγ) * K_E * t ^ (-(1 / 2 : ℝ))
    else (1 / Real.sqrt Real.pi) * (1 + Cγ) *
      ((Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12) + t ^ (-(3 / 2 : ℝ)))
  have hboundB1_int : IntegrableOn boundB1 (Ioi 0) volume := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, integrableOn_union]
    constructor
    · have h1 : IntegrableOn (fun t : ℝ => (1 / Real.sqrt Real.pi) * (1 + Cγ) * K_E * t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (show (-1 : ℝ) < -(1 / 2 : ℝ) by norm_num) (a := 0) (b := 1)).1.const_mul
          ((1 / Real.sqrt Real.pi) * (1 + Cγ) * K_E)
      refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioc
      simp [boundB1, ht.2]
    · have h1 := hI0_int.mono_set (Ioi_subset_Ioi zero_le_one)
      have h2 := integrableOn_Ioi_rpow_of_lt (show (-(3 / 2 : ℝ)) < -1 by norm_num) zero_lt_one
      have hsum : IntegrableOn (fun t : ℝ => (1 / Real.sqrt Real.pi) * (1 + Cγ) *
          ((Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12) + t ^ (-(3 / 2 : ℝ)))) (Ioi 1) volume :=
        (h1.add h2).const_mul ((1 / Real.sqrt Real.pi) * (1 + Cγ))
      refine IntegrableOn.congr_fun hsum (fun t ht => ?_) measurableSet_Ioi
      have hnot : ¬ (t ≤ 1) := not_le.mpr ht
      simp only [boundB1, hnot, ↓reduceIte]
  let IB1 := ∫ t in Ioi (0 : ℝ), boundB1 t
  have hIB1_nn : 0 ≤ IB1 := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht
    dsimp only [boundB1]
    split_ifs
    · have := Real.rpow_nonneg ht0.le (-(1 / 2 : ℝ)); positivity
    · have := Real.rpow_nonneg ht0.le (-(3 / 2 : ℝ)); positivity
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht; positivity
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht; positivity
  let C_tot : ℝ :=
    (1 / (2 * Real.sqrt Real.pi)) * (I2 + (2 + Cγ) * Cγ * I1) + IB1 + 2 * Cγ + 1
  have hC_tot_pos : 0 < C_tot := by
    dsimp only [C_tot]
    have h1 : 0 ≤ (1 / (2 * Real.sqrt Real.pi)) * (I2 + (2 + Cγ) * Cγ * I1) :=
      mul_nonneg (by positivity) (add_nonneg hI2_nn (mul_nonneg (by positivity) hI1_nn))
    linarith
  refine ⟨C_tot, hC_tot_pos, fun δ hδ0 hδ1 => ?_⟩
  have hδle1 : δ ≤ 1 := hδ1.trans (min_le_left _ _)
  have hne : Ai (airyZero 0 - δ) ≠ 0 :=
    Ai_airyZero_sub_ne_zero hδ0 (lt_of_le_of_lt hδ1 (lt_of_le_of_lt (min_le_right _ _)
      (by linarith [airyZero_strictAnti (show 0 < 1 by norm_num)])))
  -- Step 1: `∫ phiWitness δ = (laplaceWitness δ 0).re = (rayLaplaceWitness δ 0).re`.
  have hH0_eq : ((∫ τ : ℝ, phiWitness δ τ : ℝ) : ℂ) = rayLaplaceWitness δ 0 := by
    rw [← laplaceWitness_eq_ray hne (by simp)]
    unfold laplaceWitness
    simp only [zero_mul, Complex.exp_zero, one_mul]
    exact (integral_ofReal (f := phiWitness δ)).symm
  -- Step 2: Subtract `(1 + γ_δ² - 2 γ_δ) * airyJ (airyZero 0) = 0`:
  let P : ℝ → ℂ := fun t => 1 / (2 * ((Real.pi : ℂ) * ((t : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))
  let E : ℝ → ℂ := fun t => Complex.exp ((-(airyZero 0 : ℝ) : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12)
  let fA : ℝ → ℂ := fun t => P t * E t *
    ((Complex.exp (-(δ : ℂ) * ((t : ℂ) * omegaRay)) + Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 2) +
      (((gammaWitness δ : ℂ) ^ 2 - 1) * (Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 1))) * omegaRay
  let fB1 : ℝ → ℂ := fun t => 2 * (gammaWitness δ : ℂ) * P t * (E t - 1) *
    (1 - Complex.exp (-((δ : ℂ) ^ 2) / ((t : ℂ) * omegaRay))) * omegaRay
  let fB2 : ℝ → ℂ := fun t => 2 * (gammaWitness δ : ℂ) * P t *
    (1 - Complex.exp (-((δ : ℂ) ^ 2) / ((t : ℂ) * omegaRay))) * omegaRay
  have hP_norm : ∀ t : ℝ, 0 < t → ‖P t‖ = (1 / (2 * Real.sqrt Real.pi)) * (Real.sqrt t)⁻¹ := by
    intro t ht0
    have hne_z : (t : ℂ) * omegaRay ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') omegaRay_ne_zero
    dsimp only [P]
    rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_pi_mul hne_z,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one,
      Real.sqrt_mul Real.pi_pos.le]
    ring
  have hE_re : ∀ t : ℝ, 0 < t →
      ((-(airyZero 0 : ℝ) : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12).re =
        -(airyZero 0) * t / 2 - t ^ 3 / 12 := by
    intro t _
    have h3 : ((t : ℂ) * omegaRay) ^ 3 = -(t : ℂ) ^ 3 := by rw [mul_pow, omegaRay_cube]; ring
    have ht3 : ((t : ℂ) ^ 3).re = t ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h3]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, neg_zero, zero_mul, sub_zero, omegaRay_re, Complex.div_ofNat_re, ht3]
    ring
  have hE_norm : ∀ t : ℝ, 0 < t → ‖E t‖ ≤ Real.exp ((|airyZero 0| / 2) * t - t ^ 3 / 12) := by
    intro t ht0
    dsimp only [E]; rw [Complex.norm_exp, hE_re t ht0]
    apply Real.exp_le_exp.mpr
    nlinarith [neg_le_abs (airyZero 0)]
  -- Bound `fA`:
  have hfA_bd : ∀ t : ℝ, 0 < t → ‖fA t‖ ≤
      δ ^ 2 * ((1 / (2 * Real.sqrt Real.pi)) * (t ^ 2 * (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12) +
        (2 + Cγ) * Cγ * (t ^ 1 * (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)))) := by
    intro t ht0
    have h1 : ‖Complex.exp (-(δ : ℂ) * ((t : ℂ) * omegaRay)) + Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 2‖ ≤
        (δ * t) ^ 2 * Real.exp (3 * (δ * t)) := by
      have h := norm_cosh_sub_one_le ((δ : ℂ) * ((t : ℂ) * omegaRay))
      have hnorm : ‖(δ : ℂ) * ((t : ℂ) * omegaRay)‖ = δ * t := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hδ0, abs_of_pos ht0, omegaRay_norm, mul_one]
      have hcomm : Complex.exp (-(δ : ℂ) * ((t : ℂ) * omegaRay)) + Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 2 =
          Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) + Complex.exp (-((δ : ℂ) * ((t : ℂ) * omegaRay))) - 2 := by
        rw [neg_mul]; ring
      rw [hcomm, ← hnorm]; exact h
    have h2 : ‖(((gammaWitness δ : ℂ) ^ 2 - 1) * (Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 1))‖ ≤
        ((2 + Cγ) * Cγ * δ) * (δ * t * Real.exp (δ * t)) := by
      rw [norm_mul]
      have hgsq : ‖(gammaWitness δ : ℂ) ^ 2 - 1‖ ≤ (2 + Cγ) * Cγ * δ := by
        have hfac : (gammaWitness δ : ℂ) ^ 2 - 1 = ((gammaWitness δ - 1 : ℝ) : ℂ) * ((gammaWitness δ + 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have hgm : |gammaWitness δ - 1| ≤ 2 + Cγ := by
          have h1 := abs_sub_le (gammaWitness δ) 0 1
          have h2 := hγ_bdd δ hδ0 hδ1
          simp only [sub_zero, zero_sub, abs_neg, abs_one] at h1
          linarith
        calc |gammaWitness δ - 1| * |gammaWitness δ + 1|
            ≤ (2 + Cγ) * (Cγ * δ) := mul_le_mul hgm (hCγ δ hδ0 hδ1) (abs_nonneg _) (by positivity)
          _ = (2 + Cγ) * Cγ * δ := by ring
      have he : ‖Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 1‖ ≤ δ * t * Real.exp (δ * t) := by
        have h := norm_cexp_sub_one_le ((δ : ℂ) * ((t : ℂ) * omegaRay))
        have hnorm : ‖(δ : ℂ) * ((t : ℂ) * omegaRay)‖ = δ * t := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hδ0, abs_of_pos ht0, omegaRay_norm, mul_one]
        rwa [hnorm] at h
      exact mul_le_mul hgsq he (norm_nonneg _) (by positivity)
    dsimp only [fA]
    rw [norm_mul, norm_mul, norm_mul, omegaRay_norm, mul_one, hP_norm t ht0]
    have htri := norm_add_le
      (Complex.exp (-(δ : ℂ) * ((t : ℂ) * omegaRay)) + Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 2)
      (((gammaWitness δ : ℂ) ^ 2 - 1) * (Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 1))
    have hexp1 : Real.exp ((|airyZero 0| / 2) * t - t ^ 3 / 12) * Real.exp (3 * (δ * t)) ≤
        Real.exp (A₀ * t - t ^ 3 / 12) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp only [A₀]; nlinarith
    have hexp2 : Real.exp ((|airyZero 0| / 2) * t - t ^ 3 / 12) * Real.exp (δ * t) ≤
        Real.exp (A₀ * t - t ^ 3 / 12) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp only [A₀]; nlinarith
    have hprod_le : ‖E t‖ * ‖(Complex.exp (-(δ : ℂ) * ((t : ℂ) * omegaRay)) + Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 2) +
        (((gammaWitness δ : ℂ) ^ 2 - 1) * (Complex.exp ((δ : ℂ) * ((t : ℂ) * omegaRay)) - 1))‖ ≤
        δ ^ 2 * (t ^ 2 * Real.exp (A₀ * t - t ^ 3 / 12) + (2 + Cγ) * Cγ * (t ^ 1 * Real.exp (A₀ * t - t ^ 3 / 12))) := by
      calc ‖E t‖ * ‖_‖
          ≤ Real.exp ((|airyZero 0| / 2) * t - t ^ 3 / 12) *
              ((δ * t) ^ 2 * Real.exp (3 * (δ * t)) + ((2 + Cγ) * Cγ * δ) * (δ * t * Real.exp (δ * t))) := by
            apply mul_le_mul (hE_norm t ht0) (by linarith) (norm_nonneg _) (Real.exp_pos _).le
        _ = δ ^ 2 * (t ^ 2 * (Real.exp ((|airyZero 0| / 2) * t - t ^ 3 / 12) * Real.exp (3 * (δ * t))) +
              (2 + Cγ) * Cγ * (t ^ 1 * (Real.exp ((|airyZero 0| / 2) * t - t ^ 3 / 12) * Real.exp (δ * t)))) := by ring
        _ ≤ δ ^ 2 * (t ^ 2 * Real.exp (A₀ * t - t ^ 3 / 12) +
              (2 + Cγ) * Cγ * (t ^ 1 * Real.exp (A₀ * t - t ^ 3 / 12))) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hexp1 (sq_nonneg t)
            · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 (by positivity)) (by positivity)
    calc 1 / (2 * Real.sqrt Real.pi) * (Real.sqrt t)⁻¹ * ‖E t‖ * ‖_‖
        = 1 / (2 * Real.sqrt Real.pi) * (Real.sqrt t)⁻¹ * (‖E t‖ * ‖_‖) := by ring
      _ ≤ 1 / (2 * Real.sqrt Real.pi) * (Real.sqrt t)⁻¹ *
            (δ ^ 2 * (t ^ 2 * Real.exp (A₀ * t - t ^ 3 / 12) +
              (2 + Cγ) * Cγ * (t ^ 1 * Real.exp (A₀ * t - t ^ 3 / 12)))) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = δ ^ 2 * ((1 / (2 * Real.sqrt Real.pi)) * (t ^ 2 * (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12) +
            (2 + Cγ) * Cγ * (t ^ 1 * (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)))) := by ring
  -- Bound `fB1`:
  have hfB1_bd : ∀ t : ℝ, 0 < t → ‖fB1 t‖ ≤ δ ^ 2 * boundB1 t := by
    intro t ht0
    have hre_z : 0 < ((t : ℂ) * omegaRay).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]; linarith
    have h1sub : ‖1 - Complex.exp (-((δ : ℂ) ^ 2) / ((t : ℂ) * omegaRay))‖ ≤ δ ^ 2 / t := by
      have hre_le : (-((δ : ℂ) ^ 2) / ((t : ℂ) * omegaRay)).re ≤ 0 := by
        simpa [Complex.ofReal_pow] using re_neg_div_nonpos hre_z (δ ^ 2) (sq_nonneg δ)
      have h := norm_one_sub_cexp_le_of_re_nonpos hre_le
      rwa [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one] at h
    dsimp only [fB1]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_real, Real.norm_eq_abs, omegaRay_norm, mul_one, hP_norm t ht0]
    have hγ := hγ_bdd δ hδ0 hδ1
    by_cases ht1 : t ≤ 1
    · simp only [boundB1, ht1, ↓reduceIte]
      have hEsub : ‖E t - 1‖ ≤ K_E * t := by
        have h := norm_cexp_sub_one_le ((-(airyZero 0 : ℝ) : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12)
        have harg_le : ‖(-(airyZero 0 : ℝ) : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12‖ ≤
            (|airyZero 0| + 1 / 12) * t := by
          calc ‖(-(airyZero 0 : ℝ) : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12‖
              ≤ ‖(-(airyZero 0 : ℝ) : ℂ) * ((t : ℂ) * omegaRay)‖ + ‖((t : ℂ) * omegaRay) ^ 3 / 12‖ := norm_add_le _ _
            _ = |airyZero 0| * t + t ^ 3 / 12 := by
                rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one, norm_div, norm_pow, norm_mul,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, omegaRay_norm, mul_one,
                  show ‖(12 : ℂ)‖ = 12 by norm_num]
            _ ≤ (|airyZero 0| + 1 / 12) * t := by nlinarith [sq_nonneg t]
        have harg_le1 : ‖(-(airyZero 0 : ℝ) : ℂ) * ((t : ℂ) * omegaRay) + ((t : ℂ) * omegaRay) ^ 3 / 12‖ ≤
            |airyZero 0| + 1 / 12 := by nlinarith [abs_nonneg (airyZero 0)]
        calc ‖E t - 1‖
            ≤ ((|airyZero 0| + 1 / 12) * t) * Real.exp (|airyZero 0| + 1 / 12) :=
              h.trans (mul_le_mul harg_le (Real.exp_le_exp.mpr harg_le1) (Real.exp_pos _).le (by positivity))
          _ = K_E * t := by dsimp only [K_E]; ring
      have hpow : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg ht0.le]
      calc 2 * |gammaWitness δ| * (1 / (2 * Real.sqrt Real.pi) * (Real.sqrt t)⁻¹) * ‖E t - 1‖ *
            ‖1 - Complex.exp (-((δ : ℂ) ^ 2) / ((t : ℂ) * omegaRay))‖
          ≤ 2 * (1 + Cγ) * (1 / (2 * Real.sqrt Real.pi) * (Real.sqrt t)⁻¹) * (K_E * t) * (δ ^ 2 / t) := by
            apply mul_le_mul _ h1sub (norm_nonneg _) (by positivity)
            apply mul_le_mul _ hEsub (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ (by norm_num)) (by positivity)
        _ = δ ^ 2 * ((1 / Real.sqrt Real.pi) * (1 + Cγ) * K_E * (Real.sqrt t)⁻¹) := by
            field_simp [ht0.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
        _ = δ ^ 2 * ((1 / Real.sqrt Real.pi) * (1 + Cγ) * K_E * t ^ (-(1 / 2 : ℝ))) := by
            rw [hpow]
    · simp only [boundB1, ht1, ↓reduceIte]
      have ht1' : 1 < t := lt_of_not_ge ht1
      have hEsub : ‖E t - 1‖ ≤ Real.exp (A₀ * t - t ^ 3 / 12) + 1 := by
        have h1 : ‖E t - 1‖ ≤ ‖E t‖ + 1 := by simpa [norm_one] using norm_sub_le (E t) 1
        have h2 : Real.exp ((|airyZero 0| / 2) * t - t ^ 3 / 12) ≤ Real.exp (A₀ * t - t ^ 3 / 12) :=
          Real.exp_le_exp.mpr (by dsimp only [A₀]; linarith)
        linarith [hE_norm t ht0]
      have hpow : (Real.sqrt t)⁻¹ * (1 / t) = t ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le,
          show (1 : ℝ) / t = t ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add ht0]
        congr 1; norm_num
      have hinv_le : (1 : ℝ) / t ≤ 1 := by rw [div_le_one ht0]; exact ht1'.le
      calc 2 * |gammaWitness δ| * (1 / (2 * Real.sqrt Real.pi) * (Real.sqrt t)⁻¹) * ‖E t - 1‖ *
            ‖1 - Complex.exp (-((δ : ℂ) ^ 2) / ((t : ℂ) * omegaRay))‖
          ≤ 2 * (1 + Cγ) * (1 / (2 * Real.sqrt Real.pi) * (Real.sqrt t)⁻¹) *
              (Real.exp (A₀ * t - t ^ 3 / 12) + 1) * (δ ^ 2 / t) := by
            apply mul_le_mul _ h1sub (norm_nonneg _) (by positivity)
            apply mul_le_mul _ hEsub (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ (by norm_num)) (by positivity)
        _ = δ ^ 2 * ((1 / Real.sqrt Real.pi) * (1 + Cγ) *
              ((1 / t) * ((Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)) + (Real.sqrt t)⁻¹ * (1 / t))) := by
            field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', ht0.ne']
        _ ≤ δ ^ 2 * ((1 / Real.sqrt Real.pi) * (1 + Cγ) *
              (1 * ((Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)) + t ^ (-(3 / 2 : ℝ)))) := by
            rw [hpow]
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            gcongr
        _ = δ ^ 2 * ((1 / Real.sqrt Real.pi) * (1 + Cγ) *
              ((Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12) + t ^ (-(3 / 2 : ℝ)))) := by ring
  -- Evaluate `∫ t in Ioi 0, fB2 t = 2 * γ_δ * δ` by scaling `t = δ² * u` + `integral_rot_one_sub_exp_inv`:
  have hfB2_eval : ∫ t in Ioi (0 : ℝ), fB2 t = 2 * (gammaWitness δ : ℂ) * (δ : ℂ) := by
    have hcov := integral_image_eq_integral_abs_deriv_smul (f := fun u : ℝ => δ ^ 2 * u)
      (f' := fun _ => δ ^ 2) (s := Ioi (0 : ℝ)) (g := fB2) measurableSet_Ioi
      (fun u _ => by simpa using ((hasDerivAt_id u).const_mul (δ ^ 2)).hasDerivWithinAt)
      (fun x _ y _ hxy => mul_left_cancel₀ (pow_ne_zero 2 hδ0.ne') hxy)
    have himg : (fun u : ℝ => δ ^ 2 * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨u, hu, rfl⟩; positivity
      · intro ht; exact ⟨t / δ ^ 2, by positivity, mul_div_cancel₀ t (pow_ne_zero 2 hδ0.ne')⟩
    rw [himg] at hcov
    rw [hcov]
    have hcongr : ∫ u in Ioi (0 : ℝ), |δ ^ 2| • fB2 (δ ^ 2 * u) =
        (2 * (gammaWitness δ : ℂ) * (δ : ℂ)) *
          ∫ u in Ioi (0 : ℝ),
            (1 / (2 * ((Real.pi : ℂ) * ((u : ℂ) * omegaRay)) ^ (1 / 2 : ℂ))) *
              (1 - Complex.exp (-1 / ((u : ℂ) * omegaRay))) * omegaRay := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := hu
      rw [abs_of_pos (sq_pos_of_pos hδ0), Complex.real_smul]
      dsimp only [fB2, P]
      have hcp_scale : ((Real.pi : ℂ) * (((δ ^ 2 * u : ℝ) : ℂ) * omegaRay)) ^ (1 / 2 : ℂ) =
          (δ : ℂ) * ((Real.pi : ℂ) * ((u : ℂ) * omegaRay)) ^ (1 / 2 : ℂ) := by
        rw [cpow_half_pi_mul_ray (mul_pos (sq_pos_of_pos hδ0) hu0), cpow_half_pi_mul_ray hu0,
          Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0.le]
        push_cast; ring
      have hdiv_scale : -((δ : ℂ) ^ 2) / (((δ ^ 2 * u : ℝ) : ℂ) * omegaRay) = -1 / ((u : ℂ) * omegaRay) := by
        push_cast
        have hδne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
        have hune : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
        field_simp [hδne, hune, omegaRay_ne_zero]
      rw [hcp_scale, hdiv_scale]
      have hδne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
      have hcpne : ((Real.pi : ℂ) * ((u : ℂ) * omegaRay)) ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne') omegaRay_ne_zero))]
        exact Complex.exp_ne_zero _
      push_cast; field_simp [hδne, hcpne]
    rw [hcongr, integral_rot_one_sub_exp_inv, mul_one]
  -- Integrability of `fA`, `fB1`, `fB2`, and `airyJ` integrand:
  have hfA_int : IntegrableOn fA (Ioi 0) volume := by
    have hm : Measurable fA := by unfold fA P E; fun_prop
    have hdom := ((hI2_int.add (hI1_int.const_mul ((2 + Cγ) * Cγ))).const_mul (1 / (2 * Real.sqrt Real.pi))).const_mul (δ ^ 2)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hfA_bd t ht
  have hfB1_int : IntegrableOn fB1 (Ioi 0) volume := by
    have hm : Measurable fB1 := by unfold fB1 P E; fun_prop
    refine (hboundB1_int.const_mul (δ ^ 2)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hfB1_bd t ht
  have hJ_int : IntegrableOn (fun t : ℝ => P t * E t * omegaRay) (Ioi 0) volume := by
    have hm : Measurable (fun t : ℝ => P t * E t * omegaRay) := by unfold P E; fun_prop
    refine (hI0_int.const_mul (1 / (2 * Real.sqrt Real.pi))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [norm_mul, norm_mul, omegaRay_norm, mul_one, hP_norm t ht0]
    have hexp : Real.exp ((|airyZero 0| / 2) * t - t ^ 3 / 12) ≤ Real.exp (A₀ * t - t ^ 3 / 12) :=
      Real.exp_le_exp.mpr (by dsimp only [A₀]; linarith)
    calc 1 / (2 * Real.sqrt Real.pi) * (Real.sqrt t)⁻¹ * ‖E t‖
        ≤ 1 / (2 * Real.sqrt Real.pi) * (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12) :=
          mul_le_mul_of_nonneg_left ((hE_norm t ht0).trans hexp) (by positivity)
      _ = 1 / (2 * Real.sqrt Real.pi) * ((Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)) := by ring
  have hpoint_eq : ∀ t : ℝ,
      laplaceWitnessDeriv δ (0 + (t : ℂ) * omegaRay) * omegaRay -
        ((1 + (gammaWitness δ : ℂ) ^ 2 - 2 * (gammaWitness δ : ℂ)) * (P t * E t * omegaRay)) =
      fA t + fB1 t + fB2 t := by
    intro t
    unfold laplaceWitnessDeriv
    dsimp only [fA, fB1, fB2, P, E]
    simp only [zero_add]
    ring
  have hfB2_int : IntegrableOn fB2 (Ioi 0) volume := by
    have h1 := integrableOn_laplaceWitnessDeriv_ray δ (w := 0) (by simp)
    have h2 := hJ_int.const_mul (1 + (gammaWitness δ : ℂ) ^ 2 - 2 * (gammaWitness δ : ℂ))
    have hdiff := (h1.sub h2).sub (hfA_int.add hfB1_int)
    refine hdiff.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply, Pi.add_apply]
    linear_combination hpoint_eq t
  -- Combine integrals: `rayLaplaceWitness δ 0 = -(∫ fA + ∫ fB1 + ∫ fB2) = -∫ fA - ∫ fB1 - 2 γ_δ δ`!
  have hray_decomp : rayLaplaceWitness δ 0 =
      -(∫ t in Ioi (0 : ℝ), fA t) - (∫ t in Ioi (0 : ℝ), fB1 t) - 2 * (gammaWitness δ : ℂ) * (δ : ℂ) := by
    unfold rayLaplaceWitness
    have hJ0 : ∫ t in Ioi (0 : ℝ), P t * E t * omegaRay = 0 := by
      simpa [P, E, airyJ] using airyJ_airyZero_zero
    have hsub : ∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv δ (0 + (t : ℂ) * omegaRay) * omegaRay =
        ∫ t in Ioi (0 : ℝ), (fA t + fB1 t + fB2 t) := by
      have h1 : ∫ t in Ioi (0 : ℝ), (laplaceWitnessDeriv δ (0 + (t : ℂ) * omegaRay) * omegaRay -
          ((1 + (gammaWitness δ : ℂ) ^ 2 - 2 * (gammaWitness δ : ℂ)) * (P t * E t * omegaRay))) =
          ∫ t in Ioi (0 : ℝ), (fA t + fB1 t + fB2 t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => hpoint_eq t
      rw [integral_sub (integrableOn_laplaceWitnessDeriv_ray δ (w := 0) (by simp))
        (hJ_int.const_mul _), integral_const_mul, hJ0, mul_zero, sub_zero] at h1
      exact h1
    have hsum_int : ∫ t in Ioi (0 : ℝ), (fA t + fB1 t + fB2 t) =
        (∫ t in Ioi (0 : ℝ), fA t) + (∫ t in Ioi (0 : ℝ), fB1 t) + (∫ t in Ioi (0 : ℝ), fB2 t) := by
      have h1 : ∫ t in Ioi (0 : ℝ), ((fA t + fB1 t) + fB2 t) =
          (∫ t in Ioi (0 : ℝ), (fA t + fB1 t)) + (∫ t in Ioi (0 : ℝ), fB2 t) :=
        integral_add (hfA_int.add hfB1_int) hfB2_int
      rw [h1, integral_add hfA_int hfB1_int]
    rw [hsub, hsum_int, hfB2_eval]
    ring
  -- Bound `|(∫ Φ_δ) - 2 δ|`:
  have hnorm_diff : ‖(((∫ τ : ℝ, phiWitness δ τ) - 2 * δ : ℝ) : ℂ)‖ ≤ C_tot * δ ^ 2 := by
    have heq : (((∫ τ : ℝ, phiWitness δ τ) - 2 * δ : ℝ) : ℂ) =
        -(∫ t in Ioi (0 : ℝ), fA t) - (∫ t in Ioi (0 : ℝ), fB1 t) -
          2 * ((gammaWitness δ + 1 : ℝ) : ℂ) * (δ : ℂ) := by
      push_cast; rw [hH0_eq, hray_decomp]; ring
    rw [heq]
    have h1 : ‖∫ t in Ioi (0 : ℝ), fA t‖ ≤ δ ^ 2 * ((1 / (2 * Real.sqrt Real.pi)) * (I2 + (2 + Cγ) * Cγ * I1)) := by
      calc ‖∫ t in Ioi (0 : ℝ), fA t‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖fA t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ), δ ^ 2 * ((1 / (2 * Real.sqrt Real.pi)) *
              (t ^ 2 * (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12) +
                (2 + Cγ) * Cγ * (t ^ 1 * (Real.sqrt t)⁻¹ * Real.exp (A₀ * t - t ^ 3 / 12)))) := by
            refine setIntegral_mono_on hfA_int.norm
              (((hI2_int.add (hI1_int.const_mul _)).const_mul _).const_mul _) measurableSet_Ioi fun t ht => hfA_bd t ht
        _ = δ ^ 2 * ((1 / (2 * Real.sqrt Real.pi)) * (I2 + (2 + Cγ) * Cγ * I1)) := by
            rw [integral_const_mul, integral_const_mul, integral_add hI2_int (hI1_int.const_mul _), integral_const_mul]
    have h2 : ‖∫ t in Ioi (0 : ℝ), fB1 t‖ ≤ δ ^ 2 * IB1 := by
      calc ‖∫ t in Ioi (0 : ℝ), fB1 t‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖fB1 t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ), δ ^ 2 * boundB1 t :=
            setIntegral_mono_on hfB1_int.norm (hboundB1_int.const_mul _) measurableSet_Ioi fun t ht => hfB1_bd t ht
        _ = δ ^ 2 * IB1 := integral_const_mul _ _
    have h3 : ‖2 * ((gammaWitness δ + 1 : ℝ) : ℂ) * (δ : ℂ)‖ ≤ 2 * Cγ * δ ^ 2 := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ0]
      have := hCγ δ hδ0 hδ1
      nlinarith
    have htri1 := norm_sub_le (-(∫ t in Ioi (0 : ℝ), fA t) - (∫ t in Ioi (0 : ℝ), fB1 t))
      (2 * ((gammaWitness δ + 1 : ℝ) : ℂ) * (δ : ℂ))
    have htri2 := norm_sub_le (-(∫ t in Ioi (0 : ℝ), fA t)) (∫ t in Ioi (0 : ℝ), fB1 t)
    rw [norm_neg] at htri2
    dsimp only [C_tot]
    nlinarith [sq_nonneg δ]
  rwa [Complex.norm_real, Real.norm_eq_abs] at hnorm_diff

lemma laplaceWitness_conj (δ : ℝ) (w : ℂ) :
    laplaceWitness δ (starRingEnd ℂ w) = starRingEnd ℂ (laplaceWitness δ w) := by
  unfold laplaceWitness
  rw [← integral_conj]
  congr 1; ext τ
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

lemma norm_laplaceWitness_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < airyZero 0 - airyZero 1) :
    ∃ C > 0, ∀ w : ℂ, 0 ≤ w.re →
      ‖laplaceWitness δ w‖ ≤ C * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) := by
  have hne : Ai (airyZero 0 - δ) ≠ 0 := Ai_airyZero_sub_ne_zero hδ0 hδ1
  let M : ℝ := 1 + gammaWitness δ ^ 2 + 2 * |gammaWitness δ|
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  -- Constant for Region 1 (`1 ≤ w.re`, `0 ≤ w.im`):
  let C1 : ℝ := M / (2 * Real.sqrt Real.pi) * (∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * t ^ 2))
  -- Constant for Region 2 (`0 ≤ w.re ≤ 1`, `1 ≤ w.im`):
  let A2 : ℝ := (|airyZero 0| + δ) / 2
  let C2 : ℝ := M / (2 * Real.sqrt Real.pi) * (∫ t in Ioi (0 : ℝ), Real.exp (A2 * t - t ^ 3 / 12))
  -- Constant for Region 3 (`0 ≤ w.re ≤ 1`, `0 ≤ w.im ≤ 1`):
  let C3 : ℝ := Real.exp (1 / 4) * (∫ τ : ℝ, (1 + Real.exp τ) * |phiWitness δ τ|)
  have hI1_int : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * t ^ 2)) (Ioi 0) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).integrableOn
  have hI2_int : IntegrableOn (fun t : ℝ => Real.exp (A2 * t - t ^ 3 / 12)) (Ioi 0) volume := by
    have hbase := integrableOn_pow_mul_inv_sqrt_exp_cube 0 (A2 + 1)
    refine hbase.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hrt : Real.sqrt t ≤ Real.exp t := by
      have h1 : Real.sqrt t ≤ 1 + t := by
        have : t ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg t]
        exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by linarith)])
      linarith [Real.add_one_le_exp t]
    have hinv : (1 : ℝ) ≤ (Real.sqrt t)⁻¹ * Real.exp t := by
      rw [← div_eq_inv_mul, one_le_div (Real.sqrt_pos.mpr ht0)]; exact hrt
    have h1 : Real.exp (A2 * t - t ^ 3 / 12) ≤
        ((Real.sqrt t)⁻¹ * Real.exp t) * Real.exp (A2 * t - t ^ 3 / 12) := by
      nlinarith [Real.exp_pos (A2 * t - t ^ 3 / 12)]
    simpa [pow_zero, one_mul, mul_assoc, ← Real.exp_add, show t + (A2 * t - t ^ 3 / 12) = (A2 + 1) * t - t ^ 3 / 12 by ring] using h1
  have hI3_int : Integrable (fun τ : ℝ => (1 + Real.exp τ) * |phiWitness δ τ|) volume := by
    have h0 := integrable_exp_mul_abs_phiWitness hne (le_refl 0)
    simp only [zero_mul, Real.exp_zero, one_mul] at h0
    have h1 := integrable_exp_mul_abs_phiWitness hne zero_le_one
    simp only [one_mul] at h1
    exact (h0.add h1).congr (Filter.Eventually.of_forall fun τ => by dsimp only [Pi.add_apply]; ring)
  let C : ℝ := max (max C1 C2) (max C3 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  -- First prove the bound for `0 ≤ w.re` and `0 ≤ w.im`:
  have hupper : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im →
      ‖laplaceWitness δ w‖ ≤ C * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) := by
    intro w hwu hwv
    by_cases hu1 : 1 ≤ w.re
    · -- Region 1: `u ≥ 1, v ≥ 0` via vertical ray!
      rw [laplaceWitness_eq_vertical_ray hne (by linarith) hwv, norm_neg]
      calc ‖∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv δ (w + (t : ℂ) * Complex.I) * Complex.I‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖laplaceWitnessDeriv δ (w + (t : ℂ) * Complex.I) * Complex.I‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ),
              (M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12)) *
                Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
            have hmeas : Measurable (fun t : ℝ => ‖laplaceWitnessDeriv δ (w + (t : ℂ) * Complex.I) * Complex.I‖) := by
              unfold laplaceWitnessDeriv; fun_prop
            have hint_lhs : IntegrableOn (fun t : ℝ => ‖laplaceWitnessDeriv δ (w + (t : ℂ) * Complex.I) * Complex.I‖) (Ioi 0) volume := by
              refine (hI1_int.const_mul (M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12))).mono'
                hmeas.aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_I, mul_one]
              have hre : 0 < (w + (t : ℂ) * Complex.I).re := by simp; linarith
              have hbd := norm_laplaceWitnessDeriv_le δ hre
              have hnorm_ge : 1 ≤ ‖w + (t : ℂ) * Complex.I‖ := by
                have := Complex.re_le_norm (w + (t : ℂ) * Complex.I); simp at this; linarith
              have hdiv : M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * Complex.I‖)) ≤ M / (2 * Real.sqrt Real.pi) := by
                apply div_le_div_of_nonneg_left hM_pos.le (by positivity)
                have : Real.pi * 1 ≤ Real.pi * ‖w + (t : ℂ) * Complex.I‖ := mul_le_mul_of_nonneg_left hnorm_ge Real.pi_pos.le
                simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt this) (by norm_num : (0 : ℝ) ≤ 2)
              have hexp : (|airyZero 0| + |δ|) * (w + (t : ℂ) * Complex.I).re +
                  ((w + (t : ℂ) * Complex.I) ^ 3).re / 12 ≤
                  (|airyZero 0| + δ) * w.re + (w ^ 3).re / 12 + (-(1 / 4 : ℝ) * t ^ 2) := by
                rw [cube_re_add_vertical, abs_of_pos hδ0]
                have hre_eq : (w + (t : ℂ) * Complex.I).re = w.re := by simp
                rw [hre_eq]
                nlinarith [mul_nonneg hwv (show (0 : ℝ) < t from ht).le, sq_nonneg t]
              calc ‖laplaceWitnessDeriv δ (w + (t : ℂ) * Complex.I)‖
                  ≤ M / (2 * Real.sqrt Real.pi) *
                      Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12 + (-(1 / 4 : ℝ) * t ^ 2)) :=
                    hbd.trans (mul_le_mul hdiv (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity))
                _ = (M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12)) *
                      Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by rw [Real.exp_add]; ring
            refine setIntegral_mono_on hint_lhs (hI1_int.const_mul _) measurableSet_Ioi fun t ht => ?_
            rw [norm_mul, Complex.norm_I, mul_one]
            have hre : 0 < (w + (t : ℂ) * Complex.I).re := by simp; linarith
            have hbd := norm_laplaceWitnessDeriv_le δ hre
            have hnorm_ge : 1 ≤ ‖w + (t : ℂ) * Complex.I‖ := by
              have := Complex.re_le_norm (w + (t : ℂ) * Complex.I); simp at this; linarith
            have hdiv : M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * Complex.I‖)) ≤ M / (2 * Real.sqrt Real.pi) := by
              apply div_le_div_of_nonneg_left hM_pos.le (by positivity)
              have : Real.pi * 1 ≤ Real.pi * ‖w + (t : ℂ) * Complex.I‖ := mul_le_mul_of_nonneg_left hnorm_ge Real.pi_pos.le
              simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt this) (by norm_num : (0 : ℝ) ≤ 2)
            have hexp : (|airyZero 0| + |δ|) * (w + (t : ℂ) * Complex.I).re +
                ((w + (t : ℂ) * Complex.I) ^ 3).re / 12 ≤
                (|airyZero 0| + δ) * w.re + (w ^ 3).re / 12 + (-(1 / 4 : ℝ) * t ^ 2) := by
              rw [cube_re_add_vertical, abs_of_pos hδ0]
              have hre_eq : (w + (t : ℂ) * Complex.I).re = w.re := by simp
              rw [hre_eq]
              nlinarith [mul_nonneg hwv (show (0 : ℝ) < t from ht).le, sq_nonneg t]
            calc ‖laplaceWitnessDeriv δ (w + (t : ℂ) * Complex.I)‖
                ≤ M / (2 * Real.sqrt Real.pi) *
                    Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12 + (-(1 / 4 : ℝ) * t ^ 2)) :=
                  hbd.trans (mul_le_mul hdiv (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity))
              _ = (M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12)) *
                    Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by rw [Real.exp_add]; ring
        _ = C1 * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) := by
            rw [integral_const_mul]; dsimp only [C1]; ring
        _ ≤ C * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) :=
            mul_le_mul_of_nonneg_right ((le_max_left C1 C2).trans (le_max_left _ _)) (Real.exp_pos _).le
    · push Not at hu1
      by_cases hv1 : 1 ≤ w.im
      · -- Region 2: `0 ≤ u < 1, v ≥ 1` via `omegaRay`!
        rw [laplaceWitness_eq_ray hne hwu]
        unfold rayLaplaceWitness
        rw [norm_neg]
        calc ‖∫ t in Ioi (0 : ℝ), laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay) * omegaRay‖
            ≤ ∫ t in Ioi (0 : ℝ), ‖laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay) * omegaRay‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t in Ioi (0 : ℝ),
                (M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12)) *
                  Real.exp (A2 * t - t ^ 3 / 12) := by
              refine setIntegral_mono_on (integrableOn_laplaceWitnessDeriv_ray δ hwu).norm
                (hI2_int.const_mul _) measurableSet_Ioi fun t ht => ?_
              have ht0 : 0 < t := ht
              rw [norm_mul, omegaRay_norm, mul_one]
              have hre : 0 < (w + (t : ℂ) * omegaRay).re := by
                rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]
                linarith
              have hbd := norm_laplaceWitnessDeriv_le δ hre
              have hnorm_ge : 1 ≤ ‖w + (t : ℂ) * omegaRay‖ := by
                have h1 := Complex.im_le_norm (w + (t : ℂ) * omegaRay)
                rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, omegaRay_im] at h1
                nlinarith [Real.sqrt_nonneg 3]
              have hdiv : M / (2 * Real.sqrt (Real.pi * ‖w + (t : ℂ) * omegaRay‖)) ≤ M / (2 * Real.sqrt Real.pi) := by
                apply div_le_div_of_nonneg_left hM_pos.le (by positivity)
                have : Real.pi * 1 ≤ Real.pi * ‖w + (t : ℂ) * omegaRay‖ := mul_le_mul_of_nonneg_left hnorm_ge Real.pi_pos.le
                simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt this) (by norm_num : (0 : ℝ) ≤ 2)
              have hcube_le : ((w + (t : ℂ) * omegaRay) ^ 3).re ≤ (w ^ 3).re - t ^ 3 := by
                rw [cube_re_add_ray]
                have h2re : (w ^ 2 * omegaRay).re ≤ 0 := by
                  have : (w ^ 2 * omegaRay).re = (w.re ^ 2 - w.im ^ 2) / 2 - Real.sqrt 3 * w.re * w.im := by
                    have hsq : w ^ 2 = w * w := sq w
                    rw [hsq]; simp [Complex.mul_re, Complex.mul_im, omegaRay_re, omegaRay_im]; ring
                  rw [this]
                  have hprod : 0 ≤ Real.sqrt 3 * w.re * w.im := by positivity
                  nlinarith
                have h1re : (w * omegaRay ^ 2).re ≤ 0 := by
                  have : (w * omegaRay ^ 2).re = -w.re / 2 - Real.sqrt 3 / 2 * w.im := by
                    rw [omegaRay_sq, Complex.mul_re]; ring
                  rw [this]; nlinarith [Real.sqrt_nonneg 3]
                nlinarith [sq_nonneg t]
              have hexp : (|airyZero 0| + |δ|) * (w + (t : ℂ) * omegaRay).re +
                  ((w + (t : ℂ) * omegaRay) ^ 3).re / 12 ≤
                  (|airyZero 0| + δ) * w.re + (w ^ 3).re / 12 + (A2 * t - t ^ 3 / 12) := by
                rw [abs_of_pos hδ0]
                have hre_eq : (w + (t : ℂ) * omegaRay).re = w.re + t / 2 := by
                  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omegaRay_re]; ring
                rw [hre_eq]; dsimp only [A2]; linarith
              calc ‖laplaceWitnessDeriv δ (w + (t : ℂ) * omegaRay)‖
                  ≤ M / (2 * Real.sqrt Real.pi) *
                      Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12 + (A2 * t - t ^ 3 / 12)) :=
                    hbd.trans (mul_le_mul hdiv (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity))
                _ = (M / (2 * Real.sqrt Real.pi) * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12)) *
                      Real.exp (A2 * t - t ^ 3 / 12) := by rw [Real.exp_add]; ring
          _ = C2 * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) := by
              rw [integral_const_mul]; dsimp only [C2]; ring
          _ ≤ C * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) :=
              mul_le_mul_of_nonneg_right ((le_max_right C1 C2).trans (le_max_left _ _)) (Real.exp_pos _).le
      · -- Region 3: `0 ≤ u < 1, 0 ≤ v < 1`:
        push Not at hv1
        have hH_le : ‖laplaceWitness δ w‖ ≤ ∫ τ : ℝ, (1 + Real.exp τ) * |phiWitness δ τ| := by
          unfold laplaceWitness
          calc ‖∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (phiWitness δ τ : ℂ)‖
              ≤ ∫ τ : ℝ, ‖Complex.exp (w * (τ : ℂ)) * (phiWitness δ τ : ℂ)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ τ : ℝ, (1 + Real.exp τ) * |phiWitness δ τ| := by
                refine integral_mono (integrable_cexp_mul_phiWitness hne hwu).norm hI3_int fun τ => ?_
                rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
                have hre : (w * (τ : ℂ)).re = w.re * τ := by simp
                rw [hre]
                apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                by_cases hτ : 0 ≤ τ
                · have : Real.exp (w.re * τ) ≤ Real.exp τ :=
                    Real.exp_le_exp.mpr (by nlinarith)
                  linarith
                · have : Real.exp (w.re * τ) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hwu (le_of_not_ge hτ))
                  linarith [Real.exp_pos τ]
        have hexp_ge : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) := by
          apply Real.exp_le_exp.mpr
          have hcb : (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
            have : w ^ 3 = w * w * w := by ring
            rw [this]; simp [Complex.mul_re, Complex.mul_im]; ring
          rw [hcb]
          have h1 : w.re * w.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.im]
          nlinarith [pow_nonneg hwu 3, abs_nonneg (airyZero 0)]
        have h1 : ‖laplaceWitness δ w‖ ≤ C3 * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) := by
          calc ‖laplaceWitness δ w‖
              ≤ (∫ τ : ℝ, (1 + Real.exp τ) * |phiWitness δ τ|) * (Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ))) := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; exact hH_le
            _ = C3 * Real.exp (-(1 / 4 : ℝ)) := by dsimp only [C3]; ring
            _ ≤ C3 * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) :=
                mul_le_mul_of_nonneg_left hexp_ge (by
                  dsimp only [C3]
                  exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun τ => by positivity))
        exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left C3 1).trans (le_max_right _ _)) (Real.exp_pos _).le)
  -- Extend to `w.im < 0` by conjugate symmetry!
  refine ⟨C, hC_pos, fun w hwu => ?_⟩
  by_cases hwv : 0 ≤ w.im
  · exact hupper w hwu hwv
  · push Not at hwv
    have hconj_re : (starRingEnd ℂ w).re = w.re := Complex.conj_re w
    have hconj_im : 0 ≤ (starRingEnd ℂ w).im := by rw [Complex.conj_im]; linarith
    have hconj_cube : ((starRingEnd ℂ w) ^ 3).re = (w ^ 3).re := by
      rw [← map_pow, Complex.conj_re]
    have h := hupper (starRingEnd ℂ w) (by linarith) hconj_im
    rw [laplaceWitness_conj, Complex.norm_conj, hconj_re, hconj_cube] at h
    exact h

/-- **Theorem 1, Part II (Sharpness of the 1-D Airy Sign-Uncertainty Theorem).**
For every sufficiently small `δ > 0`, the explicit entire function `Φ_δ = phiWitness δ` lies in
`L¹(ℝ)`, satisfies `Φ_δ(τ) ≤ 0` for `τ ≤ 0`, `Φ_δ(τ) ≥ 0` for `τ > 0`, `∫ Φ_δ = 2 δ + O(δ²) > 0`,
and its bilateral Laplace transform `H_δ(w) = ∫ e^{w τ} Φ_δ(τ) dτ` satisfies
`‖H_δ(w)‖ ≤ C_δ exp((|a₁| + δ) Re w + Re(w³) / 12)` for all `Re w ≥ 0`. -/
theorem airy_sign_uncertainty_sharpness :
    ∃ δ_max > 0, ∃ C₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ_max →
      Differentiable ℂ (phiWitnessC δ) ∧
      Integrable (phiWitness δ) volume ∧
      (∀ τ ≤ 0, phiWitness δ τ ≤ 0) ∧
      (∀ τ > 0, 0 ≤ phiWitness δ τ) ∧
      |(∫ τ : ℝ, phiWitness δ τ) - 2 * δ| ≤ C₀ * δ ^ 2 ∧
      0 < ∫ τ : ℝ, phiWitness δ τ ∧
      ∃ C > 0, ∀ w : ℂ, 0 ≤ w.re →
        ‖laplaceWitness δ w‖ ≤ C * Real.exp ((|airyZero 0| + δ) * w.re + (w ^ 3).re / 12) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := laplaceWitness_zero_asymptotic
  let δ_max : ℝ := min (min 1 ((airyZero 0 - airyZero 1) / 2)) (1 / C₀)
  have hδ_max_pos : 0 < δ_max := by
    dsimp only [δ_max]
    exact lt_min (lt_min zero_lt_one (by linarith [airyZero_strictAnti (show 0 < 1 by norm_num)])) (by positivity)
  refine ⟨δ_max, hδ_max_pos, C₀, hC₀_pos, fun δ hδ0 hδ1 => ?_⟩
  have hδ_le : δ ≤ min 1 ((airyZero 0 - airyZero 1) / 2) := hδ1.trans (min_le_left _ _)
  have hδ_lt : δ < airyZero 0 - airyZero 1 :=
    lt_of_le_of_lt (hδ_le.trans (min_le_right _ _))
      (by linarith [airyZero_strictAnti (show 0 < 1 by norm_num)])
  have hne : Ai (airyZero 0 - δ) ≠ 0 := Ai_airyZero_sub_ne_zero hδ0 hδ_lt
  have hasymp := hC₀ δ hδ0 hδ_le
  have hpos_int : 0 < ∫ τ : ℝ, phiWitness δ τ := by
    have hle1 : C₀ * δ ≤ 1 := by
      have h1 : δ ≤ 1 / C₀ := hδ1.trans (min_le_right _ _)
      have := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
      rwa [mul_one_div_cancel hC₀_pos.ne'] at this
    have h2 := (abs_le.mp hasymp).1
    nlinarith
  exact ⟨differentiable_phiWitnessC hne, integrable_phiWitness hne,
    fun _ hτ => phiWitness_nonpos hτ, fun _ hτ => phiWitness_nonneg hτ,
    hasymp, hpos_int, norm_laplaceWitness_le hδ0 hδ_lt⟩

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
