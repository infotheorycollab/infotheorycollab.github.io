import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Laplace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation

open Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

private noncomputable def tiltWeight (b c θ : ℝ) : Fin 3 → ℝ :=
  ![1 - b, (b - c) * Real.exp (-θ), (48 * c) * Real.exp (-2 * θ) / (49 - Real.exp (-θ))]

private noncomputable def tiltMean (θ : ℝ) : Fin 3 → ℝ :=
  ![0, 1, 2 + Real.exp (-θ) / (49 - Real.exp (-θ))]

private noncomputable def tiltVariance (θ : ℝ) : Fin 3 → ℝ :=
  ![0, 0, 49 * Real.exp (-θ) / (49 - Real.exp (-θ)) ^ 2]

private theorem tiltWeight_sum (b c θ : ℝ) : ∑ i, tiltWeight b c θ i = orderTwoLaplace b c θ := by
  simp [Fin.sum_univ_three, tiltWeight, orderTwoLaplace]

private theorem tiltWeight_deriv (b c θ : ℝ) (h : Real.exp (-θ) < 49) (i : Fin 3) :
    HasDerivAt (fun u => tiltWeight b c u i) (-tiltWeight b c θ i * tiltMean θ i) θ := by
  have hex : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-θ)) θ := by
    simpa using ((hasDerivAt_id θ).neg.exp)
  have hden := (hasDerivAt_const θ (49 : ℝ)).sub hex
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (-2 * Real.exp (-2 * θ)) θ := by
    simpa [mul_comm] using (((hasDerivAt_id θ).const_mul (-2)).exp)
  fin_cases i
  · simpa [tiltWeight, tiltMean] using hasDerivAt_const θ (1 - b)
  · simpa [tiltWeight, tiltMean, mul_neg, neg_mul] using hex.const_mul (b - c)
  · have hd := (h2.const_mul (48 * c)).div hden (sub_ne_zero.mpr h.ne')
    convert hd using 1
    · rfl
    · change -(48 * c * Real.exp (-2 * θ) / (49 - Real.exp (-θ))) *
        (2 + Real.exp (-θ) / (49 - Real.exp (-θ))) =
        (48 * c * (-2 * Real.exp (-2 * θ)) * (49 - Real.exp (-θ)) -
          48 * c * Real.exp (-2 * θ) * (0 - -Real.exp (-θ))) / (49 - Real.exp (-θ)) ^ 2
      field_simp [sub_ne_zero.mpr h.ne']
      <;> ring

private theorem tiltMean_deriv (θ : ℝ) (h : Real.exp (-θ) < 49) (i : Fin 3) :
    HasDerivAt (fun u => tiltMean u i) (-tiltVariance θ i) θ := by
  have hex : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-θ)) θ := by
    simpa using ((hasDerivAt_id θ).neg.exp)
  fin_cases i
  · simpa [tiltMean, tiltVariance] using hasDerivAt_const θ (0 : ℝ)
  · simpa [tiltMean, tiltVariance] using hasDerivAt_const θ (1 : ℝ)
  · have hd := (hex.div ((hasDerivAt_const θ (49 : ℝ)).sub hex) (sub_ne_zero.mpr h.ne')).const_add 2
    convert hd using 1
    · rfl
    · change -(49 * Real.exp (-θ) / (49 - Real.exp (-θ)) ^ 2) =
        (-Real.exp (-θ) * (49 - Real.exp (-θ)) - Real.exp (-θ) * (0 - -Real.exp (-θ))) /
          (49 - Real.exp (-θ)) ^ 2
      field_simp [sub_ne_zero.mpr h.ne']
      <;> ring

private theorem tiltWeight_nonneg {b c θ : ℝ}
    (hb : b ≤ 1) (hc : 0 ≤ c) (hcb : c ≤ b) (h : Real.exp (-θ) < 49) (i : Fin 3) :
    0 ≤ tiltWeight b c θ i := by
  fin_cases i
  · simpa [tiltWeight] using sub_nonneg.mpr hb
  · simp [tiltWeight, mul_nonneg (sub_nonneg.mpr hcb) (Real.exp_pos _).le]
  · simp only [tiltWeight, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_nonneg (by positivity) (sub_nonneg.mpr h.le)

private theorem tiltWeight_pos {b c θ : ℝ}
    (hb : b ≤ 1) (hc : 0 ≤ c) (hcb : c ≤ b) (h : Real.exp (-θ) < 49) :
    0 < ∑ i, tiltWeight b c θ i := by
  by_contra! hno
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) =>
    tiltWeight_nonneg hb hc hcb h i)).mp
      (le_antisymm hno (Finset.sum_nonneg (fun i _ => tiltWeight_nonneg hb hc hcb h i)))
  have hzero := hall (0 : Fin 3) (mem_univ _)
  have hone := hall (1 : Fin 3) (mem_univ _)
  have htwo := hall (2 : Fin 3) (mem_univ _)
  simp [tiltWeight, (Real.exp_pos _).ne', (sub_pos.mpr h).ne'] at hzero hone htwo
  linarith

/-- The scalar transform has positive mass on the domain of the tilt. -/
theorem orderTwoLaplace_pos {b c θ : ℝ} (hb : b ≤ 1) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hθ : 0 ≤ θ) : 0 < orderTwoLaplace b c θ := by
  rw [← tiltWeight_sum]
  exact tiltWeight_pos hb hc hcb
    ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)).trans_lt (by norm_num))

private theorem finiteVarianceBound {ι : Type*} [Fintype ι]
    (w μ v : ι → ℝ) {B V : ℝ} (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμB : ∀ i, μ i ≤ B)
    (hv0 : ∀ i, 0 ≤ v i) (hvV : ∀ i, v i ≤ V) :
    let W := ∑ i, w i
    let D := ∑ i, w i * μ i
    let E := ∑ i, w i * (μ i ^ 2 + v i)
    0 ≤ (E * W - D ^ 2) / W ^ 2 ∧ (E * W - D ^ 2) / W ^ 2 ≤ B ^ 2 / 4 + V := by
  dsimp only
  let W := ∑ i, w i
  let D := ∑ i, w i * μ i
  let E := ∑ i, w i * (μ i ^ 2 + v i)
  have hWW : 0 < W ^ 2 := sq_pos_of_pos hW
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * μ i)
  simp_rw [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] at hcs
  have he : (∑ i, w i * μ i ^ 2) ≤ E :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hv0 i)) (hw i)
  have hen : E ≤ B * D + V * W := by
    dsimp [E, D, W]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have ht := mul_le_mul_of_nonneg_right (hμB i) (hμ0 i)
    have hm := mul_le_mul_of_nonneg_left (add_le_add (by simpa [pow_two] using ht) (hvV i)) (hw i)
    nlinarith only [hm]
  constructor
  · apply div_nonneg _ hWW.le
    have h₁ := hcs.trans (mul_le_mul_of_nonneg_left he hW.le)
    nlinarith only [h₁]
  · apply (div_le_iff₀ hWW).mpr
    have h₁ := mul_le_mul_of_nonneg_right hen hW.le
    nlinarith only [h₁, sq_nonneg (D - B * W / 2)]

private theorem phase_deriv {a b c θ : ℝ} (h : Real.exp (-θ) < 49)
    (hW : 0 < ∑ i, tiltWeight b c θ i) :
    HasDerivAt (laplacePhase a b c)
      (a - (∑ i, tiltWeight b c θ i * tiltMean θ i) / (∑ i, tiltWeight b c θ i)) θ := by
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Fin 3))) (fun i _ => tiltWeight_deriv b c θ h i)
  have ht := ((hasDerivAt_id θ).const_mul a).add (hd.log hW.ne')
  convert ht using 1
  · ext x
    simp [laplacePhase, tiltWeight_sum]
  · simp [Finset.sum_neg_distrib, neg_div, sub_eq_add_neg]

private theorem phase_deriv_second {a b c θ : ℝ} (hb : b ≤ 1) (hc : 0 ≤ c) (hcb : c ≤ b)
    (h : Real.exp (-θ) < 49) :
    let W := ∑ i, tiltWeight b c θ i
    let D := ∑ i, tiltWeight b c θ i * tiltMean θ i
    let E := ∑ i, tiltWeight b c θ i * (tiltMean θ i ^ 2 + tiltVariance θ i)
    HasDerivAt (deriv (laplacePhase a b c)) ((E * W - D ^ 2) / W ^ 2) θ := by
  dsimp only
  have hW := tiltWeight_pos hb hc hcb h
  have hw := HasDerivAt.fun_sum (u := (univ : Finset (Fin 3))) (fun i _ => tiltWeight_deriv b c θ h i)
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Fin 3)))
    (fun i _ => (tiltWeight_deriv b c θ h i).mul (tiltMean_deriv θ h i))
  have hrat := ((hasDerivAt_const θ a).sub (hd.div hw hW.ne'))
  have hsymbol : HasDerivAt
      (fun u => a - (∑ i, tiltWeight b c u i * tiltMean u i) / (∑ i, tiltWeight b c u i))
      (((∑ i, tiltWeight b c θ i * (tiltMean θ i ^ 2 + tiltVariance θ i)) *
          (∑ i, tiltWeight b c θ i) - (∑ i, tiltWeight b c θ i * tiltMean θ i)^2) /
          (∑ i, tiltWeight b c θ i)^2) θ := by
    convert hrat using 1
    have hr (i : Fin 3) :
        -tiltWeight b c θ i * tiltMean θ i * tiltMean θ i +
          tiltWeight b c θ i * (-tiltVariance θ i) =
        -(tiltWeight b c θ i * (tiltMean θ i ^ 2 + tiltVariance θ i)) := by ring
    have hwNeg : (∑ i, -tiltWeight b c θ i * tiltMean θ i) =
        -(∑ i, tiltWeight b c θ i * tiltMean θ i) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
    simp only [Pi.mul_apply, hr, hwNeg, Finset.sum_neg_distrib]
    ring
  apply hsymbol.congr_of_eventuallyEq
  have he : ∀ᶠ u in 𝓝 θ, Real.exp (-u) < 49 :=
    (((Real.continuous_exp.comp continuous_neg).tendsto θ).eventually_lt_const h)
  filter_upwards [he] with u hu
  exact (phase_deriv hu (tiltWeight_pos hb hc hcb hu)).deriv

/-- The curvature bound in Lemma 2. The three components of the tilted law
have conditional means in `[0, 97/48]` and variance at most `49/2304`. -/
theorem laplacePhase_curvature {a b c θ : ℝ} (hb : b ≤ 1) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hθ : 0 ≤ θ) :
    0 ≤ deriv (deriv (laplacePhase a b c)) θ ∧
      deriv (deriv (laplacePhase a b c)) θ ≤ 9605 / 9216 := by
  have hxp := Real.exp_pos (-θ)
  have hxx : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)
  have h : Real.exp (-θ) < 49 := by linarith
  have hden : 0 < 49 - Real.exp (-θ) := sub_pos.mpr h
  rw [(phase_deriv_second hb hc hcb h).deriv]
  have hμ0 (i : Fin 3) : 0 ≤ tiltMean θ i := by
    fin_cases i <;> simp [tiltMean] <;> positivity
  have hμB (i : Fin 3) : tiltMean θ i ≤ 97 / 48 := by
    fin_cases i
    · norm_num [tiltMean]
    · norm_num [tiltMean]
    · have hbnd : Real.exp (-θ) / (49 - Real.exp (-θ)) ≤ 1 / 48 :=
        (div_le_iff₀ hden).mpr (by linarith)
      change 2 + Real.exp (-θ) / (49 - Real.exp (-θ)) ≤ 97 / 48
      linarith
  have hv0 (i : Fin 3) : 0 ≤ tiltVariance θ i := by
    fin_cases i <;> simp [tiltVariance] <;> positivity
  have hvV (i : Fin 3) : tiltVariance θ i ≤ 49 / 2304 := by
    fin_cases i
    · norm_num [tiltVariance]
    · norm_num [tiltVariance]
    · change 49 * Real.exp (-θ) / (49 - Real.exp (-θ)) ^ 2 ≤ 49 / 2304
      apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
      nlinarith [sq_nonneg (1 - Real.exp (-θ))]
  simpa only [show (97 / 48 : ℝ) ^ 2 / 4 + 49 / 2304 = 9605 / 9216 by norm_num] using
    finiteVarianceBound (tiltWeight b c θ) (tiltMean θ) (tiltVariance θ)
      (tiltWeight_nonneg hb hc hcb h) (tiltWeight_pos hb hc hcb h) hμ0 hμB hv0 hvV

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
