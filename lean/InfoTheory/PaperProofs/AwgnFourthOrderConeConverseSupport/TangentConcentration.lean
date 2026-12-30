import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.TangentLaw
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.GaussianTools

/-! A tangent Gaussian squared norm has the moments of a sum of `n - 1` independent squares. -/

noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

open InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling (integral_sq_stdGauss gaussian_ibp_1d)

private lemma gaussian_sq_moments :
    MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) ∧
      variance (fun x : ℝ => x ^ 2) (gaussianReal 0 1) = 2 := by
  have h4norm := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 4).integrable_norm_rpow
    (by norm_num) (by norm_num)
  have h4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    refine h4norm.congr (Filter.Eventually.of_forall fun x => ?_)
    have heq : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
    norm_num [Real.norm_eq_abs, heq, Real.rpow_natCast]
  have h2 : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    convert h4 using 1
    ext x
    ring
  refine ⟨h2, ?_⟩
  have h4mean : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    have hX : Integrable (fun x : ℝ => x * x ^ 3) (gaussianReal 0 1) :=
      h4.congr (Filter.Eventually.of_forall fun x => by ring)
    have h := gaussian_ibp_1d (f := fun x : ℝ => x ^ 3) (f' := fun x : ℝ => 3 * x ^ 2)
      (fun x => by simpa using hasDerivAt_pow 3 x) (by fun_prop) hX
      ((h2.integrable one_le_two).const_mul 3)
      ⟨1, by norm_num, 3, fun x => by
        rw [one_mul, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg x) (by linarith) 3⟩
    have heq : (fun x : ℝ => x * x ^ 3) = fun x => x ^ 4 := by ext; ring
    rw [heq, integral_const_mul, integral_sq_stdGauss, mul_one] at h
    exact h
  rw [variance_eq_sub h2]
  change (∫ x : ℝ, (x ^ 2) ^ 2 ∂(gaussianReal 0 1)) -
    (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) ^ 2 = 2
  simp_rw [← pow_mul]
  norm_num [h4mean, integral_sq_stdGauss]

private lemma sqNorm_projPerp_axis {n : ℕ} (j : Fin n) (g : Fin n → ℝ) :
    sqNorm (projPerp (Pi.single j 1) g) = ∑ i : Fin n, if i = j then 0 else g i ^ 2 := by
  have hip : innerProd g (Pi.single j 1) = g j := by
    classical
    simp [innerProd, Pi.single_apply, mul_ite]
  unfold sqNorm projPerp
  rw [hip]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j <;> simp [Pi.single_apply, hi]

private lemma total_except_axis {n : ℕ} (j : Fin n) (C : ℝ) :
    (∑ i : Fin n, if i = j then 0 else C) = ((n : ℝ) - 1) * C := by
  classical
  have hn : 1 ≤ n := Nat.succ_le_of_lt ((Nat.zero_le j.val).trans_lt j.isLt)
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j), if_pos rfl, add_zero]
  calc
    _ = ∑ _i ∈ Finset.univ.erase j, C := by
      exact Finset.sum_congr rfl fun _ hi => if_neg (Finset.ne_of_mem_erase hi)
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j), Nat.cast_sub hn, nsmul_eq_mul]

private theorem gaussian_axis_lower_tail {n : ℕ} (j : Fin n) (t : ℝ)
    (ht : t < (n : ℝ) - 1) :
    (stdGaussN n).real {g | sqNorm (projPerp (Pi.single j 1) g) < t} ≤
      2 * ((n : ℝ) - 1) / (((n : ℝ) - 1) - t) ^ 2 := by
  classical
  let γ := gaussianReal 0 1
  let X : Fin n → ℝ → ℝ := fun i z => if i = j then 0 else z ^ 2
  let Y : (Fin n → ℝ) → ℝ := fun g => ∑ i, X i (g i)
  let μ := stdGaussN n
  letI : IsProbabilityMeasure μ := by dsimp [μ, stdGaussN]; infer_instance
  have hXi (i : Fin n) : MemLp (X i) 2 γ := by
    by_cases hi : i = j <;> simp [X, hi, γ, gaussian_sq_moments.1]
  have hEval (i : Fin n) : MeasurePreserving (fun g : Fin n → ℝ => g i) μ γ :=
    measurePreserving_eval (fun _ : Fin n => γ) i
  have hYi (i : Fin n) : MemLp (fun g => X i (g i)) 2 μ := (hXi i).comp_measurePreserving (hEval i)
  have hY : MemLp Y 2 μ := memLp_finsetSum Finset.univ fun i _ => hYi i
  have hmean : ∫ g, Y g ∂μ = (n : ℝ) - 1 := by
    dsimp only [Y]
    rw [integral_finsetSum (f := fun i (g : Fin n → ℝ) => X i (g i)) Finset.univ
      (fun i _ => (hYi i).integrable one_le_two)]
    have hterm (i : Fin n) : (∫ g, X i (g i) ∂μ) = if i = j then 0 else 1 := by
      rw [← integral_map (hEval i).measurable.aemeasurable
        (by rw [(hEval i).map_eq]; exact (hXi i).aestronglyMeasurable), (hEval i).map_eq]
      by_cases hi : i = j <;> simp [X, hi, γ, integral_sq_stdGauss]
    simpa [hterm] using total_except_axis j 1
  have hvar : variance Y μ = 2 * ((n : ℝ) - 1) := by
    have hvariance := variance_sum_pi (μ := fun _ : Fin n => γ) (X := X) hXi
    have hYeq : (∑ i, fun g : Fin n → ℝ => X i (g i)) = Y := by
      ext g
      simp [Y]
    rw [hYeq] at hvariance
    change variance Y (Measure.pi (fun _ : Fin n => γ)) = _
    rw [hvariance]
    have hterm (i : Fin n) : variance (X i) γ = if i = j then 0 else 2 := by
      by_cases hi : i = j
      · have hZero : X i = 0 := by
          funext z
          simp [X, hi]
        rw [if_pos hi, hZero, variance_zero]
      · simp [X, hi, γ, gaussian_sq_moments.2]
    rw [show (∑ i, variance (X i) γ) = ∑ i, if i = j then 0 else 2 from Finset.sum_congr rfl fun i _ => hterm i,
      total_except_axis, mul_comm]
  have hprob := meas_ge_le_variance_div_sq hY (sub_pos.mpr ht)
  rw [hmean, hvar] at hprob
  have hsub : {g | sqNorm (projPerp (Pi.single j 1) g) < t} ⊆
      {g | (n : ℝ) - 1 - t ≤ |Y g - ((n : ℝ) - 1)|} := by
    intro g hg
    have hgt : Y g < t := by simpa [Y, X, sqNorm_projPerp_axis] using hg
    have hlo := neg_le_abs (Y g - ((n : ℝ) - 1))
    change (n : ℝ) - 1 - t ≤ |Y g - ((n : ℝ) - 1)|
    linarith
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt ((Nat.zero_le j.val).trans_lt j.isLt))
  have hnonneg : 0 ≤ 2 * ((n : ℝ) - 1) / (((n : ℝ) - 1) - t) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hnR)) (sq_nonneg _)
  apply (measureReal_mono (μ := μ) hsub).trans
  simpa only [measureReal_def, ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono (by simp) hprob

/-- Chebyshev's inequality for the Gaussian norm after removing any unit direction. -/
theorem tangent_lower_tail (n : ℕ) (hn : 1 ≤ n) {u : Fin n → ℝ} (hu : OnUnitSphere u)
    (t : ℝ) (ht : t < (n : ℝ) - 1) :
    (stdGaussN n).real {g | sqNorm (projPerp u g) < t} ≤
      2 * ((n : ℝ) - 1) / (((n : ℝ) - 1) - t) ^ 2 := by
  let j : Fin n := ⟨0, by omega⟩
  let e : Fin n → ℝ := Pi.single j 1
  have he : OnUnitSphere e := by simp [OnUnitSphere, sqNorm, e, Pi.single_apply, apply_ite]
  let x : EuclideanSpace ℝ (Fin n) := toLp 2 u
  let y : EuclideanSpace ℝ (Fin n) := toLp 2 e
  have hnorm {v : Fin n → ℝ} (hv : OnUnitSphere v) :
      ‖(toLp 2 v : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    have hs : ‖(toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 = sqNorm v := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [show sqNorm v = 1 from hv] at hs
    nlinarith [norm_nonneg (toLp 2 v : EuclideanSpace ℝ (Fin n))]
  let R : OrthogonalMap n := (ℝ ∙ (x - y))ᗮ.reflection
  have hR : rotateCoords R u = e := by
    exact congrArg ofLp (Submodule.reflection_sub ((hnorm hu).trans (hnorm he).symm))
  let A : Set (Fin n → ℝ) := {g | sqNorm (projPerp e g) < t}
  have hA : MeasurableSet A :=
    (isOpen_lt (by unfold sqNorm projPerp innerProd; fun_prop) continuous_const).measurableSet
  have hPre : rotateCoords R ⁻¹' A = {g | sqNorm (projPerp u g) < t} := by
    ext g
    change sqNorm (projPerp e (rotateCoords R g)) < t ↔ sqNorm (projPerp u g) < t
    rw [← hR, ← rotateCoords_projPerp, rotateCoords_sqNorm]
  rw [← hPre, ← map_measureReal_apply (measurable_rotateCoords R) hA, stdGaussN_map_rotateCoords]
  exact gaussian_axis_lower_tail j t ht

run_cmd do
  let result := ``tangent_lower_tail
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
