module
public import InfoTheory.External.ProbabilityApproximation
public import Mathlib.Probability.IdentDistrib

@[expose] public section

namespace InfoTheory.External.ProbabilityApproximation

open MeasureTheory ProbabilityTheory Set

/-- Strict-CDF Berry–Esseen for a nonempty finite sum of independent copies
of a centered random variable with positive variance and finite third moment. -/
theorem finite_iid_left_cdf_bound {ι Ω Ω₀ : Type*}
    [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ₀ : Measure Ω₀)
    (X : ι → Ω → ℝ) (U : Ω₀ → ℝ)
    (hX : ∀ k, Measurable (X k)) (hIndep : iIndepFun X μ)
    (hIID : ∀ k, IdentDistrib (X k) U μ μ₀)
    (hMean : (∫ ω, U ω ∂μ₀) = 0) (hU₂ : MemLp U 2 μ₀)
    (hVar : 0 < variance U μ₀) (hU₃ : Integrable (fun ω => |U ω| ^ 3) μ₀)
    (hCard : 0 < Fintype.card ι) (x : ℝ) :
    let n := Fintype.card ι
    let σ := Real.sqrt ((n : ℝ) * variance U μ₀)
    |μ.real {ω | (∑ k, X k ω) / σ < x} - (gaussianReal 0 1).real (Iio x)| ≤
      30 * ((n : ℝ) * ∫ ω, |U ω| ^ 3 ∂μ₀) / σ ^ 3 := by
  let n := Fintype.card ι
  let σ := Real.sqrt ((n : ℝ) * variance U μ₀)
  change |μ.real {ω | (∑ k, X k ω) / σ < x} - (gaussianReal 0 1).real (Iio x)| ≤
    30 * ((n : ℝ) * ∫ ω, |U ω| ^ 3 ∂μ₀) / σ ^ 3
  have hTotalVar : 0 < (n : ℝ) * variance U μ₀ :=
    mul_pos (Nat.cast_pos.mpr hCard) hVar
  have hσ : 0 < σ := Real.sqrt_pos.2 hTotalVar
  have hσ_sq : σ ^ 2 = (n : ℝ) * variance U μ₀ := Real.sq_sqrt hTotalVar.le
  let Y (k : ι) (ω : Ω) := σ⁻¹ * X k ω
  have hY (k : ι) : Measurable (Y k) := (hX k).const_mul σ⁻¹
  have hY₂ (k : ι) : MemLp (Y k) 2 μ :=
    ((hIID k).memLp_iff.mpr hU₂).const_mul σ⁻¹
  have hYIndep : iIndepFun Y μ :=
    hIndep.comp (fun _ y => σ⁻¹ * y) (fun _ => measurable_id.const_mul σ⁻¹)
  have hYMean (k : ι) : (∫ ω, Y k ω ∂μ) = 0 := by
    simp [Y, integral_const_mul, (hIID k).integral_eq, hMean]
  have hEachVar (k : ι) : variance (Y k) μ = σ⁻¹ ^ 2 * variance U μ₀ := by
    change variance (fun ω => σ⁻¹ * X k ω) μ = _
    rw [variance_const_mul, (hIID k).variance_eq]
  have hYVar : ∑ k, variance (Y k) μ = 1 := by
    simp only [hEachVar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = (σ ^ 2)⁻¹ * ((n : ℝ) * variance U μ₀) := by rw [inv_pow]; ring
      _ = 1 := by rw [← hσ_sq, inv_mul_cancel₀ (pow_ne_zero _ hσ.ne')]
  have hMagnitude : Measurable (fun y : ℝ => |y| ^ 3) :=
    (continuous_abs.pow 3).measurable
  have hMoment (k : ι) :
      IdentDistrib (fun ω => |X k ω| ^ 3) (fun ω => |U ω| ^ 3) μ μ₀ :=
    (hIID k).comp hMagnitude
  have hEachThird (k : ι) :
      (∫ ω, |X k ω| ^ 3 ∂μ) = ∫ ω, |U ω| ^ 3 ∂μ₀ := (hMoment k).integral_eq
  have hCube (k : ι) (ω : Ω) : |Y k ω| ^ 3 = (σ⁻¹) ^ 3 * |X k ω| ^ 3 := by
    change |σ⁻¹ * X k ω| ^ 3 = _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ), mul_pow]
  have hY₃ (k : ι) : Integrable (fun ω => |Y k ω| ^ 3) μ :=
    (integrable_congr (Filter.Eventually.of_forall (hCube k))).mpr
      (((hMoment k).integrable_iff.mpr hU₃).const_mul _)
  have hSum (ω : Ω) : (∑ k, Y k ω) = (∑ k, X k ω) / σ := by
    simp only [Y, ← Finset.mul_sum, div_eq_mul_inv]
    exact mul_comm _ _
  have hThirdSum :
      (∑ k, ∫ ω, |Y k ω| ^ 3 ∂μ) =
        ((n : ℝ) * ∫ ω, |U ω| ^ 3 ∂μ₀) / σ ^ 3 := by
    simp only [hCube, integral_const_mul, hEachThird, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, inv_pow]
    change (n : ℝ) * _ = _
    ring
  have hBE := uniform_left_cdf_bound μ Y hY₂ hY hYIndep hYMean hYVar hY₃ x
  rw [hThirdSum, ← mul_div_assoc] at hBE
  simpa only [hSum] using hBE

/-- The strict-CDF Berry–Esseen bound for a finite initial sum of an i.i.d.
sequence. -/
theorem iid_left_cdf_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hIndep : iIndepFun X μ)
    (hIID : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hMean : (∫ ω, X 0 ω ∂μ) = 0) (hX₂ : MemLp (X 0) 2 μ)
    (hVar : 0 < variance (X 0) μ) (hX₃ : Integrable (fun ω => |X 0 ω| ^ 3) μ)
    {n : ℕ} (hn : 0 < n) (x : ℝ) :
    let σ := Real.sqrt ((n : ℝ) * variance (X 0) μ)
    |μ.real {ω | (∑ k ∈ Finset.range n, X k ω) / σ < x} -
      (gaussianReal 0 1).real (Iio x)| ≤
      30 * ((n : ℝ) * ∫ ω, |X 0 ω| ^ 3 ∂μ) / σ ^ 3 := by
  have hSum (ω : Ω) : (∑ k : Fin n, X k ω) = ∑ k ∈ Finset.range n, X k ω :=
    Fin.sum_univ_eq_sum_range (fun k => X k ω) n
  simpa only [Fintype.card_fin, hSum] using
    finite_iid_left_cdf_bound μ μ (fun k : Fin n => X k) (X 0)
      (fun k => hX k) (hIndep.precomp Fin.val_injective) (fun k => hIID k)
      hMean hX₂ hVar hX₃ (by simpa only [Fintype.card_fin] using hn) x

run_cmd do
  for name in [``finite_iid_left_cdf_bound, ``iid_left_cdf_bound] do
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.External.ProbabilityApproximation
