import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzGridErrors
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzScalarLaw

/-! Simultaneous approximation of Gaussian Wyner--Ziv witness moments. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped NNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Source and side grids and an auxiliary grid can make the rate-driving
innovation moment and the reconstruction moment arbitrarily close to
their Gaussian values, while keeping source quantization error small. -/
theorem gaussianWzGrid_exists_moment_bounds (N τ : ℝ≥0) (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) :
    let μ := gaussianWzScalarLaw N τ
    let a := gaussianWzSideScale N
    let b := gaussianWzTestScale N τ
    let d := gaussianWzInnovation N
    ∃ j l : ℕ,
      let X (z : (ℝ × ℝ) × ℝ) := gaussianWzGridValue j (gaussianWzGridQuantize j (gaussianWzSource z))
      let Y (z : (ℝ × ℝ) × ℝ) := gaussianWzGridValue j (gaussianWzGridQuantize j (gaussianWzSide z))
      let U (z : (ℝ × ℝ) × ℝ) := gaussianWzGridValue l (gaussianWzGridQuantize l (X z + z.2))
      cascadeRms μ (fun z => gaussianWzSource z - X z) ≤ η ∧
      (∫ z, (X z - a * Y z)^2 ∂μ) ≤ (sqrt (d : ℝ) + η)^2 ∧
      (∫ z, (X z - ((1 - b) * a * Y z + b * U z))^2 ∂μ) ≤
        (sqrt ((d : ℝ) * (τ : ℝ) / ((d : ℝ) + (τ : ℝ))) + η)^2 := by
  intro μ a b d
  let Ω := (ℝ × ℝ) × ℝ
  let X (j : ℕ) (z : Ω) := gaussianWzGridValue j (gaussianWzGridQuantize j (gaussianWzSource z))
  let Y (j : ℕ) (z : Ω) := gaussianWzGridValue j (gaussianWzGridQuantize j (gaussianWzSide z))
  let e (j : ℕ) (z : Ω) := gaussianWzSource z - X j z
  let f (j : ℕ) (z : Ω) := gaussianWzSide z - Y j z
  let A (z : Ω) := gaussianWzSource z - a * gaussianWzSide z
  let R (z : Ω) := gaussianWzSource z - ((1 - b) * a * gaussianWzSide z + b * (gaussianWzSource z + z.2))
  have hSm : Measurable gaussianWzSource := measurable_fst.comp measurable_fst
  have hYm : Measurable gaussianWzSide := by unfold gaussianWzSide; fun_prop
  have hSL := (cascade_rms_gaussian (μ := μ) hSm 1 (gaussianWz_source_side_laws N τ).1).1
  have hYL := (cascade_rms_gaussian (μ := μ) hYm (1 + N) (gaussianWz_source_side_laws N τ).2).1
  have hEl : Tendsto (fun j => cascadeRms μ (e j)) atTop (𝓝 0) :=
    gaussianWzGrid_rms_error_tendsto_zero hSm hSL
  have hFl : Tendsto (fun j => cascadeRms μ (f j)) atTop (𝓝 0) :=
    gaussianWzGrid_rms_error_tendsto_zero hYm hYL
  have hPred : Tendsto (fun j => cascadeRms μ (e j) + |a| * cascadeRms μ (f j)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hEl.add (hFl.const_mul |a|)
  have hRec : Tendsto (fun j => |1 - b| * cascadeRms μ (e j) +
      |(1 - b) * a| * cascadeRms μ (f j)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hEl.const_mul |1 - b|).add (hFl.const_mul |(1 - b) * a|)
  obtain ⟨j, hjS, hjA, hjR⟩ := (((tendsto_order.mp hEl).2 η hη).and
    (((tendsto_order.mp hPred).2 η hη).and
      ((tendsto_order.mp hRec).2 (η / 2) (by positivity)))).exists
  let U₀ (z : Ω) := X j z + z.2
  have hXm : Measurable (X j) :=
    (measurable_of_finite _).comp ((gaussianWzGridQuantize_measurable j).comp hSm)
  have hUm : Measurable U₀ := hXm.add measurable_snd
  have hWLaw : μ.map (Prod.snd : Ω → ℝ) = gaussianReal 0 τ := by
    unfold μ gaussianWzScalarLaw
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hWL := (cascade_rms_gaussian measurable_snd τ hWLaw).1
  have hUL : MemLp U₀ 2 μ := (gaussianWzGridValue_memLp hSm j).add hWL
  let U (l : ℕ) (z : Ω) := gaussianWzGridValue l (gaussianWzGridQuantize l (U₀ z))
  let q (l : ℕ) (z : Ω) := U₀ z - U l z
  have hQl : Tendsto (fun l => |b| * cascadeRms μ (q l)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (gaussianWzGrid_rms_error_tendsto_zero hUm hUL).const_mul |b|
  obtain ⟨l, hl⟩ := ((tendsto_order.mp hQl).2 (η / 2) (by positivity)).exists
  have hAM : Measurable A := hSm.sub (hYm.const_mul a)
  have hRM : Measurable R := hSm.sub ((hYm.const_mul ((1 - b) * a)).add
    ((hSm.add measurable_snd).const_mul b))
  obtain ⟨hAL, hAR⟩ := cascade_rms_gaussian hAM d (gaussianWzInnovation_law N τ)
  obtain ⟨hRL, hRR⟩ := cascade_rms_gaussian hRM (d * τ / (d + τ)) (gaussianWzReconstructionError_law N τ hτ)
  have hEL : MemLp (e j) 2 μ := hSL.sub (gaussianWzGridValue_memLp hSm j)
  have hFL : MemLp (f j) 2 μ := hYL.sub (gaussianWzGridValue_memLp hYm j)
  have hQL : MemLp (q l) 2 μ := hUL.sub (gaussianWzGridValue_memLp hUm l)
  have hSq (g : Ω → ℝ) {B : ℝ} (h : cascadeRms μ g ≤ B) :
      (∫ z, (g z)^2 ∂μ) ≤ B^2 := by
    have h' := pow_le_pow_left₀ (cascade_rms_nonneg μ g) h 2
    unfold cascadeRms at h'
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h'
  refine ⟨j, l, hjS.le, hSq _ ?_, hSq _ ?_⟩
  · have h := gaussianWz_gridPredictor_rms_le gaussianWzSource gaussianWzSide (X j) (Y j) a hAL hEL hFL
    change _ ≤ cascadeRms μ A + cascadeRms μ (e j) + |a| * cascadeRms μ (f j) at h
    rw [hAR] at h
    linarith only [h, hjA]
  · have h := gaussianWz_gridReconstruction_rms_le gaussianWzSource gaussianWzSide Prod.snd
      (X j) (Y j) (U l) a b hRL hEL hFL hQL
    change _ ≤ cascadeRms μ R + |1 - b| * cascadeRms μ (e j) +
      |(1 - b) * a| * cascadeRms μ (f j) + |b| * cascadeRms μ (q l) at h
    rw [hRR, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add] at h
    linarith only [h, hjR, hl]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
