import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarRms

/-! Actual scalar Gaussian side-information and test-channel moments. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The standard source, independent observation noise, and independent
test noise for the quadratic Gaussian Wyner--Ziv witness. -/
def gaussianWzScalarLaw (N τ : ℝ≥0) : Measure ((ℝ × ℝ) × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 N)).prod (gaussianReal 0 τ)

instance (N τ : ℝ≥0) : IsProbabilityMeasure (gaussianWzScalarLaw N τ) := by
  unfold gaussianWzScalarLaw
  infer_instance

def gaussianWzSource (z : (ℝ × ℝ) × ℝ) : ℝ := z.1.1

def gaussianWzSide (z : (ℝ × ℝ) × ℝ) : ℝ := z.1.1 + z.1.2

def gaussianWzTest (z : (ℝ × ℝ) × ℝ) : ℝ := z.1.1 + z.2

def gaussianWzSideScale (N : ℝ≥0) : ℝ := 1 / (1 + (N : ℝ))

def gaussianWzInnovation (N : ℝ≥0) : ℝ≥0 := N / (1 + N)

def gaussianWzTestScale (N τ : ℝ≥0) : ℝ :=
  (gaussianWzInnovation N : ℝ) / ((gaussianWzInnovation N : ℝ) + (τ : ℝ))

/-- A linear combination of the three independent scalar coordinates has
the centered Gaussian law with the sum of the three scaled variances. -/
theorem gaussianWzScalarLaw_map_linear (N τ : ℝ≥0) (a b c : ℝ) :
    (gaussianWzScalarLaw N τ).map (fun z => a * z.1.1 + b * z.1.2 + c * z.2) =
      gaussianReal 0 ((NNReal.mk (a ^ 2) (sq_nonneg a)) + (NNReal.mk (b ^ 2) (sq_nonneg b)) * N +
        (NNReal.mk (c ^ 2) (sq_nonneg c)) * τ) := by
  let f : ℝ × ℝ → ℝ := fun z => a * z.1 + b * z.2
  let g : ℝ × ℝ → ℝ := fun z => z.1 + c * z.2
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  change (gaussianWzScalarLaw N τ).map (g ∘ Prod.map f id) = _
  rw [← Measure.map_map hg (hf.prodMap measurable_id)]
  unfold gaussianWzScalarLaw
  rw [← map_prod_map _ _ hf measurable_id, Measure.map_id,
    cascade_gaussian_scalar_pair_linear 1 N a b, mul_one]
  have h := cascade_gaussian_scalar_pair_linear
    ((NNReal.mk (a ^ 2) (sq_nonneg a)) + (NNReal.mk (b ^ 2) (sq_nonneg b)) * N) τ 1 c
  have h1 : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg (1 : ℝ)) = 1 := by
    apply NNReal.eq
    norm_num
  simpa only [one_mul, h1] using h

/-- The normalized analog side information leaves innovation variance
N/(1+N) for the actual standard Gaussian source. -/
theorem gaussianWzInnovation_law (N τ : ℝ≥0) :
    (gaussianWzScalarLaw N τ).map (fun z => gaussianWzSource z - gaussianWzSideScale N * gaussianWzSide z) =
      gaussianReal 0 (gaussianWzInnovation N) := by
  let a := gaussianWzSideScale N
  have hFun : (fun z => gaussianWzSource z - a * gaussianWzSide z) =
      (fun z : (ℝ × ℝ) × ℝ => (1 - a) * z.1.1 + (-a) * z.1.2 + 0 * z.2) := by
    funext z
    unfold gaussianWzSource gaussianWzSide
    ring
  rw [hFun, gaussianWzScalarLaw_map_linear]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, gaussianWzInnovation, NNReal.coe_div,
    NNReal.coe_one, a, gaussianWzSideScale]
  have hPos : 0 < 1 + (N : ℝ) := by positivity
  field_simp [hPos.ne'] <;> ring

/-- The exact linear reconstruction error law has variance dτ/(d+τ)
for d = N/(1+N), with the same source, side and auxiliary samples. -/
theorem gaussianWzReconstructionError_law (N τ : ℝ≥0) (hτ : 0 < τ) :
    let d := gaussianWzInnovation N
    let a := gaussianWzSideScale N
    let b := gaussianWzTestScale N τ
    (gaussianWzScalarLaw N τ).map (fun z => gaussianWzSource z -
      ((1 - b) * a * gaussianWzSide z + b * gaussianWzTest z)) =
      gaussianReal 0 (d * τ / (d + τ)) := by
  intro d a b
  have hFun : (fun z => gaussianWzSource z -
      ((1 - b) * a * gaussianWzSide z + b * gaussianWzTest z)) =
      (fun z : (ℝ × ℝ) × ℝ => ((1 - b) * (1 - a)) * z.1.1 +
        (-(1 - b) * a) * z.1.2 + (-b) * z.2) := by
    funext z
    unfold gaussianWzSource gaussianWzSide gaussianWzTest
    ring
  rw [hFun, gaussianWzScalarLaw_map_linear]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div]
  have hInnov : (1 - a) ^ 2 + a ^ 2 * (N : ℝ) = (d : ℝ) := by
    simp only [a, d, gaussianWzSideScale, gaussianWzInnovation, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
    field_simp (disch := positivity) <;> ring
  have hB : ((d : ℝ) + (τ : ℝ)) ≠ 0 := (add_pos_of_nonneg_of_pos d.coe_nonneg (by exact_mod_cast hτ)).ne'
  rw [show ((1 - b) * (1 - a)) ^ 2 + (-(1 - b) * a) ^ 2 * (N : ℝ) + (-b) ^ 2 * (τ : ℝ) =
    (1 - b) ^ 2 * ((1 - a) ^ 2 + a ^ 2 * (N : ℝ)) + b ^ 2 * (τ : ℝ) by ring, hInnov]
  change (1 - (d : ℝ) / ((d : ℝ) + (τ : ℝ))) ^ 2 * (d : ℝ) +
    ((d : ℝ) / ((d : ℝ) + (τ : ℝ))) ^ 2 * (τ : ℝ) = _
  field_simp [hB] <;> ring

/-- The source and its normalized analog observation have Gaussian laws
with variances one and 1+N. -/
theorem gaussianWz_source_side_laws (N τ : ℝ≥0) :
    (gaussianWzScalarLaw N τ).map gaussianWzSource = gaussianReal 0 1 ∧
      (gaussianWzScalarLaw N τ).map gaussianWzSide = gaussianReal 0 (1 + N) := by
  have h₁ := gaussianWzScalarLaw_map_linear N τ 1 0 0
  have h₂ := gaussianWzScalarLaw_map_linear N τ 1 1 0
  have h0 : NNReal.mk ((0 : ℝ)^2) (sq_nonneg (0 : ℝ)) = 0 := by
    apply NNReal.eq
    norm_num
  have h1 : NNReal.mk ((1 : ℝ)^2) (sq_nonneg (1 : ℝ)) = 1 := by
    apply NNReal.eq
    norm_num
  constructor
  · change (gaussianWzScalarLaw N τ).map (fun z => z.1.1) = _
    simpa only [h0, h1, one_mul, zero_mul, add_zero] using h₁
  · change (gaussianWzScalarLaw N τ).map (fun z => z.1.1 + z.1.2) = _
    simpa only [h0, h1, one_mul, zero_mul, add_zero] using h₂

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
