import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzGrid

/-! Root-mean-square comparison for finite Gaussian Wyner--Ziv witnesses. -/

noncomputable section

open MeasureTheory Real
open InfoTheory.PaperProofs.CascadeRateDistortion

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The predictor's change under quantization is controlled by the source
and side-observation rounding errors. -/
theorem gaussianWz_gridPredictor_rms_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S Y X Z : Ω → ℝ) (a : ℝ)
    (hA : MemLp (fun ω => S ω - a * Y ω) 2 μ)
    (hS : MemLp (fun ω => S ω - X ω) 2 μ) (hY : MemLp (fun ω => Y ω - Z ω) 2 μ) :
    cascadeRms μ (fun ω => X ω - a * Z ω) ≤
      cascadeRms μ (fun ω => S ω - a * Y ω) +
        cascadeRms μ (fun ω => S ω - X ω) +
        |a| * cascadeRms μ (fun ω => Y ω - Z ω) := by
  let A (ω : Ω) := S ω - a * Y ω
  let E (ω : Ω) := S ω - X ω
  let F (ω : Ω) := Y ω - Z ω
  have hEq : (fun ω => X ω - a * Z ω) = (A - E) + a • F := by
    funext ω
    dsimp [A, E, F]
    ring
  have hFirst := cascade_rms_add hA hS.neg
  change cascadeRms μ (A - E) ≤ cascadeRms μ A + cascadeRms μ (-E) at hFirst
  have hNeg : cascadeRms μ (-E) = cascadeRms μ E := by
    unfold cascadeRms
    simp only [Pi.neg_apply, neg_sq]
  rw [hNeg] at hFirst
  rw [hEq]
  refine (cascade_rms_add (hA.sub hS) (hY.const_smul a)).trans ?_
  rw [cascade_rms_smul]
  exact add_le_add_left hFirst _

/-- The grid distortion in the test channel differs from the exact linear
Gaussian reconstruction by three measured quantization errors. -/
theorem gaussianWz_gridReconstruction_rms_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S Y W X Z U : Ω → ℝ) (a b : ℝ)
    (hR : MemLp (fun ω => S ω - ((1 - b) * a * Y ω + b * (S ω + W ω))) 2 μ)
    (hS : MemLp (fun ω => S ω - X ω) 2 μ) (hY : MemLp (fun ω => Y ω - Z ω) 2 μ)
    (hQ : MemLp (fun ω => X ω + W ω - U ω) 2 μ) :
    cascadeRms μ (fun ω => X ω - ((1 - b) * a * Z ω + b * U ω)) ≤
      cascadeRms μ (fun ω => S ω - ((1 - b) * a * Y ω + b * (S ω + W ω))) +
        |1 - b| * cascadeRms μ (fun ω => S ω - X ω) +
        |(1 - b) * a| * cascadeRms μ (fun ω => Y ω - Z ω) +
        |b| * cascadeRms μ (fun ω => X ω + W ω - U ω) := by
  let R (ω : Ω) := S ω - ((1 - b) * a * Y ω + b * (S ω + W ω))
  let E (ω : Ω) := S ω - X ω
  let F (ω : Ω) := Y ω - Z ω
  let Q (ω : Ω) := X ω + W ω - U ω
  let A := (-(1 - b)) • E
  let B := ((1 - b) * a) • F
  let C := b • Q
  have hEq : (fun ω => X ω - ((1 - b) * a * Z ω + b * U ω)) = R + A + B + C := by
    funext ω
    dsimp [R, A, B, C, E, F, Q]
    ring
  have ha : MemLp A 2 μ := hS.const_smul _
  have hb : MemLp B 2 μ := hY.const_smul _
  have hc : MemLp C 2 μ := hQ.const_smul _
  have h1 := cascade_rms_add hR ha
  have h2 := cascade_rms_add (hR.add ha) hb
  have h3 := cascade_rms_add ((hR.add ha).add hb) hc
  rw [hEq]
  change cascadeRms μ (R + A + B + C) ≤ cascadeRms μ R +
    |1 - b| * cascadeRms μ E + |(1 - b) * a| * cascadeRms μ F + |b| * cascadeRms μ Q
  simp only [A, B, C, cascade_rms_smul, abs_neg] at h1 h2 h3
  linarith only [h1, h2, h3]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
