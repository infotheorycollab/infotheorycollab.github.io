import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Mixed
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Endpoint
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Ode

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

theorem endpoint_Ju :
    -1.099172 < deriv (flagJ (49/36)) (48/43) ∧
    deriv (flagJ (49/36)) (48/43) < -1.099170 := by
  have hw : (0:ℝ)<49/36 := by norm_num
  have hu : (0:ℝ)<48/43 := by norm_num
  have e := flagJ_euler hw hu
  have o := flagJ_ode hw hu
  obtain ⟨a,b⟩ := endpoint_J
  obtain ⟨c,d⟩ := endpoint_small_j
  constructor <;> linarith

theorem endpoint_Hu :
    -0.01751 < deriv (scalarH (49/36)) (48/43) ∧
    deriv (scalarH (49/36)) (48/43) < -0.01749 := by
  rw [H_deriv (by norm_num) (by norm_num)]
  obtain ⟨a,b⟩ := endpoint_Ju
  obtain ⟨c,d⟩ := tau_tight
  unfold simplexTau
  constructor
  · nlinarith [mul_pos (sub_pos.mpr d) (neg_pos.mpr (b.trans (by norm_num)))]
  · nlinarith [mul_pos (sub_pos.mpr c) (neg_pos.mpr (b.trans (by norm_num)))]

theorem endpoint_Q : 0.0008 < scalarQ (49/36) (49/36) := by
  have a := endpoint_J.1
  have b := endpoint_Hu.1
  have c := tau_tight.1
  unfold scalarQ
  rw [scalarH]
  unfold simplexTau
  nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr c)]

theorem Hu_increasing {u : ℝ} (hu : 0 < u) :
    StrictMonoOn (fun w => deriv (scalarH w) u) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro w hw
    exact (differentiableAt_of_deriv_ne_zero
      (positive_mixed (show 0 < w from hw) hu).ne').continuousAt.continuousWithinAt
  · intro w hw
    exact positive_mixed (interior_subset hw : w ∈ Ioi 0) hu

theorem Hu_negative {w : ℝ} (hw : 0 < w) (hv : w ≤ 49/36) :
    deriv (scalarH w) (48/43) < -0.017 := by
  have h := (Hu_increasing (u := 48/43) (by norm_num)).monotoneOn
    (show w ∈ Ioi (0:ℝ) from hw) (show (49:ℝ)/36 ∈ Ioi 0 by norm_num) hv
  exact lt_of_le_of_lt h (endpoint_Hu.2.trans (by norm_num))

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
