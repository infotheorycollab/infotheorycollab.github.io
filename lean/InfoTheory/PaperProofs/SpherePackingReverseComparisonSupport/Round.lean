import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Fubini

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Metric Module

abbrev H (m : ℕ) := WithLp 2 (ℝ × E m)

def round (m : ℕ) (b r : ℝ) : Set (ℝ × E m) :=
  {p | (p.1-b)^2 + ‖p.2‖^2 < r^2}

theorem dimH (m : ℕ) : finrank ℝ (H m) = m+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × E m)).finrank_eq]
  simp [finrank_prod, E, Nat.add_comm]

theorem round_volume (m : ℕ) (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (round m b r) = r^m.succ * v (m+1) := by
  let f := @WithLp.toLp 2 (ℝ × E m)
  have he : round m b r = f ⁻¹' ball (f (b,0)) r := by
    ext p
    rw [Set.mem_preimage, mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr,
      WithLp.prod_norm_sq_eq_of_L2]
    change (p.1-b)^2 + ‖p.2‖^2 < r^2 ↔ ‖p.1-b‖^2 + ‖p.2-0‖^2 < r^2
    rw [sub_zero, Real.norm_eq_abs, sq_abs]
  rw [he, Measure.real, (WithLp.volume_preserving_toLp ℝ (E m)).measure_preimage
    measurableSet_ball.nullMeasurableSet, InnerProductSpace.volume_ball, dimH,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (show 0 ≤ (√π)^(m+1)/Gamma (((m+1:ℕ):ℝ)/2+1) from (v_pos _).le)]
  rfl

theorem round_finite (m : ℕ) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    volume (round m b r) ≠ ⊤ := by
  intro h
  have he := round_volume m b hr.le
  rw [Measure.real, h, ENNReal.toReal_top] at he
  exact (mul_pos (pow_pos hr _) (v_pos _)).ne he

open Lean in
run_cmd do
  for result in [``dimH, ``round_volume, ``round_finite] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
