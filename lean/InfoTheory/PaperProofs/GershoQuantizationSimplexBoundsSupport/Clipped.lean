import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Sides

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real MeasureTheory Set

theorem triangleT_le {A B C u : ℝ} (hA : 0 < A) (hab : A ≤ B) (hbc : B ≤ C)
    (ha : A+B+C = π) (hu : 0 < u) :
    triangleT A B C u ≤ u := by
  have h := triangle_squares ha
  have h1 : cos A^2 + cos B^2 + cos C^2 + 2*cos A*cos B*cos C = 1 := by
    linarith [sin_sq_add_cos_sq A,sin_sq_add_cos_sq B,sin_sq_add_cos_sq C]
  have h2 : 2*cos A*cos B*cos C ≤ 1/4 := by
    rcases le_total (cos C) 0 with hc|hc
    · have a := cos_nonneg_of_mem_Icc (x := A) ⟨by linarith,by linarith⟩
      have b := cos_nonneg_of_mem_Icc (x := B) ⟨by linarith,by linarith⟩
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc).trans (by norm_num)
    have h3 : 2*cos A*cos B ≤ 1 - cos C := by
      apply le_of_mul_le_mul_left _ (show 0 < 1+cos C by positivity)
      nlinarith [sq_nonneg (cos A-cos B)]
    nlinarith [mul_le_mul_of_nonneg_right h3 hc,sq_nonneg (cos C-1/2)]
  unfold triangleT
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_left h2 hu.le]

theorem side_cont {s A : ℝ} (hs : 0 < s) (hA : 0 < sin A) :
    Continuous (fun z : ℝ => sideValue (s^2+z^2) s A) := by
  unfold sideValue flux
  fun_prop (disch := intro z; positivity)

theorem clipped_edge {A B C s a b : ℝ} (hA : 0 < A) (hab : A ≤ B) (hbc : B ≤ C)
    (ha : A+B+C = π) (hs : 0 < s) (h : a ≤ b) (lo : s^2+a^2 ≤ 49/36)
    (hi : s^2+b^2 ≤ 49/36) :
    edgePrimitive (s^2) (triangleT A B C (s^2)) b -
      edgePrimitive (s^2) (triangleT A B C (s^2)) a ≤
      ∫ z in a..b, weightedFlux A B C (s^2+z^2) s := by
  have p := sin_pos_of_pos_of_lt_pi hA (by linarith)
  have q := sin_pos_of_pos_of_lt_pi (hA.trans_le hab) (by linarith)
  have r := sin_pos_of_pos_of_lt_pi (hA.trans_le (hab.trans hbc)) (by linarith)
  have cf : Continuous (fun z : ℝ => weightedFlux A B C (s^2+z^2) s) :=
    (((side_cont hs p).add (side_cont hs q)).add (side_cont hs r)).div_const _
  have hu := sq_pos_of_pos hs
  have ht := triangleT_le hA hab hbc ha hu
  apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico
    (g' := deriv (edgePrimitive (s^2) (triangleT A B C (s^2)))) h
  · exact fun z _ => (edgePrimitive_deriv hu _ z).continuousAt.continuousWithinAt
  · exact fun z _ => (edgePrimitive_deriv hu _ z).differentiableAt.hasDerivAt.hasDerivWithinAt
  · exact cf.continuousOn.integrableOn_Icc
  · intro z hz
    have hv : s^2+z^2 ≤ 49/36 := by
      rcases le_total z 0 with hn|hp
      · nlinarith [hz.1]
      · nlinarith [hz.2]
    exact (edge_reduction hu ht hv).1.trans
      (edge_tangent hA hab hbc ha hs (le_add_of_nonneg_right (sq_nonneg z)) hv)

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
