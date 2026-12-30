import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Tangent
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Bounds

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real

theorem signed_triangle {A B C x d : ℝ} (hA : 0 < A) (hab : A ≤ B) (hbc : B ≤ C)
    (ha : A+B+C = π) (hx : 0.78 < x) (hd : 0 < d) (he : d ≤ 1) :
    0 ≤ cos A * signedG x (d*sin A) + cos B * signedG x (d*sin B) +
      cos C * signedG x (d*sin C) := by
  have hB := hA.trans_le hab
  have hC := hB.trans_le hbc
  have p := sin_pos_of_pos_of_lt_pi hA (by linarith)
  have q := sin_pos_of_pos_of_lt_pi hB (by linarith)
  have r := sin_pos_of_pos_of_lt_pi hC (by linarith)
  have hp : 0 < x := by linarith
  have a := cos_nonneg_of_mem_Icc (x := A) ⟨by linarith,by linarith⟩
  have b := cos_nonneg_of_mem_Icc (x := B) ⟨by linarith,by linarith⟩
  have m := mul_nonneg b (signed_nonneg hp (mul_pos hd q))
  by_cases h : 0 ≤ cos C
  · exact add_nonneg (add_nonneg (mul_nonneg a (signed_nonneg hp (mul_pos hd p))) m)
      (mul_nonneg h (signed_nonneg hp (mul_pos hd r)))
  have hc : π/2 < C := by
    by_contra! H
    exact h (cos_nonneg_of_mem_Icc ⟨by linarith,H⟩)
  have eq : -cos C = cos (A+B) := by rw [← cos_pi_sub,show π-C=A+B by linarith]
  have c := cos_le_cos_of_nonneg_of_le_pi hA.le (by linarith : A+B ≤ π) (by linarith)
  have ca := cos_le_cos_of_nonneg_of_le_pi hA.le (by linarith : π/4 ≤ π) (by linarith)
  rw [cos_pi_div_four] at ca
  have sq := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have cp : 0.7 ≤ cos A := by nlinarith [sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)]
  have sa : d*sin A ≤ sin A := mul_le_of_le_one_left p.le he
  have ab : d*sin A ≤ d*sin C := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [← sin_pi_sub C]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have sc := mul_le_one₀ he r.le (sin_le_one C)
  have ap : d*sin A < 0.78 := by nlinarith [sin_sq_add_cos_sq A]
  have ac := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*A)
    (by linarith : A+B ≤ π) (by linarith)
  rw [cos_two_mul] at ac
  have aux : -cos C ≤ 1-2*(d*sin A)^2 := by
    rw [eq]
    nlinarith [sin_sq_add_cos_sq A,mul_pos hd p]
  have pair := obtuse_pair hx (mul_pos hd p) ab sc ap cp (by linarith : 0 ≤ -cos C)
    (by rw [eq]; exact c) aux
  linarith

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
