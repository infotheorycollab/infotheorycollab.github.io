import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Central

/-! `C` is the least constant that the two spectral bounds give. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Real

/-- The tail distribution `(1/2, 1/2, 0)`. -/
def evenTail : Tail where
  a := sqrt (1/2)
  b := sqrt (1/2)
  c := 0
  ha := sqrt_nonneg _
  hb := sqrt_nonneg _
  hc := le_rfl
  sum := by rw [sq_sqrt (by norm_num)]; norm_num

lemma evenTail_m : evenTail.m = 2 := by
  have h : sqrt (1/2) ^ 2 = 1/2 := sq_sqrt (by norm_num)
  simp only [Tail.m, Tail.r, evenTail]
  nlinarith

lemma evenTail_A : evenTail.A = 1/3 := by
  have h := evenTail.A_eq
  rw [evenTail_m] at h; linarith

lemma evenTail_H : evenTail.H = 1 := by
  have h1 := evenTail.H_nat
  have h2 : log (sqrt (1/2)) = -(log 2) / 2 := by
    rw [log_sqrt (by norm_num), one_div, log_inv]
  have h3 : sqrt (1/2) ^ 2 = 1/2 := sq_sqrt (by norm_num)
  have h4 : (evenTail.a, evenTail.b, evenTail.c) = (sqrt (1/2), sqrt (1/2), 0) := rfl
  simp only [Prod.mk.injEq] at h4
  rw [h4.1, h4.2.1, h4.2.2, h2, h3] at h1
  have h5 := log_pos (by norm_num : (1:ℝ) < 2)
  have h6 : evenTail.H * log 2 = 1 * log 2 := by rw [h1]; ring
  exact mul_right_cancel₀ h5.ne' h6

/-- At the tail `(1/2,1/2,0)` and `p = p₀`, neither bound is below `C`. -/
theorem sharp_point : Cstar < p0 * evenTail.H ∧ Cstar < 1 - hb p0 ∧
    ∀ x, 2/25 ≤ x → x ≤ p0 →
      Cstar ≤ (evenTail.A - p0) * ((1 - hb x) / (evenTail.A - x)) -
        max (1 - hb p0 - p0 * evenTail.H) 0 := by
  have h1 := Cstar_bounds.2
  have h2 := p0_lower
  have h3 := p0_upper
  have h4 := p0_spec.2.2
  rw [evenTail_H, evenTail_A]
  refine ⟨by linarith, by linarith, fun x hx hx' => ?_⟩
  have h5 : max (1 - hb p0 - p0 * 1) 0 = 0 := max_eq_right (by linarith)
  rw [h5, sub_zero, Cstar]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [le_div_iff₀ (by linarith)]
  have h6 := hb_tangent (by linarith : 0 < x) (by linarith : x < 1) x0_pos (by linarith [x0_lt])
  have h7 := x0_tangent
  nlinarith

/-- No smaller constant follows from the two spectral bounds. -/
theorem scalar_sharp {c : ℝ} (h : ScalarBound c) : Cstar ≤ c := by
  obtain ⟨h1, h2, h3⟩ := sharp_point
  rcases h.2 evenTail p0 (by linarith [p0_lower]) (by rw [evenTail_A]; linarith [p0_upper]) with
    h4 | h4 | ⟨x, h5, h6, h7⟩
  · linarith
  · linarith
  · exact (h3 x h5 h6).trans h7

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
