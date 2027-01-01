import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.ControlledHierarchy

/-! A weighted trace estimate for the off-support blocks of a positive operator. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma phase_norm (z : ℂ) : ∃ w : ℂ, w * star w = 1 ∧ w * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1,by simp,by simp [hz]⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := by positivity
  refine ⟨star z / (‖z‖ : ℂ),?_,?_⟩
  · rw [star_div₀,star_star,show star (‖z‖ : ℂ) = _ from Complex.conj_ofReal _]
    field_simp
    exact complex_star_mul_self _
  · field_simp
    exact complex_star_mul_self _

lemma trace_young {C : Matrix ι ι ℂ} (hc : C.PosSemidef)
    (X Y : Matrix ι ι ℂ) (q : ℝ) :
    2*q*‖(X*C*Yᴴ).trace‖ ≤ (X*C*Xᴴ).trace.re + q^2 * (Y*C*Yᴴ).trace.re := by
  obtain ⟨w,hw,hz⟩ := phase_norm (X*C*Yᴴ).trace
  have hs := congrArg star hz
  rw [star_mul,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hc.isHermitian.eq,
    ← Matrix.mul_assoc, show star (‖(X*C*Yᴴ).trace‖ : ℂ) = _ from Complex.conj_ofReal _] at hs
  have ha := trace_posSemidef_nonneg (hc.mul_mul_conjTranspose_same (w • X - (q:ℂ) • Y))
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
    show star (q:ℂ) = (q:ℂ) by simp] at ha
  rw [mul_sub,← mul_assoc (star w) w,mul_comm (star w) w,hw,one_mul,mul_left_comm (star w) (q:ℂ),hz,mul_comm (star w),hs] at ha
  simp at ha
  linarith

lemma trace_contraction {C : Matrix ι ι ℂ} (hc : C.PosSemidef)
    {N : Matrix ι ι ℂ} {L : ℝ}
    (hN : (((L^2:ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Nᴴ*N).PosSemidef) :
    (N*C*Nᴴ).trace.re ≤ L^2 * C.trace.re := by
  have h := trace_mul_posSemidef_nonneg hN hc
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,
    Matrix.mul_assoc,Matrix.trace_mul_comm Nᴴ,smul_eq_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  exact sub_nonneg.mp h

lemma leakage_cross {C : Matrix ι ι ℂ} (hc : C.PosSemidef)
    {N : Matrix ι ι ℂ} {L : ℝ} (hL : 0 < L)
    (hN : (((L^2:ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Nᴴ*N).PosSemidef)
    (X Y : Matrix ι ι ℂ) {q : ℝ} (hq : 0 < q) :
    2*‖(N*(X*C*Yᴴ)).trace‖ ≤ L * ((X*C*Xᴴ).trace.re / q + q * (Y*C*Yᴴ).trace.re) := by
  have h := trace_young hc (N*X) Y (L*q)
  have h1 := trace_contraction (hc.mul_mul_conjTranspose_same X) hN
  rw [Matrix.conjTranspose_mul] at h
  simp only [Matrix.mul_assoc] at h h1 ⊢
  apply le_of_mul_le_mul_left _ (show 0 < L*q by positivity)
  field_simp
  nlinarith

lemma leakage_estimate {C : Matrix ι ι ℂ} (hc : C.PosSemidef)
    {N : Matrix ι ι ℂ} {L : ℝ} (hL : 0 < L)
    (hN : (((L^2:ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Nᴴ*N).PosSemidef)
    (hz : (N*C).trace = 0) {P : Matrix ι ι ℂ}
    (hp : P.IsHermitian) (hp2 : P*P = P) {q : ℝ} (hq : 0 < q) :
    ‖(N*(P*C*P)).trace‖ ≤ L * ((P*C).trace.re / q + (1+q) * (C.trace.re - (P*C).trace.re)) := by
  let Q := 1-P
  have hQ : Qᴴ = Q := by simp [Q,hp.eq]
  have hQ2 : Q*Q = Q := by simp [Q,Matrix.sub_mul,Matrix.mul_sub,hp2]
  have h1 := leakage_cross hc hL hN P Q hq
  have h2 := leakage_cross hc hL hN Q P (inv_pos.mpr hq)
  have h3 := leakage_cross hc hL hN Q Q zero_lt_one
  have hp3 : (P*C*P).trace = (P*C).trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hp2]
  have hQ3 : (Q*C*Q).trace = C.trace - (P*C).trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hQ2]
    simp [Q,Matrix.sub_mul]
  simp only [hp.eq,hQ,hp3,hQ3,Complex.sub_re,div_inv_eq_mul,inv_mul_eq_div,one_mul,div_one] at h1 h2 h3
  have he : (N*(P*C*P)).trace =
      -((N*(P*C*Q)).trace + (N*(Q*C*P)).trace + (N*(Q*C*Q)).trace) := by
    simp only [Q,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.trace_sub,hz]
    abel
  rw [he,norm_neg]
  apply le_trans (norm_add_le _ _)
  apply le_trans (add_le_add_left (norm_add_le _ _) _)
  linarith

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
