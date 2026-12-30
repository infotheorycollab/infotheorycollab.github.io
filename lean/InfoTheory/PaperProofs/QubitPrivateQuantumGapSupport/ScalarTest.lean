import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Interp
import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.ThreeOutcome

/-! A sufficient test for the one-variable inequality. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Real

/-- The conclusion of the scalar inequality for one tail distribution. -/
def Good (C : ℝ) (q : Tail) : Prop := ∀ p : ℝ, 0 < p → p < q.A →
  p * q.H ≤ C ∨ 1 - hb p ≤ C ∨ ∃ x, 2/25 ≤ x ∧ x ≤ p ∧
    (q.A - p) * ((1 - hb x) / (q.A - x)) - max (1 - hb p - p * q.H) 0 ≤ C

/-- Slope of the binary entropy, in bits. -/
def sl (p : ℝ) : ℝ := (log (1 - p) - log p) / log 2

/-- The binary entropy lies below its tangents. -/
lemma hb_tangent {p u : ℝ} (p0 : 0 < p) (p1 : p < 1) (u0 : 0 < u) (u1 : u < 1) :
    hb p ≤ hb u + sl u * (p - u) := by
  have h1 := log_le_sub_one_of_pos (div_pos u0 p0)
  have h2 := log_le_sub_one_of_pos (div_pos (sub_pos.mpr u1) (sub_pos.mpr p1))
  rw [log_div u0.ne' p0.ne'] at h1
  rw [log_div (sub_pos.mpr u1).ne' (sub_pos.mpr p1).ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 p0.le
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_pos.mpr p1).le
  have e3 : p * (u / p - 1) = u - p := by field_simp
  have e4 : (1 - p) * ((1 - u) / (1 - p) - 1) = p - u := by
    have := (sub_pos.mpr p1).ne'
    field_simp; ring
  rw [e3] at h3; rw [e4] at h4
  have hr : hb u + sl u * (p - u) =
      (-(p * log u) - (1 - p) * log (1 - u)) / log 2 := by
    rw [hb, sl, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
    field_simp; ring
  rw [hr, hb, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  apply div_le_div_of_nonneg_right _ log2_pos.le
  linarith

/-- The scalar test. -/
theorem scalar_test {q : Tail} {c D B L x u : ℝ} (hx : 2/25 ≤ x) (hxu : x < u) (huD : u < D)
    (hD : D ≤ 1/2) (hA : q.A ≤ D) (hH : q.H ≤ B) (hxB : x * B ≤ c) (hu : hb u + u * B ≤ 1)
    (hL : L ≤ sl u + B) (hLx : 1 - hb x ≤ L * (D - x)) (hc : (D - u) * L ≤ c) : Good c q := by
  intro p p0 pA
  have hx0 : 0 < x := by linarith
  rcases le_or_gt p x with hpx | hpx
  · left
    have hB : 0 ≤ q.H := by
      have nn (z : ℝ) (hz : z^2 ≤ 1) : 0 ≤ negPLogP (z^2) := by
        rw [negPLogP_eq (sq_nonneg z)]
        exact div_nonneg (negMulLog_nonneg (sq_nonneg z) hz) log2_pos.le
      have hs := q.sum
      exact add_nonneg (add_nonneg (nn _ (by nlinarith [sq_nonneg q.b, sq_nonneg q.c]))
        (nn _ (by nlinarith [sq_nonneg q.a, sq_nonneg q.c])))
        (nn _ (by nlinarith [sq_nonneg q.a, sq_nonneg q.b]))
    calc p * q.H ≤ x * q.H := mul_le_mul_of_nonneg_right hpx hB
      _ ≤ x * B := mul_le_mul_of_nonneg_left hH hx0.le
      _ ≤ c := hxB
  right; right
  refine ⟨x, hx, hpx.le, ?_⟩
  have hbx := hb_le_one x
  have hDx : 0 < D - x := by linarith
  have hAx : 0 < q.A - x := by linarith
  have L0 : 0 ≤ L := by
    by_contra! h
    nlinarith
  -- replace the extendibility point by its upper bound
  have h1 : (q.A - p) * ((1 - hb x) / (q.A - x)) ≤ (D - p) * L := by
    rw [← mul_div_assoc, div_le_iff₀ hAx]
    have e1 : (q.A - p) * (1 - hb x) ≤ (q.A - p) * (L * (D - x)) :=
      mul_le_mul_of_nonneg_left hLx (by linarith)
    have e2 : 0 ≤ L * ((D - q.A) * (p - x)) :=
      mul_nonneg L0 (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have hm0 := le_max_right (1 - hb p - p * q.H) 0
  have hm1 := le_max_left (1 - hb p - p * q.H) 0
  rcases le_or_gt u p with hup | hup
  · have : (D - p) * L ≤ (D - u) * L := mul_le_mul_of_nonneg_right (by linarith) L0
    linarith
  · have ht := hb_tangent p0 (by linarith : p < 1) (by linarith : 0 < u) (by linarith : u < 1)
    have hpH : p * q.H ≤ p * B := mul_le_mul_of_nonneg_left hH p0.le
    have hsl := mul_le_mul_of_nonneg_left hL (sub_pos.mpr hup).le
    nlinarith

def Bn (t : ℝ) : ℝ := log (2 + t^2) - 2 * t^2 / (2 + t^2) * log t

lemma Bt_eq (t : ℝ) : Bt t = Bn t / log 2 := by
  rw [Bt, Bn]; congr 1; ring

/-- Gibbs' inequality for the family `(1, 1, t ^ 2)`. -/
lemma Bn_mono {t T : ℝ} (h0 : 0 < t) (h : t ≤ T) (h1 : T ≤ 1) : Bn t ≤ Bn T := by
  have hT : 0 < T := h0.trans_le h
  have hw : 0 < 2 + t^2 := by positivity
  have hW : 0 < 2 + T^2 := by positivity
  have g1 := log_le_sub_one_of_pos (div_pos hw hW)
  rw [log_div hw.ne' hW.ne'] at g1
  have g2 := log_le_sub_one_of_pos (div_pos (mul_pos (pow_pos hT 2) hw) (mul_pos hW (pow_pos h0 2)))
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) hw.ne',
    log_mul hW.ne' (by positivity), log_pow, log_pow] at g2
  push_cast at g2
  have g3 : 2 * (log (2 + t^2) - log (2 + T^2)) +
      t^2 * (2 * log T + log (2 + t^2) - (log (2 + T^2) + 2 * log t)) ≤ 0 := by
    have e1 : 2 * ((2 + t^2) / (2 + T^2) - 1) +
        t^2 * (T^2 * (2 + t^2) / ((2 + T^2) * t^2) - 1) = 0 := by field_simp; ring
    have := mul_le_mul_of_nonneg_left g2 (sq_nonneg t)
    linarith
  have hlT : log T ≤ 0 := log_nonpos hT.le h1
  have hfrac : t^2 / (2 + t^2) ≤ T^2 / (2 + T^2) := by
    rw [div_le_div_iff₀ hw hW]
    have := pow_le_pow_left₀ h0.le h 2
    linarith
  have s1 : Bn t ≤ log (2 + T^2) - 2 * t^2 / (2 + t^2) * log T := by
    unfold Bn
    have e : 2 * t^2 / (2 + t^2) * (log t - log T) = (2 * t^2 * (log t - log T)) / (2 + t^2) := by ring
    have : log (2 + t^2) - log (2 + T^2) ≤ 2 * t^2 / (2 + t^2) * (log t - log T) := by
      rw [e, le_div_iff₀ hw]; linarith
    linarith
  refine s1.trans ?_
  unfold Bn
  have e2 : 2 * t^2 / (2 + t^2) = 2 * (t^2 / (2 + t^2)) := by ring
  have e3 : 2 * T^2 / (2 + T^2) = 2 * (T^2 / (2 + T^2)) := by ring
  rw [e2, e3]
  nlinarith

lemma mt_mono {t T : ℝ} (h0 : 0 ≤ t) (h : t ≤ T) (h1 : T ≤ 1) : mt t ≤ mt T := by
  rw [mt, mt, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (2 + T)^2 * (2 + t^2) - (2 + t)^2 * (2 + T^2) =
      (T - t) * (8 - 2 * (t + T) - 4 * (t * T)) := by ring
  have h2 : t * T ≤ 1 := by nlinarith
  have := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 8 - 2 * (t + T) - 4 * (t * T))
  linarith

/-- One cell of the certificate. All conditions are linear in logarithms of rationals. -/
theorem cell {q : Tail} {t tl tr D x u L c : ℝ} (hm : q.m = mt t) (hH : q.H ≤ Bt t)
    (h0 : 0 < tl) (hl : tl ≤ t) (hr : t ≤ tr) (h1 : tr ≤ 1)
    (hD : 1 ≤ D * (1 + mt tl)) (hD' : D ≤ 1/2) (hx : 2/25 ≤ x) (hxu : x < u) (huD : u < D)
    (n1 : x * Bn tr ≤ c * log 2)
    (n2 : -(u * log u) - (1 - u) * log (1 - u) + u * Bn tr ≤ log 2)
    (n3 : L ≤ log (1 - u) - log u + Bn tr)
    (n4 : log 2 + x * log x + (1 - x) * log (1 - x) ≤ L * (D - x))
    (n5 : (D - u) * L ≤ c * log 2) : Good c q := by
  have l2 := log2_pos
  have hA : q.A ≤ D := by
    have h2 := mt_mono h0.le hl (hr.trans h1)
    have h3 := q.m_ge
    have hD0 : 0 < D := by linarith
    unfold Tail.A
    rw [div_le_iff₀ (by linarith), hm]
    exact hD.trans (mul_le_mul_of_nonneg_left (by linarith) hD0.le)
  have hB : q.H ≤ Bn tr / log 2 := by
    refine hH.trans ?_
    rw [Bt_eq]
    exact div_le_div_of_nonneg_right (Bn_mono (h0.trans_le hl) hr h1) l2.le
  have he (p : ℝ) : hb p = (-(p * log p) - (1 - p) * log (1 - p)) / log 2 := by
    rw [hb, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
    congr 1; ring
  refine scalar_test (B := Bn tr / log 2) (L := L / log 2) hx hxu huD hD' hA hB ?_ ?_ ?_ ?_ ?_
  · rw [← mul_div_assoc, div_le_iff₀ l2]; exact n1
  · rw [he, ← mul_div_assoc, ← add_div, div_le_one l2]; exact n2
  · rw [sl, ← add_div]; exact div_le_div_of_nonneg_right n3 l2.le
  · rw [he]
    have e : 1 - (-(x * log x) - (1 - x) * log (1 - x)) / log 2 =
        (log 2 + x * log x + (1 - x) * log (1 - x)) / log 2 := by field_simp; ring
    rw [e, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right n4 l2.le
  · rw [← mul_div_assoc, div_le_iff₀ l2]; exact n5

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
