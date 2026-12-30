import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateTournamentTails
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Summable pointwise tails at intermediate blocklengths in Theorem 5. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem exp_div_cube_monotone : MonotoneOn (fun x : ℝ => Real.exp x / x ^ 3) (Set.Ici 3) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => Real.exp y / y ^ 3)
      (Real.exp x * x ^ 2 * (x - 3) / (x ^ 3) ^ 2) x := by
    convert (Real.hasDerivAt_exp x).div ((hasDerivAt_id x).pow 3) (pow_ne_zero _ hx.ne') using 1
    · funext y; simp
    · simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, mul_one]
      ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx
    exact (hd x hx').continuousAt.continuousWithinAt
  · intro x hx
    have hx' : (3 : ℝ) ≤ x := interior_subset hx
    exact (hd x (by linarith)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : (3 : ℝ) ≤ x := interior_subset hx
    rw [(hd x (by linarith)).deriv]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx')) (by positivity)

/-- If the deviation is calibrated on the first intermediate length, the pointwise
exponential bound is summable over all subsequent intermediate lengths. -/
theorem intermediate_logRate_tail (hBLM : BoucheronLugosiMassartInput)
    {n t k J : ℕ} (hn : 2 ≤ n) (htn : 2 ^ (t - 1) ≤ n - 1) (ht : 1 < t)
    (htLarge : 6 * (1 + Real.log 2) ≤ Real.log (t : ℝ))
    (hJ : 1 ≤ J) (hJlog : 3 ≤ Real.log (J : ℝ)) (hJk : J ≤ k) (hkt : (k : ℝ) ≤ Real.sqrt t)
    (hJLarge : 3 / (J : ℝ) ≤ Real.exp (-1)) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hzJ : 108 * Real.log (J : ℝ) ^ 3 ≤ z ^ 2 * (J : ℝ)) :
    let f (ω : TournamentBits n) := spernerLogRate (tournamentOfBits n ω) k
    randomTournamentProb n (fun ω => |f ω - randomTournamentExpect n f| > z) ≤ 2 / (k : ℝ) ^ 3 := by
  intro f
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hJ.trans hJk
  have hJkR : (J : ℝ) ≤ k := by exact_mod_cast hJk
  have hlogk := Real.log_le_log hJR hJkR
  have hlogk₀ : 0 < Real.log (k : ℝ) := by linarith
  have hlogJ₀ : 0 < Real.log (J : ℝ) := by linarith
  have hq : 3 / (k : ℝ) ≤ Real.exp (-1) :=
    (div_le_div_of_nonneg_left (by norm_num) hJR hJkR).trans hJLarge
  refine (fixedLength_logRate_tail hBLM hn htn (hJ.trans hJk) ht htLarge hkR le_rfl hkt hq hz hz1).trans ?_
  have hReciprocal : (2 : ℝ) / (k : ℝ) ^ 3 = 2 * Real.exp (-(3 * Real.log (k : ℝ))) := by
    have hlog : Real.log ((k : ℝ) ^ (3 : ℕ)) = 3 * Real.log (k : ℝ) := by
      simpa only [Nat.cast_ofNat] using Real.log_pow (k : ℝ) 3
    rw [← hlog, Real.exp_neg, Real.exp_log (pow_pos hkR _), div_eq_mul_inv]
  rw [hReciprocal]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  suffices h : 3 * Real.log (k : ℝ) ≤ z ^ 2 / (3 * (3 / (k : ℝ) * (1 - Real.log (3 / (k : ℝ))) ^ 2)) by linarith
  have hstep := exp_div_cube_monotone hJlog (hJlog.trans hlogk) hlogk
  change Real.exp (Real.log (J : ℝ)) / Real.log (J : ℝ) ^ 3 ≤
    Real.exp (Real.log (k : ℝ)) / Real.log (k : ℝ) ^ 3 at hstep
  rw [Real.exp_log hJR, Real.exp_log hkR] at hstep
  have hco := mul_le_mul_of_nonneg_left hstep (sq_nonneg z)
  have hJdiv : 108 ≤ z ^ 2 * ((J : ℝ) / Real.log (J : ℝ) ^ 3) := by
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hlogJ₀ _)]
    exact hzJ
  have hkdiv : 108 * Real.log (k : ℝ) ^ 3 ≤ z ^ 2 * k := by
    simpa only [← mul_div_assoc, le_div_iff₀ (pow_pos hlogk₀ _)] using hJdiv.trans hco
  have hlin : 1 - Real.log (3 / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) := by
    rw [Real.log_div (by norm_num) hkR.ne']
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
  have hlin₀ : 0 < 1 - Real.log (3 / (k : ℝ)) := by
    have h := Real.log_le_log (by positivity : 0 < 3 / (k : ℝ)) hq
    rw [Real.log_exp] at h
    linarith
  rw [le_div_iff₀ (by positivity)]
  have hSq := pow_le_pow_left₀ hlin₀.le hlin 2
  rw [show 3 * Real.log (k : ℝ) * (3 * (3 / (k : ℝ) * (1 - Real.log (3 / (k : ℝ))) ^ 2)) =
      (27 * Real.log (k : ℝ) * (1 - Real.log (3 / (k : ℝ))) ^ 2) / (k : ℝ) by ring,
    div_le_iff₀ hkR]
  calc
    _ ≤ 27 * Real.log (k : ℝ) * (2 * Real.log (k : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = 108 * Real.log (k : ℝ) ^ 3 := by ring
    _ ≤ _ := hkdiv

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
