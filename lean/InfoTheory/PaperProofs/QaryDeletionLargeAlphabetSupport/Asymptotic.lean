import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Expansion
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Stationary

/-! Explicit expansion of the high-deletion limit for large alphabets. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

theorem log_one_add_bound {y : ℝ} (h : |y| ≤ 1 / 2) : |log (1 + y) - y| ≤ 2 * y ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hp : 0 < 1 + y := by linarith
  have a1 : log (1 + y) ≤ y := by linarith [log_le_sub_one_of_pos hp]
  have a2 := one_sub_inv_le_log_of_pos hp
  have a3 : y - 2 * y ^ 2 ≤ 1 - (1 + y)⁻¹ := by
    have : (1 + y)⁻¹ ≤ 1 - y + 2 * y ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 + 2 * y)]
    linarith
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]

theorem slope_bounds {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) :
    s / 2 - s ^ 2 / 3 ≤ slope s ∧ slope s ≤ s / 2 - s ^ 2 / 3 + s ^ 3 / 6 := by
  have a := mul_le_mul_of_nonneg_left (exp_neg_three hs.le) (by linarith : 0 ≤ 1 + s)
  have b := mul_le_mul_of_nonneg_left (exp_neg_four hs.le) (by linarith : 0 ≤ 1 + s)
  have c : 0 ≤ s ^ 4 * (1 - s) := mul_nonneg (by positivity) (by linarith)
  have hs4 : 0 < s ^ 4 := by positivity
  unfold slope
  rw [le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> nlinarith

theorem log_expm_bound {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) :
    |log (exp s - 1) - log s - s / 2| ≤ s ^ 2 / 2 := by
  have a1 := quadratic_le_exp_of_nonneg hs.le
  have a2 := exp_bound' hs.le h1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a2
  norm_num at a2
  have hz : 0 < exp s - 1 := by nlinarith
  rw [← log_div hz.ne' hs.ne']
  have b1 : 1 + s / 2 ≤ (exp s - 1) / s := by rw [le_div_iff₀ hs]; nlinarith
  have b2 : (exp s - 1) / s ≤ 1 + s / 2 + s ^ 2 / 2 := by
    rw [div_le_iff₀ hs]; nlinarith [pow_pos hs 3]
  have c1 := log_le_log (by positivity) b1
  have c2 := log_le_sub_one_of_pos (div_pos hz hs)
  have c3 := (abs_le.mp (log_one_add_bound (y := s / 2) (by rw [abs_of_pos (by positivity)]; linarith))).1
  rw [abs_le]; constructor <;> nlinarith

set_option maxHeartbeats 4000000 in
/-- The stationary repetition loss, with an explicit remainder. -/
theorem repLoss_expansion {B s : ℝ} (hB : 1024 ≤ B) (h1 : 2 / B ≤ s) (h2 : s ≤ 3 / B)
    (heq : (B + log (exp s - 1)) * slope s = 1) :
    |repLoss B s - (log B + 2 - log 2 + (-log B + log 2 - 5 / 3) / B)| ≤ 60 * (log B ^ 2 / B ^ 2) := by
  obtain ⟨hs, w1, w2, w3, w4, w5, w6, w7⟩ := window hB h1 h2
  have hB0 : 0 < B := by linarith
  have hBi : B * B⁻¹ = 1 := by field_simp
  have hBi0 : 0 < B⁻¹ := by positivity
  have hBi1 : B⁻¹ ≤ 1 / 1024 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hB
  set L := log B with hL
  set l := log (exp s - 1) with hl
  have hL6 : 6 ≤ L := by
    have : log 1024 ≤ L := log_le_log (by norm_num) hB
    have h3 : log 1024 = 10 * log 2 := by
      rw [show (1024:ℝ) = 2 ^ 10 by norm_num, log_pow]; norm_num
    linarith [log_two_gt_d9]
  have hLB := logB_le hB
  set e := L * B⁻¹ with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 100 := by
    rw [he]; calc L * B⁻¹ ≤ B / 100 * B⁻¹ := mul_le_mul_of_nonneg_right hLB hBi0.le
      _ = 1 / 100 := by field_simp
  have hEe : L ^ 2 / B ^ 2 = e ^ 2 := by rw [he]; field_simp
  have hb6 : 6 * B⁻¹ ≤ e := by rw [he]; nlinarith
  have hs3 : s ≤ 3 * B⁻¹ := by rw [← div_eq_mul_inv]; exact h2
  have hse : s ≤ e / 2 := by linarith
  have hs2 : s ^ 2 ≤ e ^ 2 / 4 := by nlinarith
  have hA : 0 < B + l := by linarith
  -- the loss in terms of the slope
  have hu : 0 < 1 - exp (-s) := by rw [sub_pos, exp_lt_one_iff]; linarith
  have hf : repLoss B s = 1 - l + (B + l) * rdef s := by
    have e1 : exp s - 1 = exp s * (1 - exp (-s)) := by rw [mul_sub, ← exp_add]; simp
    have hle : l = s + log (1 - exp (-s)) := by
      rw [hl, e1, log_mul (exp_pos _).ne' hu.ne', log_exp]
    have hh : hb (1 - exp (-s)) = s - (1 - exp (-s)) * l := by
      rw [hb, negMulLog, negMulLog, hle, show 1 - (1 - exp (-s)) = exp (-s) by ring, log_exp]; ring
    unfold repLoss; rw [hh]; unfold rdef; field_simp; ring
  obtain ⟨S1, S2⟩ := slope_bounds hs (by linarith)
  have R1 := rdef_lower hs
  have R2 := rdef_upper' hs
  have hs30 : 0 < s ^ 3 := by positivity
  have hs40 : s ^ 4 ≤ s ^ 3 := by nlinarith
  have c1 : |rdef s - slope s * (1 + s / 3)| ≤ s ^ 3 / 6 := by
    have k1 := mul_le_mul_of_nonneg_right S1 (by linarith : 0 ≤ 1 + s / 3)
    have k2 := mul_le_mul_of_nonneg_right S2 (by linarith : 0 ≤ 1 + s / 3)
    rw [abs_le]; constructor <;> nlinarith
  have c2 : |(B + l) * rdef s - (1 + s / 3)| ≤ s ^ 2 / 2 := by
    have : (B + l) * rdef s - (1 + s / 3) = (B + l) * (rdef s - slope s * (1 + s / 3)) := by
      linear_combination (1 + s / 3) * heq
    rw [this, abs_mul, abs_of_pos hA]
    calc (B + l) * |rdef s - slope s * (1 + s / 3)| ≤ B * (s ^ 3 / 6) :=
          mul_le_mul (by linarith) c1 (abs_nonneg _) hB0.le
      _ = (B * s) * (s ^ 2 / 6) := by ring
      _ ≤ 3 * (s ^ 2 / 6) := mul_le_mul_of_nonneg_right w3 (by positivity)
      _ = _ := by ring
  have c3 := log_expm_bound hs (by linarith)
  rw [← hl] at c3
  -- the logarithm of the stationarity equation
  have hS : 0 < slope s := by nlinarith
  set y1 := l * B⁻¹ with hy1
  set y2 := 2 * slope s / s - 1 with hy2
  have hlL : -L ≤ l := by
    have : log (1 / B) ≤ l := log_le_log (by positivity) (by
      refine le_trans ?_ (h1.trans w4)
      exact div_le_div_of_nonneg_right (by norm_num) hB0.le)
    rwa [one_div, log_inv] at this
  have y1b : |y1| ≤ e := by
    rw [abs_of_nonpos (by rw [hy1]; nlinarith)]; rw [hy1, he]; nlinarith
  have y2l : -(2 * s / 3) ≤ y2 := by
    have : 1 - 2 * s / 3 ≤ 2 * slope s / s := by rw [le_div_iff₀ hs]; nlinarith
    rw [hy2]; linarith
  have y2u : y2 ≤ -(2 * s / 3) + s ^ 2 / 3 := by
    rw [hy2, sub_le_iff_le_add, div_le_iff₀ hs]; nlinarith
  have y2b : |y2| ≤ s := by rw [abs_le]; constructor <;> nlinarith
  have d1 := log_one_add_bound (y1b.trans (by linarith))
  have d2 := log_one_add_bound (y2b.trans (by linarith))
  have q1 : y1 ^ 2 ≤ e ^ 2 := sq_le_sq' (by linarith [(abs_le.mp y1b).1]) (abs_le.mp y1b).2
  have q2 : y2 ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [(abs_le.mp y2b).1]) (abs_le.mp y2b).2
  have p1 : 0 < 1 + y1 := by linarith [(abs_le.mp y1b).1]
  have p2 : 0 < 1 + y2 := by linarith [(abs_le.mp y2b).1]
  have hlog : 0 = L + log (1 + y1) + (log s - log 2 + log (1 + y2)) := by
    have e1 : (B + l) * slope s = (B * (1 + y1)) * (s / 2 * (1 + y2)) := by
      rw [hy1, hy2]; field_simp; ring
    rw [heq] at e1
    have e2 := congrArg log e1
    rw [log_one, log_mul (by positivity) (by positivity), log_mul hB0.ne' p1.ne',
      log_mul (by positivity) p2.ne', log_div hs.ne' (by norm_num)] at e2
    exact e2
  obtain ⟨d1a, d1b⟩ := abs_le.mp d1
  obtain ⟨d2a, d2b⟩ := abs_le.mp d2
  obtain ⟨c2a, c2b⟩ := abs_le.mp c2
  obtain ⟨c3a, c3b⟩ := abs_le.mp c3
  -- `ln s`
  set z := log s - log 2 + L with hz
  have z1 : |z - (-y1 + 2 * s / 3)| ≤ 2 * e ^ 2 + 3 * s ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨z1a, z1b⟩ := abs_le.mp z1
  obtain ⟨y1a, y1c⟩ := abs_le.mp y1b
  have he2 : e ^ 2 ≤ e / 100 := by nlinarith
  have zb : |z| ≤ 3 / 2 * e := by rw [abs_le]; constructor <;> linarith
  -- `s` itself
  have hsz : s * B / 2 = exp z := by
    rw [hz, exp_add, exp_sub, exp_log hs, exp_log (by norm_num), exp_log hB0]; ring
  have zz := abs_exp_sub_one_le (x := z) (zb.trans (by linarith))
  rw [← hsz] at zz
  have s1 : |s - 2 * B⁻¹| ≤ e ^ 2 := by
    have : s - 2 * B⁻¹ = 2 * B⁻¹ * (s * B / 2 - 1) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc 2 * B⁻¹ * |s * B / 2 - 1| ≤ 2 * B⁻¹ * (3 * e) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ e ^ 2 := by nlinarith
  obtain ⟨s1a, s1b⟩ := abs_le.mp s1
  -- `l / B`
  have l1 : |l - (log 2 - L)| ≤ 3 * e := by rw [abs_le]; constructor <;> linarith
  have l2 : |y1 - (log 2 - L) * B⁻¹| ≤ e ^ 2 := by
    have : y1 - (log 2 - L) * B⁻¹ = B⁻¹ * (l - (log 2 - L)) := by rw [hy1]; ring
    rw [this, abs_mul, abs_of_pos hBi0]
    calc B⁻¹ * |l - (log 2 - L)| ≤ B⁻¹ * (3 * e) := mul_le_mul_of_nonneg_left l1 hBi0.le
      _ ≤ e ^ 2 := by nlinarith
  obtain ⟨l2a, l2b⟩ := abs_le.mp l2
  have hmain : L + 2 - log 2 + (-L + log 2 - 5 / 3) / B =
      L + 2 - log 2 + (log 2 - L) * B⁻¹ - 5 / 6 * (2 * B⁻¹) := by
    rw [div_eq_mul_inv]; ring
  rw [hf, hEe, hmain, abs_le]
  constructor <;> linarith

theorem hb_inv_le {B : ℝ} (hB : 1024 ≤ B) : hb (1 / exp B) ≤ 1 / B ^ 2 := by
  have hB0 : 0 < B := by linarith
  set v := 1 / exp B with hv
  have hv0 : 0 < v := by positivity
  have hv2 : v ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp B])
  have h1 : negMulLog v = v * B := by
    rw [negMulLog, hv, one_div, log_inv, log_exp]; ring
  have h2 : negMulLog (1 - v) ≤ v := by
    have h3 : 0 < 1 - v := by linarith
    have := one_sub_inv_le_log_of_pos h3
    have h4 := mul_le_mul_of_nonneg_left this h3.le
    rw [negMulLog]
    have h5 : (1 - v) * (1 - (1 - v)⁻¹) = -v := by field_simp; ring
    linarith
  have h3 := pow_div_factorial_le_exp B hB0.le 4
  have h4 : v * (B + 1) ≤ 1 / B ^ 2 := by
    rw [hv, div_mul_eq_mul_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    simp only [Nat.factorial] at h3
    norm_num at h3
    have h5 : (B + 1) * B ^ 2 ≤ B ^ 4 / 24 := by
      have : (B + 1) * 24 ≤ B ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg B)]
    linarith
  unfold hb
  rw [h1]
  linarith

theorem upper_error_le {B : ℝ} (hB : 1024 ≤ B) :
    log (exp 1 * (exp (B / 40) + 1)) / exp (B / 40) + (exp (B / 40) + 1) / exp (B / 40) ^ 2 ≤
      19200 / B ^ 2 := by
  have hB0 : 0 < B := by linarith
  set t := exp (B / 40) with ht
  have ht1 : 1 ≤ t := one_le_exp (by positivity)
  have ht0 : 0 < t := by linarith
  have h1 : log (exp 1 * (t + 1)) ≤ 2 + B / 40 := by
    rw [log_mul (exp_pos _).ne' (by positivity), log_exp]
    have : log (t + 1) ≤ log (t * 2) := log_le_log (by linarith) (by linarith)
    rw [log_mul ht0.ne' (by norm_num), ht, log_exp] at this
    linarith [log_two_lt_d9]
  have h2 : (t + 1) / t ^ 2 ≤ 2 / t := by
    rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
  have h3 := pow_div_factorial_le_exp (B / 40) (by positivity) 3
  rw [← ht] at h3
  simp only [Nat.factorial] at h3
  norm_num at h3
  calc _ ≤ (2 + B / 40) / t + 2 / t := add_le_add (div_le_div_of_nonneg_right h1 ht0.le) h2
    _ = (4 + B / 40) / t := by ring
    _ ≤ 19200 / B ^ 2 := by
      rw [div_le_div_iff₀ ht0 (by positivity)]
      have : (4 + B / 40) * B ^ 2 ≤ 2 * (B / 40) * B ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith

/-- Explicit large-alphabet expansion of the synchronization loss. -/
theorem loss_expansion {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (hB : 1024 ≤ log (Fintype.card α)) :
    |log (Fintype.card α) - ell α - (log (log (Fintype.card α)) + 2 - log 2 +
      (-log (log (Fintype.card α)) + log 2 - 5 / 3) / log (Fintype.card α))| ≤
      20000 * (log (log (Fintype.card α)) ^ 2 / log (Fintype.card α) ^ 2) := by
  obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, -⟩ :=
    QaryDeletionLargeAlphabet.existsUnique_repetition_stationary hB
  have hq0 : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  set B := log (Fintype.card α : ℝ) with hBd
  have hB0 : 0 < B := by linarith
  have hs := (window hB h1 h2).1
  have heq : (B + log (exp s - 1)) * slope s = 1 := by
    have hd : deriv QaryDeletionLargeAlphabet.repetitionDeficit s = slope s / s :=
      (rdef_deriv hs.ne').deriv
    rw [hd] at h3
    have h4 : (B + log (exp s - 1)) * s * (slope s / s) = (B + log (exp s - 1)) * slope s := by
      field_simp
    exact h4.symm.trans h3
  obtain ⟨g1, g2⟩ := power_sandwich (α := α) hB h1 h2 heq
  have et : (Fintype.card α : ℝ) ^ (1 / 40 : ℝ) = exp (B / 40) := by
    rw [rpow_def_of_pos hq0, ← hBd]; congr 1; ring
  rw [et] at g2
  have eq : (Fintype.card α : ℝ) = exp B := by rw [hBd, exp_log hq0]
  have g3 := hb_inv_le hB
  rw [← eq] at g3
  have g4 := upper_error_le hB
  have g5 := abs_le.mp (repLoss_expansion hB h1 h2 heq)
  have hL : 1 ≤ log B := by
    rw [le_log_iff_exp_le hB0]; linarith [exp_one_lt_d9]
  have g6 : 1 / B ^ 2 ≤ log B ^ 2 / B ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have g7 : 19200 / B ^ 2 = 19200 * (1 / B ^ 2) := by ring
  rw [abs_le]
  constructor <;> linarith [g5.1, g5.2]

end InfoTheory.PaperProofs.QaryDeletion
end
