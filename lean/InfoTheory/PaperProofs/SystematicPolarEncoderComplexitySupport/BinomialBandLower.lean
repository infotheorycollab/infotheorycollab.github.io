import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform quantitative lower bound for binomial weights near the mean. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private noncomputable def factorialKernel (n : ℕ) : ℝ :=
  ((n : ℝ) / Real.exp 1) ^ n

private theorem stirling_factorial_identity (n : ℕ) (hn : 0 < n) :
    Stirling.stirlingSeq n * (Real.sqrt (2 * n) * factorialKernel n) = (n.factorial : ℝ) := by
  unfold Stirling.stirlingSeq factorialKernel
  exact div_mul_cancel₀ _ (by positivity)

private theorem factorialKernel_pos (n : ℕ) (hn : 0 < n) : 0 < factorialKernel n := by
  unfold factorialKernel
  positivity

private theorem factorial_upper_at (j n : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    (j.factorial : ℝ) ≤ Stirling.stirlingSeq 1 * (Real.sqrt (2 * n) * factorialKernel j) := by
  have hS : Stirling.stirlingSeq j ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  have hkernel := factorialKernel_pos j hj
  have hroot : Real.sqrt (2 * (j : ℝ)) ≤ Real.sqrt (2 * (n : ℝ)) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (Nat.mul_le_mul_left 2 hjn)
  rw [← stirling_factorial_identity j hj]
  calc
    _ ≤ Stirling.stirlingSeq 1 * (Real.sqrt (2 * j) * factorialKernel j) :=
      mul_le_mul_of_nonneg_right hS (mul_nonneg (Real.sqrt_nonneg _) hkernel.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot hkernel.le)
      (Stirling.stirlingSeq'_pos 0).le

private theorem binomial_centered_power_bound {j k : ℕ} (hj : 0 < j) (hk : 0 < k) {C : ℝ}
    (hcenter : ((j : ℝ) - k) ^ 2 ≤ C * ((j : ℝ) + k)) :
    (2 * (j : ℝ) / ((j : ℝ) + k)) ^ j * (2 * (k : ℝ) / ((j : ℝ) + k)) ^ k ≤ Real.exp C := by
  let a := (j : ℝ)
  let b := (k : ℝ)
  have ha : 0 < a := by
    change (0 : ℝ) < j
    exact_mod_cast hj
  have hb : 0 < b := by
    change (0 : ℝ) < k
    exact_mod_cast hk
  let p := 2 * a / (a + b)
  let q := 2 * b / (a + b)
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hcalc : a * (p - 1) + b * (q - 1) = (a - b) ^ 2 / (a + b) := by
    dsimp [p, q]
    field_simp (disch := positivity)
    ring
  have hlog : Real.log (p ^ j * q ^ k) ≤ C := by
    rw [Real.log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ hq.ne'), Real.log_pow, Real.log_pow]
    change a * Real.log p + b * Real.log q ≤ C
    calc
      _ ≤ a * (p - 1) + b * (q - 1) := add_le_add
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) ha.le)
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) hb.le)
      _ ≤ C := hcalc ▸ (div_le_iff₀ (add_pos ha hb)).2 hcenter
  exact (Real.log_le_log_iff (by positivity : 0 < p ^ j * q ^ k) (Real.exp_pos C)).mp (by
    rwa [Real.log_exp])

private theorem factorialKernel_pair_bound {j k : ℕ} (hj : 0 < j) (hk : 0 < k) {C : ℝ}
    (hcenter : ((j : ℝ) - k) ^ 2 ≤ C * ((j : ℝ) + k)) :
    (2 : ℝ) ^ (j + k) * factorialKernel j * factorialKernel k ≤
      factorialKernel (j + k) * Real.exp C := by
  have hab : (0 : ℝ) < (j : ℝ) + k := by positivity
  have h (x : ℝ) : 2 * (x / Real.exp 1) =
      (((j : ℝ) + k) / Real.exp 1) * (2 * x / ((j : ℝ) + k)) := by
    field_simp (disch := positivity)
  calc
    _ = (2 * ((j : ℝ) / Real.exp 1)) ^ j * (2 * ((k : ℝ) / Real.exp 1)) ^ k := by
      simp only [factorialKernel, pow_add, mul_pow]
      ring
    _ = factorialKernel (j + k) *
        ((2 * (j : ℝ) / ((j : ℝ) + k)) ^ j * (2 * (k : ℝ) / ((j : ℝ) + k)) ^ k) := by
      rw [h (j : ℝ), h (k : ℝ)]
      simp only [factorialKernel, Nat.cast_add, pow_add, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (binomial_centered_power_bound hj hk hcenter)
      (factorialKernel_pos _ (Nat.add_pos_left hj k)).le

/-- Each positive interior layer whose squared deviation from the mean
is at most `C n / 4` has binomial mass at least a constant times `1 / sqrt n`. -/
theorem binomial_mass_lower_near_center {j k : ℕ} (hj : 0 < j) (hk : 0 < k) {C : ℝ}
    (hcenter : ((j : ℝ) - k) ^ 2 ≤ C * ((j : ℝ) + k)) :
    Real.sqrt Real.pi / (Stirling.stirlingSeq 1 ^ 2 * Real.exp C) /
        Real.sqrt (2 * ((j : ℝ) + k)) ≤
      ((j + k).choose j : ℝ) / 2 ^ (j + k) := by
  let n := j + k
  let l := Real.sqrt Real.pi
  let u := Stirling.stirlingSeq 1
  let R := Real.sqrt (2 * (n : ℝ))
  let P := ((j + k).choose j : ℝ) / 2 ^ (j + k)
  rw [← Nat.cast_add]
  change l / (u ^ 2 * Real.exp C) / R ≤ P
  have hn : 0 < n := Nat.add_pos_left hj k
  have hu : 0 < u := Stirling.stirlingSeq'_pos 0
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < factorialKernel n := factorialKernel_pos _ hn
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hjf : (j.factorial : ℝ) ≤ u * (R * factorialKernel j) :=
    factorial_upper_at j n hj (Nat.le_add_right j k)
  have hkf : (k.factorial : ℝ) ≤ u * (R * factorialKernel k) :=
    factorial_upper_at k n hk (Nat.le_add_left k j)
  have hsub : n - j = k := Nat.add_sub_cancel_left j k
  have hchoose : (n.choose j : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) = n.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ n from Nat.le_add_right j k)
    rw [hsub] at h
    exact_mod_cast h
  have hpower : (2 : ℝ) ^ n * factorialKernel j * factorialKernel k ≤ factorialKernel n * Real.exp C :=
    factorialKernel_pair_bound hj hk hcenter
  have hnum : l * (R * factorialKernel n) ≤ (n.factorial : ℝ) := by
    rw [← stirling_factorial_identity n hn]
    exact mul_le_mul_of_nonneg_right (Stirling.sqrt_pi_le_stirlingSeq hn.ne') (by positivity)
  have hden : (2 : ℝ) ^ n * j.factorial * k.factorial ≤
      u ^ 2 * R ^ 2 * (factorialKernel n * Real.exp C) := by
    calc
      _ ≤ (2 : ℝ) ^ n * (u * (R * factorialKernel j)) * (u * (R * factorialKernel k)) := by
        have hjpos := factorialKernel_pos j hj
        gcongr <;> positivity
      _ = u ^ 2 * R ^ 2 * ((2 : ℝ) ^ n * factorialKernel j * factorialKernel k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
  have hmul : l * (R * factorialKernel n) ≤ (P * (u ^ 2 * Real.exp C * R)) * (R * factorialKernel n) := by
    calc
      _ ≤ (n.factorial : ℝ) := hnum
      _ = P * ((2 : ℝ) ^ n * j.factorial * k.factorial) := by
        rw [← hchoose]
        change _ = ((n.choose j : ℝ) / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * j.factorial * k.factorial)
        field_simp
        <;> ring
      _ ≤ P * (u ^ 2 * R ^ 2 * (factorialKernel n * Real.exp C)) :=
        mul_le_mul_of_nonneg_left hden hP
      _ = _ := by ring
  have hmain := le_of_mul_le_mul_right hmul (mul_pos hR hK)
  rw [div_div]
  exact (div_le_iff₀ (by positivity)).2 hmain

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
