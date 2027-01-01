module
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Concentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform thresholds and logarithmic factors of the large-rank lower bound. -/
@[expose] public section
noncomputable section
open Real Filter
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
variable {r B ε κ : ℝ}

lemma eventually_small : ∃ d₀ : ℕ, 20 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    log (d:ℝ)^4 ≤ (d:ℝ)/10^18 := by
  have hu := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/10^18)
  have h : ∀ᶠ d : ℕ in atTop, 20 ≤ d ∧ log (d:ℝ)^4 ≤ (d:ℝ)/10^18 := by
    filter_upwards [eventually_ge_atTop 20,tendsto_natCast_atTop_atTop.eventually hu] with d hd hh
    refine ⟨hd,?_⟩
    norm_num [Real.norm_eq_abs,Real.rpow_ofNat] at hh
    rw [abs_of_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))] at hh
    linarith
  obtain ⟨d₀,hd⟩ := eventually_atTop.1 h
  exact ⟨d₀,(hd d₀ le_rfl).1,fun d h => (hd d h).2⟩

lemma log_size (hr : 20 ≤ r) : 1 ≤ log r :=
  (le_log_iff_exp_le (by linarith : 0 < r)).mpr (by linarith [exp_one_lt_d9])

lemma choose_order (hr : 20 ≤ r) (hB : 0 ≤ B) (hB' : 4*B ≤ r) :
    ∃ k : ℕ, 0 < k ∧ B*√(8*(1/2:ℝ)^k) < 1/12 ∧
      32*(k:ℝ)^2 ≤ 10000*log r^2 := by
  have hl := log_size hr
  have ht : 1/2 < log 2 := by linarith [log_two_gt_d9]
  have ht' : 0 < log 2 := by linarith
  let n := ⌈log r/log 2⌉₊
  have hn : log r/log 2 ≤ (n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ) < log r/log 2+1 := Nat.ceil_lt_add_one (by positivity)
  have hs : r ≤ (2:ℝ)^n := by
    rw [← log_le_log_iff (by linarith : 0 < r) (by positivity),log_pow]
    exact (div_le_iff₀ ht').mp hn
  have hv : log r/log 2 ≤ 2*log r := (div_le_iff₀ ht').mpr (by nlinarith)
  refine ⟨2*n+10,by omega,?_,?_⟩
  · rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (by positivity), Real.sqrt_lt' (by positivity)]
    rw [one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc, div_lt_iff₀ (by positivity),pow_add,pow_mul']
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 4*B) (by positivity : (0:ℝ) ≤ 2^n) |>.mpr
      (hB'.trans hs),show (0:ℝ)<(2^n)^2 by positivity]
  push_cast
  nlinarith [show ((2:ℝ)*n+10)^2 ≤ (16*log r)^2 by gcongr;linarith]

lemma concentration_budget (hr : 20 ≤ r) (hB : 0 ≤ B) (hB' : 4*B ≤ r)
    (hu : log r^4 ≤ r/10^18) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 10000*log r^2) :
    B*(2*(phi a 2)^2+8) ≤ (r/1000)^2/24 := by
  have hp : phi a 2 ≤ 20000*log r^2 := by
    unfold phi
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+a*2)]
  have hl := log_size hr
  have hx : (phi a 2)^2 ≤ (20000*log r^2)^2 := by
    have hn : 0 ≤ phi a 2 := log_nonneg (by linarith)
    gcongr
  have hd : 1 ≤ log r^4 := one_le_pow₀ hl
  have hb : 2*(phi a 2)^2+8 ≤ r/10^8 := by linarith
  nlinarith [mul_le_mul hB' hb (by positivity) (by linarith : 0 ≤ r)]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
