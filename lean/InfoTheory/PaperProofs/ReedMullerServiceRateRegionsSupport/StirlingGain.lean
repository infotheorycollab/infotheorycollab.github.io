module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Correction
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform Stirling estimates near the transition

A fixed additive perturbation of the row index costs a bounded
amount in logarithmic coordinates. The square-root factors then
cancel in the ratio of two binomial coefficients.
-/

@[expose] public section
open Real
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r d l n : ℕ}

noncomputable def slope : ℝ := 4-2*√2
noncomputable def gainBase : ℝ := slope ^ slope / (4*(slope-1)^(slope-1))

theorem slope_properties :
    (1:ℝ)/6 ≤ slope-1 ∧ slope-1 ≤ 1/5 ∧ (slope-1)^2 - 6*(slope-1) + 1 = 0 := by
  unfold slope
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h' := Real.sqrt_nonneg 2
  refine ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem gainBase_pos : 0 < gainBase := by
  have h := slope_properties.1
  have h₁ : 0 < slope := by linarith
  have h₂ : 0 < slope-1 := by linarith
  unfold gainBase
  positivity

theorem log_factorial_error (hn : 1 ≤ n) :
    |log (n.factorial:ℝ) - (((n:ℝ)+1/2)*log n - n)| ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Stirling.log_stirlingSeq_formula n
  rw [Real.log_mul (by norm_num) hn'.ne',Real.log_div hn'.ne' (by positivity),log_exp] at h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hu : log (Stirling.stirlingSeq (n+1)) ≤ log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one,log_div (by positivity) (by positivity),log_exp,
    log_sqrt (by norm_num)] at hu
  have hl := Stirling.log_stirlingSeq_bounded_by_constant n
  rw [abs_le]
  constructor <;> linarith

theorem scaled_log (hn : 1 ≤ n) (hd : 1 ≤ d) {x : ℝ} (hx : 1/8 ≤ x) (hx' : x ≤ 2)
    (hl : x*d-5 ≤ n) (hu : (n:ℝ) ≤ x*d) :
    |log (n.factorial:ℝ) - (((n:ℝ)+1/2)*log d + x*d*log x - n)| ≤ 50 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have xp : 0 < x := by linarith
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : log x ≤ 1 := by linarith [log_le_sub_one_of_pos xp]
  have h₂ : -7 ≤ log x := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr xp)
    rw [log_inv] at h
    have h' : x⁻¹ ≤ 8 := by rw [inv_le_iff_one_le_mul₀ xp]; linarith
    linarith
  have h₃ : log n ≤ log x + log d := by
    rw [← Real.log_mul xp.ne' dp.ne']
    exact log_le_log np hu
  have h₄ : (n:ℝ)*(log x+log d-log n) ≤ 5 := by
    have h := log_le_sub_one_of_pos (div_pos (mul_pos xp dp) np)
    rw [log_div (by positivity) np.ne',Real.log_mul xp.ne' dp.ne',le_sub_iff_add_le,
      le_div_iff₀ np] at h
    linarith
  have h₅ : log x+log d-log n ≤ 5 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₃)]
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp (log_factorial_error hn)
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₂),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₁),
    mul_nonneg np.le (sub_nonneg.mpr h₃)]

theorem choose_log (hd : 64 ≤ d) {x : ℝ} (hx : 1+1/8 ≤ x) (hx' : x ≤ 2)
    (hl : x*d-5 ≤ l) (hu : (l:ℝ) ≤ x*d) :
    |log (l.choose d:ℝ) + log d/2 - (d:ℝ)*(x*log x-(x-1)*log (x-1))| ≤ 150 := by
  have hd' : (64:ℝ) ≤ d := by exact_mod_cast hd
  have he : d < l := by
    have h : (d:ℝ) < l := by nlinarith
    exact_mod_cast h
  have h₁ := abs_le.mp (scaled_log (by omega : 1 ≤ l) (by omega : 1 ≤ d)
    (by linarith : 1/8 ≤ x) hx' hl hu)
  have h₂ := abs_le.mp (scaled_log (by omega : 1 ≤ d) (by omega : 1 ≤ d)
    (by norm_num : (1:ℝ)/8 ≤ 1) (by norm_num) (by linarith) (by linarith))
  rw [log_one] at h₂
  have h₃ := abs_le.mp (scaled_log (by omega : 1 ≤ l-d) (by omega : 1 ≤ d)
    (by linarith : 1/8 ≤ x-1) (by linarith)
    (by rw [Nat.cast_sub he.le]; linarith) (by rw [Nat.cast_sub he.le]; linarith))
  rw [Nat.cast_sub he.le] at h₃
  have h : (l.choose d:ℝ) * d.factorial * (l-d).factorial = l.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial he.le
  have h₄ := congrArg Real.log h
  have hp : (0:ℝ) < l.choose d := Nat.cast_pos.mpr (Nat.choose_pos he.le)
  have hp' : (0:ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp'' : (0:ℝ) < (l-d).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Real.log_mul (by positivity) hp''.ne',Real.log_mul hp.ne' hp'.ne'] at h₄
  rw [abs_le]
  constructor <;> linarith

theorem middle_log (hn : m+1=2*d) (hd : 64 ≤ d) :
    |log (m.choose d:ℝ) + log d/2 - (d:ℝ)*log 4| ≤ 151 := by
  have h := choose_log (l := 2*d) hd (by norm_num : (1:ℝ)+1/8 ≤ 2) le_rfl
    (by push_cast; linarith) (by push_cast; linarith)
  have hh : (2*d).choose d = 2*m.choose d := by
    rw [← hn]
    have hx := Nat.choose_succ_succ' m (d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d),(middle_counts hn (by omega)).1] at hx
    omega
  have hp : (0:ℝ) < m.choose d := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [hh,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne',
    show (2:ℝ)-1=1 by norm_num,log_one,abs_le] at h
  rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num),abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem sandwich_log {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |log x-log y| ≤ C) :
    exp (-C) * y ≤ x ∧ x ≤ exp C * y := by
  rw [← Real.log_le_log_iff (by positivity) hx,
    ← Real.log_le_log_iff hx (by positivity),Real.log_mul (by positivity) hy.ne',
    Real.log_mul (by positivity) hy.ne',log_exp,log_exp]
  rw [abs_le] at h
  constructor <;> linarith

theorem transition_count (hn : m+1=2*d) (hd : 64 ≤ d)
    (hl : slope*d-5 ≤ l) (hu : (l:ℝ) ≤ slope*d) :
    exp (-301)*((m.choose d:ℝ)*gainBase^d) ≤ l.choose d ∧
      (l.choose d:ℝ) ≤ exp 301*((m.choose d:ℝ)*gainBase^d) := by
  have hd' : (64:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨ht,ht',_⟩ := slope_properties
  have hp : (0:ℝ) < m.choose d := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp' : (0:ℝ) < l.choose d := by
    apply Nat.cast_pos.mpr
    apply Nat.choose_pos
    have h : (d:ℝ) ≤ l := by nlinarith
    exact_mod_cast h
  have hc := gainBase_pos
  apply sandwich_log hp' (by positivity)
  have h := abs_le.mp (choose_log hd (by linarith) (by linarith) hl hu)
  have h' := abs_le.mp (middle_log hn hd)
  have hs : 0 < slope := by linarith
  have hs' : 0 < slope-1 := by linarith
  rw [Real.log_mul hp.ne' (by positivity),log_pow,gainBase,log_div (by positivity)
    (by positivity),Real.log_mul (by norm_num) (by positivity),
    log_rpow hs,log_rpow hs',abs_le]
  constructor <;> linarith

theorem catalan_count (hn : m+1=2*d) (hd : 64 ≤ d) :
    exp (-151)*((4:ℝ)^d/√(d:ℝ)) ≤ m.choose d ∧
    (m.choose d:ℝ) ≤ exp 151*((4:ℝ)^d/√(d:ℝ)) := by
  have hp : (0:ℝ) < m.choose d := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply sandwich_log hp (by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_sqrt (by positivity)]
  have h := abs_le.mp (middle_log hn hd)
  rw [abs_le]
  constructor <;> linarith

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
