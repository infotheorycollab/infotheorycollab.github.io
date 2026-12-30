import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.LowerBinary
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

open Real Lean
open scoped Nat
noncomputable section
namespace InfoTheory.PaperProofs.BatchLower
variable {n t k r : ℕ}

def ratio (t : ℕ) : ℝ := ((2*t).factorial : ℝ) / (t.factorial : ℝ)
def leading (t : ℕ) : ℝ := ratio t ^ ((2 * (t : ℝ))⁻¹)

lemma log_gap (hn : 0 < n) (ht : n < t) :
    (t : ℝ) * log t - t - (n * log n - n) < log (t.factorial : ℝ) - log (n.factorial : ℝ) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have hx : 0 < (n : ℝ) := by positivity
    have h := log_lt_sub_one_of_pos (x := ((n : ℝ)+1)/n) (by positivity)
      (by intro he; rw [div_eq_iff hx.ne'] at he; linarith)
    rw [log_div (by positivity) hx.ne'] at h
    have hh := mul_lt_mul_of_pos_right h hx
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at hh
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    push_cast
    linarith
  | succ m hm ih =>
    have hx : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h := log_lt_sub_one_of_pos (x := ((m : ℝ)+1)/m) (by positivity)
      (by intro he; rw [div_eq_iff hx.ne'] at he; linarith)
    rw [log_div (by positivity) hx.ne'] at h
    have hh := mul_lt_mul_of_pos_right h hx
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at hh
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    push_cast
    linarith

lemma ratio_gt (ht : 0 < t) :
    (4 * (t : ℝ) / exp 1) ^ t < ratio t := by
  have h := log_gap (n := t) (t := 2*t) ht (by omega)
  rw [← log_lt_log_iff (by positivity) (by unfold ratio; positivity)]
  unfold ratio
  rw [log_div (by positivity) (by positivity), log_pow,
    log_div (by positivity) (by positivity), log_exp, log_mul (by positivity) (by positivity)]
  push_cast at h
  rw [log_mul (by positivity) (by positivity)] at h
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  rw [h4]
  linarith

lemma leading_pow (ht : 0 < t) : leading t ^ (2*t) = ratio t := by
  unfold leading
  rw [← Real.rpow_mul_natCast (by unfold ratio; positivity)]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]

lemma leading_gt (ht : 0 < t) : 2 / √(exp 1) * √(t : ℝ) < leading t := by
  apply lt_of_pow_lt_pow_left₀ (2*t) (by unfold leading ratio; positivity)
  rw [leading_pow ht, pow_mul, mul_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  convert ratio_gt ht using 2
  ring

lemma leading_le (ht : 0 < t) (h : n.choose t ≤ r.choose (2*t)) :
    leading t * √((n+1-t : ℕ) : ℝ) ≤ (r : ℝ) := by
  have hh := (Nat.pow_le_choose (α := ℝ) t n).trans
    ((Nat.cast_le (α := ℝ) |>.mpr h).trans (Nat.choose_le_pow_div (α := ℝ) (2*t) r))
  apply le_of_pow_le_pow_left₀ (show 2*t ≠ 0 by omega) (by positivity)
  rw [mul_pow, leading_pow ht, pow_mul, Real.sq_sqrt (by positivity)]
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm]
  exact hh


lemma constants :
    1.2130 < 2 / √(exp 1) ∧ 0.7003 < 2 / √(3 * exp 1) ∧
    0.3290 < 2 / (exp 1 * √5) ∧ 2 / (exp 1 * √5) < 0.34 := by
  have h := Real.exp_one_lt_d9
  have g := Real.exp_one_gt_d9
  have a : √5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b : 2.23 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨?_,?_,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity), mul_comm, ← lt_div_iff₀ (by norm_num),
      Real.sqrt_lt' (by norm_num)]
    linarith
  · rw [lt_div_iff₀ (by positivity), mul_comm, ← lt_div_iff₀ (by norm_num),
      Real.sqrt_lt' (by norm_num)]
    linarith
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left a (exp_pos 1)]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left b (exp_pos 1)]

lemma sharp (ht : 0 < t) (hn : t ≤ n) (h : n.choose t ≤ r.choose (2*t)) :
    leading t * √((n+1-t : ℕ) : ℝ) ≤ (r : ℝ) ∧
    2 / √(exp 1) * √((t : ℝ) * (n+1-t : ℕ)) < leading t * √((n+1-t : ℕ) : ℝ) ∧
    1.2130 * √((t : ℝ) * (n+1-t : ℕ)) < 2 / √(exp 1) * √((t : ℝ) * (n+1-t : ℕ)) := by
  have hm : 0 < n + 1 - t := by omega
  refine ⟨leading_le ht h, ?_, mul_lt_mul_of_pos_right constants.1 (by positivity)⟩
  rw [Real.sqrt_mul (by positivity), ← mul_assoc]
  exact mul_lt_mul_of_pos_right (leading_gt ht) (by positivity)

theorem universal (hn : 1 ≤ n) (hk : 3 ≤ k) (hr : k - 1 ≤ r)
    (hb : n.choose (k/3) ≤ r.choose (2*(k/3))) :
    0.3290 * √((n : ℝ)*k) < 2 / (exp 1 * √5) * √((n : ℝ)*k) ∧
    2 / (exp 1 * √5) * √((n : ℝ)*k) < r := by
  have hp : 0 < √((n : ℝ)*k) := by positivity
  refine ⟨mul_lt_mul_of_pos_right constants.2.2.1 hp,
    (mul_lt_mul_of_pos_right constants.2.2.2 hp).trans_le ?_⟩
  by_cases hx : 2 * (k/3) ≤ n
  · have ht : 0 < k / 3 := by omega
    obtain ⟨a,b,c⟩ := sharp ht (by omega) hb
    apply le_trans _ ((c.trans b).le.trans a)
    have h1 : n ≤ 2 * (n + 1 - k/3) := by omega
    have h2 : k ≤ 5 * (k/3) := by omega
    have h3 : (n : ℝ) * k ≤ 2 * ↑(n + 1 - k/3) * (5 * ↑(k/3)) := by
      exact_mod_cast Nat.mul_le_mul h1 h2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [show (0:ℝ) ≤ ↑(k/3) * ↑(n+1-k/3) by positivity]
  · have h1 : n ≤ k := by omega
    have h2 : k ≤ 2*r := by omega
    have h3 : (n : ℝ) * k ≤ 2 * (r:ℝ) * (2*r) := by
      exact_mod_cast Nat.mul_le_mul (h1.trans h2) h2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (r:ℝ)]

theorem quantitative {F : Type*} [Field F] [CharP F 2] {E : Enc F (Fin n) (Fin (n+r))}
    (b : Batch E k) (hn : 1 ≤ n) (hk : 3 ≤ k) (ht : t = k/3) :
    (t ≤ n → leading t * √((n+1-t : ℕ) : ℝ) ≤ (r : ℝ) ∧
      2 / √(exp 1) * √((t : ℝ) * (n+1-t : ℕ)) < leading t * √((n+1-t : ℕ) : ℝ) ∧
      1.2130 * √((t : ℝ) * (n+1-t : ℕ)) < 2 / √(exp 1) * √((t : ℝ) * (n+1-t : ℕ))) ∧
    0.3290 * √((n : ℝ)*k) < 2 / (exp 1 * √5) * √((n : ℝ)*k) ∧
    2 / (exp 1 * √5) * √((n : ℝ)*k) < r := by
  subst t
  haveI : NeZero n := ⟨by omega⟩
  have hc := binary_bound b (t := k/3) (by omega) (by omega)
  have hr := singleton b (by omega)
  simp only [Fintype.card_fin, Nat.add_sub_cancel_left] at hc hr
  exact ⟨fun h => sharp (by omega) h hc, universal hn hk hr hc⟩

run_cmd do
  for result in [``log_gap, ``ratio_gt, ``leading_pow, ``leading_gt,
      ``leading_le, ``constants, ``sharp, ``universal, ``quantitative] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchLower
