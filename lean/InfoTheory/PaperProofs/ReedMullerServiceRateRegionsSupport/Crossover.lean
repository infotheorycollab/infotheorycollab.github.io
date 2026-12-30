module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Threshold
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Position and uniqueness of the symmetric crossover
-/

@[expose] public section
open Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {r m : ℕ}

theorem two_r_pow (r : ℕ) : 2*r ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ]
    have h := Nat.lt_two_pow_self (n := r)
    omega

theorem central_pow (r : ℕ) : 2^r ≤ Nat.centralBinom r := by
  induction r with
  | zero => decide
  | succ r ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
    rw [Nat.succ_mul_centralBinom_succ,pow_succ]
    calc
      _ = 2 * (r+1) * 2^r := by rw [Nat.succ_eq_add_one];ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

theorem quadruple_step (r : ℕ) (hr : 3 ≤ r) :
    8 * (4*r).choose r ≤ (4*(r+1)).choose (r+1) := by
  have h (i : ℕ) : (4*r+i).choose r * (4*r+i+1) =
      (4*r+i+1).choose r * (3*r+i+1) := by
    rw [Nat.choose_mul_succ_eq,show 4*r+i+1-r = 3*r+i+1 by omega]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Nat.add_zero] at h0
  have he : (4*r).choose r * ((4*r+1)*(4*r+2)*(4*r+3)) =
      (4*r+3).choose r * ((3*r+1)*(3*r+2)*(3*r+3)) := by
    calc
      _ = (4*r).choose r * (4*r+1)*(4*r+2)*(4*r+3) := by ring
      _ = (4*r+1).choose r * (4*r+2)*(3*r+1)*(4*r+3) := by rw [h0]; ring
      _ = (4*r+2).choose r * (4*r+3)*(3*r+2)*(3*r+1) := by rw [h1]; ring
      _ = _ := by rw [h2]; ring
  have hp : 2*((3*r+1)*(3*r+2)*(3*r+3)) ≤ (4*r+1)*(4*r+2)*(4*r+3) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
    ring_nf
    omega
  have hc : 2 * (4*r).choose r ≤ (4*r+3).choose r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (3*r+1)*(3*r+2)*(3*r+3) by positivity)
    rw [← he,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ hp
  rw [Nat.choose_mul_right (Nat.succ_ne_zero r),show 4*(r+1)-1 = 4*r+3 by omega,
    Nat.succ_sub_one]
  omega

theorem quadruple_pow (hr : 6 ≤ r) : 8^r ≤ 2 * (4*r).choose r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  | succ r _ ih =>
    have h := quadruple_step r (by omega)
    rw [pow_succ]
    omega

theorem volume_top (hr : 0 < r) (m : ℕ) :
    2^(r+1) - 1 + 2^r * (m.choose r : ℝ) ≤ volume r m := by
  unfold volume
  rw [sum_range_succ,show (2:ℝ)^(r+1) - 2^r = 2^r by rw [pow_succ];ring]
  apply add_le_add_left
  have h := single_le_sum (f := fun l => (2^(r+1)-(2:ℝ)^l) * (m.choose l : ℝ))
    (fun l hl => mul_nonneg (pow_step (mem_range.mp hl).le).le (Nat.cast_nonneg _))
    (mem_range.mpr hr)
  simpa using h

theorem below_of_top (hr : 0 < r)
    (h : (2:ℝ)^m ≤ 2 * 2^r * m.choose r) : uniformRate r m < 2 := by
  rw [uniformRate,div_lt_iff₀ (volume_pos _ _)]
  linarith [volume_top hr m,show (0:ℝ)<2^(r+1) by positivity]

theorem below_half (hr : 0 < r) (hm : r ≤ m) (hm' : m ≤ 2*r) :
    uniformRate r m < 2 := by
  apply below_of_top hr
  have hc : 2^(m-r) ≤ m.choose r := by
    rw [← Nat.choose_symm hm]
    exact (central_pow _).trans (Nat.choose_le_choose _ (by omega))
  have hn : (2:ℕ)^m ≤ 2^r * m.choose r :=
    calc
      _ = 2^r * 2^(m-r) := by rw [← pow_add,Nat.add_sub_of_le hm]
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  exact_mod_cast (show (2:ℕ)^m ≤ 2 * 2^r * m.choose r by rw [mul_assoc];omega)

theorem below_quadruple (hr : 2 ≤ r) : uniformRate r (4*r) < 2 := by
  by_cases hh : 6 ≤ r
  · apply below_of_top (by omega)
    have h : (2:ℕ)^(4*r) ≤ 2 * 2^r * (4*r).choose r :=
      calc
        _ = 2^r * 8^r := by rw [pow_mul,← mul_pow];norm_num
        _ ≤ 2^r * (2 * (4*r).choose r) := Nat.mul_le_mul_left _ (quadruple_pow hh)
        _ = _ := by ring
    exact_mod_cast h
  · interval_cases r <;>
      norm_num [uniformRate,volume,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
        Nat.descFactorial,Nat.factorial]

theorem volume_growth (hr : r ≤ m) :
    ((m : ℝ)+1-r) * volume r (m+1) ≤ ((m : ℝ)+1) * volume r m := by
  unfold volume
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
  have h : (m+1-r) * (m+1).choose l ≤ (m+1)*m.choose l := by
    rw [mul_comm (m+1),Nat.choose_mul_succ_eq,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc : ((m:ℝ)+1-r) * (m+1).choose l ≤ ((m:ℝ)+1)*m.choose l := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    simpa only [Nat.cast_mul,Nat.cast_sub (show r ≤ m+1 by omega),Nat.cast_add,Nat.cast_one] using h'
  rw [mul_left_comm,mul_left_comm ((m:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left hc (pow_step hl').le

theorem uniform_step (hr : 2 ≤ r) (hm : 2*r ≤ m) :
    uniformRate r m < uniformRate r (m+1) := by
  have hm' : 2*(r:ℝ) ≤ m := by exact_mod_cast hm
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hp : 0 < (m:ℝ)+1-r := by linarith
  have hN : (r:ℝ) * (2^(r+1) - 2) < 2^m := by
    have h : (2:ℝ) * r ≤ 2^r := by exact_mod_cast two_r_pow r
    have h' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
    rw [two_mul,pow_add] at h'
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2^r by positivity)]
  have h1 : ((m:ℝ)+1) * (2^m+2^(r+1)-2) <
      ((m:ℝ)+1-r) * (2^(m+1)+2^(r+1)-2) := by
    rw [pow_succ _ m]
    linarith [mul_le_mul_of_nonneg_right hm' (show (0:ℝ) ≤ 2^m by positivity)]
  have h2 : 0 ≤ (2:ℝ)^m + 2^(r+1)-2 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ r+1 by omega)
    rw [pow_one] at h
    linarith [show (0:ℝ) ≤ 2^m by positivity]
  rw [uniformRate,uniformRate,div_lt_div_iff₀ (volume_pos _ _) (volume_pos _ _)]
  apply lt_of_mul_lt_mul_left _ hp.le
  have hvol := volume_pos r m
  linear_combination (volume r m) * h1 + (2^m + (2:ℝ)^(r+1)-2) * volume_growth (show r ≤ m by omega)

theorem uniform_strict (hr : 2 ≤ r) {n : ℕ} (hm : 2*r ≤ m) (hn : m < n) :
    uniformRate r m < uniformRate r n := by
  induction n,hn using Nat.le_induction with
  | base => exact uniform_step hr hm
  | succ n h ih => exact ih.trans (uniform_step hr (by omega))

theorem below_uniform (hr : 2 ≤ r) (hm : r+2 ≤ m) (h4 : m ≤ 4*r) :
    uniformRate r m < 2 := by
  by_cases h : m ≤ 2*r
  · exact below_half (by omega) (by omega) h
  rcases h4.eq_or_lt with he|hl
  · rw [he]; exact below_quadruple hr
  · exact (uniform_strict hr (by omega) hl).trans (below_quadruple hr)

theorem uniform_eventually (r : ℕ) : ∀ᶠ n in atTop, 2 ≤ uniformRate r n := by
  let C : ℝ := 2 * ((r:ℝ)+1) * 2^(r+1)
  have h := (tendsto_pow_const_div_const_pow_of_one_lt r
    (by norm_num : (1:ℝ)<2)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1]
    with n hn hn1
  change C * ((n:ℝ)^r / 2^n) < 1 at hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hn
  have hvol : volume r n ≤ ∑ _ ∈ range (r+1), (2:ℝ)^(r+1)*(n:ℝ)^r := by
    refine sum_le_sum fun i hi => mul_le_mul (sub_le_self _ (by positivity)) ?_
      (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast (Nat.choose_le_pow n i).trans
      (Nat.pow_le_pow_right hn1 (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at hvol
  rw [uniformRate,le_div_iff₀ (volume_pos _ _)]
  have h2 : (2:ℝ) ≤ 2^(r+1) := le_self_pow₀ (by norm_num) (by omega)
  unfold C at hn
  linarith

theorem threshold_iff (hr : 2 ≤ r) (hm : r+2 ≤ m) :
    (IsGreatest (Symmetric (monomial r m) (fun _ => 1)) (uniformRate r m) ↔
      2 ≤ uniformRate r m) ∧
    (2 ≤ uniformRate r m ↔ uniformRate r m ≤ parityRate r m) := by
  have h := rate_iff (show 1 ≤ r by omega) m
  refine ⟨⟨fun hmax => h.mpr (symmetric_bounds (by omega) (by omega) hmax.1).2,?_⟩,h⟩
  intro hz
  have h4 : 4*r ≤ m := le_of_not_gt fun h => hz.not_gt (below_uniform hr hm h.le)
  exact ⟨symmetric_sufficient h4 hm (by omega) hz,
    fun _ ht => (symmetric_bounds (by omega) (by omega) ht).1⟩

def Cross (r n : ℕ) : Prop :=
  4*r+1 ≤ n ∧ (∀ m, n ≤ m →
    IsGreatest (Symmetric (monomial r m) (fun _ => 1)) (uniformRate r m)) ∧
    ∀ m, r+2 ≤ m → m < n → parityRate r m < uniformRate r m ∧
      ∀ z ∈ Symmetric (monomial r m) (fun _ => 1), z ≤ parityRate r m

theorem cross_criterion (hr : 2 ≤ r) {n : ℕ} (hn : 4*r+1 ≤ n)
    (h : 2 ≤ uniformRate r n) (h' : uniformRate r (n-1) < 2) : Cross r n := by
  refine ⟨hn,?_,?_⟩
  · intro m hm
    apply (threshold_iff hr (by omega)).1.mpr
    rcases hm.eq_or_lt with rfl|hlt
    · exact h
    · exact h.trans (uniform_strict hr (by omega) hlt).le
  · intro m hm hmn
    have hh : uniformRate r m < 2 := by
      by_cases h4 : m ≤ 4*r
      · exact below_uniform hr hm h4
      rcases (show m ≤ n-1 by omega).eq_or_lt with rfl|hlt
      · exact h'
      · exact (uniform_strict hr (by omega) hlt).trans h'
    exact ⟨lt_of_not_ge (mt (threshold_iff hr hm).2.mpr hh.not_ge),
      fun z hz => (symmetric_bounds (by omega) (by omega) hz).2⟩

theorem crossover (hr : 2 ≤ r) : ∃ n, Cross r n := by
  classical
  have he : ∃ n, 4*r+1 ≤ n ∧ 2 ≤ uniformRate r n :=
    ((eventually_ge_atTop _).and (uniform_eventually r)).exists
  let n := Nat.find he
  obtain ⟨hn,hh⟩ : 4*r+1 ≤ n ∧ 2 ≤ uniformRate r n := Nat.find_spec he
  refine ⟨n,cross_criterion hr hn hh ?_⟩
  by_cases h : 4*r+1 ≤ n-1
  · exact lt_of_not_ge fun h' => (Nat.find_min he (show n-1 < n by omega)) ⟨h,h'⟩
  · exact below_uniform hr (by omega) (by omega)

set_option maxHeartbeats 1000000 in
theorem first_crossovers :
    Cross 2 9 ∧ Cross 3 13 ∧ Cross 4 17 ∧ Cross 5 21 ∧ Cross 6 26 := by
  refine ⟨cross_criterion (by decide) (by decide) ?_ ?_,
    cross_criterion (by decide) (by decide) ?_ ?_,
    cross_criterion (by decide) (by decide) ?_ ?_,
    cross_criterion (by decide) (by decide) ?_ ?_,
    cross_criterion (by decide) (by decide) ?_ ?_⟩
  all_goals norm_num [uniformRate,volume,sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
