module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Crossover
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Symmetric rates: infinite tails and the codimension-two bounds
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {r m : ℕ}

theorem second_order_tail (hm : 9 ≤ m) :
    IsGreatest (Symmetric (monomial 2 m) (fun _ => 1))
      ((2^m+6)/(2*(m:ℝ)^2 + 4*m + 7)) := by
  have h := first_crossovers.1.2.1 m hm
  have h2 : (m.choose 2 : ℝ) * 2 = m*(m-1:ℝ) := by
    have h := Nat.choose_succ_right_eq m 1
    rw [Nat.choose_one_right] at h
    have hh := congrArg (fun n : ℕ => (n : ℝ)) h
    simpa [Nat.cast_sub (show 1 ≤ m by omega)] using hh
  have he : volume 2 m = 2*(m:ℝ)^2 + 4*m + 7 := by
    norm_num [volume,sum_range_succ]
    linarith
  rw [uniformRate,he] at h
  rw [show (2:ℝ)^m+6 = 2^m+2^(2+1)-2 by ring]
  exact h

theorem third_order_tail (hm : 13 ≤ m) :
    IsGreatest (Symmetric (monomial 3 m) (fun _ => 1))
      (3*(2^m+14)/(4*(m:ℝ)^3 + 6*(m:ℝ)^2 + 32*m + 45)) := by
  have h := first_crossovers.2.1.2.1 m hm
  have h2 := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m 1)
  have h3 := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m 2)
  norm_num [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_sub (show 2 ≤ m by omega)] at h2 h3
  have he : 4*(m:ℝ)^3 + 6*(m:ℝ)^2 + 32*m + 45 = 3*volume 3 m := by
    norm_num [volume,sum_range_succ]
    linarith [congrArg (fun x => (m:ℝ)*x) h2]
  rw [he,mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0),
    show (2:ℝ)^m+14 = 2^m+2^(3+1)-2 by ring]
  exact h

def reciprocalSum (r m : ℕ) : ℝ :=
  ∑ l ∈ range (r+1), (m.choose l : ℝ) * (intercept r m l)⁻¹

theorem reciprocal_pos (hr : r < m) : 0 < reciprocalSum r m := by
  apply sum_pos
  · intro l hl
    have hh := Nat.le_of_lt_succ (mem_range.mp hl)
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (hh.trans hr.le)))
      (inv_pos.mpr (intercept_pos hr hh))
  · exact ⟨0,mem_range.mpr (by omega)⟩

theorem symmetric_simplex (hr : r < m) :
    (1 / reciprocalSum r m) ∈ Symmetric (monomial r m) (fun _ => 1) := by
  have hg : Recoverable (monomial r m) := fun _ => ⟨_,standard_recovery _⟩
  refine (lp_duality hg).mpr ⟨fun _ => (one_div_pos.mpr (reciprocal_pos hr)).le,?_⟩
  intro w p hw hp
  have h (I : Object r m) : p I ≤ (intercept r m I.val.card)⁻¹ * ∑ x,w x := by
    have hh := peak_bound (monomial_peak hr I).1 w hw _ (hp I)
    rwa [inv_mul_eq_div,le_div_iff₀ (intercept_pos hr I.property)]
  have he : ∑ I : Object r m, (intercept r m I.val.card)⁻¹ = reciprocalSum r m := by
    rw [sum_degrees r m (fun l => (intercept r m l)⁻¹)]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [mul_one]
  rw [← sum_mul,mul_one_div,div_le_iff₀ (reciprocal_pos hr),mul_comm,← he,sum_mul]
  exact sum_le_sum fun I _ => h I

theorem truncated (r : ℕ) (x : ℝ) :
    ∑ l ∈ range (r+1), x^l * ((r+2).choose l : ℝ) =
      (x+1)^(r+2) - x^(r+1)*((r:ℝ)+2+x) := by
  have h := add_pow x 1 (r+2)
  rw [sum_range_succ,sum_range_succ] at h
  simp only [one_pow,mul_one,Nat.choose_self,Nat.choose_succ_self_right,
    Nat.cast_succ] at h
  rw [h,pow_succ x (r+1)]
  ring

def count (m : ℕ) : ℝ := 2^m - (m:ℝ) - 1

theorem truncated_count (r : ℕ) :
    ∑ l ∈ range (r+1), ((r+2).choose l : ℝ) = count (r+2) := by
  have h := truncated r 1
  simp only [one_pow,one_mul,one_add_one_eq_two] at h
  rw [h,count,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem codim_volume (r : ℕ) : volume r (r+2) =
    (count (r+2) + ((r+2 : ℕ) : ℝ) + 2)*2^(r+1) - 3^(r+2) := by
  unfold volume
  simp only [sub_mul,sum_sub_distrib,← mul_sum,truncated_count,truncated,Nat.cast_add,Nat.cast_ofNat]
  norm_num
  ring

theorem symmetric_sandwich (hr : 2 ≤ r) :
    ∃ z, IsGreatest (Symmetric (monomial r (r+2)) (fun _ => 1)) z ∧
      1 / reciprocalSum r (r+2) ≤ z ∧
      z ≤ (3*2^(r+1)-2)/((count (r+2)+((r+2 : ℕ) : ℝ)+2)*2^(r+1)-3^(r+2)) := by
  obtain ⟨z,hz⟩ := symmetric_max (G := monomial r (r+2))
    (fun _ => ⟨_,standard_recovery _⟩) (origin _ _)
  refine ⟨z,hz,hz.2 (symmetric_simplex (by omega)),?_⟩
  rw [← codim_volume,show (3:ℝ)*2^(r+1)-2 = 2^(r+2)+2^(r+1)-2 by ring]
  exact (symmetric_bounds (by omega) (by omega) hz.1).1

def unitSize (m l : ℕ) : ℝ := 2 * 2^l / 2^m

theorem div_sum_const (T : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    ∑ i ∈ T,f i/c = (∑ i ∈ T,f i)/c := by simp only [div_eq_mul_inv,← sum_mul]

theorem moment (r d : ℕ) :
    (∑ l ∈ range (r+1), unitSize (r+2) l ^ d * ((r+2).choose l : ℝ)) / 2^(r+2) =
    2^d * (((2:ℝ)^d+1)/(2*2^d))^(r+2) - (((r+2:ℕ):ℝ)+2^d)/2^(r+2) := by
  have hu (l : ℕ) : unitSize (r+2) l ^ d =
      ((2:ℝ)^d)^l / ((2:ℝ)^d)^(r+1) := by
    unfold unitSize
    rw [pow_succ _ (r+1),mul_comm (2:ℝ) (2^l),mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0),
      div_pow,pow_right_comm,pow_right_comm (2:ℝ) (r+1)]
  simp_rw [hu,div_mul_eq_mul_div,div_sum_const]
  rw [truncated,Nat.cast_add,Nat.cast_ofNat,div_pow,mul_pow,pow_succ ((2:ℝ)^d) (r+1)]
  field_simp

theorem ratio_error {l : ℕ} (hl : l ≤ r) :
    let u := unitSize (r+2) l
    let a := (intercept r (r+2) l)⁻¹
    0 ≤ 1/3 - u/9 - 2*u^2/27 - a ∧ 1/3 - u/9 - 2*u^2/27 - a ≤ u^3 := by
  let u := unitSize (r+2) l
  have hu : 0 < u := by unfold u unitSize; positivity
  have he : u = (2:ℝ)^l / 2^(r+1) := by
    unfold u unitSize
    rw [pow_succ _ (r+1),mul_comm (2:ℝ) (2^l),mul_div_mul_right _ _ (by norm_num)]
  have hhalf : u ≤ 1/2 := by
    rw [he,div_le_div_iff₀ (by positivity) (by norm_num),pow_succ]
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl]
  have ha : (intercept r (r+2) l)⁻¹ = (1-u)/(3-2*u) := by
    rw [intercept,he,pow_succ (2:ℝ) (r+1)]
    have h := pow_step hl
    have h1 : (2:ℝ)^(r+1)*2 - 2^l > 0 := by linarith [show (0:ℝ)<2^l by positivity]
    have h2 : (3:ℝ) - 2*(2^l/2^(r+1)) > 0 := by rw [← he];linarith
    have h3 := intercept_pos (show r < r+2 by omega) hl
    rw [intercept,pow_succ (2:ℝ) (r+1)] at h3
    rw [inv_eq_one_div,div_eq_div_iff h3.ne' h2.ne']
    field_simp
    ring
  change 0 ≤ 1/3-u/9-2*u^2/27-(intercept r (r+2) l)⁻¹ ∧
    1/3-u/9-2*u^2/27-(intercept r (r+2) l)⁻¹ ≤ u^3
  rw [ha]
  have hd : 0 < 3-2*u := by linarith
  have h3 : 0 < u^3 := by positivity
  constructor
  · rw [sub_nonneg,div_le_iff₀ hd]
    linarith
  · rw [sub_le_comm,le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_right hhalf h3.le]

theorem reciprocal_errors (r : ℕ) :
    let n := r+2
    let S := reciprocalSum r n / 2^n
    let U := (count n / 2^n) / 3 -
      (2*(3/4)^n - ((n:ℝ)+2)/2^n)/9 - 2*(4*(5/8)^n - ((n:ℝ)+4)/2^n)/27
    0 ≤ U-S ∧ U-S ≤ 8*(9/16)^n := by
  let n := r+2
  let f (l : ℕ) := 1/3 - unitSize n l / 9 - 2*(unitSize n l)^2/27 -
    (intercept r n l)⁻¹
  let E := ∑ l ∈ range (r+1), f l * (n.choose l : ℝ)
  have he : 0 ≤ E := sum_nonneg fun l hl => mul_nonneg
    (ratio_error (Nat.le_of_lt_succ (mem_range.mp hl))).1 (Nat.cast_nonneg _)
  have he' : E ≤ ∑ l ∈ range (r+1), unitSize (r+2) l ^ 3 * ((r+2).choose l : ℝ) :=
    sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
      (ratio_error (Nat.le_of_lt_succ (mem_range.mp hl))).2 (Nat.cast_nonneg _)
  have h1 := moment r 1
  have h2 := moment r 2
  have h3 := moment r 3
  norm_num [show (r+2:ℕ) = n from rfl] at h1 h2 h3
  have heq : E/2^n =
      count n/2^n/3 - (2*(3/4)^n - ((n:ℝ)+2)/2^n)/9 -
      2*(4*(5/8)^n - ((n:ℝ)+4)/2^n)/27 - reciprocalSum r n/2^n := by
    have hc := truncated_count r
    change (∑ l ∈ range (r+1), (n.choose l : ℝ)) = count n at hc
    unfold E f reciprocalSum
    simp only [sub_mul,div_mul_eq_mul_div,mul_assoc,sum_sub_distrib,div_sum_const,one_mul,
      ← mul_sum,hc,mul_comm (intercept _ _ _)⁻¹]
    linear_combination -h1/9 - 2*h2/27
  have hp : (0:ℝ) < 2^n := by positivity
  have hu := div_le_div_of_nonneg_right he' hp.le
  constructor
  · exact heq ▸ div_nonneg he hp.le
  · rw [← heq]
    exact hu.trans (h3.le.trans (sub_le_self _ (by positivity)))

private theorem expansion_arithmetic {x y t u S : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1/1024) (hy : 0 ≤ y) (hyx : y ≤ x)
    (ht : 0 ≤ t) (htx : t ≤ x^2) (hu : 0 ≤ u) (hux : u ≤ x^2)
    (he : let F := (1-t-u)/3 - (2*x-(t+2*u))/9 - 2*(4*y-(t+4*u))/27
      0 ≤ F-S ∧ F-S ≤ 8*x^2) :
    |(1-t-u)/S - (3 + 2*x + 8/3*y)| ≤ 256*x^2 ∧
    |(1-t-u)*(3-4*u)/(1+u-2*x) - (3 + 6*x)| ≤ 256*x^2 := by
  dsimp only at he
  obtain ⟨he0,he1⟩ := he
  let A := 1/3 - 2*x/9 - 8*y/27
  let P := 3+2*x+8/3*y
  have he' : |S-A| ≤ 9*x^2 := by
    unfold A
    rw [abs_le]
    constructor <;> linarith
  have hxx : x^2 ≤ x/1024 := by nlinarith
  have hs : 1/4 ≤ S := by
    have h := (abs_le.mp he').1
    unfold A at h
    linarith
  have hP : |P| ≤ 4 := by
    unfold P
    rw [abs_le]
    constructor <;> linarith
  have h1 : |(S-A)*P| ≤ 36*x^2 := by
    rw [abs_mul]
    have h := mul_le_mul he' hP (abs_nonneg _) (by positivity)
    linarith
  have hxy : x*y ≤ x^2 := by nlinarith
  have hyy : y^2 ≤ x^2 := by nlinarith
  have h0 : 0 ≤ x*y := mul_nonneg hx.le hy
  have h2 : |(1-t-u) - S*P| ≤ 50*x^2 := by
    obtain ⟨h3,h4⟩ := abs_le.mp h1
    unfold P A at *
    rw [abs_le]
    constructor <;> linarith [sq_nonneg y]
  have h3 : |(1-t-u)*(3-4*u) - (1+u-2*x)*(3+6*x)| ≤ 50*x^2 := by
    have htu : t*u ≤ x^2 := (mul_le_of_le_one_right ht (by linarith : u ≤ 1)).trans htx
    have huu : u*u ≤ x^2 := (mul_le_of_le_one_right hu (by linarith : u ≤ 1)).trans hux
    have hxu : x*u ≤ x^2 := (mul_le_of_le_one_left hu (by linarith : x ≤ 1)).trans hux
    rw [abs_le]
    constructor <;> linarith [mul_nonneg ht hu,mul_nonneg hu hu,mul_nonneg hx.le hu]
  have aux (a b c : ℝ) (hb : 1/4 ≤ b) (ha : |a-b*c| ≤ 50*x^2) :
      |a/b-c| ≤ 256*x^2 := by
    have hb0 : 0 < b := by linarith
    rw [show a/b-c = (a-b*c)/b by rw [sub_div,mul_div_cancel_left₀ _ hb0.ne'],abs_div,abs_of_pos hb0,div_le_iff₀ hb0]
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg x)]
  exact ⟨aux _ _ _ hs h2,aux _ _ _ (by linarith) h3⟩

theorem normalized_upper (r : ℕ) :
    let n := r+2
    count n * uniformRate r n =
      (1 - (n:ℝ)/2^n - 1/2^n)*(3 - 4/2^n)/(1+1/2^n-2*(3/4)^n) := by
  let n := r+2
  have hn : (2:ℝ)^n = 2^(r+1)*2 := pow_succ _ _
  have hp : (0:ℝ) < 2^n := by positivity
  have hq : (0:ℝ) < 2^(r+1) := by positivity
  have he : 1+1/(2:ℝ)^n-2*(3/4:ℝ)^n = volume r n/(2^n * 2^(r+1)) := by
    rw [div_pow,show (4:ℝ)^n = 2^n*2^n by rw [← mul_pow];norm_num]
    have hvol : volume r n = (2^n+1)*2^(r+1) - 3^n := by
      unfold n
      rw [codim_volume,count]
      ring
    rw [hvol]
    field_simp
    linear_combination (norm := ring) -(3:ℝ)^n * hn
  dsimp only
  rw [he,uniformRate]
  change count n * ((2^n+2^(r+1)-2)/volume r n) = _
  have hv := volume_pos r n
  unfold count
  field_simp
  rw [hn]
  ring

private theorem small_ratios : ∀ᶠ n : ℕ in atTop,
    ((3:ℝ)/4)^n ≤ 1/1024 ∧ (n:ℝ) / 2^n ≤ (((3:ℝ)/4)^n)^2 ∧
      1 / 2^n ≤ (((3:ℝ)/4)^n)^2 := by
  have hy := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<9/8)
  filter_upwards [hy.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1024)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1]
    with n hn hh hn1
  change (n:ℝ)^1/(9/8)^n < 1 at hh
  rw [div_lt_iff₀ (by positivity),one_mul,pow_one] at hh
  have h : (n:ℝ)/2^n ≤ (((3:ℝ)/4)^n)^2 := by
    rw [div_le_iff₀ (by positivity),pow_right_comm,← mul_pow]
    norm_num
    exact hh.le
  exact ⟨le_of_lt hn,h,le_trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hn1) (by positivity)) h⟩

/-- Explicit eventual remainder constants in both printed expansions. -/
theorem codim_expansions :
    ∀ᶠ m : ℕ in atTop,
      |count m / reciprocalSum (m-2) m - (3 + 2*((3:ℝ)/4)^m + 8/3*(5/8)^m)| ≤
        256 * (((3:ℝ)/4)^m)^2 ∧
      |count m * uniformRate (m-2) m - (3 + 6*((3:ℝ)/4)^m)| ≤
        256 * (((3:ℝ)/4)^m)^2 := by
  filter_upwards [small_ratios,eventually_ge_atTop 2] with m h hm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel]
  let n := r+2
  have he := reciprocal_errors r
  have hu := normalized_upper r
  have hp : (2:ℝ)^n ≠ 0 := by positivity
  have he' : count n / 2^n = 1 - (n:ℝ)/2^n - 1/2^n := by
    rw [count,sub_div,sub_div,div_self hp]
  dsimp only at he hu
  rw [he'] at he
  rw [hu,← div_div_div_cancel_right₀ hp (count n) (reciprocalSum r n),he']
  have h' := expansion_arithmetic (x := ((3:ℝ)/4)^n) (y := ((5:ℝ)/8)^n)
    (S := reciprocalSum r n / 2^n) (by positivity) h.1 (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) h.2.1 (by positivity) h.2.2
  simpa only [mul_one_div] using h' (by
    rw [show (((3:ℝ)/4)^n)^2 = ((9:ℝ)/16)^n by rw [pow_right_comm];norm_num]
    simpa only [add_div,mul_div_assoc,mul_one_div] using he)

/-- Two explicit constants for the Theta estimate in Theorem 4(c). -/
theorem codim_theta :
    ∀ᶠ m : ℕ in atTop, ∀ z, IsGreatest (Symmetric (monomial (m-2) m) (fun _ => 1)) z →
      ((3:ℝ)/4)^m ≤ count m * z - 3 ∧ count m * z - 3 ≤ 7*((3:ℝ)/4)^m := by
  filter_upwards [codim_expansions,small_ratios,eventually_ge_atTop 4] with m h hs hm
  intro z hz
  have hc : 0 ≤ count m := by
    have h1 := two_r_pow m
    have h2 : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast (show m+1 ≤ 2^m by omega)
    unfold count
    linarith
  have hl := mul_le_mul_of_nonneg_left (hz.2 (symmetric_simplex (by omega))) hc
  rw [mul_one_div] at hl
  have hu := mul_le_mul_of_nonneg_left
    (symmetric_bounds (by omega) (by omega) hz.1).1 hc
  have h1 := (abs_le.mp h.1).1
  have h2 := (abs_le.mp h.2).2
  have hp : (0:ℝ) < (3/4)^m := by positivity
  have hh := mul_le_mul_of_nonneg_left hs.1 hp.le
  constructor <;> linarith [show (0:ℝ) < (5/8)^m by positivity]
end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
