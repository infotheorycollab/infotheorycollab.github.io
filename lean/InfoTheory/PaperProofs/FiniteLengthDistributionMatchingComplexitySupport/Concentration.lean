module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Finset Real
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]

def joint (P : α → ℝ) (n : ℕ) (x : Fin n → α) := ∏ i, P (x i)
def total (Y : α → ℝ) (n : ℕ) (x : Fin n → α) := ∑ i, Y (x i)

theorem joint_sum {P : α → ℝ} (hs : ∑ x, P x = 1) (n : ℕ) :
    ∑ x, joint P n x = 1 := by
  unfold joint
  rw [← Fintype.prod_sum]
  simp [hs]

omit [Fintype α] in
theorem joint_pos {P : α → ℝ} (hp : ∀ x, 0 < P x) (n : ℕ) (x : Fin n → α) :
    0 < joint P n x := prod_pos fun _ _ => hp _

def cis (x : ℝ) := Complex.exp (x * Complex.I)
def char (P Y : α → ℝ) (s : ℝ) := ∑ a, (P a : ℂ) * cis (s * Y a)

theorem cis_sub (x y : ℝ) : cis (x-y) = cis x * conj (cis y) := by
  simp [cis, ← Complex.exp_conj, ← Complex.exp_add, add_mul, sub_eq_add_neg]

theorem cis_sum {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    cis (∑ i, v i) = ∏ i, cis (v i) := by
  simp [cis, sum_mul, Complex.exp_sum]

theorem norm_sq (P Y : α → ℝ) (s : ℝ) :
    ‖char P Y s‖ ^ 2 =
      ∑ a, ∑ b, P a * P b * cos (s * (Y a - Y b)) := by
  calc
    _ = (char P Y s * conj (char P Y s)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = _ := by
      unfold char
      simp only [map_sum, sum_mul, mul_sum, Complex.re_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← cis_sub, ← mul_sub, ← Complex.ofReal_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        cis, Complex.exp_ofReal_mul_I_re]

def rate (P Y : α → ℝ) (a b : α) := P a * P b / π^2 * (Y a - Y b)^2

theorem char_bound {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a b : α} {s : ℝ} (hd : |s*(Y a - Y b)| ≤ π) :
    ‖char P Y s‖ ≤ exp (-rate P Y a b * s^2) := by
  let g (i j : α) := P i * P j * (1 - cos (s*(Y i - Y j)))
  have hn (i j : α) : 0 ≤ g i j := mul_nonneg (mul_pos (hp i) (hp j)).le
    (sub_nonneg.mpr (cos_le_one _))
  have hi : g a b ≤ ∑ i, ∑ j, g i j :=
    (single_le_sum (f := g a) (fun j _ => hn a j) (mem_univ b)).trans
      (single_le_sum (f := fun i => ∑ j, g i j)
        (fun i _ => sum_nonneg (fun j _ => hn i j)) (mem_univ a))
  have he : (∑ i, ∑ j, g i j) = 1 - ‖char P Y s‖^2 := by
    rw [norm_sq]
    simp only [g, mul_sub, mul_one, sum_sub_distrib, ← mul_sum, hs]
  have hl : 2*rate P Y a b * s^2 ≤ g a b := by
    have hcos := Real.cos_le_one_sub_mul_cos_sq hd
    unfold g rate
    convert mul_le_mul_of_nonneg_left (show 2/π^2 * (s*(Y a - Y b))^2 ≤
        1-cos (s*(Y a-Y b)) by linarith) (mul_pos (hp a) (hp b)).le using 1
    ring
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [← exp_nat_mul]
  have h := hl.trans (hi.trans_eq he)
  push_cast
  linarith [add_one_le_exp (2 * (-rate P Y a b * s ^ 2))]

theorem char_joint (P Y : α → ℝ) (n : ℕ) (s : ℝ) :
    char (joint P n) (total Y n) s = (char P Y s)^n := by
  have he (x : Fin n → α) : (joint P n x : ℂ) * cis (s * total Y n x) =
      ∏ i, (P (x i) : ℂ) * cis (s * Y (x i)) := by
    rw [joint, total, mul_sum, cis_sum, prod_mul_distrib, Complex.ofReal_prod]
  unfold char
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (_ : Fin n) i => (P i:ℂ) * cis (s*Y i))]
  simp

theorem cosine_bound (P Y : α → ℝ) (n : ℕ) (s u : ℝ) :
    (∑ x, joint P n x * cos (s * (total Y n x - u))) ≤ ‖char P Y s‖^n := by
  have he : (∑ x, joint P n x * cos (s * (total Y n x - u))) =
      (char (joint P n) (total Y n) s * conj (cis (s*u))).re := by
    rw [char, sum_mul, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← cis_sub, ← mul_sub]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      cis, Complex.exp_ofReal_mul_I_re]
  rw [he]
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [char_joint, norm_mul, norm_pow]
  rw [Complex.norm_conj, cis, Complex.norm_exp_ofReal_mul_I, mul_one]

def triangle (d x : ℝ) := ∫ t in (0:ℝ)..d, (d-t)*cos (t*x)

theorem triangle_eval (d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    triangle d x = (1 - cos (d*x))/x^2 := by
  let F (t : ℝ) := (d-t)*sin (t*x)/x - cos (t*x)/x^2
  have h (t : ℝ) : HasDerivAt F ((d-t)*cos (t*x)) t := by
    have h₁ := (hasDerivAt_id' t).mul_const x
    convert ((((hasDerivAt_const t d).sub (hasDerivAt_id' t)).mul h₁.sin).div_const x).sub
      (h₁.cos.div_const (x^2)) using 1
    simp only [Pi.sub_apply]
    field_simp
    ring
  rw [triangle, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [F]
  ring

theorem triangle_nonneg (d x : ℝ) : 0 ≤ triangle d x := by
  by_cases h : x = 0
  · subst x
    simp only [triangle, mul_zero, cos_zero, mul_one]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, integral_id]
    simp
    nlinarith [sq_nonneg d]
  · rw [triangle_eval d h]
    exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

theorem triangle_lower {d x : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hx : |x| ≤ 1) :
    d^2 / 4 ≤ triangle d x := by
  have hb (s : ℝ) (hs : s ∈ Set.Icc 0 d) : 1/2 ≤ cos (s*x) := by
    have ha : |s*x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs.2.trans hu)).trans hx
    have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hh
    linarith [one_sub_sq_div_two_le_cos (x := s*x)]
  calc
    _ = ∫ s in (0:ℝ)..d, d/2 - s*(1/2) := by
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
          intervalIntegral.integral_mul_const, integral_id]
      simp
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hd.le
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro s hs
      linarith [mul_le_mul_of_nonneg_left (hb s hs) (sub_nonneg.mpr hs.2)]

open MeasureTheory in
theorem gaussian_upper {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    (∫ t in (0:ℝ)..d, d * exp (-c * t^2)) ≤ d * √(π / c) := by
  rw [intervalIntegral.integral_const_mul, ← integral_gaussian,
    intervalIntegral.integral_of_le hd.le]
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hc) (Filter.Eventually.of_forall
    fun _ => (exp_pos _).le)

theorem expected_triangle {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a b : α} (h : Y a ≠ Y b) {d : ℝ} (hd : 0 < d) (hsz : d * |Y a - Y b| ≤ π)
    {n : ℕ} (hn : 0 < n) (u : ℝ) :
    (∑ x, joint P n x * triangle d (total Y n x - u)) ≤
      d * √(π / ((n:ℝ) * rate P Y a b)) := by
  have hc : 0 < rate P Y a b :=
    mul_pos (div_pos (mul_pos (hp a) (hp b)) (by positivity))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  apply le_trans _ (gaussian_upper hd (mul_pos (by positivity) hc))
  unfold triangle
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun _ _ => by apply Continuous.intervalIntegrable; fun_prop)]
  apply intervalIntegral.integral_mono_on hd.le
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro s hsd
  have he : |s*(Y a - Y b)| ≤ π := by
    rw [abs_mul, abs_of_nonneg hsd.1]
    exact (mul_le_mul_of_nonneg_right hsd.2 (abs_nonneg _)).trans hsz
  have hch := pow_le_pow_left₀ (norm_nonneg _) (char_bound hp hs he) n
  rw [← exp_nat_mul, show (n:ℝ)*(-rate P Y a b * s^2) = -(n*rate P Y a b)*s^2 by ring] at hch
  simp_rw [mul_left_comm (joint P n _) (d-s), ← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((cosine_bound P Y n s u).trans hch)
    (sub_nonneg.mpr hsd.2)).trans ?_
  exact mul_le_mul_of_nonneg_right (sub_le_self d hsd.1) (exp_pos _).le

/-- A uniform unit-window bound, proved directly by Fourier smoothing.
Only two unequal atom values and their masses enter the constant. -/
theorem small_ball {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a b : α} (h : Y a ≠ Y b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ u : ℝ,
      (∑ x, if |total Y n x - u| ≤ 1 then joint P n x else 0) ≤ C / √(n:ℝ) := by
  let d := min 1 (π / |Y a - Y b|)
  have hdiff := abs_pos.mpr (sub_ne_zero.mpr h)
  have hd : 0 < d := lt_min zero_lt_one (div_pos pi_pos hdiff)
  have hc : 0 < rate P Y a b :=
    mul_pos (div_pos (mul_pos (hp a) (hp b)) (by positivity))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  refine ⟨4 * √(π / rate P Y a b) / d, by positivity, fun n hn u => ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < d^2 / 4 by positivity)
  calc
    _ ≤ ∑ x, joint P n x * triangle d (total Y n x - u) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      split
      · rename_i hw
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (triangle_lower hd (min_le_left _ _) hw)
          (joint_pos hp _ _).le
      · rw [mul_zero]
        exact mul_nonneg (joint_pos hp _ _).le (triangle_nonneg _ _)
    _ ≤ _ := by
      have hsz := (le_div_iff₀ hdiff).mp (show d ≤ π / |Y a - Y b| from min_le_right _ _)
      refine (expected_triangle hp hs h hd hsz hn u).trans_eq ?_
      rw [show π / (n*rate P Y a b) = (π / rate P Y a b) / n by ring,
        Real.sqrt_div (show 0 ≤ π / rate P Y a b by positivity)]
      field_simp


def info (P : α → ℝ) (x : α) := -logb 2 (P x)
def entropy (P : α → ℝ) := ∑ x, P x * info P x
def dispersion (P : α → ℝ) := ∑ x, P x * (info P x - entropy P)^2

theorem spread {P : α → ℝ} (hs : ∑ x, P x = 1) (hv : 0 < dispersion P) :
    ∃ a b, info P a ≠ info P b := by
  by_contra! h
  have he (a : α) : entropy P = info P a := by
    unfold entropy
    rw [sum_congr rfl (fun x _ => congrArg (P x * ·) (h x a)), ← sum_mul, hs, one_mul]
  have hz : dispersion P = 0 := by
    apply sum_eq_zero
    intro x _
    rw [he x]
    ring
  exact hv.ne' hz

omit [Fintype α] in
theorem info_joint {P : α → ℝ} (hp : ∀ x, 0 < P x) (n : ℕ) (x : Fin n → α) :
    info (joint P n) x = total (info P) n x := by
  unfold info joint total
  rw [logb_prod _ _ (fun i _ => (hp (x i)).ne'), sum_neg_distrib]

omit [Fintype α] in
theorem exp_mass {P : α → ℝ} (hp : ∀ x, 0 < P x) (n : ℕ) (x : Fin n → α) :
    (2:ℝ)^(total (info P) n x) * joint P n x = 1 := by
  have h := joint_pos hp n x
  rw [← info_joint hp, info, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) h, inv_mul_cancel₀ h.ne']

theorem triangle_series (N : ℕ) :
    (∑ m ∈ range N, ((m:ℝ)+1)/2^m) ≤ 4 := by
  let g (m : ℕ) := -2*((m:ℝ)+2)/2^m
  have he (m : ℕ) : ((m:ℝ)+1)/2^m = g (m+1) - g m := by
    unfold g
    rw [pow_succ]
    push_cast
    field_simp
    ring
  simp_rw [he]
  rw [sum_range_sub]
  unfold g
  norm_num
  have hp : 0 < (2:ℝ)^N := by positivity
  have : (0:ℝ) ≤ N := by positivity
  have h := div_nonpos_of_nonpos_of_nonneg (show -2*((N:ℝ)+2) ≤ 0 by linarith) hp.le
  simpa only [neg_mul] using h

theorem deficit_shell (x u p : ℝ) (hp : 0 < p) (he : (2:ℝ)^x * p = 1)
    {N : ℕ} (hn : ⌊u-x⌋₊ < N) :
    max (u-x) 0 ≤ ∑ m ∈ range N,
      (((m:ℝ)+1)/2^m * (2:ℝ)^u) * if |x-(u-m)| ≤ 1 then p else 0 := by
  have hpos (m : ℕ) : 0 ≤ (((m:ℝ)+1)/2^m * (2:ℝ)^u) *
      if |x-(u-m)| ≤ 1 then p else 0 := by split <;> positivity
  refine max_le ?_ (sum_nonneg fun m _ => hpos m)
  by_cases h : u-x < 0
  · exact h.le.trans (sum_nonneg fun m _ => hpos m)
  let m := ⌊u-x⌋₊
  have hl : (m:ℝ) ≤ u-x := Nat.floor_le (le_of_not_gt h)
  have hu : u-x < (m:ℝ)+1 := Nat.lt_floor_add_one _
  refine le_trans ?_ (single_le_sum (fun i _ => hpos i) (mem_range.mpr hn))
  rw [ite_eq_left (show |x-(u-m)| ≤ 1 from abs_le.mpr ⟨by linarith, by linarith⟩)]
  have hmul : (2:ℝ)^m ≤ (2:ℝ)^u * p := by
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (m:ℝ)+x ≤ u by linarith)
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast] at hle
    have hm := mul_le_mul_of_nonneg_right hle hp.le
    rwa [mul_assoc, he, mul_one] at hm
  calc
    _ ≤ (m:ℝ)+1 := hu.le
    _ = ((m:ℝ)+1)/2^m * 2^m := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by rw [mul_assoc _ ((2:ℝ)^u) p]; gcongr

theorem deficit_block {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ u : ℝ,
      (∑ x, max (u - total (info P) n x) 0) ≤ C * (2:ℝ)^u / √(n:ℝ) := by
  obtain ⟨a,b,hab⟩ := spread hs hv
  obtain ⟨C,hC,hb⟩ := small_ball hp hs hab
  refine ⟨4*C, by positivity, fun n hn u => ?_⟩
  let S := total (info P) n
  let N := (univ.sup fun x => ⌊u-S x⌋₊) + 1
  have hN (x) : ⌊u-S x⌋₊ < N := Nat.lt_succ_of_le (le_sup (f := fun x => ⌊u-S x⌋₊) (mem_univ x))
  apply (sum_le_sum (fun x _ => deficit_shell (S x) u _ (joint_pos hp n x)
    (exp_mass hp n x) (hN x))).trans
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (sum_le_sum (s := range N) fun m _ => mul_le_mul_of_nonneg_left (hb n hn (u - m))
    (show 0 ≤ (((m:ℝ)+1)/2^m * (2:ℝ)^u) by positivity)).trans
  rw [← sum_mul, ← sum_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (triangle_series N) (by positivity : 0 ≤ (2:ℝ)^u)) (by positivity : 0 ≤ C / √(n:ℝ))).trans_eq ?_
  ring

abbrev Bits (k : ℕ) := Fin k → Bool
variable {k n : ℕ}

def avg (f : Bits k → ℝ) := (∑ z, f z) / 2^k
def kl (Q P : α → ℝ) := ∑ x, Q x * logb 2 (Q x / P x)
def out (f : Bits k → α) (x : α) : ℝ := by
  classical
  exact ∑ z, if f z = x then (1:ℝ)/2^k else 0

omit [Fintype α] in
theorem out_nonneg (f : Bits k → α) (x : α) : 0 ≤ out f x :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem push_avg (f : Bits k → α) (g : α → ℝ) :
    (∑ x, out f x * g x) = avg (fun z => g (f z)) := by
  classical
  unfold out avg
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [div_eq_mul_inv, mul_comm]
  rw [← sum_mul, mul_comm]

theorem avg_const (k : ℕ) (c : ℝ) : avg (fun _ : Bits k => c) = c := by
  simp [avg, Bits]

theorem out_sum (f : Bits k → α) : ∑ x, out f x = 1 := by
  simpa [avg_const] using push_avg f (fun _ => 1)

theorem kl_identity {P : α → ℝ} (hp : ∀ x, 0 < P x)
    {f : Bits k → Fin n → α} (hf : Function.Injective f) :
    kl (out f) (joint P n) = avg (fun z => total (info P) n (f z)) - k := by
  have he (z : Bits k) : out f (f z) = (1:ℝ)/2^k := by
    classical
    simp [out, hf.eq_iff]
  have hl (z : Bits k) : logb 2 (out f (f z) / joint P n (f z)) =
      total (info P) n (f z) - k := by
    rw [← info_joint hp, info, he, logb_div (by positivity) (joint_pos hp _ _).ne',
      one_div, logb_inv, logb_pow, logb_self_eq_one (by norm_num)]
    ring
  rw [kl, push_avg f (fun x => logb 2 (out f x / joint P n x))]
  simp_rw [hl, avg, sum_sub_distrib, sub_div]
  exact congrArg (_ - ·) (avg_const k k)

def center (k n : ℕ) := (k:ℝ) + logb 2 n / 2

theorem center_exp (k : ℕ) (hn : 0 < n) :
    (2:ℝ)^(center k n) = 2^k * √(n:ℝ) := by
  rw [center, rpow_add (by norm_num : (0:ℝ)<2), rpow_natCast, div_eq_mul_inv,
    rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_logb (by norm_num) (by norm_num) (by positivity),
    sqrt_eq_rpow, one_div]

theorem lower_deficit {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}, 0 < n → ∀ f : Bits k → Fin n → α,
      Function.Injective f → avg (fun z => max (center k n - total (info P) n (f z)) 0) ≤ C := by
  classical
  obtain ⟨C, hC, hb⟩ := deficit_block hp hs hv
  refine ⟨C, hC, fun {n k} hn f hf => ?_⟩
  let g (x : Fin n → α) := max (center k n - total (info P) n x) 0
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr
  calc
    _ = ∑ x ∈ univ.image f, g x := (sum_image hf.injOn).symm
    _ ≤ ∑ x, g x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)
    _ ≤ _ := by
      refine (hb n hn (center k n)).trans_eq ?_
      rw [center_exp k hn]
      field_simp

theorem l1_concentration {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}, 0 < n → ∀ f : Bits k → Fin n → α,
      Function.Injective f → ∀ c : ℝ, kl (out f) (joint P n) ≤ c * logb 2 n →
      avg (fun z => |total (info P) n (f z) - center k n|) ≤ (c-1/2)*logb 2 n + 2*C := by
  obtain ⟨C,hC,hb⟩ := lower_deficit hp hs hv
  refine ⟨C,hC, fun {n k} hn f hf c hc => ?_⟩
  have hl := hb hn f hf
  rw [kl_identity hp hf] at hc
  have he (x : ℝ) : |x - center k n| = x - center k n + 2 * max (center k n - x) 0 := by
    rcases le_total x (center k n) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have ha := avg_const k (center k n)
  simp_rw [he]
  unfold avg at *
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div, mul_div_assoc]
  unfold center at *
  linarith

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {α : Type*} [Fintype α] {n k : ℕ}

def marginal (Q : (Fin n → α) → ℝ) (i : Fin n) (a : α) : ℝ := by
  classical
  exact ∑ x, if x i = a then Q x else 0

theorem marginal_nonneg {Q : (Fin n → α) → ℝ} (hQ : ∀ x, 0 ≤ Q x) (i : Fin n) (a : α) :
    0 ≤ marginal Q i a :=
  sum_nonneg fun x _ => by split; exact hQ _; exact le_rfl

theorem marginal_pos {Q : (Fin n → α) → ℝ} (hQ : ∀ x, 0 ≤ Q x)
    {x : Fin n → α} (hx : 0 < Q x) (i : Fin n) : 0 < marginal Q i (x i) := by
  classical
  unfold marginal
  refine lt_of_lt_of_le ?_ (single_le_sum (fun y _ => by split; exact hQ y; exact le_rfl)
    (mem_univ x))
  simpa using hx

theorem marginal_sum {Q : (Fin n → α) → ℝ} (hQ : ∑ x, Q x = 1) (i : Fin n) :
    ∑ a, marginal Q i a = 1 := by
  classical
  unfold marginal
  rw [sum_comm]
  simp [hQ]

theorem marginal_test (Q : (Fin n → α) → ℝ) (i : Fin n) (f : α → ℝ) :
    (∑ a, marginal Q i a * f a) = ∑ x, Q x * f (x i) := by
  classical
  unfold marginal
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

theorem hellinger_atom {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    (√u-√p)^2 ≤ log 2 * (u * logb 2 (u/p)) + p - u := by
  rcases hu.eq_or_lt with he|he
  · subst u; simp [sq_sqrt hp.le]
  have h₁ : 0 < √u := sqrt_pos_of_pos he
  have h₂ : 0 < √p := sqrt_pos_of_pos hp
  have h := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [log_div h₂.ne' h₁.ne', log_sqrt hp.le, log_sqrt hu] at h
  have h₃ := mul_le_mul_of_nonneg_left h hu
  rw [mul_sub, mul_sub, ← mul_div_assoc u (√p), show u * √p / √u = √u * √p by
    rw [div_eq_iff h₁.ne']; nlinarith [congrArg (· * √p) (sq_sqrt hu)]] at h₃
  rw [logb, log_div he.ne' hp.ne', ← mul_div_assoc, mul_div_cancel₀ _
    (log_pos (by norm_num : (1:ℝ)<2)).ne']
  nlinarith [sq_sqrt hp.le, sq_sqrt hu]

theorem hellinger {P Q : α → ℝ} (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1)
    (hu : ∀ a, 0 ≤ Q a) (ht : ∑ a, Q a = 1) :
    (∑ a, (Q a-P a)^2) ≤ 4*log 2 * kl Q P := by
  have h := sum_le_sum (s := univ) fun a _ => hellinger_atom (hp a) (hu a)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hs, ht, add_sub_cancel_right] at h
  refine (le_trans ?_ (show 4*(∑ a, (√(Q a)-√(P a))^2) ≤ 4*log 2 * kl Q P from
      by unfold kl; linarith only [h]))
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  have h₁ := (single_le_sum (f := P) (fun x _ => (hp x).le) (mem_univ a)).trans_eq hs
  have h₂ := (single_le_sum (f := Q) (fun x _ => hu x) (mem_univ a)).trans_eq ht
  have he : Q a - P a = (√(Q a)+√(P a))*(√(Q a)-√(P a)) := by
    rw [← sq_sub_sq, sq_sqrt (hu a), sq_sqrt (hp a).le]
  rw [he, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [sq_sqrt (hu a), sq_sqrt (hp a).le, sq_nonneg (√(Q a)-√(P a))]

theorem marginal_kl {P : α → ℝ} (hp : ∀ x, 0 < P x)
    {Q : (Fin n → α) → ℝ} (hu : ∀ x, 0 ≤ Q x) (ht : ∑ x, Q x = 1) :
    ∑ i, kl (marginal Q i) P ≤ kl Q (joint P n) := by
  let R (x : Fin n → α) := ∏ i, marginal Q i (x i)
  have hr : ∑ x, R x = 1 := by
    unfold R
    rw [← Fintype.prod_sum]
    simp [marginal_sum ht]
  have h (x : Fin n → α) : Q x * (∑ i, logb 2 (marginal Q i (x i) / P (x i))) ≤
      Q x * logb 2 (Q x / joint P n x) + (R x - Q x)/log 2 := by
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    rcases (hu x).eq_or_lt with he|he
    · have hr' : 0 ≤ R x := prod_nonneg fun _ _ => marginal_nonneg hu _ _
      rw [← he, zero_mul, zero_mul, sub_zero, zero_add]
      exact div_nonneg hr' h₂.le
    have hr' : 0 < R x := prod_pos fun i _ => marginal_pos hu he i
    have ht' : 0 < joint P n x := joint_pos hp _ _
    have hi := hellinger_atom hr' he.le
    have hh : 0 ≤ log 2 * (Q x * logb 2 (Q x / R x)) + R x - Q x :=
      (sq_nonneg _).trans hi
    rw [← Real.logb_prod _ _ (fun i _ => (div_pos (marginal_pos hu he i) (hp _)).ne'),
      prod_div_distrib]
    change Q x * logb 2 (R x / joint P n x) ≤ _
    rw [logb_div hr'.ne' ht'.ne', logb_div he.ne' ht'.ne']
    rw [logb_div he.ne' hr'.ne'] at hh
    rw [← sub_le_iff_le_add', le_div_iff₀ h₂]
    linarith only [hh]
  have hm := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib, hr, ht, sub_self, zero_div, add_zero] at hm
  unfold kl
  have hmarg (i : Fin n) := marginal_test Q i (fun a => logb 2 (marginal Q i a / P a))
  simp_rw [hmarg]
  rw [sum_comm]
  simpa only [mul_sum] using hm

theorem kl_nonnegative {Q P : α → ℝ} (hp : ∀ a, 0 < P a)
    (hs : ∑ a, P a = 1) (hu : ∀ a, 0 ≤ Q a) (ht : ∑ a, Q a = 1) : 0 ≤ kl Q P := by
  have h := hellinger hp hs hu ht
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  exact nonneg_of_mul_nonneg_right ((sum_nonneg (fun _ _ => sq_nonneg _)).trans h)
    (by positivity)

theorem marginal_error {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {Q : (Fin n → α) → ℝ} (hu : ∀ x, 0 ≤ Q x) (ht : ∑ x, Q x = 1)
    {c : ℝ} (hc : kl Q (joint P n) ≤ c * logb 2 n) :
    ∑ i, ∑ a, (marginal Q i a-P a)^2 ≤ 4*c * log n := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hh := sum_le_sum (s := univ) fun i _ =>
    hellinger hp hs (marginal_nonneg hu i) (marginal_sum ht i)
  rw [← mul_sum] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left ((marginal_kl hp hu ht).trans hc)
    (by positivity : 0 ≤ 4*log 2)).trans_eq ?_)
  rw [logb]
  field_simp

theorem mean_error {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {Q : (Fin n → α) → ℝ} (hu : ∀ x, 0 ≤ Q x) (ht : ∑ x, Q x = 1)
    {c : ℝ} (hc : kl Q (joint P n) ≤ c * logb 2 n) :
    ((∑ x, Q x * total (info P) n x) - n * entropy P)^2 ≤
      4*c * log n * (n * ∑ a, info P a ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × α))
    (fun ia => marginal Q ia.1 ia.2 - P ia.2) (fun ia => info P ia.2)
  simp only [Fintype.sum_prod_type] at h
  have hh : (∑ i : Fin n, ∑ a, (marginal Q i a - P a) * info P a) =
      (∑ x, Q x * total (info P) n x) - n * entropy P := by
    simp_rw [sub_mul, sum_sub_distrib, marginal_test Q _ (info P)]
    rw [sum_comm]
    simp [total, entropy, mul_sum]
  rw [hh] at h
  apply h.trans
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (marginal_error hp hs hu ht hc) (by positivity)

theorem entropy_pos {P : α → ℝ} (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1)
    (hv : 0 < dispersion P) : 0 < entropy P := by
  have hy (a : α) : 0 ≤ info P a :=
    neg_nonneg.mpr (logb_nonpos (by norm_num) (hp a).le
      ((single_le_sum (f := P) (fun i _ => (hp i).le) (mem_univ a)).trans_eq hs))
  obtain ⟨a,b,hab⟩ := spread hs hv
  obtain ⟨z,hz⟩ : ∃ z, 0 < info P z := by
    by_contra! h
    exact hab ((le_antisymm (h a) (hy a)).trans (le_antisymm (hy b) (h b)))
  exact (mul_pos (hp z) hz).trans_le (single_le_sum (f := fun x => P x * info P x)
    (fun i _ => mul_nonneg (hp i).le (hy i)) (mem_univ z))

theorem input_bound {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {n k : ℕ} (hn : 0 < n) {f : Bits k → Fin n → α} (hf : Function.Injective f)
    {c : ℝ} (hc : 0 ≤ c) (hd : kl (out f) (joint P n) ≤ c * logb 2 n) :
    |(k:ℝ) - n*entropy P| ≤ (√(4*c * ∑ a, info P a ^ 2) + c / log 2) * √(n*log n) := by
  have hm := mean_error hp hs (out_nonneg f) (out_sum f) hd
  rw [push_avg] at hm
  have h₀ := kl_nonnegative (joint_pos hp n) (joint_sum hs n) (out_nonneg f) (out_sum f)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have h₁ : log n ≤ √(n*log n) := by
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (by positivity)) hl
  have hD : kl (out f) (joint P n) ≤ c / log 2 * √(n*log n) := by
    refine hd.trans ?_
    rw [logb, show c * (log n / log 2) = c / log 2 * log n by ring]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  rw [kl_identity hp hf] at h₀ hD
  have hE' := Real.le_sqrt_of_sq_le ((sq_abs _).trans_le hm |>.trans_eq
    (show (4*c*log n)*(n*∑ a, info P a ^ 2) = (4*c * ∑ a, info P a ^ 2) * (n*log n) by ring))
  rw [sqrt_mul (by positivity)] at hE'
  obtain ⟨hlow,hup⟩ := abs_le.mp hE'
  rw [add_mul]
  apply abs_le.mpr
  constructor <;> linarith only [hlow,hup,hD,h₀]

/-- A single uniform constant for the relative length error. -/
theorem input_length {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) {c : ℝ} (hc : 1/2 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}, 0 < n → ∀ f : Bits k → Fin n → α,
      Function.Injective f → kl (out f) (joint P n) ≤ c * logb 2 n →
      |1 - k/(n*entropy P)| ≤ C * √(log n / n) := by
  have h := entropy_pos hp hs hv
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc' : 0 < c := by linarith
  let A := √(4*c * ∑ a, info P a ^ 2) + c / log 2
  refine ⟨A / entropy P, by unfold A; positivity, fun {n k} hn f hf hd => ?_⟩
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hn' : 0 < (n:ℝ) := by positivity
  have he : 1 - k/(n*entropy P) = -((k:ℝ)-n*entropy P) / (n*entropy P) := by
    field_simp
    ring
  rw [he, abs_div, abs_neg, abs_of_pos (mul_pos hn' h), div_le_iff₀ (mul_pos hn' h)]
  refine (input_bound hp hs hn hf hc'.le hd).trans_eq ?_
  rw [show (n:ℝ)*log n = (log n / n)*n^2 by field_simp, sqrt_mul (show 0 ≤ log n / n by positivity),
    sqrt_sq hn'.le]
  change A * _ = _
  field_simp

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section

namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ}

/-- Real variance uses a finite second moment. Tail lower bounds are probabilities. -/
theorem two_tail (hx : MemLp X 2 μ) {a γ p q : ℝ} (hg : 0 < γ)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : p ≤ μ.real {ω | X ω ≤ a}) (hr : q ≤ μ.real {ω | a+γ ≤ X ω}) :
    γ^2 / 4 * min p q ≤ variance X μ ∧ γ^2 / 4 * (p*q) ≤ γ^2 / 4 * min p q := by
  have hh : 0 < γ/2 := by positivity
  have hd := meas_ge_le_variance_div_sq hx hh
  have ht : min p q ≤ μ.real {ω | γ/2 ≤ |X ω - μ[X]|} := by
    rcases le_total μ[X] (a + γ/2) with h|h
    · refine (min_le_right p q).trans (hr.trans (measureReal_mono ?_))
      intro ω hw
      change γ/2 ≤ |X ω - μ[X]|
      exact le_trans (by change a + γ ≤ X ω at hw; linarith) (le_abs_self (X ω - μ[X]))
    · refine (min_le_left p q).trans (hl.trans (measureReal_mono ?_))
      intro ω hw
      change γ/2 ≤ |X ω - μ[X]|
      exact le_trans (by change X ω ≤ a at hw; linarith) (neg_le_abs (X ω - μ[X]))
  constructor
  · have hd' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hd'
    have := (le_div_iff₀ (sq_pos_of_pos hh)).mp (ht.trans hd')
    linarith
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have p1 := hl.trans (measureReal_le_one)
    have q1 := hr.trans (measureReal_le_one)
    exact le_min (mul_le_of_le_one_right hp q1) (mul_le_of_le_one_left hq p1)

/-- Extended variance allows arbitrary random variables, including those
with infinite second moment. -/
theorem two_tail_extended (hx : AEMeasurable X μ) {a γ p q : ℝ} (hg : 0 < γ)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : p ≤ μ.real {ω | X ω ≤ a}) (hr : q ≤ μ.real {ω | a+γ ≤ X ω}) :
    ENNReal.ofReal (γ^2 / 4 * min p q) ≤ evariance X μ ∧
      γ^2 / 4 * (p*q) ≤ γ^2 / 4 * min p q := by
  by_cases hx2 : MemLp X 2 μ
  · obtain ⟨h1, h2⟩ := two_tail hx2 hg hp hq hl hr
    exact ⟨(ENNReal.ofReal_le_ofReal h1).trans_eq (ofReal_variance hx2), h2⟩
  · rw [evariance_eq_top hx.aestronglyMeasurable hx2]
    exact ⟨le_top, mul_le_mul_of_nonneg_left (le_min
      (mul_le_of_le_one_right hp (hr.trans measureReal_le_one))
      (mul_le_of_le_one_left hq (hl.trans measureReal_le_one))) (by positivity)⟩

private theorem pow_top (hx : MemLp X ∞ μ) (n : ℕ) : MemLp (X ^ n) ∞ μ := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact memLp_const (1 : ℝ)
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx

private theorem cross_int (hx : MemLp X ∞ μ) (hy : MemLp Y ∞ μ) (m n : ℕ) :
    Integrable (X ^ m * Y ^ n) μ :=
  (show MemLp (X ^ m * Y ^ n) ∞ μ from (pow_top hx m).mul (pow_top hy n)).integrable le_top

private theorem cross (hx : MemLp X ∞ μ) (hy : MemLp Y ∞ μ) (h : IndepFun X Y μ)
    (m n : ℕ) : μ[X ^ m * Y ^ n] = μ[X ^ m] * μ[Y ^ n] := by
  have hi : IndepFun (X ^ m) (Y ^ n) μ :=
    h.comp (measurable_id.pow_const m) (measurable_id.pow_const n)
  exact hi.integral_mul_eq_mul_integral (pow_top hx m).aestronglyMeasurable (pow_top hy n).aestronglyMeasurable

private theorem second_add (hx : MemLp X ∞ μ) (hy : MemLp Y ∞ μ) (h : IndepFun X Y μ)
    (hy0 : μ[Y] = 0) : μ[(X+Y)^2] = μ[X^2] + μ[Y^2] := by
  rw [show (X+Y)^2 = X^2 + Y^2 + (2:ℝ) • (X^1 * Y^1) by
        funext ω; simp [Pi.pow_apply]; ring]
  rw [integral_add' (((pow_top hx 2).integrable le_top).add
      ((pow_top hy 2).integrable le_top)) ((cross_int hx hy 1 1).smul (2:ℝ)),
      integral_add' ((pow_top hx 2).integrable le_top) ((pow_top hy 2).integrable le_top)]
  simp only [Pi.smul_apply, integral_smul, cross hx hy h]
  simp [hy0]

private theorem fourth_add (hx : MemLp X ∞ μ) (hy : MemLp Y ∞ μ) (h : IndepFun X Y μ)
    (hx0 : μ[X] = 0) (hy0 : μ[Y] = 0) :
    μ[(X+Y)^4] = μ[X^4] + μ[Y^4] + 6 * μ[X^2] * μ[Y^2] := by
  have h0 := ((pow_top hx 4).integrable le_top).add ((pow_top hy 4).integrable le_top)
  have h1 := (cross_int hx hy 1 3).smul (4:ℝ)
  have h2 := (cross_int hx hy 2 2).smul (6:ℝ)
  have h3 := (cross_int hx hy 3 1).smul (4:ℝ)
  rw [show (X+Y)^4 = X^4 + Y^4 + (4:ℝ) • (X^1 * Y^3) + (6:ℝ) • (X^2 * Y^2) +
        (4:ℝ) • (X^3 * Y^1) by funext ω; simp [Pi.pow_apply]; ring]
  rw [integral_add' ((h0.add h1).add h2) h3, integral_add' (h0.add h1) h2,
      integral_add' h0 h1,
      integral_add' ((pow_top hx 4).integrable le_top) ((pow_top hy 4).integrable le_top)]
  simp only [Pi.smul_apply, integral_smul, cross hx hy h]
  simp only [pow_one, hx0, hy0, smul_eq_mul]
  ring

private theorem single_fourth (hx : MemLp X ∞ μ) {M : ℝ} (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    μ[X^4] ≤ M^2 * μ[X^2] := by
  rw [← integral_const_mul]
  refine integral_mono_ae ((pow_top hx 4).integrable le_top)
    (((pow_top hx 2).integrable le_top).const_mul _) ?_
  filter_upwards [hM] with ω hω
  simp only [Pi.pow_apply]
  rw [show X ω ^ 4 = X ω ^ 2 * X ω ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hω.trans (le_abs_self _))) (sq_nonneg _)

theorem fourth_sum {ι : Type*} {Z : ι → Ω → ℝ} {M : ℝ}
    (hm : ∀ i, AEMeasurable (Z i) μ) (h : iIndepFun Z μ)
    (hc : ∀ i, μ[Z i] = 0) (hb : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ M) (s : Finset ι) :
    let S := ∑ i ∈ s, Z i
    MemLp S ∞ μ ∧ μ[S] = 0 ∧ μ[S^4] ≤ M^2 * μ[S^2] + 3 * μ[S^2]^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let S := ∑ j ∈ s, Z j
    obtain ⟨hs, hs0, h4⟩ := ih
    have hz : MemLp (Z i) ∞ μ := memLp_top_of_bound (hm i).aestronglyMeasurable M
      (by simpa only [Real.norm_eq_abs] using hb i)
    have hi' := h.indepFun_finsetSum_of_notMem₀ hm hi
    rw [Finset.sum_insert hi, add_comm]
    refine ⟨hs.add hz, ?_, ?_⟩
    · rw [integral_add' (hs.integrable le_top) (hz.integrable le_top), hs0, hc, add_zero]
    · rw [fourth_add hs hz hi' hs0 (hc i), second_add hs hz hi' (hc i)]
      nlinarith only [h4, single_fourth hz (hb i), sq_nonneg μ[(Z i)^2]]

/-- Tangent inequality for fourth-moment interpolation. -/
private theorem tangent (A : ℝ) (ha : 0 ≤ A) (x : ℝ) :
    3 * A^2 * x^2 ≤ 2 * A^3 * |x| + x^4 := by
  have hp : 0 ≤ |x| * (|x| + 2*A) * (|x| - A)^2 := by positivity
  have h2 : |x| ^ 2 = x^2 := sq_abs x
  have h4 : |x| ^ 4 = x^4 := by rw [show 4 = 2*2 from rfl, pow_mul, pow_mul, h2]
  rw [← h2, ← h4]
  linarith only [hp]

theorem interpolate (hx : MemLp X ∞ μ) {M : ℝ} (hm : 0 ≤ M)
    (h4 : μ[X^4] ≤ M^2 * μ[X^2] + 3 * μ[X^2]^2) :
    (1/2 : ℝ) * min (μ[X^2] / M) (Real.sqrt μ[X^2]) ≤ ∫ ω, |X ω| ∂μ := by
  let v := μ[X^2]
  let A := 2 * max M (Real.sqrt v)
  have hv : 0 ≤ v := integral_nonneg (fun ω => sq_nonneg (X ω))
  have hl : 0 ≤ ∫ ω, |X ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
  by_cases h : v = 0
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      (by change 1/2 * Real.sqrt v ≤ _; simpa [h] using hl)
  have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm h)
  have hr := Real.sqrt_pos_of_pos hvp
  have hA : 0 < A := by unfold A; positivity
  have hmv := max_le_iff.mp (show max M (Real.sqrt v) ≤ A / 2 by unfold A; linarith)
  have h4' : μ[X^4] ≤ A^2 * v := by
    apply h4.trans
    change M^2 * v + 3 * v^2 ≤ _
    have hh : M^2 + 3 * v ≤ A^2 := by
      nlinarith [Real.sq_sqrt hv, pow_le_pow_left₀ hm hmv.1 2,
        pow_le_pow_left₀ hr.le hmv.2 2]
    nlinarith only [mul_le_mul_of_nonneg_right hh hv]
  have ht := integral_mono (((pow_top hx 2).integrable le_top).const_mul (3*A^2))
    ((((hx.integrable le_top).abs).const_mul (2*A^3)).add ((pow_top hx 4).integrable le_top))
    (fun ω => tangent A hA.le (X ω))
  rw [integral_add' (((hx.integrable le_top).abs).const_mul (2*A^3))
        ((pow_top hx 4).integrable le_top)] at ht
  simp only [integral_const_mul] at ht
  have hvL : v ≤ A * (∫ ω, |X ω| ∂μ) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hA)
    change 3*A^2*v ≤ 2*A^3*(∫ ω, |X ω| ∂μ) + μ[X^4] at ht
    linarith only [ht, h4']
  rcases le_total M (Real.sqrt v) with hM|hM
  · unfold A at hvL
    rw [max_eq_right hM] at hvL
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    apply le_of_mul_le_mul_left _ hr
    change Real.sqrt v * (1/2 * Real.sqrt v) ≤ _
    linarith only [Real.sq_sqrt hv, hvL]
  · unfold A at hvL
    rw [max_eq_left hM] at hvL
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    rw [← mul_div_assoc, div_le_iff₀ (hr.trans_le hM)]
    change 1/2 * v ≤ _
    linarith only [hvL]

/-- Anti-concentration for any finite partial sum of independent,
essentially bounded centered real variables. -/
theorem holder_fourth {ι : Type*} {Z : ι → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, AEMeasurable (Z i) μ) (h : iIndepFun Z μ)
    (hc : ∀ i, μ[Z i] = 0) (hb : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ M) (s : Finset ι) :
    let S := ∑ i ∈ s, Z i
    let v := μ[S^2]
    (1/2 : ℝ) * min (v / M) (Real.sqrt v) ≤ ∫ ω, |S ω| ∂μ := by
  obtain ⟨hs, _, h4⟩ := fourth_sum hm h hc hb s
  exact interpolate hs hM h4

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity
end
