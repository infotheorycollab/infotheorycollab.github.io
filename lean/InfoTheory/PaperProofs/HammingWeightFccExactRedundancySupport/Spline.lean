module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Perturb
/-! # Exact cubic spline values and moments for Theorem 3 -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def cubic := acor (tent 1)

theorem cubic_kernel : Kernel cubic (power (tent 1)) := acor_kernel (tent_cont _) (tent_compact _)

theorem cubic_pos : ∀ x, 0 ≤ cubic x := acor_positive (tent_pos 1)

theorem cubic_mass : (∫ x, cubic x) = 1 := by
  rw [cubic,acor_mass (tent_pair _).int,tent_area (by norm_num),one_pow,one_pow]

theorem cubic_outside {x : ℝ} (h : 2 ≤ |x|) : cubic x = 0 := by
  have he (y : ℝ) : tent 1 y*tent 1 (y-x) = 0 := by
    rcases le_total 1 |y| with h₁|h₁
    · simp [tent,max_eq_right (sub_nonpos.mpr h₁)]
    have hh : 1 ≤ |y-x| := by
      have := abs_sub y (y-x)
      rw [sub_sub_cancel] at this
      linarith
    simp [tent,max_eq_right (sub_nonpos.mpr hh)]
  simp [cubic,acor,he]

def quad (a b c d y : ℝ) := a*c*y+(a*d+b*c)*y^2/2+b*d*y^3/3

theorem integrate_lines {f : ℝ → ℝ} {l u a b c d : ℝ} (h : l ≤ u)
    (he : ∀ y ∈ Icc l u, f y = (a+b*y)*(c+d*y)) :
    (∫ y in l..u, f y) = quad a b c d u-quad a b c d l := by
  have hd (x : ℝ) : HasDerivAt (quad a b c d) ((a+b*x)*(c+d*x)) x := by
    unfold quad
    have hi := hasDerivAt_id' x
    convert ((hi.const_mul (a*c)).add
      (((hi.pow 2).const_mul (a*d+b*c)).div_const (2:ℝ))).add
      (((hi.pow 3).const_mul (b*d)).div_const (3:ℝ)) using 1
    norm_num
    ring
  refine Eq.trans ?_ (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := quad a b c d) (f' := fun y => (a+b*y)*(c+d*y)) (fun y _ => hd y)
    ((show Continuous (fun y => (a+b*y)*(c+d*y)) by fun_prop).intervalIntegrable _ _))
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  exact he

def prodTent (x y : ℝ) := tent 1 y * tent 1 (y-x)

theorem cubic_window {x : ℝ} (hx : x ≤ 2) :
    cubic x = ∫ y in x-1..1, prodTent x y := by
  rw [intervalIntegral.integral_of_le (by linarith : x-1 ≤ 1),← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  intro y hy
  simp only [mem_Icc,not_and_or,not_le] at hy
  rcases hy with h|h
  · have hh : 1 ≤ |y-x| := by linarith [neg_le_abs (y-x)]
    simp [prodTent,tent,max_eq_right (sub_nonpos.mpr hh)]
  have hh : 1 ≤ |y| := by linarith [le_abs_self y]
  simp [prodTent,tent,max_eq_right (sub_nonpos.mpr hh)]

theorem tent_up {x : ℝ} (h : -1 ≤ x) (k : x ≤ 0) : tent 1 x = 1+x := by
  rw [tent,abs_of_nonpos k,max_eq_left (by linarith),sub_neg_eq_add]

theorem tent_down {x : ℝ} (h : 0 ≤ x) (k : x ≤ 1) : tent 1 x = 1-x := by
  rw [tent,abs_of_nonneg h,max_eq_left (by linarith)]

theorem product_middle {x a b : ℝ} (ha : x-1 ≤ a) (hp : 0 ≤ a)
    (hb : b ≤ 1) (hq : b ≤ x) (hab : a ≤ b) :
    (∫ y in a..b, prodTent x y) = quad 1 (-1) (1-x) 1 b-quad 1 (-1) (1-x) 1 a := by
  apply integrate_lines hab
  intro y hy
  rw [prodTent,tent_down (by linarith [hy.1,hy.2] : 0 ≤ y) (by linarith [hy.1,hy.2]),tent_up (by linarith [hy.1,hy.2]) (by linarith [hy.1,hy.2])]
  ring

theorem cubic_far {x : ℝ} (h : 1 ≤ x) (hu : x ≤ 2) : cubic x = (2-x)^3/6 := by
  rw [cubic_window hu,product_middle le_rfl (by linarith) le_rfl h (by linarith)]
  unfold quad
  ring

theorem cubic_near {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1) : cubic x = 2/3-x^2+x^3/2 := by
  have hi : Continuous (prodTent x) :=
    (tent_cont _).mul ((tent_cont _).comp (continuous_id.sub continuous_const))
  have hl : (∫ y in x-1..0, prodTent x y) = quad 1 1 (1-x) 1 0-quad 1 1 (1-x) 1 (x-1) := by
    apply integrate_lines (by linarith)
    intro y hy
    rw [prodTent,tent_up (by linarith [hy.1,hy.2] : -1 ≤ y) hy.2,tent_up (by linarith [hy.1,hy.2]) (by linarith [hy.1,hy.2])]
    ring
  have hr : (∫ y in x..1, prodTent x y) = quad 1 (-1) (1+x) (-1) 1-quad 1 (-1) (1+x) (-1) x := by
    apply integrate_lines hu
    intro y hy
    rw [prodTent,tent_down (by linarith [hy.1,hy.2] : 0 ≤ y) hy.2,tent_down (by linarith [hy.1,hy.2]) (by linarith [hy.1,hy.2])]
    ring
  rw [cubic_window (by linarith : x ≤ 2),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (x-1) x)
      (hi.intervalIntegrable x 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (x-1) 0)
      (hi.intervalIntegrable 0 x),hl,hr,product_middle (by linarith) le_rfl hu le_rfl h]
  unfold quad
  ring

def weighted (n x : ℝ) := max |x| |n| * cubic x

theorem weighted_integral (n : ℝ) :
    moment (bump cubic n) =
      2*((∫ x in (0:ℝ)..1, weighted n x)+(∫ x in (1:ℝ)..2, weighted n x)) := by
  have hc := cubic_kernel.cont
  have hi : Continuous (weighted n) := by unfold weighted;fun_prop
  have he (x : ℝ) : weighted n (-x) = weighted n x := by
    rw [weighted,weighted,abs_neg,cubic_kernel.even]
  have hs : (∫ x, weighted n x) = ∫ x in (-2:ℝ)..2, weighted n x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
      ← integral_Icc_eq_integral_Ioc,setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [weighted,cubic_outside (le_of_not_ge fun h => hx (abs_le.mp h)),mul_zero]
  have hh := intervalIntegral.integral_comp_neg (weighted n) (a := 0) (b := 2)
  simp only [he,neg_zero] at hh
  rw [bump_moment cubic_kernel,intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 1) (hi.intervalIntegrable 1 2)]
  refine hs.trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (-2) 0)
    (hi.intervalIntegrable 0 2),← hh,two_mul]

theorem weighted_near {n : ℝ} (hn : n = 0 ∨ n = 1) :
    (∫ x in (0:ℝ)..1, weighted n x) = n*11/24+(1-n)*11/60 := by
  let F (x : ℝ) := n*(2*x/3-x^3/3+x^4/8)+(1-n)*(x^2/3-x^4/4+x^5/10)
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt F (weighted n x) x := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    have he : max |x| |n| = n+(1-n)*x := by
      rcases hn with rfl|rfl
      · simp [abs_of_nonneg hx.1,hx.1]
      simp [abs_of_nonneg hx.1,hx.2]
    rw [weighted,he,cubic_near hx.1 hx.2]
    have h := hasDerivAt_id' x
    convert (((((h.const_mul (2:ℝ)).div_const 3).sub ((h.pow 3).div_const (3:ℝ))).add
      ((h.pow 4).div_const (8:ℝ))).const_mul n).add (((((h.pow 2).div_const (3:ℝ)).sub
      ((h.pow 4).div_const (4:ℝ))).add ((h.pow 5).div_const (10:ℝ))).const_mul (1-n)) using 1
    norm_num
    ring
  have hc := cubic_kernel.cont
  have hi : Continuous (weighted n) := by unfold weighted;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  unfold F
  ring

theorem weighted_far {n : ℝ} (hn : n = 0 ∨ n = 1) :
    (∫ x in (1:ℝ)..2, weighted n x) = 1/20 := by
  let F (x : ℝ) := (4*x^2-4*x^3+3/2*x^4-x^5/5)/6
  have hd (x : ℝ) (hx : x ∈ uIcc (1:ℝ) 2) : HasDerivAt F (weighted n x) x := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    have he : max |x| |n| = x := by
      have hp : 0 ≤ x := by linarith [hx.1]
      rw [abs_of_nonneg hp,max_eq_left]
      rcases hn with rfl|rfl <;> norm_num <;> linarith [hx.1]
    rw [weighted,he,cubic_far hx.1 hx.2]
    have h := hasDerivAt_id' x
    convert (((((h.pow 2).const_mul (4:ℝ)).sub ((h.pow 3).const_mul (4:ℝ))).add
      ((h.pow 4).const_mul (3/2:ℝ))).sub ((h.pow 5).div_const (5:ℝ))).div_const (6:ℝ) using 1
    norm_num
    ring
  have hc := cubic_kernel.cont
  have hi : Continuous (weighted n) := by unfold weighted;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  norm_num [F]

theorem spline_moment (m : ℕ) :
    moment (bump cubic m) = if m = 0 then 7/15 else if m = 1 then 61/60 else (m:ℝ) := by
  split_ifs with h k
  · subst m
    rw [Nat.cast_zero,weighted_integral,weighted_near (.inl rfl),weighted_far (.inl rfl)]
    norm_num
  · subst m
    rw [Nat.cast_one,weighted_integral,weighted_near (.inr rfl),weighted_far (.inr rfl)]
    norm_num
  have he : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  rw [far_moment cubic_kernel,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)),cubic_mass,mul_one]
  exact fun x hx => cubic_outside ((he.trans (le_abs_self _)).trans hx.le)

theorem spline_origin (m : ℕ) :
    bump cubic m 0 = if m = 0 then 2/3 else if m = 1 then 1/6 else 0 := by
  rw [bump,zero_sub,zero_sub,neg_neg,cubic_kernel.even]
  split_ifs with h k
  · subst m
    norm_num [cubic_near (x := 0) (by norm_num) (by norm_num)]
  · subst m
    norm_num [cubic_near (x := 1) (by norm_num) le_rfl]
  have he : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  rw [cubic_outside (he.trans (le_abs_self _))]
  ring

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
