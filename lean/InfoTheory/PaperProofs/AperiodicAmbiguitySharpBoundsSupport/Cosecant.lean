module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Atlas
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp

/-! Integrated cosecant correction and the endpoint harmonic estimate. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset Real
open Complex (I)

theorem chord (x : ℝ) :
    ‖Complex.exp ((2*x : ℝ)*I)-1‖ = 2*|sin x| := by
  have h := congrArg (fun z : ℂ => ‖z‖) (Complex.two_sin (x : ℂ))
  simp only [norm_mul,Complex.norm_I, mul_one, Complex.norm_ofNat, ← Complex.ofReal_sin,
    Complex.norm_real,Real.norm_eq_abs] at h
  rw [h, norm_sub_rev]
  have he : 1 - Complex.exp ((2*x : ℝ)*I) = Complex.exp (x*I) *
      (Complex.exp (-x*I) - Complex.exp (x*I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, neg_mul, add_neg_cancel,
      Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem geometric_bound (M : ℕ) (x : ℝ) :
    ‖∑ i : Fin M, Complex.exp ((2*x : ℝ)*I)^i.val‖ * sin |x| ≤ 1 := by
  let z := Complex.exp ((2*x : ℝ)*I)
  have hn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : (∑ i : Fin M, z^i.val) * (z-1) = z^M-1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => z^n)]
    exact geom_sum_mul z M
  have hh := congrArg (fun w : ℂ => ‖w‖) he
  change ‖(∑ i : Fin M, z^i.val)*(z-1)‖ = ‖z^M-1‖ at hh
  rw [norm_mul,chord] at hh
  have ht := norm_sub_le (z^M) 1
  rw [norm_pow,hn,one_pow,norm_one] at ht
  have hs : sin |x| ≤ |sin x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; exact le_abs_self _
    · rw [abs_of_nonpos hx, sin_neg]; exact neg_le_abs _
  change ‖∑ i : Fin M, z^i.val‖ * sin |x| ≤ 1
  refine le_trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) ?_
  linarith

theorem cosecant_local {x : ℝ} (hx : 0 < x) (hu : x ≤ π / 2) :
    1 / sin x ≤ 1/x + x/3 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  rw [div_le_iff₀ hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sin_gt_sub_cube hx).le
      (by positivity : 0 ≤ 1/x + x/3))
  have h : x^2 ≤ 3 := by nlinarith [pi_lt_d2]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ x^3 by positivity)]

theorem half_harmonic (d : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ range d, 1 / ((j : ℝ)+1/2) ≤ 2 + log (2*d-1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · subst d; norm_num
    have hd' : 1 ≤ d := by omega
    have hr : 1 ≤ (d : ℝ) := by exact_mod_cast hd'
    have ha : 0 < 2*(d : ℝ)-1 := by linarith
    have hb : 0 < 2*(d : ℝ)+1 := by positivity
    rw [sum_range_succ,Nat.cast_succ,show 2*((d : ℝ)+1)-1 = 2*d+1 by ring]
    have hh := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at hh
    have he : (2*(d : ℝ)-1)/(2*d+1)-1 = -(1/(d+1/2 : ℝ)) := by
      field_simp
      ring
    linarith [ih hd']

def burden (p : ℝ) := 2/π * log (p-2) + 2 + 2/π

theorem cosecant_sum (d : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp : p = 2*d+1) :
    p + 2 * (∑ i : Fin d, 1 / sin (π*(i.val+1/2)/p)) ≤ p * burden p := by
  have hp0 : 0 < p := by rw [hp]; positivity
  have hh : ∑ j ∈ range d, ((j : ℝ)+1/2) = (d : ℝ)^2/2 := by
    clear hp hp0 hd
    induction d with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      ring
  have hc : ∑ i : Fin d, 1 / sin (π*(i.val+1/2)/p) ≤
      p / π * (2 + log (p-2)) + π/(3*p) * ((d : ℝ)^2/2) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 1 / sin (π*((i : ℝ)+1/2)/p)),← hh,
      show p-2 = 2*d-1 by linarith]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (half_harmonic d hd) (show 0 ≤ p / π by positivity)) le_rfl)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hi' : (i : ℝ) + 1 ≤ d := by exact_mod_cast (mem_range.mp hi : i+1 ≤ d)
    have hu : π*((i : ℝ)+1/2)/p ≤ π/2 := by
      rw [div_le_iff₀ hp0]
      nlinarith [pi_pos]
    apply le_trans (cosecant_local (by positivity) hu)
    exact le_of_eq (by field_simp)
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)))
  have he : π^2*(d : ℝ)^2 ≤ (3*π - 6)*p^2 := by
    calc
      _ ≤ 10*(d : ℝ)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [pi_pos,pi_lt_d2]
      _ ≤ 3*p^2 := by rw [hp]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [pi_gt_d2]) (sq_nonneg _)
  unfold burden
  have := pi_pos
  field_simp
  linarith

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
