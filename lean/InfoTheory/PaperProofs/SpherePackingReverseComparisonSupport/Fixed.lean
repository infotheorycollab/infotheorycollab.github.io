import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Finite

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

variable {n : ℕ} {s : ℝ}

theorem shrink_limit : Tendsto shrink atTop (𝓝 1) := by
  unfold shrink
  simpa only [sub_zero,Real.sqrt_one] using ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))).sqrt

theorem fixed_slice (hn : 2 ≤ n) (hs : 0 < s) (hu : s < 1) :
    1 ≤ exp (s^2/2) * slice (n-2) (width n s) := by
  have hp : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < (n:ℝ)-s^2 := by nlinarith
  have hb : 0 < 1 - s^2/n := by rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  rw [slice, width, div_pow, sq_sqrt (by positivity)]
  rw [← log_le_log_iff (by norm_num) (by positivity), log_one, log_mul (by positivity)
    (by positivity), log_exp, log_pow, log_sqrt hb.le, Nat.cast_sub hn]
  push_cast
  have he : -(s^2/((n:ℝ)-s^2)) ≤ log (1 - s^2/n) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos hb)
    exact le_of_eq (by field_simp; ring)
  have hh : ((n:ℝ)-2)*(s^2/((n:ℝ)-s^2)) ≤ s^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hr]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : (n:ℝ)-2 ≤ n-s^2)
      (sq_nonneg s)).trans_eq (mul_comm _ _)
  nlinarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hn')]

theorem normal_upper (hn : 2 ≤ n) :
    Z n * √n * shrink n ≤ 2*√(π/2) := by
  have hp : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq := shrink_pos hn
  have hu := (normalization hn).2
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu.le (sqrt_nonneg _)) hq.le).trans
  apply le_of_sq_le_sq _ (by positivity)
  have hv : 0 ≤ 1-1/(n:ℝ) := by rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith
  rw [shrink,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ π/2),
    sq_sqrt hv,sq_sqrt (by positivity : 0 ≤ (n:ℝ)),sq_sqrt (div_nonneg
      (by positivity) (by linarith))]
  have : 0 < (n:ℝ)-1 := by linarith
  field_simp
  <;> linarith

def fixedBase (n : ℕ) (s : ℝ) := √(π/2)*exp (s^2/2)/(s*shrink n)

theorem fixed_penalty (hn : 2 ≤ n) (hs : 0 < s) (hu : s < 1) :
    penalty n s ≤ fixedBase n s ^ ((n:ℝ)⁻¹) := by
  have hp : 0 < n := by omega
  have hq := shrink_pos hn
  have hz : 0 < Z n := wallis_pos _
  have hw := fixed_slice hn hs hu
  have ht : 0 < slice (n-2) (width n s) := pos_of_mul_pos_right
    (one_pos.trans_le hw) (exp_pos _).le
  have hh : 0 < middle n s := by
    unfold middle
    have : 0 < width n s := by unfold width; positivity
    positivity
  have hb := retention_pos n s
  apply rpow_le_rpow (by positivity : 0 ≤ 1/retention n s) _ (by positivity)
  apply (one_div_le_one_div_of_le hh (le_max_right (bands n) (middle n s))).trans
  unfold middle fixedBase
  have he := normal_upper hn
  have hm := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*√(π/2))
  rw [width] at ht hw hm ⊢
  field_simp
  <;> nlinarith only [he,hm]

theorem fixed_error (hs : 0 < s) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |fixedBase n s ^ ((n:ℝ)⁻¹) - 1| ≤ C / n := by
  let L := √(π/2)*exp (s^2/2) / (s*1)
  have hL : 0 < L := by unfold L; positivity
  have ht : Tendsto (fun n => fixedBase n s) atTop (𝓝 L) :=
    tendsto_const_nhds.div (shrink_limit.const_mul s) (by positivity)
  let C := |log L|+1
  have he : ∀ᶠ n in atTop, |log (fixedBase n s)| ≤ C :=
    (ht.log hL.ne').abs.eventually (ge_mem_nhds (by unfold C; linarith))
  refine ⟨2*C, ?_⟩
  filter_upwards [he, ht.eventually (lt_mem_nhds hL),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with n hb hp hn hn'
  rw [rpow_def_of_pos hp, ← div_eq_mul_inv]
  have hh := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) n)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hh
  rw [← abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hh
  have hu : |log (fixedBase n s) / n| ≤ 1 :=
    hh.trans (div_le_one_of_le₀ hn (by positivity))
  exact (Real.abs_exp_sub_one_le hu).trans (by linarith [show 2*C/n = 2*(C/n) by ring])

open Lean in
run_cmd do
  for result in [``shrink_limit, ``fixed_slice, ``normal_upper, ``fixed_penalty, ``fixed_error] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
