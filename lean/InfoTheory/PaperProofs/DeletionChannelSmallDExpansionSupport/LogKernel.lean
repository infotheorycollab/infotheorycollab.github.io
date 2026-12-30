import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunAbel

/-! The signed logarithmic coefficient kernel after convolution. Its rescaled shifts have a polynomial envelope uniform in the coefficient order. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def logKernel (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then -1 else
  1/((n:ℝ)*(n-1))

theorem kernel_zero : logKernel 0 = 0 := by simp [logKernel]

theorem kernel_norm (n : ℕ) : (n:ℝ)^2*|logKernel n| ≤ 2 := by
  by_cases h : n = 0
  · simp [h]
  by_cases hu : n = 1
  · norm_num [hu,logKernel]
  have hp : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hh : 0 < (n:ℝ)*(n-1) := by nlinarith
  rw [logKernel,ite_eq_right h,ite_eq_right hu,abs_of_pos (one_div_pos.mpr hh),← mul_div_assoc,div_le_iff₀ hh]
  nlinarith

theorem shifted_kernel (m k : ℕ) : (m:ℝ)^2 * |logKernel (m-k)| ≤ 2*(k+1:ℝ)^2 := by
  by_cases hk : m ≤ k
  · rw [Nat.sub_eq_zero_of_le hk,kernel_zero,abs_zero,mul_zero]
    positivity
  have hn : (1:ℝ) ≤ (m-k:ℕ) := by exact_mod_cast (by omega : 1 ≤ m-k)
  have hh : (m:ℝ) ≤ (k+1:ℝ)*((m-k:ℕ):ℝ) := by
    have he : (m:ℝ) = k+((m-k:ℕ):ℝ) := by exact_mod_cast (by omega : m = k+(m-k))
    nlinarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
    (abs_nonneg (logKernel (m-k)))).trans ?_
  rw [mul_pow,mul_assoc,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (kernel_norm _) (by positivity)

theorem shifted_limit (k : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*logKernel (m-k)) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := ((tendsto_const_nhds (x:=(k:ℝ))).div_atTop ht).const_sub 1
  have hg := ((tendsto_const_nhds (x:=(k:ℝ)+1)).div_atTop ht).const_sub 1
  have hs := (hh.mul hg).inv₀ (by norm_num)
  norm_num only [sub_zero,one_mul,inv_one] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop (k+2)] with m hm
  have hp : (k:ℝ)+2 ≤ m := by exact_mod_cast hm
  have hk : (m:ℝ) ≠ 0 := by linarith
  rw [logKernel,ite_eq_right (by omega),ite_eq_right (by omega),Nat.cast_sub (by omega)]
  have ha : (m:ℝ)-k ≠ 0 := by linarith
  have hb : (m:ℝ)-k-1 ≠ 0 := by linarith
  have hc : (m:ℝ)-(k+1) ≠ 0 := by linarith
  field_simp
  ring

open Lean in
run_cmd do
  for nm in #[``kernel_zero,``kernel_norm,``shifted_kernel,``shifted_limit] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
