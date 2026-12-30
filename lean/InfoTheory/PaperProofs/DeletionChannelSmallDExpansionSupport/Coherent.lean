import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.KernelError

/-! Uniform control of the logarithmic convolution, including the entire analytic remainder at each order. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def signedConv (f : ℕ → ℝ) (m : ℕ) :=
  ∑ k ∈ range (m+1), f k * logKernel (m-k)

variable {f g : ℕ → ℝ} {C : ℝ}

theorem conv_error (hf : ∀ k, |f k| ≤ C*envelope k) (m : ℕ) :
    |(m:ℝ)^2*signedConv f m - ∑' k, f k| ≤ C*∑' k, kernelError m k := by
  let F := fun k => (m:ℝ)^2 * (f k * logKernel (m-k))
  have he : HasSum F ((m:ℝ)^2*signedConv f m) := by
    rw [signedConv,mul_sum]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp only [mem_range] at hk
    simp [F,Nat.sub_eq_zero_of_le (by omega : m ≤ k),kernel_zero]
  have hs : Summable f := (env_sum.mul_left C).of_norm_bounded
    (fun k => by simpa only [Real.norm_eq_abs] using hf k)
  have hd := he.sub hs.hasSum
  have hb (k) : ‖F k - f k‖ ≤ C * kernelError m k := by
    rw [Real.norm_eq_abs,show F k-f k=f k*((m:ℝ)^2*logKernel (m-k)-1) by unfold F; ring,
      abs_mul,kernelError,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf k) (abs_nonneg _)
  rw [← hd.tsum_eq,← tsum_mul_left,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hd.summable.norm).trans
    (hd.summable.norm.tsum_le_tsum hb ((error_sum m).mul_left C))

def convError (m : ℕ) := (∑' k, kernelError m k) + (m:ℝ)^2 * envelope m

theorem conv_limit : Tendsto convError atTop (𝓝 0) := by
  simpa only [zero_add] using! error_limit.add env_second.tendsto_atTop_zero

theorem coherent_error (hf : ∀ k, |f k| ≤ C*envelope k)
    (hg : ∀ k, |g k| ≤ C*envelope k) (m : ℕ) :
    |(m:ℝ)^2*(signedConv f m + g m) - ∑' k, f k| ≤ C*convError m := by
  rw [mul_add,add_sub_right_comm,convError,mul_add]
  refine (abs_add_le _ _).trans (add_le_add (conv_error hf m) ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg (m:ℝ)),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hg m) (sq_nonneg _)

theorem coherent_sign {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ f g : ℕ → ℝ,
      (∀ k, |f k| ≤ C*envelope k) → (∀ k, |g k| ≤ C*envelope k) →
      a ≤ ∑' k, f k → (∑' k, f k) ≤ C →
      a/2 ≤ (m:ℝ)^2*(signedConv f m + g m) ∧
        (m:ℝ)^2*(signedConv f m + g m) ≤ C+a/2 := by
  have hh : Tendsto (fun m => C*convError m) atTop (𝓝 0) := by
    simpa using conv_limit.const_mul C
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos ha))] with m hm f g hf hg hl hu
  have ht := abs_le.mp (coherent_error hf hg m)
  change C*convError m < a/2 at hm
  constructor <;> linarith

open Lean in
run_cmd do
  for nm in #[``conv_error,``conv_limit,``coherent_error,``coherent_sign] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
