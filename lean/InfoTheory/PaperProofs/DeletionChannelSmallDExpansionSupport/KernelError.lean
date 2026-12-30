import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LogKernel

/-! The normalized convolution error goes to zero uniformly for every sequence under the same exponential envelope. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def envelope (k : ℕ) := (1/2:ℝ)^k
def kernelError (m k : ℕ) := envelope k * |(m:ℝ)^2*logKernel (m-k) - 1|

theorem env_sum : Summable envelope := summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem env_second : Summable (fun k : ℕ => (k:ℝ)^2 * envelope k) :=
  summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1/2:ℝ)‖ < 1)

theorem error_env : Summable (fun k : ℕ => envelope k * (2*(k+1:ℝ)^2 + 1)) := by
  have hs := ((summable_nat_add_iff 1).mpr env_second).mul_left 4
  refine (hs.add env_sum).congr ?_
  intro k
  simp only [envelope,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem error_bound (m k : ℕ) : ‖kernelError m k‖ ≤ envelope k * (2*(k+1:ℝ)^2+1) := by
  have hp : 0 ≤ envelope k := by unfold envelope; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold kernelError; positivity)]
  apply mul_le_mul_of_nonneg_left _ hp
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg (m:ℝ)),abs_one]
  exact add_le_add (shifted_kernel m k) le_rfl

theorem error_sum (m : ℕ) : Summable (kernelError m) :=
  error_env.of_norm_bounded (error_bound m)

theorem error_limit : Tendsto (fun m => ∑' k, kernelError m k) atTop (𝓝 0) := by
  have hh (k) : Tendsto (fun m => kernelError m k) atTop (𝓝 0) := by
    simpa [kernelError] using ((shifted_limit k).sub_const 1).abs.const_mul (envelope k)
  simpa using tendsto_tsum_of_dominated_convergence (f := kernelError) (g := fun _ => 0)
    error_env hh (Eventually.of_forall error_bound)

open Lean in
run_cmd do
  for nm in #[``env_sum,``env_second,``error_env,``error_bound,``error_sum,``error_limit] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
