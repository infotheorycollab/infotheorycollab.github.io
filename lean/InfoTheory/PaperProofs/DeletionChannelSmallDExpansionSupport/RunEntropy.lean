import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunCylinders

/-! The renewal entropy is finite under the mean assumption alone. The geometric reference distribution has linear log likelihood. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

namespace RunLaw
variable (p : RunLaw) {μ : ℝ}

def entropy := ∑' n, negMulLog (p.mass n)

def divergence := ∑' n, p.mass n * log (p.mass n / (1/2:ℝ)^(n+1))

theorem bounded (n : ℕ) : p.mass n ≤ 1 :=
  le_trans (p.total.summable.le_tsum n (fun i _ => p.nonneg i)) p.total.tsum_eq.le

theorem geom_log (n : ℕ) : log ((1/2:ℝ)^(n+1)) = -((n:ℝ)+1)*log 2 := by
  rw [log_pow,one_div,log_inv]
  push_cast
  ring

theorem entropy_sum (h : HasSum (fun n : ℕ => (n+1:ℝ)*p.mass n) μ) :
    HasSum (fun n => negMulLog (p.mass n)) p.entropy := by
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (1/2:ℝ)
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => negMulLog_nonneg (p.nonneg n) (p.bounded n))
    ?_ ((h.summable.mul_right (log 2)).add hg)
  intro n
  have ht := atom_bound (p.nonneg n) (show (0:ℝ) ≤ 1 from zero_le_one)
    (show (0:ℝ) ≤ (1/2:ℝ)^(n+1) by positivity) (fun _ => ⟨one_pos,by positivity⟩) 0
  rw [geom_log,exp_zero,log_one] at ht
  rw [negMulLog_eq_neg]
  simp only
  rw [pow_succ] at ht
  linarith [p.nonneg n]

theorem divergence_eq (h : HasSum (fun n : ℕ => (n+1:ℝ)*p.mass n) μ) :
    p.divergence = μ*log 2 - p.entropy := by
  have he (n : ℕ) : p.mass n * log (p.mass n / (1/2:ℝ)^(n+1)) =
      (n+1:ℝ)*p.mass n*log 2 - negMulLog (p.mass n) := by
    by_cases hz : p.mass n = 0
    · simp [hz]
    rw [log_div hz (by positivity),geom_log,negMulLog_eq_neg]
    ring
  simp_rw [divergence,he]
  exact ((h.mul_right (log 2)).sub (p.entropy_sum h)).tsum_eq

end RunLaw

open Lean in
run_cmd do
  for nm in #[``RunLaw.bounded,``RunLaw.geom_log,``RunLaw.entropy_sum,``RunLaw.divergence_eq] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
