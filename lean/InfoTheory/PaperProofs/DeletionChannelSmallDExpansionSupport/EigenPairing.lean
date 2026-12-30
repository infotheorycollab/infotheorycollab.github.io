import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LimitRoot

/-! Control the pairing of left and right eigenvectors uniformly on the energy ball. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Filter
open scoped Topology
variable {α : Type*} [Fintype α] [Nonempty α]
variable {K B : α → α → ℂ}

theorem limit_bound (h : energy K ≤ (1/32:ℝ)^2) : rms (limitVector K) ≤ 2 := by
  have ht : Tendsto (fun n => rms (iter K n)) atTop (𝓝 (rms (limitVector K))) := by
    unfold rms
    exact (tendsto_finsetSum _ (fun i _ => (limit_coord h i).norm.pow 2)).sqrt.div_const _
  exact le_of_tendsto ht (Eventually.of_forall (iter_bound h))

theorem centered_bound (h : energy K ≤ (1/32:ℝ)^2) :
    rms (fun i => limitVector K i - 1) ≤ 1/6 := by
  have he (i : α) : root K * (limitVector K i - 1) =
      action K (limitVector K) i - (root K - 1) * 1 := by
    rw [mul_sub,root_eq h]
    ring
  have hh := multiplier_lower h (limit_bound h)
  change 15/16 ≤ ‖root K‖ at hh
  apply le_of_mul_le_mul_left _ (by linarith : 0 < ‖root K‖)
  rw [← rms_mul]
  simp only [he]
  refine (rms_sub _ (fun _ => (root K - 1) * 1)).trans ?_
  rw [rms_mul,rms_one]
  linarith [action_le h (limitVector K),limit_bound h,root_close h]

def pairing (f g : α → ℂ) := uniform (fun i => f i * g i)

theorem pairing_lower (h : energy K ≤ (1/32:ℝ)^2) (hb : energy B ≤ (1/32:ℝ)^2) :
    2/3 ≤ ‖pairing (limitVector K) (limitVector B)‖ := by
  have he := pairing_le (limitVector K) (fun i => limitVector B i - 1)
  simp only [mul_sub,mul_one,uniform_diff,root_normalized h] at he
  have hh := he.trans (mul_le_mul (limit_bound h) (centered_bound hb) (rms_nonneg _)
    (by norm_num))
  have ht := norm_sub_norm_le (1:ℂ) (pairing (limitVector K) (limitVector B))
  rw [norm_one,norm_sub_rev] at ht
  unfold pairing at *
  linarith

open Lean in
run_cmd do
  for nm in #[``limit_bound,``centered_bound,``pairing_lower] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
