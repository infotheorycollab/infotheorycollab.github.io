import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LimitVector

/-! The limiting multiplier lies in the disk of radius 1/16 about one and yields a normalized eigenfunction. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Filter
open scoped Topology
variable {α : Type*} [Fintype α] [Nonempty α]
variable {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2)
def root (K : α → α → ℂ) := multiplier K (limitVector K)

include h

theorem action_limit (i : α) :
    Tendsto (fun n => action K (iter K n) i) atTop (𝓝 (action K (limitVector K) i)) := by
  unfold action uniform
  exact (tendsto_finsetSum _ (fun j _ => (limit_coord h j).const_mul (K i j))).div_const _

theorem root_limit :
    Tendsto (fun n => multiplier K (iter K n)) atTop (𝓝 (root K)) := by
  unfold root multiplier uniform
  exact tendsto_const_nhds.add ((tendsto_finsetSum _ (fun i _ => action_limit h i)).div_const _)

theorem root_close : ‖root K - 1‖ ≤ 1/16 := by
  apply le_of_tendsto ((root_limit h).sub_const 1).norm
  exact Eventually.of_forall (fun n => multiplier_close h (iter_bound h n))

theorem root_ne : root K ≠ 0 := by
  intro he
  have hh := root_close h
  rw [he,zero_sub,norm_neg,norm_one] at hh
  norm_num at hh

theorem root_eq (i : α) : root K * limitVector K i = 1 + action K (limitVector K) i := by
  have ht : Tendsto (fun n => iter K (n+1) i) atTop (𝓝 (limitVector K i)) :=
    (limit_coord h i).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique ((root_limit h).mul ht)
  refine (tendsto_const_nhds.add (action_limit h i)).congr' ?_
  exact Eventually.of_forall (fun n => (advance_eq h (iter_bound h n) i).symm)

theorem root_normalized : uniform (limitVector K) = 1 := by
  apply mul_left_cancel₀ (root_ne h)
  rw [uniform,← mul_div_assoc,mul_sum,mul_one]
  simp only [root_eq h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,add_div]
  rw [div_self (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := α)))]
  rfl

open Lean in
run_cmd do
  for nm in #[``action_limit,``root_limit,``root_close,``root_ne,``root_eq,``root_normalized] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
