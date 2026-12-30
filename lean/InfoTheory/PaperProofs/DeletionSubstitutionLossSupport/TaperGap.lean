import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Taper
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagChanges
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Cyclic
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
variable {m b R : ℕ} {δ s : ℝ}
noncomputable section

theorem corr_step (P : Cell m) (j : Fin (m+1)) :
    |corr P (j.val+1)-pair P 0 j| ≤ 1-corr P 1 := by
  by_cases h : j.val+1 ≤ m
  · let k : Fin (m+1) := ⟨j.val+1,by omega⟩
    have hh : pair P j k = corr P 1 := by
      have hv := corr_lag P j.val (j.val+1) (by omega) h
      rw [show j.val+1-j.val = 1 by omega] at hv
      exact hv
    have he : pair P k j = pair P j k := by simp [pair,mul_comm]
    rw [corr_eq P h]
    change |pair P 0 k-pair P 0 j| ≤ _
    exact abs_le.mpr ⟨by linarith [pair_triangle P 0 j k],by linarith [pair_triangle P 0 k j]⟩
  have hh : corr P (j.val+1) = pair P 0 j := by
    unfold corr
    congr 1
    exact Fin.ext (show min (j.val+1) m = j.val by omega)
  rw [hh,sub_self,abs_zero]
  exact sub_nonneg.mpr (abs_le.mp (corr_bound P 1)).2

theorem taper_gap (P : Cell m) (j : Fin (m+1)) :
    (knot P j.succ-taper j.succ * pair P 0 j)^2 ≤ 2*(1-corr P 1) := by
  have hu : |knot P j.succ-taper j.succ * pair P 0 j| ≤ 1-corr P 1 := by
    change |taper j.succ * corr P (j.val+1)-taper j.succ * pair P 0 j| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (taper_range _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (taper_range _).2).trans (corr_step _ _)
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  exact hv.trans (by nlinarith [abs_le.mp (corr_bound P 1)])

theorem taper_error (hd : 0 ≤ δ) (hs : 0 ≤ s) (P : Space b m) :
    ‖signal δ s P-taperMap (plainSignal δ s P)‖^2 ≤
      ∑ i, ∑ _ : Fin (m+1), δ*s*(2*(1-corr (P i) 1)) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro j _
  let a := knot (P i) j.succ-taper j.succ * pair (P i) 0 j
  have hv (k : Bool) :
      (signal δ s P-taperMap (plainSignal δ s P)) (i,j,k) = √(δ*s) * coeff 0 a k := by
    change √(δ*s) * coeff (knot (P i) j.castSucc) (knot (P i) j.succ) k -
      √(δ*s)*pair (P i) 0 j * coeff (taper j.castSucc) (taper j.succ) k = _
    rw [knot_left]
    cases k <;> simp [coeff,taper,a] <;> ring
  simp only [hv,mul_pow,sq_sqrt (mul_nonneg hd hs),← Finset.mul_sum,
    coeff_sq,linear_integral,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_add]
  exact mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 3)).trans
    (taper_gap _ _)) (mul_nonneg hd hs)

end

run_cmd do
  for result in #[``corr_step, ``taper_gap, ``taper_error] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
