import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSymmetry
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockPair
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}

theorem double {W D : Op I} (hw : IsStrictlyPos W) (hd : D.IsHermitian)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    let U : Op I := hw.isHermitian.eigenvectorUnitary
    let x := hw.isHermitian.eigenvalues
    2*fisher W D s = ∑ i, ∑ j, paired (x i) (x j) (Complex.normSq ((Uᴴ*D*U) i j)) s := by
  intro U x
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1.le⟩
  have hu := Ioo_subset_Icc_self hs
  rw [two_mul]
  conv_lhs => rhs; rw [← symmetric hw hd hu]
  rw [spectral hw D hu,spectral hw D ht,sub_sub_cancel,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  <;> rfl

theorem envelope {W D : Op I} (hw : IsStrictlyPos W) (hd : D.IsHermitian)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    fisher W D (1/2) ≤ fisher W D s ∧ fisher W D s ≤ fisher W D (1/2) / bump s := by
  have hm : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  constructor
  · apply le_of_mul_le_mul_left _ (zero_lt_two (α:=ℝ))
    rw [double hw hd hm,double hw hd hs]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (pair_bounds (hw.eigenvalues_pos i) (hw.eigenvalues_pos j) (Complex.normSq_nonneg _) hs).1
  · apply le_of_mul_le_mul_left _ (zero_lt_two (α:=ℝ))
    rw [← mul_div_assoc,double hw hd hs,double hw hd hm,div_eq_mul_inv,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← div_eq_mul_inv]
    exact (pair_bounds (hw.eigenvalues_pos i) (hw.eigenvalues_pos j) (Complex.normSq_nonneg _) hs).2

end Block
open Lean in
run_cmd do
  for n in #[``Block.double, ``Block.envelope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
