import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Common
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem tv_triangle (P Q R : GroupPMF α) :
    P.tvDist R ≤ P.tvDist Q + Q.tvDist R := by
  unfold tvDist
  rw [← mul_add,← (summable_abs_sub P Q).tsum_add (summable_abs_sub Q R)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (summable_abs_sub P R).tsum_le_tsum (fun x => abs_sub_le _ _ _)
    ((summable_abs_sub P Q).add (summable_abs_sub Q R))

theorem tv_same (t : Weight) (B P Q : GroupPMF G) :
    (mix t B P).tvDist (mix t B Q) ≤ t.val := by
  have h (x) : |(mix t B P).pmf x - (mix t B Q).pmf x| =
      t.val * |P.pmf x - Q.pmf x| := by
    simp only [mix,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg t.property.1]
  unfold tvDist
  simp_rw [h]
  rw [tsum_mul_left,mul_left_comm]
  exact mul_le_of_le_one_right t.property.1 (tvDist_le_one P Q)

theorem tv_sums (t : Weight) {B : GroupPMF G} (A : GroupPMF G)
    (hs : reflect B = B) :
    ((mix t B A).conv (mix t B A)).tvDist (reflect ((mix t B A).conv (mix t B A))) ≤
      2*t.val := by
  rw [reflect_conv,reflect_mix,hs,two_mul]
  apply le_trans (tv_triangle _ ((mix t B A).conv (mix t B (reflect A))) _)
  apply add_le_add
  · rw [conv_mix t B A,conv_mix t B (reflect A)]
    exact tv_same _ _ _ _
  · rw [mix_conv,mix_conv]
    exact tv_same _ _ _ _

open Lean in
run_cmd do
  for n in #[``tv_triangle, ``tv_same, ``tv_sums] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
