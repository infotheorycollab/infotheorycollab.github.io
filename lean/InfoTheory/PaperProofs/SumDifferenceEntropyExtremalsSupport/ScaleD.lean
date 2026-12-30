import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tiny
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem scale_D {q : Weight} (H : Tiny q) {R : GroupPMF G} (hr : R.HasFiniteEntropy)
    (hz : R.pmf 0 = 0) :
    q.val*ell q - 4*q.val ≤ minus (spike q R) ∧
    (R.entropy ≤ 1 → minus (spike q R) ≤ q.val*ell q+8*q.val) := by
  have hp := H.pos
  have hl := H.lp
  have hk := H.quarter
  have ht := sub_nonneg.mpr q.property.2
  obtain ⟨hd,_,hx,_⟩ := tail_decomposition q hr hz
  obtain ⟨hj,hj'⟩ := J_bounds hr
  have hx' : errorTerm q R (reflect R) ≤ 3*q.val^2*ell q :=
    hx.2.trans (bin_square hp hk)
  have ha : 0 ≤ 2*q.val*(1-q.val) := by positivity
  have he := abs_le.mp (base_ranges q hp hk).1
  unfold baseD at he
  constructor
  · linarith only [hd,he.1,mul_nonneg ha hj,hx.1,mul_nonneg (sq_nonneg q.val) (minus_nonneg hr),
      mul_nonneg (mul_nonneg hp.le ht) R.entropy_nonneg,mul_le_mul_of_nonneg_left H.qL hp.le,
      mul_le_mul_of_nonneg_left hk hp.le,
      mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) ha,
      hp,sq_nonneg q.val]
  intro hm
  have h₁ : minus R ≤ 1 := (increment_top false hr).trans hm
  linarith only [hd,he.2,hx',mul_le_mul_of_nonneg_left hj' ha,
    mul_le_mul_of_nonneg_left hm (mul_nonneg hp.le ht),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg q.val),mul_le_mul_of_nonneg_left hk hp.le,
    mul_le_mul_of_nonneg_left H.qL hp.le,hp]

open Lean in
run_cmd do
  for n in #[``scale_D] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
