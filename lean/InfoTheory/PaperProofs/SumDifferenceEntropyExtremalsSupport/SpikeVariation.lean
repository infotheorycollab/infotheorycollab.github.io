import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Variation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem spike_sum (q : Weight) (R : GroupPMF G) (x : G) :
    ((spike q R).conv (spike q R)).pmf x =
    (1-q.val)^2*(dirac 0).pmf x + 2*q.val*(1-q.val)*R.pmf x +
    q.val^2*(R.conv R).pmf x := by
  unfold spike
  rw [mix_conv,dirac_zero_conv,conv_mix,conv_dirac_zero]
  simp only [mix]
  ring

theorem spike_outside (q : Weight) (R : GroupPMF G) :
    1-((spike q R).conv (spike q R)).pmf 0 ≤ q.val*(2-q.val) := by
  rw [spike_sum]
  have h : (dirac (0:G)).pmf 0 = 1 := by simp [dirac]
  rw [h]
  linarith only [mul_nonneg (mul_nonneg q.property.1 (sub_nonneg.mpr q.property.2))
    (R.nonneg 0),mul_nonneg (sq_nonneg q.val) ((R.conv R).nonneg 0)]

theorem tv_spike (q : Weight) (R : GroupPMF G) :
    2*q.val*(1-q.val)*R.tvDist (reflect R) ≤
    ((spike q R).conv (spike q R)).tvDist (reflect ((spike q R).conv (spike q R))) +
    q.val^2*(R.conv R).tvDist (reflect (R.conv R)) := by
  let S := (spike q R).conv (spike q R)
  let D := R.conv R
  let b := 2*q.val*(1-q.val)
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) q.property.1)
    (sub_nonneg.mpr q.property.2)
  have h (x : G) : b*|R.pmf x - (reflect R).pmf x| ≤
      |S.pmf x - (reflect S).pmf x| + q.val^2*|D.pmf x - (reflect D).pmf x| := by
    have he : b*(R.pmf x - (reflect R).pmf x) =
        (S.pmf x - (reflect S).pmf x) - q.val^2*(D.pmf x - (reflect D).pmf x) := by
      simp only [S,D,b,reflect,spike_sum,dirac,neg_eq_zero]
      ring
    rw [← abs_of_nonneg hb,← abs_mul,he]
    have hu := abs_sub (S.pmf x - (reflect S).pmf x) (q.val^2*(D.pmf x - (reflect D).pmf x))
    rwa [abs_mul,abs_of_nonneg (sq_nonneg q.val)] at hu
  have ht := ((summable_abs_sub R (reflect R)).mul_left b).tsum_le_tsum h
    ((summable_abs_sub S (reflect S)).add
      ((summable_abs_sub D (reflect D)).mul_left (q.val^2)))
  rw [(summable_abs_sub S _).tsum_add ((summable_abs_sub D _).mul_left _),
    tsum_mul_left,tsum_mul_left] at ht
  unfold tvDist
  unfold b S D at ht
  linarith only [ht]

open Lean in
run_cmd do
  for n in #[``spike_sum, ``spike_outside, ``tv_spike] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
