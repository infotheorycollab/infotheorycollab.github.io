import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.NearZero
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.OverlapAtom
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem conv_atom (P Q : GroupPMF G) (x y : G) :
    P.pmf x * Q.pmf y ≤ (P.conv Q).pmf (x+y) := by
  rw [conv_pmf_eq]
  have hs : Summable (fun z => P.pmf z * Q.pmf (x+y-z)) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (P.nonneg _) (Q.nonneg _))
      (fun z => mul_le_of_le_one_right (P.nonneg z) (Q.le_one _)) P.summable
  simpa using hs.le_tsum x (fun z _ => mul_nonneg (P.nonneg z) (Q.nonneg _))

theorem both_atom (q : Weight) {R : GroupPMF G} {r : G} (hh : 0 < R.pmf r)
    {z : G} {S : GroupPMF G} (hz : R.pmf r ^ 2 ≤ S.pmf z) (h : 0 < q.val) :
    0 < q.val^2*S.pmf z ∧ q.val^2*S.pmf z ≤ q.val^2 ∧
      q.val^2*(1-2*(1-R.pmf r)) ≤ q.val^2*S.pmf z := by
  exact ⟨mul_pos (by positivity) ((by positivity : 0 < R.pmf r ^ 2).trans_le hz),
    mul_le_of_le_one_right (sq_nonneg _) (S.le_one _),
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-R.pmf r)]) (sq_nonneg _)⟩

theorem single_atom (q : Weight) (P : GroupPMF G) (z : G) :
    (1-(both q).val)*(spike (single q) P).pmf z =
      (1-q.val)^2*(dirac 0).pmf z + 2*q.val*(1-q.val)*P.pmf z := by
  have hp : 0 < 1+q.val := by linarith [q.property.1]
  simp only [both,spike,single,mix]
  field_simp
  ring

theorem minus_error (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4)
    {R : GroupPMF G} (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0)
    {r : G} (hh : 0 < R.pmf r) :
    errorTerm q R (reflect R) ≤ 6*q.val^3 + 2*(1-R.pmf r)*q.val^2*(2*(-log q.val)+1) := by
  have h₁ : R.pmf r ^ 2 ≤ (R.conv (reflect R)).pmf 0 := by
    simpa [reflect,sq] using conv_atom R (reflect R) r (-r)
  obtain ⟨hy,hu,hl⟩ := both_atom q hh h₁ h
  have hm := overlap_atom (both q)
    (mix_finite (single q) origin_finite (mix_finite half hr (reflect_finite hr)))
    (hasFiniteEntropy_conv _ _ hr (reflect_finite hr)) 0
  have h₀ : (1-(both q).val)*(mix (single q) (dirac 0) (mix half R (reflect R))).pmf 0 =
      (1-q.val)^2 := by
    apply (single_atom q (mix half R (reflect R)) 0).trans
    simp [mix,reflect,hz,dirac]
  rw [h₀] at hm
  have he := origin_overlap h k hy hu hl
  change overlap ((1-q.val)^2) (q.val^2*(R.conv (reflect R)).pmf 0) ≤
    binEnt (q.val^2) - errorTerm q R (reflect R) at hm
  linarith only [he,hm]

open Lean in
run_cmd do
  for n in #[``conv_atom, ``both_atom, ``single_atom, ``minus_error] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
