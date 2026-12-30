import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Denominator
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def baseTerm (q : Weight) (x d : ℝ) := q.val*(1-q.val)*x + q.val^2*d

theorem plus_tail (q : Weight) {R : GroupPMF G} (hr : R.HasFiniteEntropy)
    (hz : R.pmf 0 = 0) :
    plus (spike q R) = baseTerm q R.entropy (plus R) + F q + errorTerm q R R := by
  have h := tail_decomposition q hr hz
  unfold baseTerm
  linarith only [h.1,h.2.1]

theorem tail_bounds (q : Weight) {R : GroupPMF G} (hr : R.HasFiniteEntropy)
    (hz : R.pmf 0 = 0) :
    plus (spike q R) - baseTerm q R.entropy (plus R) ∈ Set.Icc (F q) (F q + 3*log 2) ∧
    minus (spike q R) - baseTerm q R.entropy (minus R) ∈ Set.Icc (F q) (F q + 3*log 2) := by
  have h := tail_decomposition q hr hz
  have hu : binEnt (q.val^2) ≤ log 2 := bin_bound (both q)
  have hj := J_bounds hr
  have hn := mul_nonneg q.property.1 (sub_nonneg.mpr q.property.2)
  have hq := mul_le_of_le_one_right q.property.1 (sub_le_self 1 q.property.1)
  have hw := mul_le_mul_of_nonneg_right (hq.trans q.property.2) hj.1
  rw [plus_tail q hr hz,h.1]
  unfold baseTerm
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [hu,h.2.2.1.1,h.2.2.1.2,h.2.2.2.1,h.2.2.2.2,hw,hj.1,hj.2,
      mul_nonneg hn hj.1]

open Lean in
run_cmd do
  for n in #[``baseTerm, ``plus_tail, ``tail_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
