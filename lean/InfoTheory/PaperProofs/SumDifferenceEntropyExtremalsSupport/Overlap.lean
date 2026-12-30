import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Selector
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tangent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def overlap (x y : ℝ) := entTerm x + entTerm y - entTerm (x+y)

theorem overlap_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ overlap x y := sub_nonneg.mpr (ent_add_le hx hy)

theorem overlap_sum (t : Weight) {P Q : GroupPMF α} (hp : P.HasFiniteEntropy)
    (hq : Q.HasFiniteEntropy) :
    HasSum (fun z => overlap ((1-t.val)*P.pmf z) (t.val*Q.pmf z))
      (binEnt t.val - info t P Q) := by
  have h := ((weighted_sum hp (sub_nonneg.mpr t.property.2)).add
    (weighted_sum hq t.property.1)).sub (mix_finite t hp hq).hasSum
  convert h using 1
  · rfl
  unfold info binEnt GroupPMF.entropy
  ring

theorem overlap_upper {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < u) (hv : 0 < v) (he : u+v = 1) :
    overlap x y ≤ x*(-log u) + y*(-log v) := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [overlap,hx',hy',entTerm_zero]
  have h₁ := tangent hx (mul_pos hu h)
  have h₂ := tangent hy (mul_pos hv h)
  rw [log_mul hu.ne' h.ne'] at h₁
  rw [log_mul hv.ne' h.ne'] at h₂
  rw [overlap,show entTerm (x+y) = -(x+y)*log (x+y) from ite_eq_right h.not_ge]
  linarith only [h₁,h₂,congrArg (fun t => t*(x+y)) he]

theorem overlap_formula {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    overlap x y = x*log ((x+y)/x) + y*log ((x+y)/y) := by
  have h := add_pos hx hy
  simp only [overlap,entTerm,ite_eq_right hx.not_ge,ite_eq_right hy.not_ge,
    ite_eq_right h.not_ge,log_div h.ne' hx.ne',log_div h.ne' hy.ne']
  ring

open Lean in
run_cmd do
  for n in #[``overlap, ``overlap_nonneg, ``overlap_sum, ``overlap_upper, ``overlap_formula] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
