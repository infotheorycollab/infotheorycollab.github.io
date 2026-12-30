import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ThreeSize
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem three_cost {q : Weight} (H : Tiny q) :
    |slope q*q.val*(1-q.val)*(R₃ q).entropy - q.val^2*log 2| * ell q ≤ 8*q.val^2 := by
  have h := H.pos
  have hl := H.lp
  have hk := H.quarter
  obtain ⟨hm,hu,_⟩ := three_size H
  have h₀ : |(1-q.val)*(R₃ q).entropy - q.val/2*ell q| ≤ q.val := by
    rw [abs_le]
    have hm' : (R₃ q).entropy ≤ 1 := (three_size H).2.2
    constructor <;> linarith only [hm,hu,h,mul_le_mul_of_nonneg_left hm' h.le,
      mul_nonneg h.le (R₃ q).entropy_nonneg]
  let z := slope q*ell q
  have hz : |z| ≤ 2 := by
    rw [abs_of_nonneg (zero_le_one.trans H.slope_bounds.1)]
    exact H.slope_bounds.2.1
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hz h.le) h₀ (abs_nonneg _)
    (by positivity : 0 ≤ 2*q.val)
  have h₂ := mul_le_mul_of_nonneg_right H.scaled (by positivity : 0 ≤ q.val^2 * ell q)
  have h₃ : 8/ell q * (q.val^2 * ell q) = 8*q.val^2 := by field_simp
  rw [h₃] at h₂
  rw [← abs_of_pos h,← abs_mul,abs_of_pos h,← abs_mul] at h₁
  rw [← abs_of_pos (by positivity : 0 < q.val^2 * ell q),← abs_mul] at h₂
  rw [← abs_of_pos hl,← abs_mul,abs_le]
  unfold z at h₁
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,sq_nonneg q.val]

open Lean in
run_cmd do
  for n in #[``three_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
