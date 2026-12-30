import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ReverseFinite
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent


theorem anisotropic_extended (hc : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive) :
    ENNReal.ofReal (rootDet S.toLinearMap * power (Q ∗ P)) ≤
      ENNReal.ofReal (power Q * power P / finrank ℝ E) *
      (CR.fisher Q S.toLinearMap.toContinuousLinearMap +
        CR.fisher P S.toLinearMap.toContinuousLinearMap) := by
  let C := S.toLinearMap.toContinuousLinearMap
  let u := CR.fisher Q C
  let v := CR.fisher P C
  let w := power Q * power P / (finrank ℝ E : ℝ)
  have hd : (0:ℝ) < (finrank ℝ E : ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hw : 0 < w := div_pos (mul_pos (power_pos Q) (power_pos P)) hd
  change _ ≤ ENNReal.ofReal w * (u+v)
  by_cases htop : u+v = ∞
  · rw [htop,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw).ne']
    exact le_top
  have hu := (ENNReal.add_ne_top.mp htop).1
  have hv := (ENNReal.add_ne_top.mp htop).2
  have he := anisotropic (extend_scalar hc) hq hp hs ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hu).ge (ENNReal.ofReal_toReal hv).ge
  rw [← ENNReal.ofReal_toReal htop,← ENNReal.ofReal_mul hw.le,ENNReal.toReal_add hu hv]
  apply ENNReal.ofReal_le_ofReal
  convert he using 1 <;> dsimp [w] <;> ring

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.anisotropic_extended] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
