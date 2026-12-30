import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.LinearRayLimit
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


open ContinuousLinearMap

theorem detScale_smul_pos (T : E →L[ℝ] E) {t : ℝ} (ht : 0 < t) :
    detScale (t • T) = t^2 * detScale T := by
  have hn : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'
  unfold detScale
  rw [toLinearMap_smul,LinearMap.det_smul,abs_mul,abs_of_nonneg (pow_nonneg ht.le _),
    Real.mul_rpow (pow_nonneg ht.le _) (abs_nonneg _),← Real.rpow_natCast_mul ht.le,
    show (finrank ℝ E : ℝ)*(2/finrank ℝ E) = 2 by field_simp,
    show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast]

theorem detScale_equiv_pos (A : E ≃ₗ[ℝ] E) : 0 < detScale A.toLinearMap.toContinuousLinearMap := by
  unfold detScale
  exact Real.rpow_pos_of_pos (abs_pos.mpr A.isUnit_det'.ne_zero) _

theorem scaled_power (hq : finiteLaw Q) {t : ℝ} (ht : 0 < t) :
    power (scaleLaw Q t) = t^2 * power Q := by
  let T := t • ContinuousLinearMap.id ℝ E
  have hdet : T.toLinearMap.det ≠ 0 := by
    simp [T,toLinearMap_smul,LinearMap.det_smul,pow_ne_zero _ ht.ne']
  obtain ⟨A,hA⟩ := linearEquiv_of_det hdet
  have hE : A.toLinearMap.toContinuousLinearMap = T := by
    apply ContinuousLinearMap.coe_injective
    exact hA
  have he : (A : E → E) = fun x => t • x := by
    funext x
    exact congrArg (fun B : E →L[ℝ] E => B x) hE
  rw [scaleLaw,← he,power_linear hq]
  have hd : |A.toLinearMap.det| ^ (2 / (finrank ℝ E : ℝ)) =
      detScale (t • ContinuousLinearMap.id ℝ E) := by
    rw [show (t • ContinuousLinearMap.id ℝ E) = T from rfl,← hE]
    rfl
  rw [hd,detScale_smul_pos _ ht]
  have hid : detScale (ContinuousLinearMap.id ℝ E) = 1 := by simp [detScale]
  rw [hid,mul_one,mul_comm]

def rawGap (X Y W : Measure E) :=
  power (X ∗ W) * power (Y ∗ W) - power X * power Y -
    power W * power ((X ∗ Y) ∗ W)

theorem raw_eq_scaled {W : Measure E} [IsProbabilityMeasure W] (hw : finiteLaw W)
    {t : ℝ} (ht : 0 < t) :
    rawGap Q P (scaleLaw W t) = t^2 * commonGap Q P W t := by
  unfold rawGap commonGap
  rw [noise_law,noise_law,noise_law,scaled_power hw ht]
  field_simp

theorem scale_normalized_map (W : Measure E) (A B : E ≃ₗ[ℝ] E)
    {t : ℝ} (h : t • B.toLinearMap = A.toLinearMap) :
    scaleLaw (W.map B) t = W.map A := by
  rw [scaleLaw,Measure.map_map (show Measurable (fun x : E => t • x) from
      measurable_const.smul measurable_id)
    (show Measurable (B : E → E) from B.toContinuousLinearEquiv.continuous.measurable)]
  congr 1
  funext x
  exact LinearMap.congr_fun h x

theorem gap_linear_equiv (hq : finiteLaw Q) (hp : finiteLaw P)
    {W : Measure E} [IsProbabilityMeasure W] (hw : finiteLaw W) (A : E ≃ₗ[ℝ] E) :
    rawGap (Q.map A) (P.map A) (W.map A) =
      (detScale A.toLinearMap.toContinuousLinearMap)^2 * rawGap Q P W := by
  unfold rawGap
  rw [← map_sum,← map_sum,← map_sum,← map_sum,power_linear (hq.conv hw),
    power_linear (hp.conv hw),power_linear hq,power_linear hp,power_linear hw,
    power_linear ((hq.conv hp).conv hw)]
  rw [show detScale A.toLinearMap.toContinuousLinearMap =
    |A.toLinearMap.det| ^ (2 / (finrank ℝ E : ℝ)) from rfl]
  ring

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.detScale_smul_pos, ``Reverse.detScale_equiv_pos, ``Reverse.scaled_power, ``Reverse.raw_eq_scaled, ``Reverse.scale_normalized_map, ``Reverse.gap_linear_equiv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
