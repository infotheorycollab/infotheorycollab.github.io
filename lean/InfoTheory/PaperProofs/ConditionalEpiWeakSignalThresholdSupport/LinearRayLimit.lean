import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TransportDet
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.VariableSlope
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.StrictGap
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

theorem linearEquiv_of_det {T : E →L[ℝ] E} (h : T.toLinearMap.det ≠ 0) :
    ∃ A : E ≃ₗ[ℝ] E, A.toLinearMap = T.toLinearMap := by
  have hk : T.toLinearMap.ker = ⊥ := by
    by_contra hn
    exact h (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have hi := LinearMap.ker_eq_bot.mp hk
  exact ⟨LinearEquiv.ofBijective T.toLinearMap ⟨hi,LinearMap.surjective_of_injective hi⟩,rfl⟩

theorem positive_fisher_approx {j : ℝ≥0∞} (hj : 0 < j) :
    ∃ a : ℝ, 0 < a ∧ ENNReal.ofReal a ≤ j := by
  by_cases h : j = ∞
  · exact ⟨1,zero_lt_one,by simp [h]⟩
  · exact ⟨j.toReal,ENNReal.toReal_pos hj.ne' h,(ENNReal.ofReal_toReal h).le⟩

theorem linear_ray_limit (h : isotropic E) (hq : finiteLaw Q) (hp : finiteLaw P)
    {W : Measure E} [IsProbabilityMeasure W] (hw : finiteLaw W)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap)
    (A : ℕ → E ≃ₗ[ℝ] E) {T : E →L[ℝ] E}
    (hAT : Tendsto (fun i => (A i).toLinearMap.toContinuousLinearMap) atTop (𝓝 T))
    (hA : ∀ i, ‖(A i).toLinearMap.toContinuousLinearMap‖ ≤ 1) (hT : T ≠ 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) {r : ℝ}
    (hr : r < power (Q ∗ P) * (rootDet S.toLinearMap - power W)) :
    ∀ᶠ i in atTop, detScale (A i).toLinearMap.toContinuousLinearMap * r <
      commonGap Q P (W.map (A i)) (t i) := by
  let C := S.toLinearMap.toContinuousLinearMap
  let B (i : ℕ) := (A i).toLinearMap.toContinuousLinearMap
  let V (i : ℕ) := W.map (A i)
  let D (i : ℕ) := pushedCov (B i) C
  let G := pushedCov T C
  haveI : ∀ i, IsProbabilityMeasure (V i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (B i).continuous.measurable.aemeasurable).mpr inferInstance
  have hV : ∀ i, finiteLaw (V i) := fun i => hw.linear (A i)
  have hD : Tendsto D atTop (𝓝 G) := ((covariance_continuous C).tendsto T).comp hAT
  have hVM (i : ℕ) : Moments (center (V i)) (D i) := by
    change Moments (center (W.map (B i))) _
    rw [center_map W hw.2]
    exact mapped_covariance (center W) hc (B i)
  have htail (i n : ℕ) : tail (center (V i)) n ≤ tail (center W) n := by
    change tail (center (W.map (B i))) n ≤ _
    rw [center_map W hw.2]
    exact mapped_tail (center W) (center_second W hw.2) (hA i) n
  have hV₂ (i : ℕ) : ∫ x, ‖x‖^2 ∂V i ≤ ∫ x, ‖x‖^2 ∂W := by
    have hm : AEStronglyMeasurable (fun x : E => ‖x‖^2) (W.map (B i)) :=
      (continuous_norm.pow 2).aestronglyMeasurable
    have he := integral_map (B i).continuous.measurable.aemeasurable hm
    have hi := (integrable_map_measure hm (B i).continuous.measurable.aemeasurable).mp (hV i).2
    change (∫ x, ‖x‖^2 ∂W.map (B i)) ≤ _
    rw [he]
    refine integral_mono hi hw.2 fun x => ?_
    have hx : ‖B i x‖ ≤ ‖x‖ :=
      calc ‖B i x‖ ≤ ‖B i‖ * ‖x‖ := (B i).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hA i) (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have htm : Tendsto (fun i => (t i)^2 * ∫ x, ‖x‖^2 ∂V i) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _)))
      (fun i => mul_le_mul_of_nonneg_left (hV₂ i) (sq_nonneg _)) ?_
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
      ((ht.mono_right nhdsWithin_le_nhds).pow 2).mul_const (∫ x, ‖x‖^2 ∂W)
  have hdet := (detScale_continuous.tendsto T).comp hAT
  have hpW : Tendsto (fun i => power (V i)) atTop (𝓝 (detScale T*power W)) := by
    have he (i : ℕ) : power (V i) = detScale (B i)*power W := by
      rw [show V i = W.map (A i) from rfl,power_linear hw]
      exact mul_comm _ _
    exact (hdet.mul_const (power W)).congr (fun i => (he i).symm)
  have hfq := transported_fisher_pos hq.2 hs hT
  have hfp := transported_fisher_pos hp.2 hs hT
  obtain ⟨a,b,ha,hb,hmargin⟩ : ∃ a b : ℝ,
      ENNReal.ofReal a ≤ CR.fisher Q G ∧ ENNReal.ofReal b ≤ CR.fisher P G ∧
        detScale T*r < power Q * power P * ((a+b) / finrank ℝ E) -
          (detScale T*power W)*power (Q ∗ P) := by
    by_cases hd : T.toLinearMap.det = 0
    · have hzero : detScale T = 0 := by
        rw [detScale,hd,abs_zero,Real.zero_rpow (div_ne_zero two_ne_zero
          (by exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'))]
      obtain ⟨a,ha,hfit⟩ := positive_fisher_approx hfq
      refine ⟨a,0,hfit,by simp,?_⟩
      simp only [hzero,zero_mul,sub_zero,add_zero]
      have hd' : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
      exact mul_pos (mul_pos (power_pos Q) (power_pos P)) (div_pos ha hd')
    have hR : 0 < detScale T := by unfold detScale; exact Real.rpow_pos_of_pos (abs_pos.mpr hd) _
    have hC := C.isPositive_toLinearMap_iff.mpr hs
    have hdetG := covariance_det T C hC
    have hdetG' : G.toLinearMap.det ≠ 0 := by
      intro hz
      change rootDet G.toLinearMap = _ at hdetG
      rw [rootDet,hz,Real.zero_rpow (div_ne_zero one_ne_zero
        (by exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'))] at hdetG
      exact (ne_of_lt (mul_pos hR (root_pos hs))) hdetG
    obtain ⟨U,hU⟩ := linearEquiv_of_det hdetG'
    have hU' : U.toLinearMap.IsPositive := by
      rw [hU]
      exact G.isPositive_toLinearMap_iff.mp (covariance_positive T C hC)
    obtain ⟨a,b,ha,hb,hy⟩ := fisher_budgets h hq hp hU'
    rw [hU] at ha hb hy
    change ENNReal.ofReal a ≤ CR.fisher Q G at ha
    change ENNReal.ofReal b ≤ CR.fisher P G at hb
    rw [hdetG] at hy
    refine ⟨a,b,ha,hb,?_⟩
    calc
      _ < detScale T * (power (Q ∗ P) * (rootDet S.toLinearMap - power W)) :=
        mul_lt_mul_of_pos_left hr hR
      _ = (detScale T * rootDet S.toLinearMap)*power (Q ∗ P) -
          (detScale T*power W)*power (Q ∗ P) := by ring
      _ ≤ _ := sub_le_sub_right hy _
  obtain ⟨r',hr₁,hr₂⟩ := exists_between hmargin
  have hgood := variable_slope hp hq hV ht htm D hD hVM
    (tail_limit (center_second W hw.2)) htail hfq hfp ha hb hpW hr₂
  filter_upwards [(hdet.mul_const r).eventually (gt_mem_nhds hr₁),hgood] with i hi hj
  exact hi.trans_le hj

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.linearEquiv_of_det, ``Reverse.positive_fisher_approx, ``Reverse.linear_ray_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
