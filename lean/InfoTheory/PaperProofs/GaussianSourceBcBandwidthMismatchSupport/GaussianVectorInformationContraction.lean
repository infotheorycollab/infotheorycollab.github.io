import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.BlockConverse

/-! Gaussian-vector information contraction via the scalar Han functional. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianDhtAffineBridge

private theorem corrKernel_zero_apply (x : ℝ) : corrKernel 0 x = stdNormal := by
  ext s hs
  rw [affineKernel_apply]
  simp

private theorem vecKernel_corrZero_apply : ∀ (n : ℕ) (x : Vec n),
    vecKernel (fun _ => corrKernel 0) n x = vecLaw n
  | 0, x => by
    cases x
    rfl
  | n + 1, x => by
    change (corrKernel 0 ∥ₖ vecKernel (fun _ => corrKernel 0) n)
      (show ℝ × Vec n from x) = stdNormal.prod (vecLaw n)
    rw [Kernel.parallelComp_apply, corrKernel_zero_apply,
      vecKernel_corrZero_apply n]

private theorem pushLast_vecKernel_corrZero {A : Type*} [MeasurableSpace A]
    {n : ℕ} (J : Measure (A × Vec n)) [IsProbabilityMeasure J] :
    pushLast (vecKernel (fun _ => corrKernel 0) n) J = J.fst.prod (vecLaw n) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_pushLast _ _ hf]
  simp_rw [vecKernel_corrZero_apply]
  rw [lintegral_prod _ hf.aemeasurable, Measure.fst, lintegral_map hf.lintegral_prod_right' measurable_fst]

private theorem gaussianHanValue_zero_right (a r : ℝ) (ha : a ^ 2 < 1) :
    gaussianHanValue a 0 (exp (-2 * r)) = -(1 / 2) * log (outVar a r) := by
  have hv : 0 < outVar a r := by
    unfold outVar
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr ha)
      (mul_nonneg (sq_nonneg a) (exp_pos _).le)
  have hExp := exp_pos (-2 * r)
  have hRatio : exp (-2 * r) / (exp (-2 * r) * outVar a r) = (outVar a r)⁻¹ := by
    field_simp [hv.ne', hExp.ne']
  simp only [gaussianHanValue, bridgeCovariance, bridgeCoupling, zero_div, zero_mul, mul_zero,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, mul_one, zero_add]
  change (1 / 2 : ℝ) * log (exp (-2 * r) / (exp (-2 * r) * outVar a r)) =
    -(1 / 2) * log (outVar a r)
  rw [hRatio, log_inv]
  ring

/-- Applying the same Gaussian correlation channel to every independent
standard Gaussian coordinate contracts information by the entropy-power
bound evaluated at the original information per coordinate. -/
theorem gaussianVectorInformation_contraction {A : Type} [MeasurableSpace A] {n : ℕ}
    (hn : 0 < n) {J : Measure (A × Vec n)} [IsProbabilityMeasure J]
    (hX : J.snd = vecLaw n) (hFin : klDiv J (J.fst.prod (vecLaw n)) ≠ ∞)
    {a : ℝ} (ha : a ^ 2 < 1) :
    let r := (klDiv J (J.fst.prod (vecLaw n))).toReal / (n : ℝ)
    klDiv (pushLast (vecKernel (fun _ => corrKernel a) n) J) (J.fst.prod (vecLaw n)) ≤
      ENNReal.ofReal (-(n : ℝ) / 2 * log (outVar a r)) := by
  intro r
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hBound := klDiv_block_le n (fun _ => a) (fun _ => 0) (fun _ => r)
    (fun _ => ha) (fun _ => by norm_num) (fun _ => by simp) J hX hFin
  rw [pushLast_vecKernel_corrZero] at hBound
  have hSum : (∑ i ∈ Finset.range n, (infoSeq n J i).toReal) =
      (klDiv J (J.fst.prod (vecLaw n))).toReal := by
    rw [← ENNReal.toReal_sum (fun i hi => infoSeq_ne_top hFin (Finset.mem_range.mp hi)), sum_infoSeq]
  have hCentered : (∑ i ∈ Finset.range n, ((infoSeq n J i).toReal - r)) = 0 := by
    rw [Finset.sum_sub_distrib, hSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change _ - (n : ℝ) * (_ / (n : ℝ)) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn₀, sub_self]
  have hValue : (∑ i ∈ Finset.range n, (gaussianHanValue a 0 (exp (-2 * r)) +
        hanSlope a 0 (exp (-2 * r)) * ((infoSeq n J i).toReal - r))) =
      -(n : ℝ) / 2 * log (outVar a r) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hCentered, mul_zero, add_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, gaussianHanValue_zero_right a r ha]
    ring
  exact hBound.trans (le_of_eq (congrArg ENNReal.ofReal hValue))

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
