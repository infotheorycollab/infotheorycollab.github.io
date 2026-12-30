import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderScale
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderLoss

/-! Normalization at the high-noise scale and the BSC clause of Lemma 7. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

lemma first_order_scale {t : ℝ} (ht : 0 < t) :
    (t^(1/3:ℝ))^3 = t ∧ (t^(1/3:ℝ))^5 = t^(5/3:ℝ) := by
  constructor <;> rw [← Real.rpow_mul_natCast ht.le] <;> norm_num

lemma FirstOrder.normalized (Q : FirstOrder) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hq : Q.q = 2*a*t^(1/3:ℝ)) (hs : t < 1) :
    Q.bscEnvelope t / t^(5/3:ℝ) =
      (corrScale t*Q.source.bias)^2/2 +
      (1-Q.q)^2/(4*a*(2-Q.q)*(1-t)) + t^(1/3:ℝ) := by
  let x := t^(1/3:ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos ht _
  obtain ⟨h3,h5⟩ := first_order_scale ht
  have h1 : 0 < 2-Q.q := Q.denom_pos
  have h2 := sub_pos.mpr hs
  have he : 1-(1-Q.q)^2 = 2*a*x*(2-Q.q) := by
    rw [← show Q.q = 2*a*x from hq]
    ring
  have hc : corrScale t = x⁻¹ := Real.rpow_neg ht.le _
  unfold bscEnvelope
  rw [he,hc,← h5]
  change (t/2*(Q.source.bias^2+(1-Q.q)^2*t/(2*a*x*(2-Q.q)*(1-t)))+t^2)/x^5 =
    (x⁻¹*Q.source.bias)^2/2+(1-Q.q)^2/(4*a*(2-Q.q)*(1-t))+x
  have ht3 : x^3 = t := h3
  field_simp
  rw [← ht3]
  ring

theorem first_order_envelope_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (firstOrderAt a t).bscEnvelope t/t^(5/3:ℝ))
      (𝓝[>] 0) (𝓝 (a^2/2+1/(8*a))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx := ht.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/3)
  have hq : Tendsto (fun t => (firstOrderAt a t).q) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t => 2*a*t^(1/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hx.const_mul (2*a)
    refine h0.congr' ?_
    filter_upwards [first_order_parameter ha] with t hs
    exact hs.2.1.symm
  have h := ((((first_order_bias_limit ha).pow 2).div_const 2).add
    (((hq.const_sub 1).pow 2).div (((hq.const_sub 2).const_mul (4*a)).mul
      (ht.const_sub 1)) (by positivity))).add hx
  rw [show a^2/2+(1-0)^2/(4*a*(2-0)*(1-0))+0 = a^2/2+1/(8*a) by ring] at h
  refine h.congr' ?_
  filter_upwards [first_order_parameter ha,self_mem_nhdsWithin,
    ht.eventually (gt_mem_nhds zero_lt_one)] with t hq' ht' hu
  exact ((firstOrderAt a t).normalized ha ht' hq'.2.1 hu).symm

end
run_cmd do
  for result in #[``first_order_scale, ``FirstOrder.normalized, ``first_order_envelope_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
