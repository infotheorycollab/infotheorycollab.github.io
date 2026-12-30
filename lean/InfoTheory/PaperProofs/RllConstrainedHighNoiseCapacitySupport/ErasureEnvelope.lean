import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.LagPotential
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ExponentialArea

/-! Normalization of the erasure loss for the first-order family. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

def erasureArea := Real.log 2 - Real.pi^2/24

def FirstOrder.erasureEnvelope (Q : FirstOrder) (t ε : ℝ) :=
  t*(Q.source.bias^2/2 + Q.source.bias^4 + t*lagPotential Q.q ε 0)

lemma FirstOrder.erasure_normalized (Q : FirstOrder) {a t : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hq : Q.q = 2*a*t^(1/3:ℝ)) (ε : ℝ) :
    Q.erasureEnvelope t ε/t^(5/3:ℝ) =
      (corrScale t*Q.source.bias)^2/2 +
      (corrScale t*Q.source.bias)^2*Q.source.bias^2 + (erasureArea+ε)/(2*a) := by
  let x := t^(1/3:ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos ht _
  obtain ⟨h3,h5⟩ := first_order_scale ht
  have hc : corrScale t = x⁻¹ := Real.rpow_neg ht.le _
  unfold erasureEnvelope lagPotential erasureArea
  rw [pow_zero,exponential_area,hq,hc,← h5]
  change (t*(Q.source.bias^2/2 + Q.source.bias^4 +
    t*((Real.log 2-Real.pi^2/24+ε*1)/(2*a*x))))/x^5 = _
  field_simp
  rw [← show x^3 = t from h3]
  ring

lemma first_order_bias_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (firstOrderAt a t).source.bias) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx := ht.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/3)
  have h := hx.mul (first_order_bias_limit ha)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t^(1/3:ℝ)*(corrScale t*(firstOrderAt a t).source.bias) = _
  rw [← mul_assoc,mul_comm _ (corrScale t),corrScale_mul ht,one_mul]

theorem erasure_envelope_limit {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    Tendsto (fun t => (firstOrderAt a t).erasureEnvelope t ε/t^(5/3:ℝ))
      (𝓝[>] 0) (𝓝 (a^2/2+(erasureArea+ε)/(2*a))) := by
  have hd := (first_order_bias_limit ha).pow 2
  have h := ((hd.div_const 2).add (hd.mul ((first_order_bias_zero ha).pow 2))).add_const
    ((erasureArea+ε)/(2*a))
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [first_order_parameter ha,self_mem_nhdsWithin] with t hq ht
  exact ((firstOrderAt a t).erasure_normalized ha ht hq.2.1 ε).symm

end
run_cmd do
  for result in #[``FirstOrder.erasure_normalized, ``first_order_bias_zero, ``erasure_envelope_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
