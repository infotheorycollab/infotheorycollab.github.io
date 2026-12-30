import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderMoments
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DefectLimit

/-! The first-order family at scale s. Clipping only defines a valid
law away from the asymptotic regime. It is inactive for small t > 0. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

def firstOrderAt (a t : ℝ) : FirstOrder where
  q := max 0 (min 1 (2*a/corrScale t))
  nonneg := le_max_left _ _
  upper := max_le zero_le_one (min_le_left _ _)

lemma first_order_parameter {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (firstOrderAt a t).q = 2*a/corrScale t ∧
      (firstOrderAt a t).q = 2*a*t^(1/3:ℝ) ∧ 0 < (firstOrderAt a t).q ∧
      (firstOrderAt a t).q < 1 := by
  have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => 2*a*t^(1/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hl.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/3)).const_mul (2*a)
  filter_upwards [self_mem_nhdsWithin,hu.eventually (gt_mem_nhds zero_lt_one)] with t ht ht'
  have ht0 : 0 < t := ht
  have he : 2*a/corrScale t = 2*a*t^(1/3:ℝ) := by
    unfold corrScale
    rw [Real.rpow_neg ht0.le,div_inv_eq_mul]
  have h1 : 2*a*t^(1/3:ℝ) < 1 := ht'
  have h0 : 0 < 2*a*t^(1/3:ℝ) := by positivity
  change max 0 (min 1 (2*a/corrScale t)) = _ ∧ _
  simp only [firstOrderAt,he,min_eq_right h1.le,max_eq_right h0.le]
  exact ⟨trivial,trivial,h0,h1⟩

theorem first_order_bias_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => corrScale t*(firstOrderAt a t).source.bias) (𝓝[>] 0) (𝓝 a) := by
  have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => 2*a*t^(1/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hl.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/3)).const_mul (2*a)
  have hq : Tendsto (fun t => (firstOrderAt a t).q) (𝓝[>] 0) (𝓝 0) := by
    refine hu.congr' ?_
    filter_upwards [first_order_parameter ha] with t ht
    exact ht.2.1.symm
  have h := (tendsto_const_nhds (x := 2*a)).div (hq.const_sub 2) (by norm_num)
  rw [show 2*a/(2-0) = a by ring] at h
  refine h.congr' ?_
  filter_upwards [first_order_parameter ha,self_mem_nhdsWithin] with t ht ht0
  change 2*a/(2-(firstOrderAt a t).q) = _
  rw [FirstOrder.bias,← mul_div_assoc,ht.1,mul_div_cancel₀ _ (show 0 < corrScale t from Real.rpow_pos_of_pos ht0 _).ne']

end
run_cmd do
  for result in #[``first_order_parameter, ``first_order_bias_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
