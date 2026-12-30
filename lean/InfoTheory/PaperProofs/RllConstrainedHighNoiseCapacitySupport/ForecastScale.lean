import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastArea

/-! Joint scaling of the conditional bias, mixing window and posterior
denominator. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

def forecastBias (n L : ℕ) := (renewalSource n L).bias+2*mixResidual n L

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ} {t : ι → ℝ} {r : ℝ}

lemma forecast_bias_scale (n : ℕ) (ht : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale (t i)) l (𝓝 r)) :
    Tendsto (fun i => corrScale (t i)*forecastBias n (L i))
      l (𝓝 (renewalA (n+1)/r)) := by
  have hL := renewal_scale_large ht hr hl
  have hd := (renewal_scaled_defect n ht hr hl).add
    (((mixResidual_small n hL).div hl hr.ne').const_mul 2)
  rw [zero_div,mul_zero,add_zero] at hd
  refine hd.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin,hL.eventually (eventually_ge_atTop 3)]
    with i hi hli
  have heq := defect_probability (Blocks.marked_legal (renewal_marked n hli))
  change defectProbability (renewalSource n (L i)) = (renewalSource n (L i)).bias at heq
  have hp : 0 < (L i:ℝ) := by exact_mod_cast (show 0 < L i by omega)
  have hs : 0 < corrScale (t i) := Real.rpow_pos_of_pos hi _
  rw [Pi.div_apply,heq,forecastBias]
  field_simp

lemma forecast_weight (n : ℕ) (ht : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale (t i)) l (𝓝 r)) :
    Tendsto (fun i => ((2*forecastHalf n (L i):ℕ):ℝ)^2*t i) l (𝓝 0) := by
  have hL := renewal_scale_large ht hr hl
  have hd := (forecast_square n hL).mul (hl.pow 3)
  rw [zero_mul] at hd
  refine hd.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin,hL.eventually (eventually_ge_atTop 1)]
    with i hi hli
  have hp : 0 < (L i:ℝ) := by exact_mod_cast hli
  have ht' : 0 < t i := hi
  rw [corrScale,Real.rpow_neg ht'.le,div_inv_eq_mul,mul_pow,(first_order_scale ht').1]
  field_simp

lemma forecast_denom (n : ℕ) (ht : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale (t i)) l (𝓝 r)) :
    Tendsto (fun i => ((2*forecastHalf n (L i):ℕ):ℝ)*Real.sqrt (t i)) l (𝓝 0) := by
  have h := (forecast_weight n ht hr hl).sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun i => by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

end
run_cmd do
  for result in #[``forecast_bias_scale, ``forecast_weight, ``forecast_denom] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
