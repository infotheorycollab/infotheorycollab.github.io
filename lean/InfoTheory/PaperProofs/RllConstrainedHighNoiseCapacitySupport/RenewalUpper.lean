import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastScale
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalChannels

/-! Normalizing the finite forecast bound on the high-noise scale. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter Finset
open scoped Topology
noncomputable section

def forecastCost (F : ℝ → ℝ) (n L : ℕ) (t θ : ℝ) :=
  rateEnvelope F (2*forecastHalf n L) t θ (forecastBias n L)
    (renewalEnvelope n L (mixResidual n L))/t^(5/3:ℝ)

def scaledForecast (x d a J z b : ℝ) :=
  (d^2/2+d^4*x^2+a*J+z*x+x)/(1-b)

lemma normalized_forecast (F : ℝ → ℝ) (n L : ℕ) (hL : 0 < L) {t θ : ℝ} (ht : 0 < t)
    (hc : ((2*forecastHalf n L:ℕ):ℝ)*θ < 1) :
    forecastCost F n L t θ = scaledForecast (t^(1/3:ℝ)) (corrScale t*forecastBias n L)
      ((L:ℝ)/corrScale t) (forecastArea F n L)
      (((2*forecastHalf n L:ℕ):ℝ)^2*t) (((2*forecastHalf n L:ℕ):ℝ)*θ) := by
  have hx := Real.rpow_pos_of_pos ht (1/3:ℝ)
  obtain ⟨h3,h5⟩ := first_order_scale ht
  have hd := sub_pos.mpr hc
  rw [forecastCost,rateEnvelope,scaledForecast,forecastArea,
    corrScale,Real.rpow_neg ht.le,div_inv_eq_mul,← h5]
  generalize he : t^(1/3:ℝ) = x at *
  rw [← h3]
  field_simp

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ} {t θ : ι → ℝ} {r J : ℝ} {F : ℝ → ℝ}

theorem forecast_upper (hF : ShortProfile F J) (hf : ∀ x, 0 ≤ x → x ≤ 1 → F x ≤ x)
    (n : ℕ) (ht : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale (t i)) l (𝓝 r))
    (hb : Tendsto (fun i => ((2*forecastHalf n (L i):ℕ):ℝ)*θ i) l (𝓝 0)) :
    Tendsto (fun i => forecastCost F n (L i) (t i) (θ i)) l (𝓝 (renewalCost F (n+1) r)) := by
  have hx := (ht.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ)<1/3)
  have hL := renewal_scale_large ht hr hl
  have hd := forecast_bias_scale n ht hr hl
  have hz := forecast_weight n ht hr hl
  have hJ := forecast_area_limit hF hf n hL
  have ha := ((((hd.pow 2).div_const 2).add ((hd.pow 4).mul (hx.pow 2))).add
    (hl.mul hJ) |>.add (hz.mul hx) |>.add hx).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub hb) (by norm_num)
  have he : (renewalA (n+1)/r)^2/2 = (renewalA (n+1))^2/(2*r^2) := by
    rw [div_pow, div_div, mul_comm (r^2)]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,sub_zero,div_one,he] at ha
  refine ha.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin,hL.eventually (eventually_ge_atTop 1),
    hb.eventually (gt_mem_nhds zero_lt_one)] with i hi hli hbi
  exact (normalized_forecast F n (L i) hli hi hbi).symm

end
run_cmd do
  for result in #[``normalized_forecast, ``forecast_upper] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
