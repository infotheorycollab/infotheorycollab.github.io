import Mathlib.Analysis.Real.Pi.Bounds
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureEnvelope
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PriorLag
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderBsc

/-! First-order erasure-channel achievability in Lemma 7 and Theorem 3. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

theorem first_order_bec {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (ht : 0 ≤ t) (hu : t ≤ 1),
      ∃ R, RateLimit (erasureDmc t ht hu) (firstOrderAt a t).source R ∧
        (∀ m : ℕ, 1 ≤ m → R ∈ markovRates (erasureDmc t ht hu) m) ∧
        (t*Real.log 2-R)/t^(5/3:ℝ) ≤ a^2/2+erasureArea/(2*a)+ε := by
  have he' : 0 < a*ε := by positivity
  have h0 : a^2/2+(erasureArea+a*ε)/(2*a) < a^2/2+erasureArea/(2*a)+ε := by
    rw [add_div erasureArea,show a*ε/(2*a)=ε/2 by field_simp]
    linarith
  have h := (erasure_envelope_limit ha (a*ε)).eventually (gt_mem_nhds h0)
  obtain ⟨η,hη,hc⟩ := FirstOrder.lag_cost he'
  have hd := first_order_bias_zero ha
  filter_upwards [first_order_parameter ha,h,self_mem_nhdsWithin,hd.eventually (gt_mem_nhds hη),
    hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t hq hl ht' hd1 hd2
  intro ht hu
  let Q := firstOrderAt a t
  have hp : 0 < Q.q := hq.2.2.1
  have hu' : Q.q < 1 := hq.2.2.2
  have hd' : Q.source.bias ≤ 1/2 := le_of_lt hd2
  obtain ⟨R,hR,hr⟩ := Q.bec_loss t ht hu (lagPotential Q.q (a*ε))
    (lagPotential_nonneg hp hu' he') (hc Q hp hu' (le_of_lt hd1) hd') hd'
  refine ⟨R,hR,fun _ hm => Q.rate_mem _ hm hR,?_⟩
  exact (div_le_div_of_nonneg_right hr (Real.rpow_pos_of_pos ht' _).le).trans
    (le_of_lt hl)

lemma erasure_area_pos : 0 < erasureArea := by
  unfold erasureArea
  nlinarith [Real.log_two_gt_d9,Real.pi_lt_four,Real.pi_pos]

lemma short_optimum {J : ℝ} (hJ : 0 < J) :
    0 < biasOpt J ∧ profileC J = (biasOpt J)^2/2+J/(2*biasOpt J) := by
  have h : 0 < biasOpt J := by unfold biasOpt; positivity
  have h0 : (biasOpt J)^3 = J/2 := by
    unfold biasOpt
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ J/2)]
    norm_num
  have h1 : profileC J = 3/2*(biasOpt J)^2 := by
    unfold profileC biasOpt
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ J/2)]
    norm_num
  refine ⟨h,?_⟩
  rw [h1]
  field_simp
  linarith

theorem bec_short_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (ht : 0 ≤ t) (hu : t ≤ 1),
      ∀ m : ℕ, 1 ≤ m →
        (t*Real.log 2-markovCapacity (erasureDmc t ht hu) m)/t^(5/3:ℝ)
          ≤ profileC erasureArea+ε := by
  obtain ⟨ha,heq⟩ := short_optimum erasure_area_pos
  rw [heq]
  filter_upwards [first_order_bec ha he,self_mem_nhdsWithin] with t h ht'
  intro ht hu m hm
  obtain ⟨R,_,hm',hl⟩ := h ht hu
  exact (div_le_div_of_nonneg_right (sub_le_sub_left
      (rate_le_markov (bec_stationary_reduction t ht hu) (hm' m hm)) _)
      (Real.rpow_pos_of_pos ht' _).le).trans hl

end
run_cmd do
  for result in #[``first_order_bec, ``erasure_area_pos, ``short_optimum, ``bec_short_upper] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
