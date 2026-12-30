import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.CitedInputs
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The dual form of the Gaussian transport inequality. -/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

variable {n : ℕ}

lemma mul_exp_bound {x K : ℝ} (hx : x ≤ K) : |x| * Real.exp x ≤ 1 + |K| * Real.exp K := by
  rcases le_or_gt x 0 with h | h
  · rw [abs_of_nonpos h]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : -x * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    have : 0 ≤ |K| * Real.exp K := by positivity
    linarith
  · have h1 : |x| ≤ |K| := by rw [abs_of_pos h, abs_of_pos (h.trans_le hx)]; exact hx
    have h2 : |x| * Real.exp x ≤ |K| * Real.exp K :=
      mul_le_mul h1 (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le (abs_nonneg _)
    linarith

/-- Dual form of the transport inequality for bounded-above test functions. -/
lemma transport_dual_bdd (hT : GaussianT2) {f ψ : V n → ℝ} {K : ℝ} (hf : Measurable f)
    (hψ : Integrable ψ (gam n 1)) (hK : ∀ x, f x ≤ K)
    (h : ∀ x y, f x ≤ ψ y + nsq (x - y) / 2) :
    Real.log (∫ x, Real.exp (f x) ∂(gam n 1)) ≤ ∫ x, ψ x ∂(gam n 1) := by
  set μ := gam n 1 with hμ
  have hexp : Integrable (fun x => Real.exp (f x)) μ := by
    refine (integrable_const (Real.exp K)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hK x)
  let ν := μ.tilted f
  have hνp : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hexp
  have hac : ν ≪ μ := tilted_absolutelyContinuous μ f
  have hfν : Integrable f ν := by
    rw [integrable_tilted_iff hexp]
    refine (integrable_const (1 + |K| * Real.exp K)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_comm]
    exact mul_exp_bound (hK x)
  have hllr : llr ν μ =ᵐ[ν] fun x => f x - Real.log (∫ z, Real.exp (f z) ∂μ) :=
    hac.ae_le (log_rnDeriv_tilted_left_self hexp)
  have hllri : Integrable (llr ν μ) ν := by
    rw [integrable_congr hllr]; exact hfν.sub (integrable_const _)
  have hfin : klDiv ν μ ≠ ⊤ := klDiv_ne_top hac hllri
  have hkl : (klDiv ν μ).toReal = ∫ x, f x ∂ν - Real.log (∫ z, Real.exp (f z) ∂μ) := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
      integral_sub hfν (integrable_const _)]
    simp
  obtain ⟨q, hq1, hq2, hq3⟩ := hT n ν hνp hfin
  have hcost : Integrable (fun p : V n × V n => nsq (p.1 - p.2)) q := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => nsq_nonneg _)]
    exact lt_of_le_of_lt hq3 (ENNReal.mul_lt_top (by simp) hfin.lt_top)
  have hcost2 : ∫ p, nsq (p.1 - p.2) ∂q ≤ 2 * (klDiv ν μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => nsq_nonneg _) (by fun_prop)]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) hq3
    simpa using this
  have h1 : ∫ p, f p.1 ∂q = ∫ x, f x ∂ν := by
    rw [← hq1, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have hi1 : Integrable (fun p : V n × V n => f p.1) q := by
    rw [← hq1] at hfν
    exact (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp hfν
  have hψ' : Integrable ψ (q.map Prod.snd) := by rw [hq2]; exact hψ
  have h2 : ∫ p, ψ p.2 ∂q = ∫ x, ψ x ∂μ := by
    rw [hμ, ← hq2, integral_map measurable_snd.aemeasurable hψ'.aestronglyMeasurable]
  have hi2 : Integrable (fun p : V n × V n => ψ p.2) q :=
    (integrable_map_measure hψ'.aestronglyMeasurable measurable_snd.aemeasurable).mp hψ'
  have h3 : ∫ p, f p.1 ∂q ≤ ∫ p, (ψ p.2 + nsq (p.1 - p.2) / 2) ∂q :=
    integral_mono hi1 (hi2.add (hcost.div_const 2)) fun p => h p.1 p.2
  rw [integral_add hi2 (hcost.div_const 2), h1, h2, integral_div] at h3
  linarith

/-- **Dual transport inequality.** If `f x ≤ ψ y + |x-y|²/2` for all `x, y` then
`E exp (f - E ψ) ≤ 1` under the standard Gaussian law. -/
theorem transport_dual (hT : GaussianT2) {f ψ : V n → ℝ} (hf : Measurable f)
    (hψ : Integrable ψ (gam n 1)) (h : ∀ x y, f x ≤ ψ y + nsq (x - y) / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (f x - ∫ y, ψ y ∂(gam n 1))) ∂(gam n 1) ≤ 1 := by
  set c := ∫ y, ψ y ∂(gam n 1) with hc
  have hk : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (min (f x) k - c)) ∂(gam n 1) ≤ 1 := by
    intro k
    have hm : Measurable fun x => min (f x) (k : ℝ) := hf.min measurable_const
    have hexp : Integrable (fun x => Real.exp (min (f x) (k : ℝ))) (gam n 1) := by
      refine (integrable_const (Real.exp k)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (min_le_right _ _)
    have h1 := transport_dual_bdd hT hm hψ (fun x => min_le_right _ _)
      (fun x y => (min_le_left _ _).trans (h x y))
    have hpos : 0 < ∫ x, Real.exp (min (f x) (k : ℝ)) ∂(gam n 1) := integral_exp_pos hexp
    have h2 : ∫ x, Real.exp (min (f x) (k : ℝ)) ∂(gam n 1) ≤ Real.exp c := by
      rw [← Real.log_le_iff_le_exp hpos]; exact h1
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [ENNReal.ofReal_le_one]
      simp only [Real.exp_sub]
      rw [integral_div, div_le_one (Real.exp_pos _)]
      exact h2
    · simp only [Real.exp_sub]; exact hexp.div_const _
    · exact ae_of_all _ fun x => (Real.exp_pos _).le
  have hlim : ∀ x, Filter.liminf (fun k : ℕ => ENNReal.ofReal (Real.exp (min (f x) k - c)))
      Filter.atTop = ENNReal.ofReal (Real.exp (f x - c)) := by
    intro x
    refine Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge (f x)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    rw [min_eq_left (hN.trans (by exact_mod_cast hk))]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (f x - c)) ∂(gam n 1)
      = ∫⁻ x, Filter.liminf (fun k : ℕ => ENNReal.ofReal (Real.exp (min (f x) k - c)))
          Filter.atTop ∂(gam n 1) := lintegral_congr fun x => (hlim x).symm
    _ ≤ Filter.liminf (fun k : ℕ => ∫⁻ x, ENNReal.ofReal (Real.exp (min (f x) k - c)) ∂(gam n 1))
          Filter.atTop := lintegral_liminf_le fun k => by fun_prop
    _ ≤ 1 := by
        refine Filter.liminf_le_of_le ⟨0, by simp⟩ fun b hb => ?_
        obtain ⟨k, hk'⟩ := hb.exists
        exact hk'.trans (hk k)

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
