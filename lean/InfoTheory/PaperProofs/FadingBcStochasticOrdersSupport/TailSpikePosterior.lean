import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.StandardGaussianTail
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianRegression

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

/-- In the real channel Y = a G + W the standardized innovation of G is
independent of the observation, including at a = 0. -/
theorem tail_spike_innovation (a : ℝ) :
    ((γ).prod γ).map (fun z => (a*z.1 + z.2, (Real.sqrt (1+a^2))⁻¹ * (z.1-a*z.2))) =
      (((γ).prod γ).map (fun z => a*z.1 + z.2)).prod γ := by
  let P := (γ).prod γ
  let G := fun z : ℝ × ℝ => z.1
  let W := fun z : ℝ × ℝ => z.2
  let Y := fun z => a * G z + W z
  let R := fun z => G z - a * W z
  let t := (Real.sqrt (1+a^2))⁻¹
  have hg : Measurable G := measurable_fst
  have hw : Measurable W := measurable_snd
  have hG : P.map G = γ := by
    change ((γ).prod γ).fst = γ
    rw [Measure.fst_prod]
  have hW : P.map W = γ := by
    change ((γ).prod γ).snd = γ
    rw [Measure.snd_prod]
  have g : HasGaussianLaw G P := ⟨hg.aemeasurable, by rw [hG]; infer_instance⟩
  have w : HasGaussianLaw W P := ⟨hw.aemeasurable, by rw [hW]; infer_instance⟩
  have hi : IndepFun G W P := indepFun_prod measurable_id measurable_id
  have hj := hi.hasGaussianLaw g w
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let H := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hYR : HasGaussianLaw (fun z => (Y z,R z)) P :=
    hj.map_fun ((a • F + H).prod (F - a • H))
  have hR : HasGaussianLaw R P := hj.map_fun (F - a • H)
  have hvars (X : ℝ × ℝ → ℝ) (hx : Measurable X) (h : P.map X = γ) :
      Var[X; P] = 1 ∧ (∫ z, X z ∂P) = 0 := by
    have hv := variance_map (μ := P) (X := fun x : ℝ => x) measurable_id.aemeasurable hx.aemeasurable
    have he := integral_map (μ := P) (f := fun x : ℝ => x) hx.aemeasurable
      measurable_id.aestronglyMeasurable
    rw [h, variance_fun_id_gaussianReal, NNReal.coe_one] at hv
    rw [h, integral_id_gaussianReal] at he
    exact ⟨hv.symm,he.symm⟩
  obtain ⟨vg,mg⟩ := hvars G hg hG
  obtain ⟨vw,mw⟩ := hvars W hw hW
  have c := hi.covariance_eq_zero g.memLp_two w.memLp_two
  have hzero : cov[Y,R; P] = 0 := by
    change cov[(fun z => a * G z) + W,R; P] = _
    rw [covariance_add_left (g.memLp_two.const_mul a) w.memLp_two hR.memLp_two,
      covariance_const_mul_left]
    unfold R
    rw [covariance_fun_sub_right g.memLp_two g.memLp_two (w.memLp_two.const_mul a),
      covariance_fun_sub_right w.memLp_two g.memLp_two (w.memLp_two.const_mul a),
      covariance_const_mul_right, covariance_const_mul_right,
      covariance_comm W G, c, covariance_self hg.aemeasurable, covariance_self hw.aemeasurable,
      vg, vw]
    ring
  have hvar : Var[R; P] = 1+a^2 := by
    unfold R
    rw [variance_fun_sub g.memLp_two (w.memLp_two.const_mul a), covariance_const_mul_right,
      variance_const_mul, c, vg, vw]
    ring
  have hm : (∫ z, R z ∂P) = 0 := by
    unfold R
    rw [integral_sub g.integrable (w.integrable.const_mul a), integral_const_mul, mg, mw]
    ring
  have hr : P.map (fun z => t * R z) = γ := by
    change P.map ((fun x : ℝ => t*x) ∘ R) = _
    have hmr : Measurable R := hg.sub (measurable_const.mul hw)
    rw [← Measure.map_map (by fun_prop) hmr, hR.map_eq_gaussianReal, hm, hvar,
      gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
    unfold t
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hind : IndepFun Y (fun z => t * R z) P :=
    (hYR.indepFun_of_covariance_eq_zero hzero).comp measurable_id
      (show Measurable (fun x : ℝ => t*x) by fun_prop)
  have hmy : Measurable Y := by unfold Y; fun_prop
  have hmr : Measurable (fun z => t * R z) := by unfold R; fun_prop
  change P.map (fun z => (Y z,t * R z)) = (P.map Y).prod γ
  rw [hind.map_prod_eq_prod_map_map hmy.aemeasurable hmr.aemeasurable, hr]

/-- Posterior of the tail event at the scalar Gaussian receiver. The
identity as measures gives the conditional probability without choosing a
pointwise version of a disintegration. Set a = √(sP) at squared gain s. -/
theorem tail_spike_posterior (a Δ : ℝ) :
    (((γ).prod γ).restrict {z | Δ ≤ z.1}).map (fun z => a*z.1 + z.2) =
      (((γ).prod γ).map (fun z => a*z.1 + z.2)).withDensity (fun y =>
        ENNReal.ofReal (standardGaussianTail
          ((Δ - a/(1+a^2)*y) / Real.sqrt ((1+a^2)⁻¹)))) := by
  let P := (γ).prod γ
  let Y := fun z : ℝ × ℝ => a*z.1 + z.2
  let E := fun z : ℝ × ℝ => (Real.sqrt (1+a^2))⁻¹ * (z.1-a*z.2)
  let T := fun y => (Δ - a/(1+a^2)*y) / Real.sqrt ((1+a^2)⁻¹)
  have hy : Measurable Y := by unfold Y; fun_prop
  have he : Measurable E := by unfold E; fun_prop
  have ht : Measurable T := by unfold T; fun_prop
  have hi : P.map (fun z => (Y z, E z)) = (P.map Y).prod γ := tail_spike_innovation a
  have heq (z : ℝ × ℝ) : T (Y z) ≤ E z ↔ Δ ≤ z.1 := by
    let d := Real.sqrt (1+a^2)
    have hd : 0 < d := by unfold d; positivity
    have hd2 : d^2 = 1+a^2 := Real.sq_sqrt (by positivity)
    have h : E z - T (Y z) = (z.1-Δ)*d := by
      unfold E T Y
      rw [Real.sqrt_inv]
      change d⁻¹*(z.1-a*z.2) - (Δ - a/(1+a^2)*(a*z.1+z.2))/d⁻¹ = _
      rw [inv_mul_eq_div, div_inv_eq_mul]
      apply mul_right_cancel₀ hd.ne'
      rw [sub_mul, div_mul_cancel₀ _ hd.ne', mul_assoc _ d d, mul_assoc _ d d, ← sq, hd2]
      field_simp <;> ring
    rw [← sub_nonneg, h, mul_nonneg_iff_of_pos_right hd, sub_nonneg]
  ext s hs
  let A := {z : ℝ × ℝ | z.1 ∈ s ∧ T z.1 ≤ z.2}
  have ha : MeasurableSet A := (measurable_fst hs).inter
    (measurableSet_le (ht.comp measurable_fst) measurable_snd)
  change (P.restrict {z | Δ ≤ z.1}).map Y s =
    ((P.map Y).withDensity (fun y => ENNReal.ofReal (standardGaussianTail (T y)))) s
  have hset : (fun z => (Y z,E z)) ⁻¹' A = Y ⁻¹' s ∩ {z | Δ ≤ z.1} := by
    ext z
    change (Y z ∈ s ∧ T (Y z) ≤ E z) ↔ Y z ∈ s ∧ Δ ≤ z.1
    rw [heq]
  rw [Measure.map_apply hy hs, Measure.restrict_apply (hy hs), ← hset,
    ← Measure.map_apply (hy.prodMk he) ha, hi, Measure.prod_apply ha, withDensity_apply _ hs,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro y
  by_cases h : y ∈ s
  · have ha' : Prod.mk y ⁻¹' A = Ici (T y) := by ext; simp [A,h]
    rw [ha', indicator_of_mem h, standardGaussianTail, ofReal_measureReal (measure_ne_top γ (Ici (T y)))]
  · have ha' : Prod.mk y ⁻¹' A = ∅ := by ext; simp [A,h]
    rw [ha', measure_empty, indicator_of_notMem h]


/-- Integrate any measurable function of the observation against the
posterior tail probability. The result is exactly the tail mass times
its expectation under the truncated-input, fresh-noise pair. -/
theorem tail_spike_posterior_integral (a Δ : ℝ) (L : ℝ → ℝ) (hL : Measurable L) :
    (∫ y, standardGaussianTail ((Δ-a/(1+a^2)*y)/Real.sqrt ((1+a^2)⁻¹)) * L y
      ∂(((γ).prod γ).map (fun z => a*z.1 + z.2))) =
      standardGaussianTail Δ *
        ∫ z, L (a*z.1+z.2) ∂(((γ)[|Ici Δ]).prod γ) := by
  let P := (γ).prod γ
  let Y := fun z : ℝ × ℝ => a*z.1+z.2
  let T := fun y => (Δ-a/(1+a^2)*y)/Real.sqrt ((1+a^2)⁻¹)
  let f := fun y => ENNReal.ofReal (standardGaussianTail (T y))
  have hy : Measurable Y := by unfold Y; fun_prop
  have ht : Measurable T := by unfold T; fun_prop
  have hQ : Antitone standardGaussianTail :=
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (hQ.measurable.comp ht)
  have hc : (γ).restrict (Ici Δ) = (γ) (Ici Δ) • ((γ)[|Ici Δ]) := by
    ext s hs
    rw [Measure.smul_apply, smul_eq_mul, mul_comm, cond_mul_eq_inter measurableSet_Ici,
      Measure.restrict_apply hs, inter_comm]
  have hμ : P.restrict {z | Δ ≤ z.1} =
      (γ) (Ici Δ) • (((γ)[|Ici Δ]).prod γ) := by
    rw [← Measure.prod_smul_left, ← hc, Measure.restrict_prod_eq_prod_univ, prod_univ]
    rfl
  have h := integral_withDensity_eq_integral_toReal_smul (μ := P.map Y) hf
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) L
  have hp : (P.restrict {z | Δ ≤ z.1}).map Y = (P.map Y).withDensity f :=
    tail_spike_posterior a Δ
  rw [← hp, integral_map hy.aemeasurable hL.aestronglyMeasurable,
    hμ, integral_smul_measure, smul_eq_mul] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards with y
  change standardGaussianTail (T y) * L y =
    (ENNReal.ofReal (standardGaussianTail (T y))).toReal • L y
  rw [ENNReal.toReal_ofReal (show 0 ≤ standardGaussianTail (T y) from measureReal_nonneg),
    smul_eq_mul]

/-- The posterior averages to the actual prior tail probability. -/
theorem tail_spike_posterior_mean (a Δ : ℝ) :
    (∫ y, standardGaussianTail ((Δ-a/(1+a^2)*y)/Real.sqrt ((1+a^2)⁻¹))
      ∂(((γ).prod γ).map (fun z => a*z.1 + z.2))) = standardGaussianTail Δ := by
  have h := tail_spike_posterior_integral a Δ (fun _ => 1) measurable_const
  have he : standardGaussianTail Δ *
      (∫ _ : ℝ × ℝ, (1:ℝ) ∂(((γ)[|Ici Δ]).prod γ)) = standardGaussianTail Δ := by
    by_cases hz : (γ) (Ici Δ) = 0
    · simp [standardGaussianTail, measureReal_def, hz]
    haveI : IsProbabilityMeasure ((γ)[|Ici Δ]) := cond_isProbabilityMeasure hz
    simp
  simpa only [mul_one] using h.trans he

open Lean in
run_cmd do
  for decl in [``tail_spike_innovation, ``tail_spike_posterior,
      ``tail_spike_posterior_integral, ``tail_spike_posterior_mean] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
