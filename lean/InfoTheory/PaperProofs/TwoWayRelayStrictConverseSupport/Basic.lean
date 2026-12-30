import InfoTheory.Bridge.GaussianConverse
import Mathlib.Probability.Kernel.CondDistrib

/-! Gibbs' inequality in the form `E log X ≤ 0` and conditional entropies of finite variables. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-! ### The basic inequality -/

section Gibbs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma integrable_of_lintegral_ofReal_le_one {X : Ω → ℝ} (hm : AEStronglyMeasurable X μ)
    (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω) (h1 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ 1) : Integrable X μ := by
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h0]
  exact lt_of_le_of_lt h1 ENNReal.one_lt_top

lemma integral_le_one_of_lintegral {X : Ω → ℝ} (hm : AEStronglyMeasurable X μ)
    (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω) (h1 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ 1) : ∫ ω, X ω ∂μ ≤ 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

/-- If `X > 0` and `E X ≤ 1` then `E log X ≤ 0`. -/
theorem integral_log_nonpos [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : AEStronglyMeasurable X μ)
    (h0 : ∀ᵐ ω ∂μ, 0 < X ω) (h1 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ 1) :
    ∫ ω, Real.log (X ω) ∂μ ≤ 0 := by
  have h0' : ∀ᵐ ω ∂μ, 0 ≤ X ω := h0.mono fun _ h => h.le
  have hX := integrable_of_lintegral_ofReal_le_one hm h0' h1
  have hX1 := integral_le_one_of_lintegral hm h0' h1
  by_cases hint : Integrable (fun ω => Real.log (X ω)) μ
  · have h := integral_mono_ae hint (hX.sub (integrable_const (1 : ℝ)))
      (h0.mono fun ω h => Real.log_le_sub_one_of_pos h)
    have h2 : ∫ ω, (X ω - (1 : ℝ)) ∂μ = ∫ ω, X ω ∂μ - 1 := by
      rw [integral_sub hX (integrable_const _)]; simp
    have h3 : ∫ ω, Real.log (X ω) ∂μ ≤ ∫ ω, (X ω - (1 : ℝ)) ∂μ := h
    linarith
  · rw [integral_undef hint]

/-- One-sided domination: `f ≤ g` with `g` integrable and `f` bounded below by an integrable
function. -/
lemma integrable_of_between {f l u : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hl : Integrable l μ) (hu : Integrable u μ)
    (h1 : ∀ᵐ ω ∂μ, l ω ≤ f ω) (h2 : ∀ᵐ ω ∂μ, f ω ≤ u ω) : Integrable f μ := by
  refine (hl.norm.add hu.norm).mono' hf ?_
  filter_upwards [h1, h2] with ω h1 h2
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_le]
  constructor
  · have := neg_abs_le (l ω); have := abs_nonneg (u ω); linarith
  · have := le_abs_self (u ω); have := abs_nonneg (l ω); linarith

end Gibbs

lemma _root_.MeasureTheory.Integrable.fun_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω => f ω - g ω) μ := hf.sub hg

/-! ### Conditional entropy of a finite variable -/

section Posterior

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {𝒪 : Type*} [MeasurableSpace 𝒪]

/-- `Q` is a version of the posterior of the finite variable `U` given `O`. -/
structure IsPost (μ : Measure Ω) (U : Ω → ι) (O : Ω → 𝒪) (Q : ι → 𝒪 → ℝ) : Prop where
  meas : ∀ u, Measurable (Q u)
  nonneg : ∀ u o, 0 ≤ Q u o
  sum_one : ∀ o, ∑ u, Q u o = 1
  disint : ∀ h : ι → 𝒪 → ℝ≥0∞, (∀ u, Measurable (h u)) →
    ∫⁻ ω, h (U ω) (O ω) ∂μ = ∫⁻ ω, ∑ u, ENNReal.ofReal (Q u (O ω)) * h u (O ω) ∂μ

/-- The posterior probability `P(U = u | O = o)`. -/
noncomputable def post (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → ι) (O : Ω → 𝒪)
    (u : ι) (o : 𝒪) : ℝ :=
  (condDistrib U O μ o).real {u}

/-- The conditional entropy `H(U | O) = - E log P(U | O)` in nats. -/
noncomputable def condEnt (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → ι) (O : Ω → 𝒪) : ℝ :=
  -∫ ω, Real.log (post μ U O (U ω) (O ω)) ∂μ

theorem isPost_post [IsFiniteMeasure μ] {U : Ω → ι} {O : Ω → 𝒪} (hU : Measurable U)
    (hO : Measurable O) : IsPost μ U O (post μ U O) where
  meas u := by
    unfold post Measure.real
    exact (Kernel.measurable_coe _ (measurableSet_singleton u)).ennreal_toReal
  nonneg u o := measureReal_nonneg
  sum_one o := by
    unfold post
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  disint h hh := by
    have hh' : Measurable (fun p : 𝒪 × ι => h p.2 p.1) :=
      measurable_from_prod_countable_left fun u => hh u
    have h1 : ∫⁻ ω, h (U ω) (O ω) ∂μ = ∫⁻ p, h p.2 p.1 ∂(μ.map fun ω => (O ω, U ω)) :=
      (lintegral_map hh' (hO.prodMk hU)).symm
    rw [h1, ← compProd_map_condDistrib hO.aemeasurable hU.aemeasurable,
      Measure.lintegral_compProd hh', lintegral_map hh'.lintegral_kernel_prod_right' hO]
    refine lintegral_congr fun ω => ?_
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_comm, post, ofReal_measureReal]

variable {U : Ω → ι} {O : Ω → 𝒪} {Q : ι → 𝒪 → ℝ}

omit [Nonempty ι] in
lemma measurable_eval_finite {F : ι → 𝒪 → ℝ} (hF : ∀ u, Measurable (F u)) (hU : Measurable U)
    (hO : Measurable O) : Measurable fun ω => F (U ω) (O ω) := by
  have hF' : Measurable (fun p : 𝒪 × ι => F p.2 p.1) :=
    measurable_from_prod_countable_left fun u => hF u
  exact hF'.comp (hO.prodMk hU)

omit [Nonempty ι] in
lemma IsPost.pos_ae (hQ : IsPost μ U O Q) (hU : Measurable U) (hO : Measurable O) :
    ∀ᵐ ω ∂μ, 0 < Q (U ω) (O ω) := by
  have hms : ∀ u, MeasurableSet {o | Q u o = 0} := fun u =>
    (hQ.meas u) (measurableSet_singleton 0)
  have h := hQ.disint (fun u o => Set.indicator {o | Q u o = 0} (fun _ => 1) o)
    (fun u => measurable_const.indicator (hms u))
  have hz : ∀ ω, ∑ u, ENNReal.ofReal (Q u (O ω)) *
      Set.indicator {o | Q u o = 0} (fun _ => (1 : ℝ≥0∞)) (O ω) = 0 := by
    intro ω
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : Q u (O ω) = 0
    · simp [hu]
    · simp [hu]
  simp only [hz, lintegral_zero] at h
  have hm : Measurable fun ω => Set.indicator {o | Q (U ω) o = 0} (fun _ => (1 : ℝ≥0∞)) (O ω) := by
    have hF' : Measurable (fun p : 𝒪 × ι =>
        Set.indicator {o | Q p.2 o = 0} (fun _ => (1 : ℝ≥0∞)) p.1) :=
      measurable_from_prod_countable_left fun u => measurable_const.indicator (hms u)
    exact hF'.comp (hO.prodMk hU)
  rw [lintegral_eq_zero_iff hm] at h
  filter_upwards [h] with ω hω
  refine lt_of_le_of_ne (hQ.nonneg _ _) fun h0 => ?_
  simp [Set.indicator, h0.symm] at hω

omit [Nonempty ι] in
lemma IsPost.integrable_log [IsProbabilityMeasure μ] (hQ : IsPost μ U O Q) (hU : Measurable U)
    (hO : Measurable O) : Integrable (fun ω => Real.log (Q (U ω) (O ω))) μ := by
  have hm : Measurable fun ω => Real.log (Q (U ω) (O ω)) :=
    (measurable_eval_finite hQ.meas hU hO).log
  have hle : ∀ u o, Q u o ≤ 1 := fun u o => by
    rw [← hQ.sum_one o]
    exact Finset.single_le_sum (fun i _ => hQ.nonneg i o) (Finset.mem_univ u)
  rw [← integrable_neg_iff]
  refine ⟨hm.neg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => by
    simpa using Real.log_nonpos (hQ.nonneg _ _) (hle _ _))]
  have h := hQ.disint (fun u o => ENNReal.ofReal (-Real.log (Q u o)))
    (fun u => (hQ.meas u).log.neg.ennreal_ofReal)
  simp only [Pi.neg_apply]
  rw [h]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ∑ _u : ι, (1 : ℝ≥0∞)) fun ω =>
    Finset.sum_le_sum fun u _ => ?_) (by simp [ENNReal.natCast_lt_top])
  rw [← ENNReal.ofReal_mul (hQ.nonneg _ _), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (hQ.nonneg u (O ω)).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
    rw [Real.log_inv] at h1
    calc Q u (O ω) * -Real.log (Q u (O ω)) ≤ Q u (O ω) * ((Q u (O ω))⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left h1 h0.le
      _ = 1 - Q u (O ω) := by field_simp
      _ ≤ 1 := by linarith

omit [Nonempty ι] in
/-- Gibbs' inequality for the posterior of a finite variable. -/
theorem IsPost.gibbs [IsProbabilityMeasure μ] (hQ : IsPost μ U O Q) (hU : Measurable U)
    (hO : Measurable O) {F : ι → 𝒪 → ℝ} (hFm : ∀ u, Measurable (F u))
    (hF0 : ∀ u o, 0 ≤ F u o) (hF1 : ∀ o, ∑ u, F u o ≤ 1)
    (hFpos : ∀ᵐ ω ∂μ, 0 < F (U ω) (O ω))
    (hFint : Integrable (fun ω => Real.log (F (U ω) (O ω))) μ) :
    ∫ ω, Real.log (F (U ω) (O ω)) ∂μ ≤ ∫ ω, Real.log (Q (U ω) (O ω)) ∂μ := by
  have hQi := hQ.integrable_log hU hO
  have hpos := hQ.pos_ae hU hO
  have hX := integral_log_nonpos (μ := μ) (X := fun ω => F (U ω) (O ω) / Q (U ω) (O ω))
    ((measurable_eval_finite hFm hU hO).div
      (measurable_eval_finite hQ.meas hU hO)).aestronglyMeasurable
    (by filter_upwards [hFpos, hpos] with ω h1 h2 using div_pos h1 h2)
    (by
      rw [hQ.disint (fun u o => ENNReal.ofReal (F u o / Q u o))
        (fun u => ((hFm u).div (hQ.meas u)).ennreal_ofReal)]
      calc ∫⁻ ω, ∑ u, ENNReal.ofReal (Q u (O ω)) * ENNReal.ofReal (F u (O ω) / Q u (O ω)) ∂μ
          ≤ ∫⁻ _ω, 1 ∂μ := by
            refine lintegral_mono fun ω => ?_
            calc ∑ u, ENNReal.ofReal (Q u (O ω)) * ENNReal.ofReal (F u (O ω) / Q u (O ω))
                ≤ ∑ u, ENNReal.ofReal (F u (O ω)) := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  rw [← ENNReal.ofReal_mul (hQ.nonneg _ _)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  rcases (hQ.nonneg u (O ω)).eq_or_lt with h0 | h0
                  · rw [← h0]; simpa using hF0 u (O ω)
                  · rw [mul_div_cancel₀ _ h0.ne']
              _ = ENNReal.ofReal (∑ u, F u (O ω)) :=
                  (ENNReal.ofReal_sum_of_nonneg fun u _ => hF0 u _).symm
              _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal (hF1 (O ω))
        _ = 1 := by simp)
  have hsplit : ∫ ω, Real.log (F (U ω) (O ω) / Q (U ω) (O ω)) ∂μ =
      ∫ ω, Real.log (F (U ω) (O ω)) ∂μ - ∫ ω, Real.log (Q (U ω) (O ω)) ∂μ := by
    rw [← integral_sub hFint hQi]
    refine integral_congr_ae ?_
    filter_upwards [hFpos, hpos] with ω h1 h2 using Real.log_div h1.ne' h2.ne'
  rw [hsplit] at hX
  linarith

/-- Any version of the posterior computes the conditional entropy. -/
theorem IsPost.condEnt_eq [IsProbabilityMeasure μ] (hQ : IsPost μ U O Q) (hU : Measurable U)
    (hO : Measurable O) : condEnt μ U O = -∫ ω, Real.log (Q (U ω) (O ω)) ∂μ := by
  have hP := isPost_post (μ := μ) hU hO
  have h1 := hQ.gibbs hU hO hP.meas hP.nonneg (fun o => (hP.sum_one o).le) (hP.pos_ae hU hO)
    (hP.integrable_log hU hO)
  have h2 := hP.gibbs hU hO hQ.meas hQ.nonneg (fun o => (hQ.sum_one o).le) (hQ.pos_ae hU hO)
    (hQ.integrable_log hU hO)
  unfold condEnt
  linarith

theorem condEnt_nonneg [IsProbabilityMeasure μ] (hU : Measurable U) (hO : Measurable O) :
    0 ≤ condEnt μ U O := by
  have hP := isPost_post (μ := μ) hU hO
  unfold condEnt
  rw [← integral_neg]
  refine integral_nonneg fun ω => ?_
  have hle : post μ U O (U ω) (O ω) ≤ 1 := by
    rw [← hP.sum_one (O ω)]
    exact Finset.single_le_sum (fun i _ => hP.nonneg i _) (Finset.mem_univ _)
  simpa using Real.log_nonpos (hP.nonneg _ _) hle

/-- Upper bound on `H(U|O)` from any test conditional law. -/
theorem condEnt_le_of_test [IsProbabilityMeasure μ] (hU : Measurable U)
    (hO : Measurable O) {F : ι → 𝒪 → ℝ} (hFm : ∀ u, Measurable (F u))
    (hF0 : ∀ u o, 0 ≤ F u o) (hF1 : ∀ o, ∑ u, F u o ≤ 1)
    (hFpos : ∀ᵐ ω ∂μ, 0 < F (U ω) (O ω))
    (hFint : Integrable (fun ω => Real.log (F (U ω) (O ω))) μ) :
    condEnt μ U O ≤ -∫ ω, Real.log (F (U ω) (O ω)) ∂μ :=
  neg_le_neg ((isPost_post (μ := μ) hU hO).gibbs hU hO hFm hF0 hF1 hFpos hFint)

/-- Data processing: a function of the observation is no better than the observation. -/
theorem condEnt_le_comp [IsProbabilityMeasure μ] {𝒪' : Type*} [MeasurableSpace 𝒪']
    (hU : Measurable U) (hO : Measurable O) {f : 𝒪 → 𝒪'} (hf : Measurable f) :
    condEnt μ U O ≤ condEnt μ U (fun ω => f (O ω)) := by
  have hP := isPost_post (μ := μ) hU (hf.comp hO)
  exact condEnt_le_of_test hU hO (F := fun u o => post μ U (f ∘ O) u (f o))
    (fun u => (hP.meas u).comp hf) (fun u o => hP.nonneg u _) (fun o => (hP.sum_one _).le)
    (hP.pos_ae hU (hf.comp hO)) (hP.integrable_log hU (hf.comp hO))

variable {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- Chain rule `H(U,W|O) = H(U|O) + H(W|U,O)`. -/
theorem condEnt_prod [IsProbabilityMeasure μ] {W : Ω → κ} (hU : Measurable U) (hW : Measurable W)
    (hO : Measurable O) :
    condEnt μ (fun ω => (U ω, W ω)) O = condEnt μ U O + condEnt μ W (fun ω => (U ω, O ω)) := by
  have hUW : Measurable fun ω => (U ω, W ω) := hU.prodMk hW
  have hUO : Measurable fun ω => (U ω, O ω) := hU.prodMk hO
  have hPU := isPost_post (μ := μ) hU hO
  have hPW := isPost_post (μ := μ) hW hUO
  have hP := isPost_post (μ := μ) hUW hO
  apply le_antisymm
  · have h := condEnt_le_of_test (μ := μ) hUW hO
      (F := fun p o => post μ U O p.1 o * post μ W (fun ω => (U ω, O ω)) p.2 (p.1, o))
      (fun p => (hPU.meas _).mul ((hPW.meas _).comp measurable_prodMk_left))
      (fun p o => mul_nonneg (hPU.nonneg _ _) (hPW.nonneg _ _))
      (fun o => by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, hPW.sum_one, mul_one, hPU.sum_one, le_refl])
      (by filter_upwards [hPU.pos_ae hU hO, hPW.pos_ae hW hUO] with ω h1 h2 using mul_pos h1 h2)
      (((hPU.integrable_log hU hO).add (hPW.integrable_log hW hUO)).congr (by
        filter_upwards [hPU.pos_ae hU hO, hPW.pos_ae hW hUO] with ω h1 h2
        simp only [Pi.add_apply]
        rw [Real.log_mul h1.ne' h2.ne']))
    refine h.trans_eq ?_
    unfold condEnt
    rw [← neg_add, ← integral_add (hPU.integrable_log hU hO) (hPW.integrable_log hW hUO)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hPU.pos_ae hU hO, hPW.pos_ae hW hUO] with ω h1 h2
      using Real.log_mul h1.ne' h2.ne'
  · let R : ι × κ → 𝒪 → ℝ := post μ (fun ω => (U ω, W ω)) O
    let S : ι → 𝒪 → ℝ := fun u o => ∑ w, R (u, w) o
    have hRS : ∀ u w o, R (u, w) o ≤ S u o := fun u w o =>
      Finset.single_le_sum (f := fun w => R (u, w) o) (fun i _ => hP.nonneg _ _)
        (Finset.mem_univ w)
    have hRpos : ∀ᵐ ω ∂μ, 0 < R (U ω, W ω) (O ω) := hP.pos_ae hUW hO
    have hRint : Integrable (fun ω => Real.log (R (U ω, W ω) (O ω))) μ :=
      hP.integrable_log hUW hO
    have hSm : ∀ u, Measurable (S u) := fun u => Finset.measurable_sum _ fun w _ => hP.meas _
    have hS0 : ∀ u o, 0 ≤ S u o := fun u o => Finset.sum_nonneg fun w _ => hP.nonneg _ _
    have hS1 : ∀ o, ∑ u, S u o = 1 := fun o => by
      rw [← hP.sum_one o, Fintype.sum_prod_type]
    have hSpos : ∀ᵐ ω ∂μ, 0 < S (U ω) (O ω) :=
      hRpos.mono fun ω h => h.trans_le (hRS _ _ _)
    have hSle : ∀ u o, S u o ≤ 1 := fun u o => by
      rw [← hS1 o]; exact Finset.single_le_sum (fun i _ => hS0 i o) (Finset.mem_univ u)
    have hSint : Integrable (fun ω => Real.log (S (U ω) (O ω))) μ := by
      refine integrable_of_between (measurable_eval_finite hSm hU hO).log.aestronglyMeasurable
        hRint (integrable_const (0 : ℝ)) ?_ ?_
      · filter_upwards [hRpos] with ω h using Real.log_le_log h (hRS _ _ _)
      · exact ae_of_all _ fun ω => Real.log_nonpos (hS0 _ _) (hSle _ _)
    let G : κ → ι × 𝒪 → ℝ := fun w p => R (p.1, w) p.2 / S p.1 p.2
    have hGm : ∀ w, Measurable (G w) := fun w => by
      have : ∀ u, Measurable fun o => R (u, w) o / S u o := fun u => (hP.meas _).div (hSm u)
      exact measurable_from_prod_countable_right this
    have hGint : Integrable (fun ω => Real.log (G (W ω) (U ω, O ω))) μ := by
      refine (hRint.sub hSint).congr ?_
      filter_upwards [hRpos, hSpos] with ω h1 h2
      simp only [Pi.sub_apply, G]
      rw [Real.log_div h1.ne' h2.ne']
    have h1 := condEnt_le_of_test (μ := μ) hU hO hSm hS0 (fun o => (hS1 o).le) hSpos hSint
    have h2 := condEnt_le_of_test (μ := μ) hW hUO hGm
      (fun w p => div_nonneg (hP.nonneg _ _) (hS0 _ _))
      (fun p => by
        change ∑ w, R (p.1, w) p.2 / S p.1 p.2 ≤ 1
        rw [← Finset.sum_div]
        exact div_self_le_one _)
      (by filter_upwards [hRpos, hSpos] with ω h1 h2 using div_pos h1 h2) hGint
    have h3 : condEnt μ (fun ω => (U ω, W ω)) O =
        -∫ ω, Real.log (S (U ω) (O ω)) ∂μ + -∫ ω, Real.log (G (W ω) (U ω, O ω)) ∂μ := by
      rw [← neg_add, ← integral_add hSint hGint]
      unfold condEnt
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hRpos, hSpos] with ω h1 h2
      change Real.log (R (U ω, W ω) (O ω)) = _
      simp only [G]
      rw [Real.log_div h1.ne' h2.ne']
      ring
    linarith

/-- Relabelling the finite variable does not change the conditional entropy. -/
theorem condEnt_equiv [IsProbabilityMeasure μ] (hU : Measurable U) (hO : Measurable O)
    (e : ι ≃ κ) : condEnt μ (fun ω => e (U ω)) O = condEnt μ U O := by
  have heU : Measurable fun ω => e (U ω) := (measurable_of_countable e).comp hU
  have hP := isPost_post (μ := μ) hU hO
  have h : IsPost μ (fun ω => e (U ω)) O (fun k o => post μ U O (e.symm k) o) :=
    { meas := fun k => hP.meas _
      nonneg := fun k o => hP.nonneg _ _
      sum_one := fun o => by rw [← hP.sum_one o]; exact Equiv.sum_comp e.symm (fun u => post μ U O u o)
      disint := fun h hh => by
        rw [hP.disint (fun u o => h (e u) o) (fun u => hh _)]
        refine lintegral_congr fun ω => ?_
        rw [← Equiv.sum_comp e]
        simp }
  rw [h.condEnt_eq heU hO]
  simp [condEnt]

/-- Transport of conditional entropies along a pushforward. -/
theorem condEnt_map {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {f : Ω' → Ω} (hf : Measurable f) [IsProbabilityMeasure (ν.map f)] (hU : Measurable U)
    (hO : Measurable O) :
    condEnt (ν.map f) U O = condEnt ν (fun ω => U (f ω)) (fun ω => O (f ω)) := by
  have hP := isPost_post (μ := ν.map f) hU hO
  have h : IsPost ν (fun ω => U (f ω)) (fun ω => O (f ω)) (post (ν.map f) U O) :=
    { meas := hP.meas
      nonneg := hP.nonneg
      sum_one := hP.sum_one
      disint := fun h hh => by
        have h1 := hP.disint h hh
        have hm1 : Measurable fun ω => h (U ω) (O ω) := by
          have hF' : Measurable (fun p : 𝒪 × ι => h p.2 p.1) :=
            measurable_from_prod_countable_left fun u => hh u
          exact hF'.comp (hO.prodMk hU)
        rw [lintegral_map hm1 hf, lintegral_map ?_ hf] at h1
        · exact h1
        · exact Finset.measurable_sum _ fun u _ =>
            ((hP.meas u).comp hO).ennreal_ofReal.mul ((hh u).comp hO) }
  rw [h.condEnt_eq (hU.comp hf) (hO.comp hf)]
  unfold condEnt
  rw [integral_map hf.aemeasurable
    (measurable_eval_finite hP.meas hU hO).log.aestronglyMeasurable]

end Posterior

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
