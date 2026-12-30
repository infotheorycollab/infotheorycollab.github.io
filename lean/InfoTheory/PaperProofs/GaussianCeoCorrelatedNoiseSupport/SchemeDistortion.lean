import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Averaging
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.Floor

/-!
# Distortion of the scalar modulo scheme with averaged offsets

For any probability law `P` of `(A, B)` such that `T = A - c B` has finite second moment, there is
an offset pair `θ` such that the scalar modulo scheme reconstructs `T` with mean-squared error at
most `δ²/6 + 9 E[T² 1{|T| ≥ M δ/2 - δ}]`.
-/

open MeasureTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

variable {M : ℕ} [NeZero M]

/-- Squared error of the scheme at offsets `θ = (θ₁, θ₂)` and source sample `ω = (a, b)`. -/
def schemeErr (M : ℕ) (δ c : ℝ) (θ : ℝ × ℝ) (ω : ℝ × ℝ) : ℝ :=
  ((ω.1 - c * ω.2) - decode M δ (θ.1 - θ.2) (qidx M δ (ω.1 + θ.1)) (qidx M δ (c * ω.2 + θ.2))) ^ 2

lemma schemeErr_eq {δ : ℝ} (hδ : 0 < δ) (c : ℝ) (θ ω : ℝ × ℝ) :
    schemeErr M δ c θ ω = ((ω.1 - c * ω.2) - wrap (M * δ) ((ω.1 - c * ω.2) -
      (qerr δ (ω.1 + θ.1) - qerr δ (c * ω.2 + θ.2)))) ^ 2 := by
  unfold schemeErr; rw [decode_qidx hδ]

lemma measurable_wrap (Δ : ℝ) : Measurable (wrap Δ) := by
  unfold wrap
  have : Measurable fun z : ℝ => ((⌊z / Δ + 1 / 2⌋ : ℤ) : ℝ) :=
    measurable_from_top.comp (Measurable.floor ((measurable_id.div_const Δ).add_const _))
  exact measurable_id.sub (this.const_mul Δ)

lemma measurable_schemeErr_uncurry {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => schemeErr M δ c p.1 p.2) := by
  have e : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => schemeErr M δ c p.1 p.2) = fun p =>
      ((p.2.1 - c * p.2.2) - wrap (M * δ) ((p.2.1 - c * p.2.2) -
        (qerr δ (p.2.1 + p.1.1) - qerr δ (c * p.2.2 + p.1.2)))) ^ 2 := by
    funext p; exact schemeErr_eq hδ c p.1 p.2
  rw [e]
  have hT : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1 - c * p.2.2 := by fun_prop
  have h1 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => qerr δ (p.2.1 + p.1.1) :=
    (measurable_qerr δ).comp (by fun_prop)
  have h2 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => qerr δ (c * p.2.2 + p.1.2) :=
    (measurable_qerr δ).comp (by fun_prop)
  exact (hT.sub ((measurable_wrap _).comp (hT.sub (h1.sub h2)))).pow_const 2

/-- Pointwise (in the source sample) average over the offsets. -/
lemma lintegral_offsets_le {δ : ℝ} (hδ : 0 < δ) (hM4 : (4 : ℝ) ≤ M) (c : ℝ) (ω : ℝ × ℝ) :
    ∫⁻ φ, ENNReal.ofReal (schemeErr M δ c (δ * φ.1, δ * φ.2) ω) ∂unif01sq ≤
      ENNReal.ofReal (δ ^ 2 / 6 + 9 * ((ω.1 - c * ω.2) ^ 2 *
        (if M * δ / 2 - δ ≤ |ω.1 - c * ω.2| then 1 else 0))) := by
  set T := ω.1 - c * ω.2 with hT
  have hpt : ∀ φ : ℝ × ℝ, schemeErr M δ c (δ * φ.1, δ * φ.2) ω ≤
      if |T| < M * δ / 2 - δ then (qerr δ (ω.1 + δ * φ.1) - qerr δ (c * ω.2 + δ * φ.2)) ^ 2
      else 9 * T ^ 2 := by
    intro φ
    rw [schemeErr_eq hδ]
    exact sq_err_le hδ hM4 T _ (abs_qerr_sub_lt hδ _ _)
  by_cases hw : |T| < M * δ / 2 - δ
  · have hnot : ¬ (M * δ / 2 - δ ≤ |T|) := not_le.mpr hw
    simp only [hnot, if_false, mul_zero, add_zero]
    calc ∫⁻ φ, ENNReal.ofReal (schemeErr M δ c (δ * φ.1, δ * φ.2) ω) ∂unif01sq
        ≤ ∫⁻ φ, ENNReal.ofReal ((qerr δ (ω.1 + δ * φ.1) - qerr δ (c * ω.2 + δ * φ.2)) ^ 2)
            ∂unif01sq := by
          refine lintegral_mono fun φ => ENNReal.ofReal_le_ofReal ?_
          have := hpt φ; simp only [hw, if_true] at this; exact this
      _ = ENNReal.ofReal (δ ^ 2 / 6) := by
          rw [← ofReal_integral_eq_lintegral_ofReal, integral_err_sq hδ]
          · refine Integrable.of_bound (C := δ ^ 2) ?_ ?_
            · exact (((measurable_qerr δ).comp (by fun_prop)).sub
                ((measurable_qerr δ).comp (by fun_prop))).pow_const 2 |>.aestronglyMeasurable
            · refine Filter.Eventually.of_forall fun φ => ?_
              rw [Real.norm_eq_abs, abs_pow, sq_abs]
              have := abs_qerr_sub_lt hδ (ω.1 + δ * φ.1) (c * ω.2 + δ * φ.2)
              have h0 := abs_nonneg (qerr δ (ω.1 + δ * φ.1) - qerr δ (c * ω.2 + δ * φ.2))
              nlinarith [sq_abs (qerr δ (ω.1 + δ * φ.1) - qerr δ (c * ω.2 + δ * φ.2))]
          · exact Filter.Eventually.of_forall fun φ => sq_nonneg _
  · have hyes : M * δ / 2 - δ ≤ |T| := not_lt.mp hw
    simp only [hyes, if_true, mul_one]
    calc ∫⁻ φ, ENNReal.ofReal (schemeErr M δ c (δ * φ.1, δ * φ.2) ω) ∂unif01sq
        ≤ ∫⁻ _φ, ENNReal.ofReal (9 * T ^ 2) ∂unif01sq := by
          refine lintegral_mono fun φ => ENNReal.ofReal_le_ofReal ?_
          have := hpt φ; simp only [hw, if_false] at this; exact this
      _ = ENNReal.ofReal (9 * T ^ 2) := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (δ ^ 2 / 6 + 9 * T ^ 2) :=
          ENNReal.ofReal_le_ofReal (by have : 0 ≤ δ ^ 2 / 6 := by positivity
                                       linarith)

/-- Nonnegative version of the scheme error as a function of the offset seed and the sample. -/
def errENN (M : ℕ) (δ c : ℝ) (φ ω : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (schemeErr M δ c (δ * φ.1, δ * φ.2) ω)

lemma measurable_errENN {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    Measurable (Function.uncurry (errENN M δ c)) := by
  have h1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      schemeErr M δ c (δ * p.1.1, δ * p.1.2) p.2) :=
    (measurable_schemeErr_uncurry (M := M) hδ c).comp
      (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((δ * p.1.1, δ * p.1.2), p.2)) (by fun_prop)
  exact h1.ennreal_ofReal

set_option maxHeartbeats 600000 in
/-- **Distortion via offset averaging.**  If `T = A - cB` has a finite second moment under `P`,
some offset pair achieves MSE at most `δ²/6 + 9 E[T² 1{|T| ≥ Mδ/2 - δ}]`. -/
theorem exists_offsets_distortion {δ : ℝ} (hδ : 0 < δ) (hM4 : (4 : ℝ) ≤ M) (c : ℝ)
    (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    (hT2 : Integrable (fun ω : ℝ × ℝ => (ω.1 - c * ω.2) ^ 2) P) :
    ∃ θ : ℝ × ℝ, Integrable (schemeErr M δ c θ) P ∧
      ∫ ω, schemeErr M δ c θ ω ∂P ≤ δ ^ 2 / 6 + 9 * ∫ ω, (ω.1 - c * ω.2) ^ 2 *
        (if M * δ / 2 - δ ≤ |ω.1 - c * ω.2| then 1 else 0) ∂P := by
  set g : ℝ × ℝ → ℝ := fun ω => (ω.1 - c * ω.2) ^ 2 *
    (if M * δ / 2 - δ ≤ |ω.1 - c * ω.2| then 1 else 0) with hg
  have hgm : Measurable g := by
    refine (by fun_prop : Measurable fun ω : ℝ × ℝ => (ω.1 - c * ω.2) ^ 2).mul ?_
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
      measurable_const
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => by
    simp only [hg]; split_ifs <;> positivity
  have hgi : Integrable g P := by
    refine hT2.mono' hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]
    simp only [hg]; split_ifs <;> simp [sq_nonneg]
  have hGm := measurable_errENN (M := M) hδ c
  -- Tonelli and the pointwise bound
  have hswap : ∫⁻ φ, ∫⁻ ω, errENN M δ c φ ω ∂P ∂unif01sq = ∫⁻ ω, ∫⁻ φ, errENN M δ c φ ω ∂unif01sq ∂P :=
    lintegral_lintegral_swap hGm.aemeasurable
  have hbound : ∫⁻ ω, ∫⁻ φ, errENN M δ c φ ω ∂unif01sq ∂P ≤
      ENNReal.ofReal (δ ^ 2 / 6 + 9 * ∫ ω, g ω ∂P) := by
    calc ∫⁻ ω, ∫⁻ φ, errENN M δ c φ ω ∂unif01sq ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (δ ^ 2 / 6 + 9 * g ω) ∂P :=
          lintegral_mono fun ω => lintegral_offsets_le (M := M) hδ hM4 c ω
      _ = ENNReal.ofReal (∫ ω, (δ ^ 2 / 6 + 9 * g ω) ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (integrable_const _).add (hgi.const_mul 9)
          · exact Filter.Eventually.of_forall fun ω => by have := hg0 ω; positivity
      _ = ENNReal.ofReal (δ ^ 2 / 6 + 9 * ∫ ω, g ω ∂P) := by
          rw [integral_add (integrable_const _) (hgi.const_mul 9), integral_const_mul,
            integral_const, probReal_univ, one_smul]
  have hmeas : AEMeasurable (fun φ => ∫⁻ ω, errENN M δ c φ ω ∂P) unif01sq :=
    (Measurable.lintegral_prod_right' hGm).aemeasurable
  obtain ⟨φ, hφ⟩ := exists_le_lintegral hmeas
  refine ⟨(δ * φ.1, δ * φ.2), ?_, ?_⟩
  · -- integrability: `err ≤ δ² + 9 T²`
    refine Integrable.mono' ((integrable_const (δ ^ 2)).add (hT2.const_mul 9)) ?_ ?_
    · exact ((measurable_schemeErr_uncurry (M := M) hδ c).comp
        (by fun_prop : Measurable fun ω : ℝ × ℝ => ((δ * φ.1, δ * φ.2), ω))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := schemeErr_eq (M := M) hδ c (δ * φ.1, δ * φ.2) ω
      have h2 := sq_err_le (M := M) hδ hM4 (ω.1 - c * ω.2) _
        (abs_qerr_sub_lt hδ (ω.1 + (δ * φ.1, δ * φ.2).1) (c * ω.2 + (δ * φ.1, δ * φ.2).2))
      rw [← h] at h2
      refine h2.trans ?_
      have he := abs_qerr_sub_lt hδ (ω.1 + (δ * φ.1, δ * φ.2).1) (c * ω.2 + (δ * φ.1, δ * φ.2).2)
      simp only [Pi.add_apply]
      split_ifs
      · have : (qerr δ (ω.1 + (δ * φ.1, δ * φ.2).1) - qerr δ (c * ω.2 + (δ * φ.1, δ * φ.2).2)) ^ 2
            ≤ δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he.le 2
        have : 0 ≤ 9 * (ω.1 - c * ω.2) ^ 2 := by positivity
        linarith
      · have : 0 ≤ δ ^ 2 := by positivity
        linarith
  · have hint : Integrable (schemeErr M δ c (δ * φ.1, δ * φ.2)) P := by
      refine Integrable.mono' ((integrable_const (δ ^ 2)).add (hT2.const_mul 9)) ?_ ?_
      · exact ((measurable_schemeErr_uncurry (M := M) hδ c).comp
          (by fun_prop : Measurable fun ω : ℝ × ℝ => ((δ * φ.1, δ * φ.2), ω))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun ω => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := schemeErr_eq (M := M) hδ c (δ * φ.1, δ * φ.2) ω
        have h2 := sq_err_le (M := M) hδ hM4 (ω.1 - c * ω.2) _
          (abs_qerr_sub_lt hδ (ω.1 + (δ * φ.1, δ * φ.2).1) (c * ω.2 + (δ * φ.1, δ * φ.2).2))
        rw [← h] at h2
        refine h2.trans ?_
        have he := abs_qerr_sub_lt hδ (ω.1 + (δ * φ.1, δ * φ.2).1) (c * ω.2 + (δ * φ.1, δ * φ.2).2)
        simp only [Pi.add_apply]
        split_ifs
        · have : (qerr δ (ω.1 + (δ * φ.1, δ * φ.2).1) - qerr δ (c * ω.2 + (δ * φ.1, δ * φ.2).2)) ^ 2
              ≤ δ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he.le 2
          have : 0 ≤ 9 * (ω.1 - c * ω.2) ^ 2 := by positivity
          linarith
        · have : 0 ≤ δ ^ 2 := by positivity
          linarith
    have h1 : ENNReal.ofReal (∫ ω, schemeErr M δ c (δ * φ.1, δ * φ.2) ω ∂P) ≤
        ENNReal.ofReal (δ ^ 2 / 6 + 9 * ∫ ω, g ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
      exact hφ.trans ((le_of_eq hswap).trans hbound)
    have hpos : 0 ≤ δ ^ 2 / 6 + 9 * ∫ ω, g ω ∂P := by
      have := integral_nonneg (μ := P) hg0; positivity
    exact (ENNReal.ofReal_le_ofReal_iff hpos).mp h1

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
