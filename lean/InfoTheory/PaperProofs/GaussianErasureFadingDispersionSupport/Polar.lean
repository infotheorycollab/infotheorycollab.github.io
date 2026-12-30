import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.BoxBound
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Polar factorization of homogeneous Gaussian integrals -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

lemma energy_nonneg {n : ℕ} (g : Fin n → ℝ) : 0 ≤ energy g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Lebesgue density of the Gaussian block law. -/
lemma gaussBlock_eq {P : ℝ} (hP : 0 < P) (n : ℕ) :
    gaussBlock P n = (volume : Measure (Fin n → ℝ)).withDensity
      (fun g => ENNReal.ofReal ((√(2 * Real.pi * P))⁻¹ ^ n * Real.exp (-energy g / (2 * P)))) := by
  have htoNN : ((Real.toNNReal P : ℝ≥0) : ℝ) = P := Real.coe_toNNReal P hP.le
  have hne : Real.toNNReal P ≠ 0 := by
    intro h0; have := congrArg NNReal.toReal h0; rw [htoNN] at this; exact hP.ne' this
  set f : ℝ → ℝ := gaussianPDFReal 0 (Real.toNNReal P) with hf
  have hdens : ∀ g : Fin n → ℝ, (√(2 * Real.pi * P))⁻¹ ^ n * Real.exp (-energy g / (2 * P)) =
      ∏ i, f (g i) := fun g => by
    simp only [hf, gaussianPDFReal, htoNN, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2
    rw [energy, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hdens]
  have hint : Integrable (fun g : Fin n → ℝ => ∏ i, f (g i)) :=
    Integrable.fintype_prod (f := fun _ : Fin n => f) fun _ => integrable_gaussianPDFReal _ _
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (.of_forall fun g => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    ← integral_indicator (MeasurableSet.univ_pi hs)]
  have e1 : ∀ g : Fin n → ℝ, (Set.univ.pi s).indicator (fun g => ∏ i, f (g i)) g =
      ∏ i, (s i).indicator f (g i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [e1]
  have e2 := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
    (fun i => (s i).indicator f)
  rw [volume_pi, e2, ENNReal.ofReal_prod_of_nonneg fun i _ =>
    integral_nonneg fun x => indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i), gaussP, gaussianReal_apply_eq_integral _ hne]

/-- Radial integral of the Gaussian weight. -/
noncomputable def radial (P : ℝ) (k : ℕ) (A : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), A.indicator (fun r => ENNReal.ofReal (r ^ k * Real.exp (-r ^ 2 / (2 * P)))) r

/-- **Polar factorization.** Direction and radius separate for homogeneous integrands. -/
theorem polar {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : Measure (Fin n → ℝ), (∀ᵐ θ ∂σ, energy θ = 1) ∧
      ∀ (W : (Fin n → ℝ) → ℝ≥0∞), Measurable W → ∀ d : ℕ,
        (∀ r : ℝ, 0 < r → ∀ g, W (fun i => r * g i) = ENNReal.ofReal (r ^ d) * W g) →
        ∀ A : Set ℝ, MeasurableSet A →
          ∫⁻ g in {g | √(energy g) ∈ A}, W g ∂gaussBlock P n =
            (∫⁻ θ, W θ ∂σ) * radial P (n - 1 + d) A := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnt : Nontrivial E := by
    have : Nontrivial (Fin n → ℝ) := Function.nontrivial
    exact (WithLp.equiv 2 (Fin n → ℝ)).nontrivial
  set κ := (√(2 * Real.pi * P))⁻¹ ^ n with hκ
  have hκ0 : 0 ≤ κ := by positivity
  let S := (volume : Measure E).toSphere
  let c : Metric.sphere (0 : E) 1 → (Fin n → ℝ) := fun θ => WithLp.ofLp (θ : E)
  have hcm : Measurable c := (WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp measurable_subtype_coe
  have henorm : ∀ x : E, energy (WithLp.ofLp x) = ‖x‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  refine ⟨ENNReal.ofReal κ • S.map c, ?_, fun W hW d hom A hA => ?_⟩
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_map_iff hcm.aemeasurable (measurableSet_eq_fun measurable_energy measurable_const)]
    refine .of_forall fun θ => ?_
    have h1 : ‖(θ : E)‖ = 1 := by simpa using θ.2
    show energy (WithLp.ofLp (θ : E)) = 1
    rw [henorm, h1, one_pow]
  have hEm := measurable_energy (n := n)
  have hAm : MeasurableSet {g : Fin n → ℝ | √(energy g) ∈ A} := hEm.sqrt hA
  set F : (Fin n → ℝ) → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (κ * Real.exp (-energy g / (2 * P))) *
      {g : Fin n → ℝ | √(energy g) ∈ A}.indicator W g with hF
  have hFm : Measurable F := by
    have := hW.indicator hAm
    simp only [hF]; fun_prop
  have h1 : ∫⁻ g in {g | √(energy g) ∈ A}, W g ∂gaussBlock P n = ∫⁻ g, F g := by
    rw [← lintegral_indicator hAm, gaussBlock_eq hP,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hW.indicator hAm)]
    rfl
  have h2 : ∫⁻ g, F g = ∫⁻ x : E, F (WithLp.ofLp x) :=
    ((PiLp.volume_preserving_ofLp (Fin n)).lintegral_comp hFm).symm
  have hFm' : Measurable fun x : E => F (WithLp.ofLp x) :=
    hFm.comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
  have h3 : ∫⁻ x : E, F (WithLp.ofLp x) =
      ∫⁻ x : ({(0 : E)}ᶜ : Set E), F (WithLp.ofLp (x : E)) ∂((volume : Measure E).comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl
      (fun x : E => F (WithLp.ofLp x)), restrict_compl_singleton]
  let G : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p =>
    W (c p.1) * (ENNReal.ofReal κ * A.indicator (fun r => ENNReal.ofReal
      (r ^ d * Real.exp (-r ^ 2 / (2 * P)))) (p.2 : ℝ))
  have hGm2 : Measurable fun r : ℝ => ENNReal.ofReal κ * A.indicator (fun r => ENNReal.ofReal
      (r ^ d * Real.exp (-r ^ 2 / (2 * P)))) r := by
    have : Measurable (A.indicator (fun r : ℝ => ENNReal.ofReal
      (r ^ d * Real.exp (-r ^ 2 / (2 * P))))) := by
      apply Measurable.indicator _ hA; fun_prop
    fun_prop
  have hGm : Measurable G :=
    (hW.comp (hcm.comp measurable_fst)).mul (hGm2.comp (measurable_subtype_coe.comp measurable_snd))
  have h4 : ∀ x : ({(0 : E)}ᶜ : Set E), F (WithLp.ofLp (x : E)) =
      G (homeomorphUnitSphereProd E x) := fun x => by
    have hx : (x : E) ≠ 0 := x.2
    set r := ‖(x : E)‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 hx
    have hsnd : ((homeomorphUnitSphereProd E x).2 : ℝ) = r := by simp [hr]
    have hfst : ((homeomorphUnitSphereProd E x).1 : E) = r⁻¹ • (x : E) := by simp [hr]
    have hxW : W (WithLp.ofLp (x : E)) =
        ENNReal.ofReal (r ^ d) * W (c (homeomorphUnitSphereProd E x).1) := by
      rw [← hom r hr0]
      congr 1
      ext i
      show (x : E) i = r * ((homeomorphUnitSphereProd E x).1 : E) i
      rw [hfst]
      show (x : E) i = r * (r⁻¹ * (x : E) i)
      rw [mul_inv_cancel_left₀ hr0.ne']
    have hen : √(energy (WithLp.ofLp (x : E))) = r := by
      rw [henorm, Real.sqrt_sq hr0.le]
    simp only [hF, G, hsnd]
    by_cases hmem : r ∈ A
    · rw [indicator_of_mem (show _ ∈ {g : Fin n → ℝ | √(energy g) ∈ A} by
        show √(energy (WithLp.ofLp (x : E))) ∈ A; rwa [hen]), indicator_of_mem hmem, hxW, henorm,
        ENNReal.ofReal_mul hκ0, ENNReal.ofReal_mul (by positivity)]
      ring
    · rw [indicator_of_notMem (show _ ∉ {g : Fin n → ℝ | √(energy g) ∈ A} by
        show ¬ √(energy (WithLp.ofLp (x : E))) ∈ A; rwa [hen]), indicator_of_notMem hmem]
      simp
  have h5 : ∫⁻ x : ({(0 : E)}ᶜ : Set E), F (WithLp.ofLp (x : E)) ∂((volume : Measure E).comap (↑)) =
      ∫⁻ p, G p ∂(S.prod (.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    simp_rw [h4]
    exact (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp hGm
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  rw [h1, h2, h3, h5, hdim]
  have h6 : ∫⁻ p, G p ∂(S.prod (.volumeIoiPow (n - 1))) = (∫⁻ θ, W (c θ) ∂S) *
      ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal κ * A.indicator (fun r => ENNReal.ofReal
        (r ^ d * Real.exp (-r ^ 2 / (2 * P)))) (r : ℝ) ∂(.volumeIoiPow (n - 1)) :=
    lintegral_prod_mul (hW.comp hcm).aemeasurable (hGm2.comp measurable_subtype_coe).aemeasurable
  rw [h6, lintegral_smul_measure, lintegral_map hW hcm]
  have h7 : ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal κ * A.indicator (fun r => ENNReal.ofReal
      (r ^ d * Real.exp (-r ^ 2 / (2 * P)))) (r : ℝ) ∂(.volumeIoiPow (n - 1)) =
      ENNReal.ofReal κ * radial P (n - 1 + d) A := by
    have hm0 : Measurable fun r : ℝ => A.indicator (fun r => ENNReal.ofReal
      (r ^ d * Real.exp (-r ^ 2 / (2 * P)))) r := by
      apply Measurable.indicator _ hA; fun_prop
    have hm1 : Measurable fun r : Ioi (0 : ℝ) => A.indicator (fun r => ENNReal.ofReal
      (r ^ d * Real.exp (-r ^ 2 / (2 * P)))) (r : ℝ) := hm0.comp measurable_subtype_coe
    rw [lintegral_const_mul _ hm1, Measure.volumeIoiPow,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm1,
      radial]
    congr 1
    have := lintegral_subtype_comap (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
      (fun r => ENNReal.ofReal (r ^ (n - 1)) * A.indicator (fun r => ENNReal.ofReal
        (r ^ d * Real.exp (-r ^ 2 / (2 * P)))) r)
    refine this.trans ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    by_cases hmem : r ∈ A
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [pow_add]; ring
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]
  rw [h7, smul_eq_mul]
  ring

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
