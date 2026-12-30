import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.SubspaceCoupling
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.PermutationOrbits
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.SublinearKLAndMixing
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exact Statements of Theorems 3 and 4 from Theorem 1

This module discharges:
1. `EmpCoordCouplingProp` and `SignedEmpCoordCouplingProp` in Theorem 3(a) directly from
   `theorem_1_subspace_coupling` (Theorem 1 + Remark 1), plus the orbit-mixture specialization
   of Theorem 3(b).
2. `GaussianCoordinateDecomp` in Theorem 4(a) directly for the concrete isotropic Gaussian law
   `stdGaussianEuc n = N(0, I_n / n)` (proving its exact fourth moment `3 / n²` and discharging
   the rank-1 couplings from Theorem 1), plus the extended-real linear-KL converse removing
   `hKL_fin`.
3. The per-summand rank-sensitive couplings in Theorem 4(b) directly from Theorem 1.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Theorem 3(a) & 3(b): Permutation-Orbit and Orbit-Mixture Barriers -/

/-- Discharges `EmpCoordCouplingProp` directly from Theorem 1 (`Theorem1CitedInputs`). -/
theorem empCoordCouplingProp_of_theorem1 (hT1 : Theorem1CitedInputs) :
    EmpCoordCouplingProp := by
  intro n hn a r hr0 hr1
  dsimp only
  intro j
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : MeasurableSpace (Fin n) := ⊤
  let μmean : ℝ := (∑ i : Fin n, a i) / (n : ℝ)
  let f : Fin n → Euc n := fun k => EuclideanSpace.single j (a k - μmean)
  let μj : Measure (Euc n) := (unifFinProb (Fin n)).map f
  have : IsProbabilityMeasure (unifFinProb (Fin n)) := isProbabilityMeasure_unifFinProb (Fin n)
  have hf_meas : Measurable f := measurable_of_countable f
  have : IsProbabilityMeasure μj :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ]; exact measure_univ⟩
  have hSq : Integrable (fun x : Euc n => ‖x‖ ^ 2) μj :=
    (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 2)).aestronglyMeasurable
      hf_meas.aemeasurable).mpr Integrable.of_finite
  have hMean : (∫ x : Euc n, x ∂μj) = 0 := by
    dsimp [μj]
    rw [integral_map hf_meas.aemeasurable (by fun_prop : Continuous (fun x : Euc n => x)).aestronglyMeasurable]
    change (∫ k : Fin n, EuclideanSpace.single j (a k - μmean) ∂(unifFinProb (Fin n))) = 0
    have hlin : (fun k : Fin n => EuclideanSpace.single j (a k - μmean)) =
        fun k => (a k - μmean) • EuclideanSpace.single j (1 : ℝ) := by
      ext k i
      simp [PiLp.single_apply, PiLp.smul_apply]
    rw [hlin, integral_smul_const, integral_unifFinProb]
    have hsum : ∑ k : Fin n, (a k - μmean) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      dsimp [μmean]
      field_simp [hn0]
      ring
    rw [hsum, mul_zero, zero_smul]
  have hSub : ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ 1 ∧ ∀ᵐ x ∂μj, x ∈ W := by
    refine ⟨coordSubspace {j}, ?_, ?_⟩
    · simpa using finrank_coordSubspace_le ({j} : Finset (Fin n))
    · refine (ae_map_iff hf_meas.aemeasurable
        (coordSubspace ({j} : Finset (Fin n))).isClosed_of_finiteDimensional.measurableSet).mpr ?_
      filter_upwards with k
      refine mem_coordSubspace_of_eq_zero fun i hi => ?_
      have hij : i ≠ j := by simpa using hi
      simp [f, PiLp.single_apply, hij]
  obtain ⟨Q, hCoup, _, hInner, hKL⟩ :=
    theorem_1_subspace_coupling μj hSq hMean hSub hr0 hr1 hT1
  exact ⟨Q, hCoup, hInner, by simpa using hKL⟩

/-- Discharges `SignedEmpCoordCouplingProp` directly from Theorem 1 (`Theorem1CitedInputs`). -/
theorem signedEmpCoordCouplingProp_of_theorem1 (hT1 : Theorem1CitedInputs) :
    SignedEmpCoordCouplingProp := by
  intro n hn a r hr0 hr1
  dsimp only
  intro j
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : MeasurableSpace (Bool × Fin n) := ⊤
  let f : Bool × Fin n → Euc n :=
    fun p => EuclideanSpace.single j ((if p.1 then (1 : ℝ) else -1) * a p.2)
  let μj : Measure (Euc n) := (unifFinProb (Bool × Fin n)).map f
  have : IsProbabilityMeasure (unifFinProb (Bool × Fin n)) :=
    isProbabilityMeasure_unifFinProb (Bool × Fin n)
  have hf_meas : Measurable f := measurable_of_countable f
  have : IsProbabilityMeasure μj :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ]; exact measure_univ⟩
  have hSq : Integrable (fun x : Euc n => ‖x‖ ^ 2) μj :=
    (integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 2)).aestronglyMeasurable
      hf_meas.aemeasurable).mpr Integrable.of_finite
  have hMean : (∫ x : Euc n, x ∂μj) = 0 := by
    dsimp [μj]
    rw [integral_map hf_meas.aemeasurable (by fun_prop : Continuous (fun x : Euc n => x)).aestronglyMeasurable]
    have hlin : (fun p : Bool × Fin n => f p) =
        fun p => ((if p.1 then (1 : ℝ) else -1) * a p.2) • EuclideanSpace.single j (1 : ℝ) := by
      ext p i
      rcases p with ⟨b, k⟩
      cases b <;> by_cases hij : i = j <;> simp [f, PiLp.single_apply, hij]
    rw [hlin, integral_smul_const, integral_unifFinProb]
    have hsum : ∑ p : Bool × Fin n, (if p.1 then (1 : ℝ) else -1) * a p.2 = 0 := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_neg_distrib]
    rw [hsum, mul_zero, zero_smul]
  have hSub : ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ 1 ∧ ∀ᵐ x ∂μj, x ∈ W := by
    refine ⟨coordSubspace {j}, ?_, ?_⟩
    · simpa using finrank_coordSubspace_le ({j} : Finset (Fin n))
    · refine (ae_map_iff hf_meas.aemeasurable
        (coordSubspace ({j} : Finset (Fin n))).isClosed_of_finiteDimensional.measurableSet).mpr ?_
      filter_upwards with p
      refine mem_coordSubspace_of_eq_zero fun i hi => ?_
      have hij : i ≠ j := by simpa using hi
      simp [f, PiLp.single_apply, hij]
  obtain ⟨Q, hCoup, _, hInner, hKL⟩ :=
    theorem_1_subspace_coupling μj hSq hMean hSub hr0 hr1 hT1
  rw [Nat.cast_one] at hKL
  exact ⟨Q, hCoup, hInner, hKL⟩

/-- **Theorem 3(a) (Unconditional Uniform Permutation-Orbit Barrier — Exact Form):**
Eliminates `EmpCoordCouplingProp`, relying only on `Theorem1CitedInputs`. -/
theorem theorem_3a_unconditional_perm_orbit_barrier_from_l2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hT1 : Theorem1CitedInputs) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      ∀ a : Euc n, ‖a‖ = 1 → conflictRate n s (permOrbitLaw a) ≤ gaussianRate s + η :=
  theorem_3a_unconditional_perm_orbit_barrier hs0 hs1 (empCoordCouplingProp_of_theorem1 hT1)

/-- **Theorem 3(a) (Unconditional Uniform Signed-Permutation-Orbit Barrier — Exact Form):**
Eliminates `SignedEmpCoordCouplingProp`, relying only on `Theorem1CitedInputs`. -/
theorem theorem_3a_signed_perm_orbit_barrier_from_l2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hT1 : Theorem1CitedInputs) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      ∀ a : Euc n, ‖a‖ = 1 → conflictRate n s (signedPermOrbitLaw a) ≤ gaussianRate s + η :=
  theorem_3a_signed_perm_orbit_barrier hs0 hs1 (signedEmpCoordCouplingProp_of_theorem1 hT1)

/-- **Theorem 3(b) (Permutation-Orbit Mixture Specialization):**
Any countable mixture of permutation orbits with sublinear Rényi-2 mixing entropy
`H_2(w_n) = o(n)` satisfies `limsup_{n→∞} -n⁻¹ log p_s(P_n) ≤ I(s)`. -/
theorem theorem_3b_perm_orbit_mixture_barrier {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a : ∀ n, ι n → Euc n) (ha : ∀ n, 2 ≤ n → ∀ α, ‖a n α‖ = 1)
    (w : ∀ n, ι n → ℝ≥0∞) (hw : ∀ n, ∑' α, w n α = 1)
    (hmix : Tendsto (fun n : ℕ => mixingRenyi (w n) / (n : ℝ)) atTop (𝓝 0))
    (hT1 : Theorem1CitedInputs) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      conflictRate n s (mixture (fun α => permOrbitLaw (a n α)) (w n)) ≤ gaussianRate s + η := by
  have hProb : ∀ n (α : ι n), IsProbabilityMeasure (permOrbitLaw (a n α)) := by
    intro n α
    unfold permOrbitLaw
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    haveI : IsProbabilityMeasure (unifFinProb (Equiv.Perm (Fin n))) :=
      isProbabilityMeasure_unifFinProb (Equiv.Perm (Fin n))
    exact ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]; exact measure_univ⟩
  have hUnit : ∀ n, 2 ≤ n → ∀ α : ι n, ∀ᵐ x ∂(permOrbitLaw (a n α)), ‖x‖ = 1 := by
    intro n hdim α
    unfold permOrbitLaw
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    rw [ae_map_iff (measurable_of_countable _).aemeasurable
      (isClosed_eq continuous_norm continuous_const).measurableSet]
    filter_upwards with σ
    have hsq : ‖WithLp.toLp 2 (fun i : Fin n => a n α (σ i))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
      rw [Equiv.sum_comp σ (fun i => (a n α i) ^ 2)]
      have h1 := EuclideanSpace.norm_sq_eq (a n α)
      simp only [ha n hdim α, one_pow, Real.norm_eq_abs, sq_abs] at h1
      exact h1.symm
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n => a n α (σ i)))]
  have hcomp : ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      ∀ α : ι n, conflictRate n s (permOrbitLaw (a n α)) ≤ gaussianRate s + η := by
    intro η hη
    filter_upwards [theorem_3a_unconditional_perm_orbit_barrier_from_l2 hs0 hs1 hT1 η hη,
      eventually_ge_atTop (2 : ℕ)] with n hn hdim α
    exact hn (a n α) (ha n hdim α)
  exact spherical_mixture_barrier (F := fun n => Euc n) (P := fun n α => permOrbitLaw (a n α))
    (w := w) hw s hs0 hs1 hUnit hcomp hmix

/-! ### 2. Concrete Isotropic Gaussian `N(0, I_n / n)` and Theorem 4(a) -/

/-- Exact fourth moment of a centered 1D Gaussian: `E[X⁴] = 3 v²` for `X ~ N(0, v)`. -/
theorem integral_pow_four_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v)) = 3 * (v : ℝ) ^ 2 := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hmem4 : MemLp id 4 (gaussianReal 0 v) := memLp_id_gaussianReal 4
  have hmem2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hint4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    have h := hmem4.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofNat]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [hsq]
      _ = x ^ 4 := by ring
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
    have h := hmem2.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofNat]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  -- Convert integrals against gaussianReal 0 v to Lebesgue integrals with gaussianPDFReal 0 v
  have hpdf_lt_top : ∀ᵐ x ∂volume, gaussianPDF 0 v x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hpdf4 : Integrable (fun x : ℝ => gaussianPDFReal 0 v x * x ^ 4) volume := by
    have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 v) hpdf_lt_top).mp
      (by rw [← gaussianReal_of_var_ne_zero 0 hv]; exact hint4)
    simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v _), smul_eq_mul, mul_comm] using h
  have hpdf2 : Integrable (fun x : ℝ => gaussianPDFReal 0 v x * x ^ 2) volume := by
    have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 v) hpdf_lt_top).mp
      (by rw [← gaussianReal_of_var_ne_zero 0 hv]; exact hint2)
    simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v _), smul_eq_mul, mul_comm] using h
  -- Integration by parts on F(x) = x^3 * gaussianPDFReal 0 v x
  let F : ℝ → ℝ := fun x => x ^ 3 * gaussianPDFReal 0 v x
  let F' : ℝ → ℝ := fun x => (3 * x ^ 2 - x ^ 4 / (v : ℝ)) * gaussianPDFReal 0 v x
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (gaussianPDFReal 0 v) (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
      unfold gaussianPDFReal
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t - 0) ^ 2 / (2 * (v : ℝ))))
          (Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) * (-(x / (v : ℝ)))) x := by
        have hlin : HasDerivAt (fun t : ℝ => -(t - 0) ^ 2 / (2 * (v : ℝ))) (-(x / (v : ℝ))) x := by
          have hs : HasDerivAt (fun t : ℝ => (t - 0) ^ 2) (2 * x) x := by
            simpa using hasDerivAt_pow 2 x
          have hneg := hs.neg.div_const (2 * (v : ℝ))
          convert hneg using 1
          field_simp [hvpos.ne']
        exact hlin.exp
      convert hexp.const_mul ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) using 1
      ring
    convert h1.mul h2 using 1
    dsimp [F']
    ring
  have hF'_int : Integrable F' volume := by
    have h1 : Integrable (fun x : ℝ => 3 * (gaussianPDFReal 0 v x * x ^ 2)) volume := hpdf2.const_mul 3
    have h2 : Integrable (fun x : ℝ => (v : ℝ)⁻¹ * (gaussianPDFReal 0 v x * x ^ 4)) volume :=
      hpdf4.const_mul (v : ℝ)⁻¹
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp [F']; ring
  -- F(x) → 0 as x → ±∞
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hc : (0 : ℝ) < (2 * (v : ℝ))⁻¹ := by positivity
    have hlim : Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => (2 * (v : ℝ))⁻¹ * x ^ 2) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h3 : Tendsto (fun y : ℝ => y ^ 2 * Real.exp (-y)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hcomp := h3.comp hsq
      refine squeeze_zero_norm' ?_ (by simpa using hcomp.const_mul ((2 * (v : ℝ)) ^ 2))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      have hx3 : x ^ 3 ≤ x ^ 4 := by
        have h0 : 0 ≤ x ^ 3 := by positivity
        nlinarith
      have hexp : 0 ≤ Real.exp (-((2 * (v : ℝ))⁻¹ * x ^ 2)) := (Real.exp_pos _).le
      have halg : (2 * (v : ℝ)) ^ 2 * (((v : ℝ)⁻¹ * 2⁻¹ * x ^ 2) ^ 2 *
          Real.exp (-((v : ℝ)⁻¹ * 2⁻¹ * x ^ 2))) =
          x ^ 4 * Real.exp (-((2 * (v : ℝ))⁻¹ * x ^ 2)) := by
        have hinv : (v : ℝ)⁻¹ * 2⁻¹ = (2 * (v : ℝ))⁻¹ := by ring
        rw [hinv]; field_simp [hvpos.ne']
      rw [halg]
      have hneg : -(2 * (v : ℝ))⁻¹ * x ^ 2 = -((2 * (v : ℝ))⁻¹ * x ^ 2) := by ring
      rw [hneg]
      exact mul_le_mul_of_nonneg_right hx3 hexp
    have hmul := hlim.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun x => ?_
    dsimp [F, gaussianPDFReal]
    have hexp_eq : -(x - 0) ^ 2 / (2 * (v : ℝ)) = -(2 * (v : ℝ))⁻¹ * x ^ 2 := by ring
    rw [hexp_eq]; ring
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ => -F (-x)) atBot (𝓝 0) := by
      have h1 := (hF_top.comp tendsto_neg_atBot_atTop).neg
      simpa using h1
    refine hneg.congr fun x => ?_
    dsimp [F, gaussianPDFReal]
    have hexp_eq : -(-x - 0) ^ 2 / (2 * (v : ℝ)) = -(x - 0) ^ 2 / (2 * (v : ℝ)) := by ring
    rw [hexp_eq]; ring
  have hzero : (∫ x : ℝ, F' x) = 0 := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hF'_int hF_bot hF_top
    simpa using h
  have hsplit : (∫ x : ℝ, F' x) =
      3 * (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v)) - (v : ℝ)⁻¹ * (∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v)) := by
    have hsub : F' = fun x => 3 * (gaussianPDFReal 0 v x * x ^ 2) - (v : ℝ)⁻¹ * (gaussianPDFReal 0 v x * x ^ 4) := by
      ext x; dsimp [F']; ring
    rw [hsub, integral_sub (hpdf2.const_mul 3) (hpdf4.const_mul (v : ℝ)⁻¹),
      integral_const_mul, integral_const_mul]
    congr 2
    · rw [integral_gaussianReal_eq_integral_smul hv]
      simp [smul_eq_mul]
    · rw [integral_gaussianReal_eq_integral_smul hv]
      simp [smul_eq_mul]
  have h2 : (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v)) = (v : ℝ) := by
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
    change Var[id; gaussianReal 0 v] = (v : ℝ) at hvar
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id_eq, integral_id_gaussianReal, sub_zero] at hvar
    exact hvar
  rw [hsplit, h2] at hzero
  have h4 : (v : ℝ)⁻¹ * (∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v)) = 3 * (v : ℝ) := by linarith
  have hmul := congrArg (fun t => (v : ℝ) * t) h4
  rw [← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul] at hmul
  linarith

/-- Concrete isotropic Gaussian law `γ_n = N(0, I_n / n)` on `Euc n`. -/
noncomputable def stdGaussianEuc (n : ℕ) : Measure (Euc n) :=
  (Measure.pi (fun _ : Fin n => gaussianReal 0 ((1 / (n : ℝ)).toNNReal))).map (WithLp.toLp 2)

/-- Constructs `GaussianCoordinateDecomp n (stdGaussianEuc n)` directly from `Theorem1CitedInputs`,
with zero extra coordinate-decomposition or single-summand coupling hypotheses. -/
noncomputable def gaussianCoordinateDecomp_stdGaussian {n : ℕ} (hn : 1 ≤ n)
    (hT1 : Theorem1CitedInputs) :
    GaussianCoordinateDecomp n (stdGaussianEuc n) := by
  let v : ℝ≥0 := (1 / (n : ℝ)).toNNReal
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hv_coe : (v : ℝ) = 1 / (n : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hv_ne : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := by simp [h0]
    rw [hv_coe] at this
    have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  let μs : Fin n → Measure (Euc n) :=
    fun i => (gaussianReal 0 v).map (EuclideanSpace.single i)
  have hsm : ∀ i : Fin n, Measurable (EuclideanSpace.single i : ℝ → Euc n) := by
    intro i
    have hlin : (EuclideanSpace.single i : ℝ → Euc n) = fun t => t • EuclideanSpace.single i (1 : ℝ) := by
      ext t j; simp [PiLp.single_apply, PiLp.smul_apply]
    rw [hlin]
    exact (continuous_id.smul continuous_const).measurable
  have hProb : ∀ i, IsProbabilityMeasure (μs i) := fun i =>
    ⟨by rw [Measure.map_apply (hsm i) MeasurableSet.univ]; exact measure_univ⟩
  have hCentered : ∀ i, (∫ x : Euc n, x ∂(μs i)) = 0 := by
    intro i
    dsimp [μs]
    rw [integral_map (hsm i).aemeasurable (by fun_prop : Continuous (fun x : Euc n => x)).aestronglyMeasurable]
    have hL : (fun t : ℝ => EuclideanSpace.single i t) =
        fun t => t • EuclideanSpace.single i (1 : ℝ) := by
      ext t j; simp [PiLp.single_apply, PiLp.smul_apply]
    rw [hL, integral_smul_const, integral_id_gaussianReal, zero_smul]
  have hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs i) := by
    intro i
    dsimp [μs]
    rw [integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable
      (hsm i).aemeasurable]
    have hmem4 : MemLp id 4 (gaussianReal 0 v) := memLp_id_gaussianReal 4
    have h := hmem4.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [id_eq, Function.comp_def, Real.norm_eq_abs, ENNReal.toReal_ofNat]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hns : ‖EuclideanSpace.single i t‖ = |t| := by
      simpa using PiLp.norm_single (p := 2) (β := fun _ : Fin n => ℝ) i t
    rw [hns]
  have hSumLaw : (Measure.pi μs).map (fun u : Fin n → Euc n => (0 : Euc n) + ∑ i : Fin n, u i) =
      stdGaussianEuc n := by
    dsimp [μs, stdGaussianEuc]
    have hpi : Measure.pi (fun i : Fin n => (gaussianReal 0 v).map (EuclideanSpace.single i)) =
        (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map
          (fun t : Fin n → ℝ => fun i : Fin n => EuclideanSpace.single i (t i)) :=
      (Measure.pi_map_pi (fun i => (hsm i).aemeasurable)).symm
    rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext t j
    simp only [Function.comp_def, zero_add, PiLp.toLp_apply]
    have hsum_apply : ∀ (T : Finset (Fin n)) (g : Fin n → Euc n),
        (∑ i ∈ T, g i) j = ∑ i ∈ T, g i j := by
      intro T g
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]
    rw [hsum_apply]
    simp only [PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hSigmaLe : summandSigmaSq (0 : Euc n) μs ≤ 6 / (n : ℝ) := by
    unfold summandSigmaSq
    have hquad : ∀ i : Fin n, covQuad (μs i) (0 : Euc n) = 0 := by
      intro i; unfold covQuad; simp
    have hcross : ∀ i j : Fin n, i ≠ j → covCrossTrace (μs i) (μs j) = 0 := by
      intro i j hij
      unfold covCrossTrace
      have hprod : (μs i).prod (μs j) =
          ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
            (Prod.map (EuclideanSpace.single i) (EuclideanSpace.single j)) := by
        dsimp [μs]
        rw [Measure.map_prod_map _ _ (hsm i) (hsm j)]
      rw [hprod, integral_map ((hsm i).prodMap (hsm j)).aemeasurable
        (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ ^ 2)).aestronglyMeasurable]
      have hzero : (fun p : ℝ × ℝ => ⟪EuclideanSpace.single i p.1, EuclideanSpace.single j p.2⟫_ℝ ^ 2) = 0 := by
        ext p
        simp [EuclideanSpace.inner_single_left, hij]
      dsimp only [Prod.map]
      rw [hzero]
      exact integral_zero _ _
    have h4val : ∀ i : Fin n, (∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i)) = 3 * (v : ℝ) ^ 2 := by
      intro i
      dsimp [μs]
      rw [integral_map (hsm i).aemeasurable (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable]
      have hnorm : (fun t : ℝ => ‖EuclideanSpace.single i t‖ ^ 4) = fun t : ℝ => t ^ 4 := by
        ext t
        have hns : ‖EuclideanSpace.single i t‖ = |t| := by
          simpa using PiLp.norm_single (p := 2) (β := fun _ : Fin n => ℝ) i t
        rw [hns]
        have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
        calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
          _ = (t ^ 2) ^ 2 := by rw [hsq]
          _ = t ^ 4 := by ring
      rw [hnorm]
      exact integral_pow_four_gaussianReal hv_ne
    have h1 : ∑ i : Fin n, covQuad (μs i) (0 : Euc n) = 0 :=
      Finset.sum_eq_zero fun i _ => hquad i
    have h3 : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        covCrossTrace (μs i) (μs j) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
        hcross i j (ne_of_lt (Finset.mem_filter.mp hj).2)
    have h2 : ∑ i : Fin n, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i) = (n : ℝ) * (3 * (v : ℝ) ^ 2) := by
      simp [h4val]
    rw [h1, h2, h3, hv_coe]
    have halg : 8 * 0 + 2 * ((n : ℝ) * (3 * (1 / (n : ℝ)) ^ 2)) + 4 * 0 = 6 / (n : ℝ) := by
      field_simp [hnpos.ne']; ring
    linarith
  have hCoupling : ∀ r : ℝ, 0 < r → r < 1 → ∀ i : Fin n,
      ∃ Q : Measure (Euc n × Euc n),
        IsCoupling (μs i) (μs i) Q ∧
        (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂(μs i) ∧
        klDiv Q ((μs i).prod (μs i)) ≤ ENNReal.ofReal ((1 : ℝ) * gaussianRate r) := by
    intro r hr0 hr1 i
    haveI := hProb i
    have hSq : Integrable (fun x : Euc n => ‖x‖ ^ 2) (μs i) := by
      refine Integrable.mono' ((hFourth i).add (integrable_const (1 : ℝ)))
        (continuous_norm.pow 2).aestronglyMeasurable ?_
      filter_upwards with x
      simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
    have hSub : ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ 1 ∧ ∀ᵐ x ∂(μs i), x ∈ W := by
      refine ⟨coordSubspace {i}, by simpa using finrank_coordSubspace_le ({i} : Finset (Fin n)), ?_⟩
      refine (ae_map_iff (hsm i).aemeasurable
        (coordSubspace ({i} : Finset (Fin n))).isClosed_of_finiteDimensional.measurableSet).mpr ?_
      filter_upwards with t
      refine mem_coordSubspace_of_eq_zero fun j hj => ?_
      have hji : j ≠ i := by simpa using hj
      simp [PiLp.single_apply, hji]
    obtain ⟨Q, hCoup, _, hInner, hKL⟩ :=
      theorem_1_subspace_coupling (μs i) hSq (hCentered i) hSub hr0 hr1 hT1
    exact ⟨Q, hCoup, hInner, by simpa using hKL⟩
  exact ⟨μs, hProb, hCentered, hFourth, hSumLaw, hSigmaLe, hCoupling⟩

/-- **Theorem 4(a) (Sublinear-KL Barrier — Exact Form):**
Eliminates `GaussianCoordinateDecomp`, requiring only `G.gamma = stdGaussianEuc n`
and `Theorem1CitedInputs`. -/
theorem theorem_4a_sublinear_kl_barrier_from_l2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (σ : ∀ n, Measure (Euc n))
    (G : ∀ n, 2 ≤ n → GaussianRadialModel n)
    (hSigma : ∀ n (hn : 2 ≤ n), (G n hn).sigma = σ n)
    (hGamma : ∀ n (hn : 2 ≤ n), (G n hn).gamma = stdGaussianEuc n)
    (P : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (P n)]
    (hUnit : ∀ n, 2 ≤ n → ∀ᵐ x ∂(P n), ‖x‖ = 1)
    (hKL_fin : ∀ᶠ n in atTop, klDiv (P n) (σ n) ≠ ⊤)
    (hKL_sub : Tendsto (fun n : ℕ => (klDiv (P n) (σ n)).toReal / (n : ℝ)) atTop (𝓝 0))
    (hT1 : Theorem1CitedInputs) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, conflictRate n s (P n) ≤ gaussianRate s + η := by
  let D : ∀ n (hn : 2 ≤ n), GaussianCoordinateDecomp n (G n hn).gamma :=
    fun n hn => (hGamma n hn).symm ▸ gaussianCoordinateDecomp_stdGaussian (by omega) hT1
  exact theorem_4a_sublinear_kl_barrier hs0 hs1 σ G hSigma D P hUnit hKL_fin hKL_sub

private theorem cube_root_sum_majorizes {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y ≤ (x ^ ((1 : ℝ) / 3) + y ^ ((1 : ℝ) / 3)) ^ 3 := by
  have hc (z : ℝ) (hz : 0 ≤ z) : (z ^ ((1 : ℝ) / 3)) ^ 3 = z := by
    rw [← Real.rpow_mul_natCast hz, show (1 : ℝ) / 3 * (↑(3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have cross : 0 ≤ x ^ ((1 : ℝ) / 3) * y ^ ((1 : ℝ) / 3) *
      (x ^ ((1 : ℝ) / 3) + y ^ ((1 : ℝ) / 3)) := by positivity
  linarith only [hc x hx, hc y hy, cross]

private theorem cube_root_le_of_le_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ y ^ 3) : x ^ ((1 : ℝ) / 3) ≤ y := by
  have hr := Real.rpow_le_rpow hx h (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hy,
    show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hr

/-- Explicit rate in the small-excess regime. The cutoff holds eventually if KL/n → 0. -/
theorem theorem_4a_finite_excess_from_l2 {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (G : GaussianRadialModel n) (hGamma : G.gamma = stdGaussianEuc n)
    (P : Measure (Euc n)) [IsProbabilityMeasure P]
    (hPunit : ∀ᵐ x ∂P, ‖x‖ = 1)
    (hKL_fin : klDiv P G.sigma ≠ ⊤)
    (hT1 : Theorem1CitedInputs) :
    let δ := (klDiv P G.sigma).toReal / (n : ℝ)
    let u := (1 / (n : ℝ)) ^ ((1 : ℝ) / 3) + δ ^ ((1 : ℝ) / 3)
    6 * u ≤ (1 - s) / 8 →
      conflictRate n s P ≤ gaussianRate s +
        (6 * (2 * gaussianRate s + 8 * rateLipConst s) + 2 * Real.log 2) * u := by
  intro δ u hcut
  let D : GaussianCoordinateDecomp n G.gamma :=
    hGamma.symm ▸ gaussianCoordinateDecomp_stdGaussian (by omega) hT1
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hδ0 : 0 ≤ δ := div_nonneg ENNReal.toReal_nonneg hn'.le
  have hw2_raw := theorem_4a_radial_w2_bound hn G P hPunit hKL_fin
  have hsq_le : (Real.sqrt (2 / (n : ℝ)) + Real.sqrt (2 * δ)) ^ 2 ≤ 4 / (n : ℝ) + 4 * δ := by
    have h1 := sq_nonneg (Real.sqrt (2 / (n : ℝ)) - Real.sqrt (2 * δ))
    have h2 : Real.sqrt (2 / (n : ℝ)) ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (2 * δ) ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
    have h4 : (4 : ℝ) / (n : ℝ) = 2 * (2 / (n : ℝ)) := by ring
    nlinarith
  have hw2 : HasW2SqLe P ((Measure.pi D.μs).map (fun u : Fin n → Euc n => (0 : Euc n) + ∑ i, u i))
      (4 / (n : ℝ) + 4 * δ) := by
    rw [D.hSumLaw]
    exact hasW2SqLe_mono hw2_raw hsq_le
  have hσ_nonneg : 0 ≤ summandSigmaSq (0 : Euc n) D.μs := by
    unfold summandSigmaSq
    have ha : 0 ≤ ∑ i : Fin n, covQuad (D.μs i) (0 : Euc n) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hb : 0 ≤ ∑ i : Fin n, ∫ x : Euc n, ‖x‖ ^ 4 ∂(D.μs i) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    have hc : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        covCrossTrace (D.μs i) (D.μs j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    linarith
  have := D.hProb
  have hx : 0 < 1 / (n : ℝ) := by positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hc : 1 / (n : ℝ) + δ ≤ u ^ 3 := cube_root_sum_majorizes hx.le hδ0
  have h6 : 6 / (n : ℝ) ≤ (2 * u) ^ 3 := by
    rw [show (6 : ℝ) / n = 6 * (1 / (n : ℝ)) by ring]
    linarith only [hc, hδ0, hx]
  have h48 : 12 * (4 / (n : ℝ) + 4 * δ) ≤ (4 * u) ^ 3 := by
    rw [show (4 : ℝ) / n = 4 * (1 / (n : ℝ)) by ring]
    linarith only [hc, hδ0, hx]
  have hΔ : (summandSigmaSq (0 : Euc n) D.μs) ^ ((1 : ℝ) / 3) +
      (12 * (4 / (n : ℝ) + 4 * δ)) ^ ((1 : ℝ) / 3) ≤ 6 * u := by
    have ha := cube_root_le_of_le_cube hσ_nonneg (by positivity) (D.hSigmaLe.trans h6)
    have hb := cube_root_le_of_le_cube (by positivity) (by positivity) h48
    linarith only [ha, hb]
  have hrate := rate_bound_of_w2_summands hn0 hs0 hs1 (by positivity) P hPunit
    (0 : Euc n) D.μs (fun _ => 1) D.hCentered D.hFourth hw2
    (fun r hr0 hr1 i => by simpa using D.hCoupling r hr0 hr1 i) (hΔ.trans hcut)
  have hsum1 : (((∑ _i : Fin n, (1 : ℕ) : ℕ) : ℝ) / (n : ℝ)) = 1 := by
    simp [div_self hn'.ne']
  rw [hsum1, one_mul, one_mul] at hrate
  have hC_pos : 0 < 2 * gaussianRate s + 8 * rateLipConst s := by
    have hIs : 0 < gaussianRate s := by
      dsimp [gaussianRate]
      have ha : 0 < 1 - s ^ 2 := by nlinarith
      have hb : 1 - s ^ 2 < 1 := by nlinarith
      nlinarith [Real.log_neg ha hb]
    have hLs : 0 < rateLipConst s := by
      dsimp [rateLipConst]
      have : 0 < 1 - s := sub_pos.mpr hs1
      have : 0 < 3 + s := by linarith
      positivity
    linarith
  have hx1 : 1 / (n : ℝ) ≤ 1 := (div_le_iff₀ hn').mpr (by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hxu : 1 / (n : ℝ) ≤ u := by
    have ht := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (1 : ℝ) / 3 ≤ 1)
    rw [Real.rpow_one] at ht
    exact ht.trans (le_add_of_nonneg_right (by positivity : 0 ≤ δ ^ ((1 : ℝ) / 3)))
  have hlog := mul_le_mul_of_nonneg_left hxu (show 0 ≤ 2 * Real.log 2 by positivity)
  rw [show 2 * Real.log 2 / (n : ℝ) = 2 * Real.log 2 * (1 / (n : ℝ)) by ring] at hrate
  linarith only [hrate, hlog, mul_le_mul_of_nonneg_left hΔ hC_pos.le]

/-- **Theorem 4(a) (Linear-KL Converse — Extended-Real Exact Form):**
Eliminates both `GaussianCoordinateDecomp` and the finite-KL hypothesis `hKL_fin`,
stating `ENNReal.ofReal ((c₀(s, γ) / 48) * n - 9 / 8) ≤ klDiv P G.sigma` unconditionally. -/
theorem theorem_4a_kl_converse_ennreal {n : ℕ} (hn : 2 ≤ n)
    {s γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hγ : 0 < γ)
    (hnγ : 4 * Real.log 2 / γ ≤ (n : ℝ))
    (G : GaussianRadialModel n)
    (hGamma : G.gamma = stdGaussianEuc n)
    (P : Measure (Euc n)) [IsProbabilityMeasure P]
    (hPunit : ∀ᵐ x ∂P, ‖x‖ = 1)
    (hRate : gaussianRate s + γ ≤ conflictRate n s P)
    (hT1 : Theorem1CitedInputs) :
    ENNReal.ofReal ((dichotomyConst s γ / 48) * (n : ℝ) - 9 / 8) ≤ klDiv P G.sigma := by
  by_cases hfin : klDiv P G.sigma = ⊤
  · rw [hfin]; exact le_top
  · have hD : GaussianCoordinateDecomp n G.gamma :=
      hGamma.symm ▸ gaussianCoordinateDecomp_stdGaussian (by omega) hT1
    have hreal := theorem_4a_kl_converse hn hs0 hs1 hγ hnγ G hD P hPunit hfin hRate
    calc ENNReal.ofReal ((dichotomyConst s γ / 48) * (n : ℝ) - 9 / 8)
        ≤ ENNReal.ofReal (klDiv P G.sigma).toReal := ENNReal.ofReal_le_ofReal hreal
      _ = klDiv P G.sigma := ENNReal.ofReal_toReal hfin

/-! ### 3. Theorem 4(b): General Talagrand `T_2(C/n)` Perturbation Barrier -/

/-- **Theorem 4(b) (General Talagrand $T_2(C/n)$ Perturbation Barrier — Exact Form):**
Eliminates the per-summand `hCoupling` input by deriving rank-sensitive couplings directly
from `Theorem1CitedInputs` and subspace ranks `d n i` (`D_n ≤ n + o(n)`). -/
theorem theorem_4b_t2_perturbation_barrier_from_l2 {s C : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hC : 0 < C)
    (k : ℕ → ℕ) (m : ∀ n, Euc n)
    (μs : ∀ n, Fin (k n) → Measure (Euc n)) [∀ n i, IsProbabilityMeasure (μs n i)]
    (d : ∀ n, Fin (k n) → ℕ)
    (hCentered : ∀ n i, (∫ x, x ∂(μs n i)) = 0)
    (hFourth : ∀ n i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs n i))
    (hSub : ∀ n i, ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ d n i ∧ ∀ᵐ x ∂(μs n i), x ∈ W)
    (hRank : ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ((∑ i : Fin (k n), d n i : ℕ) : ℝ) / (n : ℝ) ≤ 1 + δ)
    (hSigma : Tendsto (fun n : ℕ => summandSigmaSq (m n) (μs n)) atTop (𝓝 0))
    (hNormMean : Tendsto (fun n : ℕ =>
      ∫ z : Euc n, ‖z‖ ^ 2 ∂((Measure.pi (μs n)).map (fun u : Fin (k n) → Euc n => m n + ∑ i, u i)))
      atTop (𝓝 1))
    (hT2 : ∀ n, 1 ≤ n →
      SatisfiesT2 ((Measure.pi (μs n)).map (fun u : Fin (k n) → Euc n => m n + ∑ i, u i)) (C / (n : ℝ)))
    (Ptilde : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (Ptilde n)]
    (hKL_fin : ∀ᶠ n in atTop,
      klDiv (Ptilde n) ((Measure.pi (μs n)).map (fun u : Fin (k n) → Euc n => m n + ∑ i, u i)) ≠ ⊤)
    (hKL_sub : Tendsto (fun n : ℕ =>
      (klDiv (Ptilde n) ((Measure.pi (μs n)).map (fun u : Fin (k n) → Euc n => m n + ∑ i, u i))).toReal /
        (n : ℝ)) atTop (𝓝 0))
    (e : ∀ n, Euc n) (he : ∀ n, 1 ≤ n → ‖e n‖ = 1)
    (hT1 : Theorem1CitedInputs) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      conflictRate n s ((Ptilde n).map (radialNormalize (e n))) ≤ gaussianRate s + η := by
  refine theorem_4b_t2_perturbation_barrier hs0 hs1 hC k m μs d hCentered hFourth ?_
    hRank hSigma hNormMean hT2 Ptilde hKL_fin hKL_sub e he
  intro n r hr0 hr1 i
  have hSq : Integrable (fun x : Euc n => ‖x‖ ^ 2) (μs n i) := by
    refine Integrable.mono' ((hFourth n i).add (integrable_const (1 : ℝ)))
      (continuous_norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
  obtain ⟨Q, hCoup, _, hInner, hKL⟩ :=
    theorem_1_subspace_coupling (μs n i) hSq (hCentered n i) (hSub n i) hr0 hr1 hT1
  exact ⟨Q, hCoup, hInner, hKL⟩

open Lean in
run_cmd do
  for name in #[``empCoordCouplingProp_of_theorem1, ``signedEmpCoordCouplingProp_of_theorem1,
      ``theorem_3a_unconditional_perm_orbit_barrier_from_l2,
      ``theorem_3a_signed_perm_orbit_barrier_from_l2,
      ``theorem_3b_perm_orbit_mixture_barrier,
      ``integral_pow_four_gaussianReal,
      ``theorem_4a_sublinear_kl_barrier_from_l2,
      ``theorem_4a_finite_excess_from_l2,
      ``theorem_4a_kl_converse_ennreal,
      ``theorem_4b_t2_perturbation_barrier_from_l2] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
