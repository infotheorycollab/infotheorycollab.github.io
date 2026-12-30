import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.Defs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic

/-!
# Gaussian Probability Tools

Reusable Gaussian lemmas on `gaussianReal 0 1` and its finite product `stdGaussPi ι`:
- Standard moments (`E[g] = 0`, `E[g²] = 1`, `E[g³] = 0`), MGF (`E[e^{tg}] = e^{t²/2}`),
  and centered chi-square MGF bound (`E[e^{u(g² - 1)}] ≤ e^{2u²}` for `|u| ≤ 1/4`).
- Orthogonal invariance of `stdGaussPi ι` under `LinearIsometryEquiv` on `EuclideanSpace ℝ ι`.
- Independence and marginal laws of orthogonal linear functionals of `stdGaussPi ι`.
- Exact 2D Gaussian radial tail `P((g₁² + g₂²)/2 > u) = exp(-u)`.
- 1D Gaussian integration by parts (Stein's lemma).
- Log-sum-exp maximal expectation bound from MGFs.
-/

noncomputable section

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Product Standard Gaussian Measure -/

/-- Product of i.i.d. standard real Gaussians `N(0, 1)` on `ι → ℝ`. -/
def stdGaussPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGaussPi ι) := by
  unfold stdGaussPi
  infer_instance

/-! ### 2. 1D Standard Gaussian Moments and MGFs -/

lemma integral_id_stdGauss : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by
  simpa using integral_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))

lemma integral_sq_stdGauss : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 := by
    simpa using variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_stdGauss] at hvar
  simpa using hvar

lemma measurePreserving_neg_stdGauss :
    MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
  have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  simp only [neg_zero] at h
  exact ⟨measurable_neg, h⟩

lemma integral_cube_stdGauss : ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1) = 0 := by
  have h := measurePreserving_neg_stdGauss.integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => x ^ 3)
  have hneg : (∫ x : ℝ, (-x) ^ 3 ∂(gaussianReal 0 1)) = -(∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1)) := by
    rw [← integral_neg]
    congr 1; ext x; ring
  rw [hneg] at h
  linarith

lemma mgf_stdGauss (t : ℝ) :
    ∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h := congr_fun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) t
  simpa [mgf, zero_mul, zero_add, one_mul] using h

/-- Elementary log-inequality for the centered chi-square MGF:
`exp(-u) / √(1 - 2u) ≤ exp(2 u²)` for `|u| ≤ 1/4`. -/
lemma chiSq_mgf_bound {u : ℝ} (hu : |u| ≤ 1 / 4) :
    Real.exp (-u) / Real.sqrt (1 - 2 * u) ≤ Real.exp (2 * u ^ 2) := by
  have hu_le : u ≤ 1 / 4 := (abs_le.mp hu).2
  have hu_ge : -(1 / 4 : ℝ) ≤ u := (abs_le.mp hu).1
  have h12u : 0 < 1 - 2 * u := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * u) := Real.sqrt_pos.mpr h12u
  rw [div_le_iff₀ hsqrt_pos]
  let g : ℝ → ℝ := fun x => 2 * x ^ 2 + x + (1 / 2) * Real.log (1 - 2 * x)
  have hg_deriv : ∀ x ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      HasDerivAt g (2 * x * (1 - 4 * x) / (1 - 2 * x)) x := by
    intro x hx
    have hpos : 0 < 1 - 2 * x := by linarith [hx.2]
    have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2 + x) (4 * x + 1) x := by
      have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact ((hpow.const_mul 2).add (hasDerivAt_id x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ => (1 / 2) * Real.log (1 - 2 * x))
        ((1 / 2) * ((-2) / (1 - 2 * x))) x :=
      (h2.log hpos.ne').const_mul (1 / 2)
    exact (h1.add h3).congr_deriv (by
      have hne : 1 - 2 * x ≠ 0 := hpos.ne'
      rw [eq_div_iff hne]
      calc (4 * x + 1 + 1 / 2 * (-2 / (1 - 2 * x))) * (1 - 2 * x)
          = (4 * x + 1) * (1 - 2 * x) - 1 / (1 - 2 * x) * (1 - 2 * x) := by ring
        _ = (4 * x + 1) * (1 - 2 * x) - 1 := by rw [one_div_mul_cancel hne]
        _ = 2 * x * (1 - 4 * x) := by ring)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nonneg : 0 ≤ g u := by
    by_cases h0 : 0 ≤ u
    · have hmono : MonotoneOn g (Set.Icc 0 (1 / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4)) ?_ ?_ ?_
        · intro x hx
          exact (hg_deriv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hg_deriv x ⟨by linarith [hx.1], le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hg_deriv x ⟨by linarith [hx.1], le_of_lt hx.2⟩).deriv]
          have hpos : 0 < 1 - 2 * x := by linarith [hx.2]
          have hnum : 0 ≤ 2 * x * (1 - 4 * x) :=
            mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
          exact div_nonneg hnum hpos.le
      rw [← hg0]
      exact hmono ⟨le_refl 0, by norm_num⟩ ⟨h0, hu_le⟩ h0
    · push_neg at h0
      have hanti : AntitoneOn g (Set.Icc (-(1 / 4 : ℝ)) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 4 : ℝ)) 0) ?_ ?_ ?_
        · intro x hx
          exact (hg_deriv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hg_deriv x ⟨le_of_lt hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hg_deriv x ⟨le_of_lt hx.1, by linarith [hx.2]⟩).deriv]
          have hpos : 0 < 1 - 2 * x := by linarith [hx.2]
          have hnum : 2 * x * (1 - 4 * x) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith [hx.2])
          exact div_nonpos_of_nonpos_of_nonneg hnum hpos.le
      rw [← hg0]
      exact hanti ⟨hu_ge, h0.le⟩ ⟨by norm_num, le_refl 0⟩ h0.le
  have hexp : Real.exp (-u) ≤ Real.exp (2 * u ^ 2 + (1 / 2) * Real.log (1 - 2 * u)) := by
    apply Real.exp_le_exp.mpr
    dsimp [g] at hg_nonneg
    linarith
  have hrhs : Real.exp (2 * u ^ 2 + (1 / 2) * Real.log (1 - 2 * u)) =
      Real.exp (2 * u ^ 2) * Real.sqrt (1 - 2 * u) := by
    rw [Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h12u]
    congr 2; ring
  rwa [hrhs] at hexp

/-- Exact MGF of `g² - 1` for `g ~ N(0, 1)` when `u < 1/2`. -/
lemma integral_exp_chiSq_sub_one {u : ℝ} (hu : u < 1 / 2) :
    ∫ x : ℝ, Real.exp (u * (x ^ 2 - 1)) ∂(gaussianReal 0 1) =
      Real.exp (-u) / Real.sqrt (1 - 2 * u) := by
  have h12u : 0 < 1 - 2 * u := by linarith
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
    Real.sqrt_one, inv_one]
  have hrew : ∀ x : ℝ,
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (u * (x ^ 2 - 1)) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u)) *
          Real.exp (-((1 - 2 * u) / 2) * x ^ 2) := by
    intro x
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_gaussian ((1 - 2 * u) / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / ((1 - 2 * u) / 2)) =
      Real.sqrt (2 * Real.pi) / Real.sqrt (1 - 2 * u) := by
    rw [div_div_eq_mul_div, mul_comm Real.pi 2, Real.sqrt_div (by positivity)]
  rw [hsqrt]
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [h2pi_ne]

/-! ### 3. Density and Orthogonal Invariance of `stdGaussPi` -/

/-- Density of `stdGaussPi ι` with respect to Lebesgue measure `volume` on `ι → ℝ`. -/
lemma stdGaussPi_eq_withDensity (ι : Type*) [Fintype ι] :
    stdGaussPi ι =
      volume.withDensity (fun x : ι → ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
          Real.exp (-(∑ i : ι, (x i) ^ 2) / 2))) := by
  unfold stdGaussPi
  refine Measure.pi_eq (μ := fun _ : ι => gaussianReal (0 : ℝ) 1) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  let g : ι → ℝ → ℝ := fun i x => Set.indicator (s i) (gaussianPDFReal 0 1) x
  have hg_nonneg : ∀ i x, 0 ≤ g i x := fun i x =>
    Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) x
  have hg_int : ∀ i, Integrable (g i) volume := fun i =>
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hprod_ind : ∀ x : ι → ℝ,
      Set.indicator (Set.univ.pi s)
        (fun x : ι → ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
          Real.exp (-(∑ i : ι, (x i) ^ 2) / 2))) x =
      ENNReal.ofReal (∏ i : ι, g i (x i)) := by
    intro x
    have hpdf : ∀ i : ι, gaussianPDFReal 0 1 (x i) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x i) ^ 2 / 2) := by
      intro i
      rw [gaussianPDFReal_def]
      dsimp only
      simp only [NNReal.coe_one, mul_one, sub_zero]
    by_cases hx : x ∈ Set.univ.pi s
    · simp only [Set.indicator_of_mem hx]
      congr 1
      have hgi : ∀ i : ι, g i (x i) = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x i) ^ 2 / 2) := by
        intro i
        simp only [g, Set.indicator_of_mem (hx i trivial), hpdf i]
      simp_rw [hgi]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    · simp only [Set.indicator_of_notMem hx]
      have hex : ∃ i : ι, x i ∉ s i := by
        by_contra hall
        push Not at hall
        exact hx (fun i _ => hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : ∏ i : ι, g i (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [h0, ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hprod_ind]
  have hvol : (volume : Measure (ι → ℝ)) = Measure.pi fun _ : ι => (volume : Measure ℝ) := rfl
  rw [hvol, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hg_int)
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hg_nonneg i (x i))]
  rw [integral_fintype_prod_eq_prod g]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hg_nonneg i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  have hgi_eq : ∀ x : ℝ, Set.indicator (s i) (gaussianPDF 0 1) x = ENNReal.ofReal (g i x) := by
    intro x
    by_cases h : x ∈ s i
    · simp [g, Set.indicator_of_mem h, gaussianPDF]
    · simp [g, Set.indicator_of_notMem h]
  simp_rw [hgi_eq]
  exact ofReal_integral_eq_lintegral_ofReal (hg_int i) (Eventually.of_forall (hg_nonneg i))

/-- Every linear isometry equivalence of `EuclideanSpace ℝ ι` preserves `stdGaussPi ι`. -/
lemma measurePreserving_stdGaussPi_of_linearIsometryEquiv {ι : Type*} [Fintype ι]
    (Q : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    MeasurePreserving (fun x : ι → ℝ => (Q (WithLp.toLp 2 x)).ofLp)
      (stdGaussPi ι) (stdGaussPi ι) := by
  let T : (ι → ℝ) → (ι → ℝ) := fun x => (Q (WithLp.toLp 2 x)).ofLp
  have hT_vol : MeasurePreserving T volume volume := by
    have h1 := PiLp.volume_preserving_toLp ι
    have h2 := Q.measurePreserving
    have h3 := PiLp.volume_preserving_ofLp ι
    exact (h3.comp h2).comp h1
  have hT_norm : ∀ x : ι → ℝ, ∑ i : ι, (T x i) ^ 2 = ∑ i : ι, (x i) ^ 2 := by
    intro x
    have hsq := congr_arg (fun r : ℝ => r ^ 2) (Q.norm_map (WithLp.toLp 2 x))
    simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_eq_abs, sq_abs] at hsq
    exact hsq
  let dens : (ι → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
      Real.exp (-(∑ i : ι, (x i) ^ 2) / 2))
  have hdens_inv : ∀ x, dens (T x) = dens x := by
    intro x
    simp only [dens, hT_norm x]
  let e : (ι → ℝ) ≃ₜ (ι → ℝ) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toHomeomorph.trans
      Q.toHomeomorph).trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toHomeomorph
  have he_eq : (e : (ι → ℝ) → (ι → ℝ)) = T := rfl
  rw [stdGaussPi_eq_withDensity]
  refine ⟨hT_vol.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hT_vol.measurable hs, withDensity_apply _ (hT_vol.measurable hs),
    withDensity_apply _ hs]
  have hcomp := hT_vol.setLIntegral_comp_preimage_emb (f := dens) (s := s)
    (he_eq ▸ e.measurableEmbedding)
  simpa only [hdens_inv] using hcomp

/-! ### 4. Orthogonal Linear Functionals of `stdGaussPi` -/

/-- Orthogonal linear functionals of `stdGaussPi ι`: for any orthonormal basis `b` of
`EuclideanSpace ℝ ι`, the inner-product projections `x ↦ ⟪b j, toLp 2 x⟫` are i.i.d. `N(0, 1)`. -/
lemma measurePreserving_orthonormalBasis_stdGaussPi {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) :
    MeasurePreserving (fun x : ι → ℝ => fun k : κ => inner ℝ (b k) (WithLp.toLp 2 x))
      (stdGaussPi ι) (stdGaussPi κ) := by
  -- Transport via the linear isometry equivalence `b.repr`
  have hcard : Fintype.card κ = Fintype.card ι := by
    have h1 := Module.finrank_eq_card_basis b.toBasis
    rw [finrank_euclideanSpace] at h1
    exact h1.symm
  let e : κ ≃ ι := Fintype.equivOfCardEq hcard
  let Q : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    b.repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
  have hQ := measurePreserving_stdGaussPi_of_linearIsometryEquiv Q
  have hperm : MeasurePreserving (fun y : ι → ℝ => fun k : κ => y (e k))
      (stdGaussPi ι) (stdGaussPi κ) := by
    unfold stdGaussPi
    convert MeasureTheory.measurePreserving_piCongrLeft (fun _ : κ => gaussianReal 0 1) e.symm
      using 1
    ext y k
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  have hcomp := hperm.comp hQ
  convert hcomp using 1
  ext x k
  simp [Q, e, LinearIsometryEquiv.piLpCongrLeft_apply, OrthonormalBasis.repr_apply_apply]

/-- A linear functional `x ↦ ∑ i, a i * x i` under `stdGaussPi ι` has law `N(0, ∑ i, (a i)²)`. -/
lemma map_linearFunctional_stdGaussPi {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Measure.map (fun x : ι → ℝ => ∑ i : ι, a i * x i) (stdGaussPi ι) =
      gaussianReal 0 ⟨∑ i : ι, (a i) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i : ι, (a i) ^ 2 := by
    simp [v, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  by_cases hv : v = 0
  · have ha0 : ∀ i, a i = 0 := fun i => congr_fun (congr_arg WithLp.ofLp hv) i
    simp only [ha0, zero_mul, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    change Measure.map (fun _ : ι → ℝ => (0 : ℝ)) (stdGaussPi ι) = gaussianReal 0 0
    rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    let s : Finset (EuclideanSpace ℝ ι) := {u}
    have hortho : Orthonormal ℝ ((↑) : s → EuclideanSpace ℝ ι) := by
      rw [orthonormal_iff_ite]
      intro x y
      have hx : (x : EuclideanSpace ℝ ι) = u := Finset.mem_singleton.mp x.2
      have hy : (y : EuclideanSpace ℝ ι) = u := Finset.mem_singleton.mp y.2
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      subst hxy
      simp [hx, real_inner_self_eq_norm_sq, hu_norm]
    obtain ⟨U, b, hsU, hb⟩ := hortho.exists_orthonormalBasis_extension
    have huU : u ∈ U := hsU (Finset.mem_singleton_self u)
    let k0 : U := ⟨u, huU⟩
    have hbk0 : b k0 = u := congr_fun hb k0
    have hmp := measurePreserving_orthonormalBasis_stdGaussPi b
    have heval := measurePreserving_eval (fun _ : U => gaussianReal (0 : ℝ) 1) k0
    have hproj : Measure.map (fun x : ι → ℝ => inner ℝ u (WithLp.toLp 2 x)) (stdGaussPi ι) =
        gaussianReal 0 1 := by
      have hcomp := (heval.comp hmp).map_eq
      simpa [stdGaussPi, Function.comp_def, hbk0] using hcomp
    have hfun : (fun x : ι → ℝ => ∑ i : ι, a i * x i) =
        (fun r : ℝ => ‖v‖ * r) ∘ (fun x : ι → ℝ => inner ℝ u (WithLp.toLp 2 x)) := by
      ext x
      simp only [Function.comp_apply, u, inner_smul_left, RCLike.conj_to_real]
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hfun, ← Measure.map_map (measurable_const_mul ‖v‖)
      (continuous_const.inner (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))).measurable,
      hproj, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    ext
    simp [hnorm_sq]
    rfl

/-- Mutually orthogonal linear functionals of `stdGaussPi ι` are mutually independent. -/
lemma iIndepFun_orthogonal_linearFunctionals_stdGaussPi {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ]
    (a : κ → ι → ℝ) (horth : Pairwise fun j k => ∑ i : ι, a j i * a k i = 0) :
    iIndepFun (fun k (x : ι → ℝ) => ∑ i : ι, a k i * x i) (stdGaussPi ι) := by
  classical
  let v : κ → EuclideanSpace ℝ ι := fun k => WithLp.toLp 2 (a k)
  let nz : Set κ := {k | v k ≠ 0}
  have hinner_v : ∀ j k, inner ℝ (v j) (v k) = ∑ i : ι, a j i * a k i := by
    intro j k
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  let u : κ → EuclideanSpace ℝ ι := fun k => ‖v k‖⁻¹ • v k
  have hu_orth : ∀ j k, j ≠ k → v j ≠ 0 → v k ≠ 0 → inner ℝ (u j) (u k) = 0 := by
    intro j k hjk _ _
    simp [u, inner_smul_left, inner_smul_right, hinner_v j k, horth hjk]
  have hu_norm : ∀ k, v k ≠ 0 → ‖u k‖ = 1 := by
    intro k hk
    simp [u, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hk).ne']
  have hu_inj : Set.InjOn u nz := by
    intro j hj k hk heq
    by_contra hne
    have h0 := hu_orth j k hne hj hk
    rw [heq, real_inner_self_eq_norm_sq, hu_norm k hk] at h0
    norm_num at h0
  have hfin_nz : nz.Finite := Set.toFinite nz
  let s : Finset (EuclideanSpace ℝ ι) := hfin_nz.toFinset.image u
  have hortho_s : Orthonormal ℝ ((↑) : s → EuclideanSpace ℝ ι) := by
    rw [orthonormal_iff_ite]
    intro x y
    obtain ⟨j, hj, hxj⟩ := Finset.mem_image.mp x.2
    obtain ⟨k, hk, hyk⟩ := Finset.mem_image.mp y.2
    have hj' : v j ≠ 0 := hfin_nz.mem_toFinset.mp hj
    have hk' : v k ≠ 0 := hfin_nz.mem_toFinset.mp hk
    by_cases hxy : x = y
    · subst hxy
      simp [← hxj, real_inner_self_eq_norm_sq, hu_norm j hj']
    · have hjk : j ≠ k := by
        intro heq; apply hxy; exact Subtype.ext (by rw [← hxj, ← hyk, heq])
      simp [hxy, ← hxj, ← hyk, hu_orth j k hjk hj' hk']
  obtain ⟨U, b, hsU, hb⟩ := hortho_s.exists_orthonormalBasis_extension
  have hmp := measurePreserving_orthonormalBasis_stdGaussPi b
  have hpi_ind : iIndepFun (fun m : U => fun y : U → ℝ => y m) (stdGaussPi U) :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hproj_ind : iIndepFun (fun m : U => fun x : ι → ℝ => inner ℝ (b m) (WithLp.toLp 2 x))
      (stdGaussPi ι) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi_ind ⊢
    intro S sets hsets
    have hsets_m : ∀ m ∈ S, MeasurableSet ((fun y : U → ℝ => y m) ⁻¹' sets m) :=
      fun m hm => (measurable_pi_apply m) (hsets m hm)
    have hInter_meas : MeasurableSet (⋂ m ∈ S, (fun y : U → ℝ => y m) ⁻¹' sets m) :=
      Finset.measurableSet_biInter S hsets_m
    have hInter : (⋂ m ∈ S, (fun x : ι → ℝ => inner ℝ (b m) (WithLp.toLp 2 x)) ⁻¹' sets m) =
        (fun x : ι → ℝ => fun k : U => inner ℝ (b k) (WithLp.toLp 2 x)) ⁻¹'
          (⋂ m ∈ S, (fun y : U → ℝ => y m) ⁻¹' sets m) := by
      ext x; simp
    rw [hInter, hmp.measure_preimage hInter_meas.nullMeasurableSet,
      hpi_ind S (sets := sets) hsets]
    refine Finset.prod_congr rfl fun m hm => ?_
    exact (hmp.measure_preimage (hsets_m m hm).nullMeasurableSet).symm
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hproj_ind ⊢
  intro S sets hsets
  let S_nz := S.filter (fun k => v k ≠ 0)
  let S_z := S.filter (fun k => v k = 0)
  have hzero_eq : ∀ k, v k = 0 → (fun x : ι → ℝ => ∑ i : ι, a k i * x i) = fun _ => 0 := by
    intro k hk; ext x
    have ha0 : ∀ i, a k i = 0 := fun i => congr_fun (congr_arg WithLp.ofLp hk) i
    simp [ha0]
  by_cases h0_empty : ∃ k ∈ S_z, (0 : ℝ) ∉ sets k
  · obtain ⟨k₀, hk₀, hnot0⟩ := h0_empty
    have hk₀S : k₀ ∈ S := (Finset.mem_filter.mp hk₀).1
    have hk₀v : v k₀ = 0 := (Finset.mem_filter.mp hk₀).2
    have hpre0 : (fun x : ι → ℝ => ∑ i : ι, a k₀ i * x i) ⁻¹' sets k₀ = ∅ := by
      ext x; simp [hzero_eq k₀ hk₀v, hnot0]
    have hlhs : (⋂ k ∈ S, (fun x : ι → ℝ => ∑ i : ι, a k i * x i) ⁻¹' sets k) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨k₀, hk₀S, by rw [hpre0]; simp⟩
    rw [hlhs, measure_empty]
    symm
    exact Finset.prod_eq_zero hk₀S (by rw [hpre0, measure_empty])
  · push Not at h0_empty
    have hpre_univ : ∀ k ∈ S_z, (fun x : ι → ℝ => ∑ i : ι, a k i * x i) ⁻¹' sets k = Set.univ := by
      intro k hk
      ext x; simp [hzero_eq k (Finset.mem_filter.mp hk).2, h0_empty k hk]
    have hlhs_eq : (⋂ k ∈ S, (fun x : ι → ℝ => ∑ i : ι, a k i * x i) ⁻¹' sets k) =
        ⋂ k ∈ S_nz, (fun x : ι → ℝ => ∑ i : ι, a k i * x i) ⁻¹' sets k := by
      ext x; simp only [Set.mem_iInter, S_nz, Finset.mem_filter]
      constructor
      · intro h k hk; exact h k hk.1
      · intro h k hk
        by_cases hv : v k = 0
        · have hk' : k ∈ S_z := Finset.mem_filter.mpr ⟨hk, hv⟩
          rw [hpre_univ k hk']; trivial
        · exact h k ⟨hk, hv⟩
    have hrhs_eq : ∏ k ∈ S, (stdGaussPi ι) ((fun x : ι → ℝ => ∑ i : ι, a k i * x i) ⁻¹' sets k) =
        ∏ k ∈ S_nz, (stdGaussPi ι) ((fun x : ι → ℝ => ∑ i : ι, a k i * x i) ⁻¹' sets k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun k => v k ≠ 0)]
      have h1 : ∏ k ∈ S.filter (fun k => ¬ v k ≠ 0),
          (stdGaussPi ι) ((fun x : ι → ℝ => ∑ i : ι, a k i * x i) ⁻¹' sets k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hk' : k ∈ S_z := by
          simp only [Finset.mem_filter, not_not] at hk
          exact Finset.mem_filter.mpr hk
        rw [hpre_univ k hk', measure_univ]
      rw [h1, mul_one]
    rw [hlhs_eq, hrhs_eq]
    let toU : {k // k ∈ S_nz} → U := fun k =>
      ⟨u k.1, hsU (Finset.mem_image.mpr ⟨k.1, hfin_nz.mem_toFinset.mpr (Finset.mem_filter.mp k.2).2, rfl⟩)⟩
    have htoU_inj : Function.Injective toU := by
      intro k₁ k₂ heq
      have hu_eq : u k₁.1 = u k₂.1 := congr_arg Subtype.val heq
      exact Subtype.ext (hu_inj (Finset.mem_filter.mp k₁.2).2 (Finset.mem_filter.mp k₂.2).2 hu_eq)
    let T : Finset U := S_nz.attach.image toU
    let setsU : U → Set ℝ := fun m =>
      if hm : ∃ k : {k // k ∈ S_nz}, toU k = m then
        (fun r : ℝ => ‖v hm.choose.1‖ * r) ⁻¹' sets hm.choose.1
      else Set.univ
    have hsetsU_meas : ∀ m ∈ T, MeasurableSet (setsU m) := by
      intro m hm
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
      have hex : ∃ k' : {k // k ∈ S_nz}, toU k' = toU k := ⟨k, rfl⟩
      simp only [setsU, hex, ↓reduceDIte]
      exact (measurable_const_mul _) (hsets hex.choose.1 (Finset.mem_filter.mp hex.choose.2).1)
    have hmatch : ∀ k : {k // k ∈ S_nz},
        (fun x : ι → ℝ => inner ℝ (b (toU k)) (WithLp.toLp 2 x)) ⁻¹' setsU (toU k) =
          (fun x : ι → ℝ => ∑ i : ι, a k.1 i * x i) ⁻¹' sets k.1 := by
      intro k
      have hex : ∃ k' : {k // k ∈ S_nz}, toU k' = toU k := ⟨k, rfl⟩
      have hch : hex.choose = k := htoU_inj hex.choose_spec
      simp only [setsU, hex, ↓reduceDIte, hch]
      ext x
      simp only [Set.mem_preimage]
      have hbk : b (toU k) = u k.1 := congr_fun hb (toU k)
      have hv_pos : 0 < ‖v k.1‖ := norm_pos_iff.mpr (Finset.mem_filter.mp k.2).2
      have hinner : ‖v k.1‖ * inner ℝ (b (toU k)) (WithLp.toLp 2 x) = ∑ i : ι, a k.1 i * x i := by
        rw [hbk]
        simp only [u, inner_smul_left, RCLike.conj_to_real]
        rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
        simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hinner]
    have hInter_eq : (⋂ k ∈ S_nz, (fun x : ι → ℝ => ∑ i : ι, a k i * x i) ⁻¹' sets k) =
        ⋂ m ∈ T, (fun x : ι → ℝ => inner ℝ (b m) (WithLp.toLp 2 x)) ⁻¹' setsU m := by
      ext x
      simp only [Set.mem_iInter, T, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · intro h m ⟨k, hkm⟩
        subst hkm
        rw [hmatch k]
        exact h k.1 k.2
      · intro h k hk
        have := h (toU ⟨k, hk⟩) ⟨⟨k, hk⟩, rfl⟩
        rwa [hmatch ⟨k, hk⟩] at this
    rw [hInter_eq, hproj_ind T (sets := setsU) hsetsU_meas]
    rw [Finset.prod_image (fun k₁ _ k₂ _ heq => htoU_inj heq)]
    have hprod_attach : ∏ k ∈ S_nz.attach,
        (stdGaussPi ι) ((fun x : ι → ℝ => inner ℝ (b (toU k)) (WithLp.toLp 2 x)) ⁻¹' setsU (toU k)) =
        ∏ k ∈ S_nz.attach,
          (stdGaussPi ι) ((fun x : ι → ℝ => ∑ i : ι, a k.1 i * x i) ⁻¹' sets k.1) := by
      refine Finset.prod_congr rfl fun k _ => by rw [hmatch k]
    rw [hprod_attach]
    exact Finset.prod_attach S_nz (fun k => (stdGaussPi ι) ((fun x : ι → ℝ => ∑ i : ι, a k i * x i) ⁻¹' sets k))

/-- Exact 2D Gaussian radial tail: for `g₁, g₂` i.i.d. `N(0, 1)` and `u ≥ 0`,
`P((g₁² + g₂²)/2 > u) = exp(-u)`. -/
lemma prob_two_stdGauss_sq_gt {u : ℝ} (hu : 0 ≤ u) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 2 > u} = Real.exp (-u) := by
  have hprod : (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1) =
      volume.withDensity (fun p : ℝ × ℝ =>
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))) := by
    symm
    refine (Measure.prod_eq (μ := gaussianReal (0 : ℝ) 1) (ν := gaussianReal (0 : ℝ) 1)
      (fun s t hs ht => ?_)).symm
    rw [withDensity_apply _ (hs.prod ht)]
    have hrew : ∀ p : ℝ × ℝ,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) =
          gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 := by
      intro p
      rw [gaussianPDF, gaussianPDF, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      calc (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by
              rw [hsq, ← Real.exp_add]; congr 2; ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2 / 2)) := by ring
    simp_rw [hrew]
    have hrest : (volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t) =
        ((volume : Measure ℝ).restrict s).prod ((volume : Measure ℝ).restrict t) :=
      (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) s t).symm
    rw [hrest, lintegral_prod]
    · simp_rw [lintegral_const_mul _ (measurable_gaussianPDF 0 1)]
      rw [lintegral_mul_const _ (measurable_gaussianPDF 0 1)]
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hs, withDensity_apply _ ht]
    · exact (((measurable_gaussianPDF 0 1).comp measurable_fst).mul
        ((measurable_gaussianPDF 0 1).comp measurable_snd)).aemeasurable
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 2 > u} :=
    measurableSet_lt measurable_const
      ((((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).div_const 2))
  rw [Measure.real, hprod, withDensity_apply _ hmeas_set, ← lintegral_indicator hmeas_set]
  let f : ℝ × ℝ → ℝ≥0∞ :=
    Set.indicator {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 2 > u}
      (fun p => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)))
  have hpol := lintegral_comp_polarCoord_symm f
  have hval : ∫⁻ p : ℝ × ℝ, f p = ENNReal.ofReal (Real.exp (-u)) := by
    rw [← hpol]
    have hsimp : ∀ r θ : ℝ, 0 < r →
        ENNReal.ofReal r * f (polarCoord.symm (r, θ)) =
          Set.indicator (Set.Ioi (Real.sqrt (2 * u)))
            (fun r => ENNReal.ofReal ((2 * Real.pi)⁻¹ * (r * Real.exp (-r ^ 2 / 2)))) r := by
      intro r θ hr
      simp only [f, polarCoord_symm_apply, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Ioi]
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = r ^ 2 := mul_one _
      rw [hsq]
      have hiff : r ^ 2 / 2 > u ↔ Real.sqrt (2 * u) < r := by
        constructor
        · intro h
          rw [Real.sqrt_lt' hr]
          linarith
        · intro h
          have h2 : 2 * u < r ^ 2 := (Real.sqrt_lt' hr).mp h
          linarith
      by_cases h : Real.sqrt (2 * u) < r
      · have h' : r ^ 2 / 2 > u := hiff.mpr h
        simp only [h, h', ↓reduceIte]
        rw [← ENNReal.ofReal_mul hr.le]
        congr 1; ring
      · have h' : ¬ (r ^ 2 / 2 > u) := fun hc => h (hiff.mp hc)
        simp only [h, h', ↓reduceIte, mul_zero]
    have hvol_prod : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
    simp only [smul_eq_mul]
    rw [polarCoord_target, hvol_prod,
      ← Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)), lintegral_prod]
    · have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * f (polarCoord.symm (r, θ)) =
            Set.indicator (Set.Ioi (Real.sqrt (2 * u)))
              (fun r => ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2))) r := by
        intro r hr
        have hcongr : ∀ θ, ENNReal.ofReal r * f (polarCoord.symm (r, θ)) =
            Set.indicator (Set.Ioi (Real.sqrt (2 * u)))
              (fun r => ENNReal.ofReal ((2 * Real.pi)⁻¹ * (r * Real.exp (-r ^ 2 / 2)))) r :=
          fun θ => hsimp r θ hr
        simp_rw [hcongr]
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
        have hlen : ENNReal.ofReal (Real.pi - -Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
          congr 1; ring
        rw [hlen]
        by_cases h : r ∈ Set.Ioi (Real.sqrt (2 * u))
        · simp only [Set.indicator_of_mem h]
          have hnn : 0 ≤ (2 * Real.pi)⁻¹ * (r * Real.exp (-r ^ 2 / 2)) :=
            mul_nonneg (inv_nonneg.mpr (by positivity)) (mul_nonneg (le_of_lt hr) (Real.exp_nonneg _))
          rw [← ENNReal.ofReal_mul hnn]
          congr 1
          have h2pi : (2 * Real.pi) ≠ 0 := by positivity
          field_simp [h2pi]
        · simp only [Set.indicator_of_notMem h, zero_mul]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      rw [setLIntegral_indicator measurableSet_Ioi]
      have hsub : Set.Ioi (Real.sqrt (2 * u)) ∩ Set.Ioi (0 : ℝ) = Set.Ioi (Real.sqrt (2 * u)) := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, and_iff_left_iff_imp]
        intro h; exact lt_of_le_of_lt (Real.sqrt_nonneg _) h
      rw [hsub]
      have hderiv : ∀ r ∈ Set.Ici (Real.sqrt (2 * u)),
          HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (r * Real.exp (-r ^ 2 / 2)) r := by
        intro r _
        have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
          simpa using hasDerivAt_pow 2 r
        have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-r) r := by
          have := (hpow.neg).div_const 2
          convert this using 1; ring
        have h2 := (h1.exp).neg
        convert h2 using 1; ring
      have htend : Tendsto (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
          have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
            tendsto_pow_atTop (by norm_num : 2 ≠ 0)
          exact (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by norm_num)
        simpa using (Real.tendsto_exp_atBot.comp h1).neg
      have hne : ∀ r ∈ Set.Ioi (Real.sqrt (2 * u)), 0 ≤ r * Real.exp (-r ^ 2 / 2) :=
        fun r hr => mul_nonneg (le_trans (Real.sqrt_nonneg _) (le_of_lt hr)) (Real.exp_nonneg _)
      have hint_on : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2))
          (Set.Ioi (Real.sqrt (2 * u))) volume :=
        integrableOn_Ioi_deriv_of_nonneg' hderiv hne htend
      have hint_val := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_on htend
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hne)), hint_val]
      congr 1
      rw [zero_sub, neg_neg, Real.sq_sqrt (by linarith)]
      ring_nf
    · have hmpol : Measurable polarCoord.symm := continuous_polarCoord_symm.measurable
      have hf_meas : Measurable f := by
        refine Measurable.indicator ?_ hmeas_set
        refine ENNReal.measurable_ofReal.comp ?_
        have hcont : Continuous (fun p : ℝ × ℝ => (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
          fun_prop
        exact hcont.measurable
      exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hf_meas.comp hmpol)).aemeasurable
  rw [hval, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-! ### 5. 1D Gaussian Integration by Parts (Stein's Lemma) -/

/-- 1D Gaussian integration by parts: `E[g f(g)] = E[f'(g)]` for `C¹` functions `f`
with polynomial growth. -/
lemma gaussian_ibp_1d {f f' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hcont' : Continuous f')
    (hf_int : Integrable (fun x => x * f x) (gaussianReal 0 1))
    (hf'_int : Integrable f' (gaussianReal 0 1))
    (hpoly : ∃ C > 0, ∃ k : ℕ, ∀ x : ℝ, |f x| ≤ C * (1 + |x|) ^ k) :
    ∫ x : ℝ, x * f x ∂(gaussianReal 0 1) = ∫ x : ℝ, f' x ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
    Real.sqrt_one, inv_one]
  let φ : ℝ → ℝ := fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (-x * φ x) x := by
    intro x
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      have := (hpow.neg).div_const 2
      convert this using 1; ring
    have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    convert h2 using 1
    dsimp [φ]; ring
  have h_ibp_R : ∀ R : ℝ,
      ∫ x in (-R)..R, φ x * (x * f x) =
        (∫ x in (-R)..R, φ x * f' x) - (φ R * f R - φ (-R) * f (-R)) := by
    intro R
    have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := f) (v := fun x => -φ x) (u' := f') (v' := fun x => x * φ x)
      (a := -R) (b := R)
      (fun x _ => hderiv x)
      (fun x _ => by convert (hφ_deriv x).neg using 1; ring)
      (hcont'.intervalIntegrable _ _)
      ((continuous_id.mul (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)))).intervalIntegrable _ _)
    have hlhs : ∫ x in (-R)..R, φ x * (x * f x) = ∫ x in (-R)..R, f x * (x * φ x) := by
      refine intervalIntegral.integral_congr fun x _ => by ring
    have hrhs : ∫ x in (-R)..R, f' x * (-φ x) = -(∫ x in (-R)..R, φ x * f' x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hlhs, hpart, hrhs]
    ring
  obtain ⟨C, hC, k, hbound⟩ := hpoly
  have hbd_zero : Tendsto (fun x : ℝ => φ x * f x) atTop (𝓝 0) := by
    have hdom : ∀ᶠ x : ℝ in atTop, ‖φ x * f x‖ ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 * x) ^ k * Real.exp (-x ^ 2 / 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ φ x)]
      have h1 : |f x| ≤ C * (2 * x) ^ k := by
        calc |f x| ≤ C * (1 + |x|) ^ k := hbound x
          _ = C * (1 + x) ^ k := by rw [abs_of_pos (by linarith)]
          _ ≤ C * (2 * x) ^ k := by gcongr; linarith
      calc φ x * |f x| ≤ φ x * (C * (2 * x) ^ k) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 * x) ^ k * Real.exp (-x ^ 2 / 2) := by
            dsimp [φ]; ring
    have htend : Tendsto (fun x : ℝ =>
        (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 * x) ^ k * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
      have hstep : ∀ᶠ x : ℝ in atTop,
          (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 * x) ^ k * Real.exp (-x ^ 2 / 2) ≤
            (Real.sqrt (2 * Real.pi))⁻¹ * C * 2 ^ k * (x ^ k * Real.exp (-x)) := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        have hexp : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-x) := by
          apply Real.exp_le_exp.mpr; nlinarith
        rw [mul_pow]
        have hpos : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 ^ k * x ^ k) := by positivity
        calc (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 ^ k * x ^ k) * Real.exp (-x ^ 2 / 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 ^ k * x ^ k) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_left hexp hpos
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * C * 2 ^ k * (x ^ k * Real.exp (-x)) := by ring
      have hbase : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
      have hupper : Tendsto (fun x : ℝ =>
          (Real.sqrt (2 * Real.pi))⁻¹ * C * 2 ^ k * (x ^ k * Real.exp (-x))) atTop (𝓝 0) := by
        simpa using hbase.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * C * 2 ^ k)
      refine squeeze_zero' ?_ hstep hupper
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      positivity
    exact squeeze_zero_norm' hdom htend
  have hbd_neg : Tendsto (fun R : ℝ => φ (-R) * f (-R)) atTop (𝓝 0) := by
    have hdom : ∀ᶠ R : ℝ in atTop, ‖φ (-R) * f (-R)‖ ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 * R) ^ k * Real.exp (-R ^ 2 / 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ φ (-R))]
      have h1 : |f (-R)| ≤ C * (2 * R) ^ k := by
        calc |f (-R)| ≤ C * (1 + |-R|) ^ k := hbound (-R)
          _ = C * (1 + R) ^ k := by rw [abs_neg, abs_of_pos (by linarith)]
          _ ≤ C * (2 * R) ^ k := by gcongr; linarith
      have hφ_even : φ (-R) = φ R := by simp [φ]
      rw [hφ_even]
      calc φ R * |f (-R)| ≤ φ R * (C * (2 * R) ^ k) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 * R) ^ k * Real.exp (-R ^ 2 / 2) := by
            dsimp [φ]; ring
    have htend : Tendsto (fun R : ℝ =>
        (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 * R) ^ k * Real.exp (-R ^ 2 / 2)) atTop (𝓝 0) := by
      have hstep : ∀ᶠ R : ℝ in atTop,
          (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 * R) ^ k * Real.exp (-R ^ 2 / 2) ≤
            (Real.sqrt (2 * Real.pi))⁻¹ * C * 2 ^ k * (R ^ k * Real.exp (-R)) := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
        have hexp : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-R) := by
          apply Real.exp_le_exp.mpr; nlinarith
        rw [mul_pow]
        have hpos : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 ^ k * R ^ k) := by positivity
        calc (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 ^ k * R ^ k) * Real.exp (-R ^ 2 / 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * C * (2 ^ k * R ^ k) * Real.exp (-R) :=
              mul_le_mul_of_nonneg_left hexp hpos
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * C * 2 ^ k * (R ^ k * Real.exp (-R)) := by ring
      have hbase : Tendsto (fun R : ℝ => R ^ k * Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
      have hupper : Tendsto (fun R : ℝ =>
          (Real.sqrt (2 * Real.pi))⁻¹ * C * 2 ^ k * (R ^ k * Real.exp (-R))) atTop (𝓝 0) := by
        simpa using hbase.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * C * 2 ^ k)
      refine squeeze_zero' ?_ hstep hupper
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      positivity
    exact squeeze_zero_norm' hdom htend
  have hint1 : Integrable (fun x : ℝ => φ x * (x * f x)) volume := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hf_int
    have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hf_int
    convert h using 1; ext x
    simp only [φ, gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))]
    ring
  have hint2 : Integrable (fun x : ℝ => φ x * f' x) volume := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hf'_int
    have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hf'_int
    convert h using 1; ext x
    simp only [φ, gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))]
    ring
  have ht1 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, φ x * (x * f x)) atTop
      (𝓝 (∫ x : ℝ, φ x * (x * f x))) :=
    intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id
  have ht2 : Tendsto (fun R : ℝ => (∫ x in (-R)..R, φ x * f' x) - (φ R * f R - φ (-R) * f (-R)))
      atTop (𝓝 (∫ x : ℝ, φ x * f' x)) := by
    have h1 := intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
    have h2 : Tendsto (fun R : ℝ => φ R * f R - φ (-R) * f (-R)) atTop (𝓝 0) := by
      simpa using hbd_zero.sub hbd_neg
    simpa using h1.sub h2
  have heq : (fun R : ℝ => ∫ x in (-R)..R, φ x * (x * f x)) =
      (fun R : ℝ => (∫ x in (-R)..R, φ x * f' x) - (φ R * f R - φ (-R) * f (-R))) :=
    funext h_ibp_R
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-! ### 6. Log-Sum-Exp Maximal Expectation Bound -/

/-- If `E[exp(t X_j)] ≤ exp(t² σ² / 2)` for each `j ∈ S` and `t > 0`, then
`E[max_{j ∈ S} X_j] ≤ log(#S) / t + t σ² / 2`. -/
lemma expect_max_le_of_mgf {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Finset α} (hne : S.Nonempty)
    {X : α → Ω → ℝ} {t σsq : ℝ} (ht : 0 < t)
    (hintX : ∀ j ∈ S, Integrable (X j) P)
    (hintExp : ∀ j ∈ S, Integrable (fun ω => Real.exp (t * X j ω)) P)
    (hmgf : ∀ j ∈ S, ∫ ω, Real.exp (t * X j ω) ∂P ≤ Real.exp (t ^ 2 * σsq / 2)) :
    ∫ ω, S.sup' hne (fun j => X j ω) ∂P ≤ Real.log (S.card : ℝ) / t + t * σsq / 2 := by
  have hM_int : Integrable (fun ω => S.sup' hne (fun j => X j ω)) P := by
    induction S using Finset.cons_induction with
    | empty => exact (Finset.not_nonempty_empty hne).elim
    | cons a s ha ih =>
      by_cases hs : s.Nonempty
      · have hrew : (fun ω => (Finset.cons a s ha).sup' hne (fun j => X j ω)) =
            fun ω => max (X a ω) (s.sup' hs (fun j => X j ω)) := by
          ext ω; exact Finset.sup'_cons hs _
        rw [hrew]
        exact (hintX a (Finset.mem_cons_self a s)).sup
          (ih hs (fun j hj => hintX j (Finset.mem_cons_of_mem hj))
            (fun j hj => hintExp j (Finset.mem_cons_of_mem hj))
            (fun j hj => hmgf j (Finset.mem_cons_of_mem hj)))
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        simpa using hintX a (Finset.mem_cons_self a ∅)
  let M : Ω → ℝ := fun ω => S.sup' hne (fun j => X j ω)
  have hexpM_le : ∀ ω, Real.exp (t * M ω) ≤ ∑ j ∈ S, Real.exp (t * X j ω) := by
    intro ω
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun j => X j ω)
    rw [show M ω = X j₀ ω from hmax]
    exact Finset.single_le_sum (fun j _ => Real.exp_nonneg _) hj₀
  have hsum_int : Integrable (fun ω => ∑ j ∈ S, Real.exp (t * X j ω)) P :=
    integrable_finsetSum S fun j hj => hintExp j hj
  have hexpM_int : Integrable (fun ω => Real.exp (t * M ω)) P := by
    refine Integrable.mono' hsum_int ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        hM_int.aestronglyMeasurable
    · exact Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hexpM_le ω
  have hjensen : Real.exp (t * ∫ ω, M ω ∂P) ≤ ∫ ω, Real.exp (t * M ω) ∂P := by
    have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (by simp : ∀ᵐ ω ∂P, t * M ω ∈ Set.univ)
      (hM_int.const_mul t) hexpM_int
    simpa [integral_const_mul] using h
  have hsum_le : ∫ ω, Real.exp (t * M ω) ∂P ≤ (S.card : ℝ) * Real.exp (t ^ 2 * σsq / 2) := by
    calc ∫ ω, Real.exp (t * M ω) ∂P
        ≤ ∫ ω, (∑ j ∈ S, Real.exp (t * X j ω)) ∂P :=
          integral_mono hexpM_int hsum_int hexpM_le
      _ = ∑ j ∈ S, ∫ ω, Real.exp (t * X j ω) ∂P :=
          integral_finsetSum S fun j hj => hintExp j hj
      _ ≤ ∑ _j ∈ S, Real.exp (t ^ 2 * σsq / 2) :=
          Finset.sum_le_sum fun j hj => hmgf j hj
      _ = (S.card : ℝ) * Real.exp (t ^ 2 * σsq / 2) := by simp
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hne.card_pos
  have hlog := Real.log_le_log (Real.exp_pos _) (hjensen.trans hsum_le)
  rw [Real.log_exp, Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hdiv : ∫ ω, M ω ∂P ≤ (Real.log (S.card : ℝ) + t ^ 2 * σsq / 2) / t := by
    rw [le_div_iff₀ ht]; linarith
  calc ∫ ω, M ω ∂P
      ≤ (Real.log (S.card : ℝ) + t ^ 2 * σsq / 2) / t := hdiv
    _ = Real.log (S.card : ℝ) / t + t * σsq / 2 := by field_simp [ht.ne']

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
