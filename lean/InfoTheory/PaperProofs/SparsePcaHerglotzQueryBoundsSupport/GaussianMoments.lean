import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianRotation
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Moments, linear images and a Mills-ratio tail bound for standard Gaussian vectors. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- Independent standard Gaussian coordinates indexed by a finite type. -/
def gaussOn (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (gaussOn ι) := by
  unfold gaussOn; infer_instance

theorem gaussVec_eq_gaussOn (d : ℕ) : gaussVec d = gaussOn (Fin d) := rfl

theorem charFunDual_gaussOn {ι : Type*} [Fintype ι] [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (gaussOn ι) L =
      Complex.exp (-((∑ i, (L (Pi.single i 1))^2 : ℝ) : ℂ)/2) := by
  rw [gaussOn, charFunDual_pi]
  simp_rw [charFunDual_gaussianReal_std]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Function.comp_apply]

/-- The dot product `c · a` as a continuous linear functional. -/
def dotL {ι : Type*} [Fintype ι] (c : ι → ℝ) : StrongDual ℝ (ι → ℝ) :=
  ∑ i, c i • ContinuousLinearMap.proj i

theorem dotL_apply {ι : Type*} [Fintype ι] (c a : ι → ℝ) : dotL c a = ∑ i, c i * a i := by
  simp [dotL]

/-- The image of a standard Gaussian vector under `a ↦ c · a` is `N(0, ‖c‖²)`. -/
theorem gaussOn_map_dot {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    (gaussOn ι).map (fun a => ∑ i, c i * a i) = gaussianReal 0 (∑ i, c i ^ 2).toNNReal := by
  classical
  have hf : (fun a : ι → ℝ => ∑ i, c i * a i) = dotL c := by
    funext a; rw [dotL_apply]
  rw [hf]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_eq_charFunDual_smul, charFunDual_gaussOn, charFun_gaussianReal]
  have hnn : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [Real.coe_toNNReal _ hnn]
  congr 1
  have : ∀ i, (t • dotL c) (Pi.single i 1) = t * c i := by
    intro i
    rw [ContinuousLinearMap.smul_apply, dotL_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  simp_rw [this]
  push_cast
  simp only [mul_pow, ← Finset.mul_sum]
  ring

/-! ### Second and fourth moments of a centred Gaussian -/

private def gexp (v : ℝ) (t : ℝ) : ℝ := rexp (v * t ^ 2 / 2)

private theorem hasDerivAt_gexp (v t : ℝ) : HasDerivAt (gexp v) (v * t * gexp v t) t := by
  have h := ((hasDerivAt_pow 2 t).const_mul (v / 2)).exp
  unfold gexp
  convert h using 1
  · funext s; ring_nf
  · ring_nf

private theorem hasDerivAt_poly_gexp (v : ℝ) (P P' : ℝ → ℝ) (t : ℝ)
    (hP : HasDerivAt P (P' t) t) :
    HasDerivAt (fun s => P s * gexp v s) ((P' t + P t * (v * t)) * gexp v t) t := by
  convert hP.mul (hasDerivAt_gexp v t) using 1
  ring

private theorem iteratedDeriv_gexp (v : ℝ) :
    (iteratedDeriv 4 (gexp v) = fun t => (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * gexp v t) ∧
    (iteratedDeriv 2 (gexp v) = fun t => (v + v ^ 2 * t ^ 2) * gexp v t) := by
  have d1 : iteratedDeriv 1 (gexp v) = fun t => (v * t) * gexp v t := by
    rw [iteratedDeriv_one]; funext t; exact (hasDerivAt_gexp v t).deriv
  have d2 : iteratedDeriv 2 (gexp v) = fun t => (v + v ^ 2 * t ^ 2) * gexp v t := by
    rw [iteratedDeriv_succ, d1]; funext t
    have := hasDerivAt_poly_gexp v (fun s => v * s) (fun _ => v) t
      ((hasDerivAt_id t).const_mul v |>.congr_deriv (by simp))
    rw [this.deriv]; ring
  have d3 : iteratedDeriv 3 (gexp v) = fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * gexp v t := by
    rw [iteratedDeriv_succ, d2]; funext t
    have hP : HasDerivAt (fun s => v + v ^ 2 * s ^ 2) (2 * v ^ 2 * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (v ^ 2)).const_add v
      convert this using 1; ring
    rw [(hasDerivAt_poly_gexp v _ (fun s => 2 * v ^ 2 * s) t hP).deriv]; ring
  refine ⟨?_, d2⟩
  rw [iteratedDeriv_succ, d3]; funext t
  have hP : HasDerivAt (fun s => 3 * v ^ 2 * s + v ^ 3 * s ^ 3)
      (3 * v ^ 2 + 3 * v ^ 3 * t ^ 2) t := by
    have := ((hasDerivAt_id t).const_mul (3 * v ^ 2)).add ((hasDerivAt_pow 3 t).const_mul (v ^ 3))
    convert this using 1
    · funext s; simp only [Pi.add_apply, id]
    · simp; ring
  rw [(hasDerivAt_poly_gexp v _ (fun s => 3 * v ^ 2 + 3 * v ^ 3 * s ^ 2) t hP).deriv]; ring

private theorem mgf_gaussianReal_zero (v : ℝ≥0) : mgf id (gaussianReal 0 v) = gexp v := by
  rw [mgf_id_gaussianReal]; funext t; simp [gexp]

theorem gaussianReal_moment_four (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal]; simp
  have := iteratedDeriv_mgf_zero h0 4
  rw [mgf_gaussianReal_zero, (iteratedDeriv_gexp v).1] at this
  have h2 : ∫ x, x ^ 4 ∂(gaussianReal 0 v) = ∫ x, (id ^ 4 : ℝ → ℝ) x ∂(gaussianReal 0 v) := by simp
  rw [h2, ← this]
  simp [gexp]

theorem gaussianReal_moment_two (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal]; simp
  have := iteratedDeriv_mgf_zero h0 2
  rw [mgf_gaussianReal_zero, (iteratedDeriv_gexp v).2] at this
  have h2 : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = ∫ x, (id ^ 2 : ℝ → ℝ) x ∂(gaussianReal 0 v) := by simp
  rw [h2, ← this]
  simp [gexp]

theorem integrable_pow_gaussianReal (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal]; simp
  exact integrable_pow_of_mem_interior_integrableExpSet h0 n

/-! ### Mills-ratio tail bound -/

private def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

private theorem phi_eq (x : ℝ) : phi x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

private theorem gaussianReal_Ioi_le {τ : ℝ} (hτ : 0 < τ) :
    (gaussianReal 0 1).real (Set.Ioi τ) ≤ phi τ / τ := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      (fun x _ => gaussianPDFReal_nonneg 0 1 x))]
  -- antiderivative of `x ↦ x φ(x)` is `-φ`
  have hderiv : ∀ x ∈ Set.Ici τ, HasDerivAt (fun x => -phi x) (x * phi x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      convert this using 1; simp; ring
    have h := (h1.exp).const_mul (√(2 * π))⁻¹
    have hf : (fun x => -phi x) = fun y => -((√(2 * π))⁻¹ * rexp (-y ^ 2 / 2)) :=
      funext fun y => by rw [phi_eq]
    rw [hf, phi_eq]
    convert h.neg using 1
    ring
  have hlim : Tendsto (fun x => -phi x) atTop (𝓝 0) := by
    simp_rw [phi_eq]
    have : Tendsto (fun x : ℝ => rexp (-x ^ 2 / 2)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      apply Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2)
      exact tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))
    simpa using (this.const_mul (√(2 * π))⁻¹).neg
  have hint : IntegrableOn (fun x => x * phi x) (Set.Ioi τ) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun x hx => mul_nonneg (hτ.le.trans hx.out.le) (gaussianPDFReal_nonneg 0 1 x)) hlim
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have hmono : ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x ≤ ∫ x in Set.Ioi τ, (x * phi x) / τ := by
    apply setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn (hint.div_const τ)
      measurableSet_Ioi
    intro x hx
    rw [le_div_iff₀ hτ]
    have : τ * phi x ≤ x * phi x :=
      mul_le_mul_of_nonneg_right (le_of_lt hx) (gaussianPDFReal_nonneg 0 1 x)
    simpa [phi, mul_comm] using this
  rw [integral_div, heq] at hmono
  simpa using hmono

/-- Two-sided Mills bound `P(|N| > τ) ≤ 2 φ(τ)/τ` for a standard normal `N`. -/
theorem gaussianReal_abs_gt_le {τ : ℝ} (hτ : 0 < τ) :
    (gaussianReal 0 1).real {x | τ < |x|} ≤ 2 * ((√(2 * π))⁻¹ * rexp (-τ ^ 2 / 2)) / τ := by
  have hsplit : {x : ℝ | τ < |x|} = Set.Ioi τ ∪ (fun x => -x) ⁻¹' Set.Ioi τ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_preimage]
    constructor
    · intro h; rcases le_or_gt 0 x with hx | hx
      · left; rwa [abs_of_nonneg hx] at h
      · right; rwa [abs_of_neg hx] at h
    · rintro (h | h)
      · exact lt_of_lt_of_le h (le_abs_self x)
      · exact lt_of_lt_of_le h (neg_le_abs x)
  have hneg : (gaussianReal 0 1).real ((fun x => -x) ⁻¹' Set.Ioi τ) =
      (gaussianReal 0 1).real (Set.Ioi τ) := by
    have hm : Measurable (fun x : ℝ => -x) := measurable_neg
    rw [← map_measureReal_apply hm measurableSet_Ioi, gaussianReal_map_neg]
    simp
  calc (gaussianReal 0 1).real {x | τ < |x|}
      ≤ (gaussianReal 0 1).real (Set.Ioi τ) + (gaussianReal 0 1).real
          ((fun x => -x) ⁻¹' Set.Ioi τ) := by rw [hsplit]; exact measureReal_union_le _ _
    _ ≤ phi τ / τ + phi τ / τ := by rw [hneg]; linarith [gaussianReal_Ioi_le hτ]
    _ = _ := by rw [phi_eq]; ring

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
