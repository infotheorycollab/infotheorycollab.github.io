import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.CitedInputs
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.BlockConverse

/-! # The Gaussian value of Han's bound for one scalar component

The minimization over all feasible triples, not only Gaussian ones, is bounded below by a dual
quadratic test function. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

theorem jointGauss_fst (ρ : ℝ) : (jointGauss ρ).fst = stdNormal := Measure.fst_compProd _ _

/-- Relative entropy of the test channel. -/
theorem klDiv_testChannel {g t : ℝ} (ht : 0 < t) (hg : g ^ 2 = 1 - t) :
    klDiv (stdNormal ⊗ₘ corrKernel g) (stdNormal.prod stdNormal) =
      ENNReal.ofReal ((1 / 2) * log (1 / t)) := by
  have hv : 1 - g ^ 2 = t := by linarith
  let F : ℝ → ℝ := fun x => (1 / 2) * (log (1 / t) + (t + (g * x) ^ 2) / 1 - 1)
  have hexp (x : ℝ) : F x = (1 / 2) * (log (1 / t) + t - 1) + g ^ 2 / 2 * x ^ 2 := by
    simp only [F]; ring
  have i1 := integrable_sq_stdNormal.const_mul (g ^ 2 / 2)
  have hFi : Integrable F stdNormal :=
    ((integrable_const _).add i1).congr (ae_of_all _ fun x => (hexp x).symm)
  have hF0 (x : ℝ) : 0 ≤ F x := by
    have h1 := log_le_sub_one_of_pos ht
    have h2 : log (1 / t) = -log t := by rw [one_div, log_inv]
    have h3 := sq_nonneg (g * x)
    simp only [F]; rw [h2]; linarith
  have hFv : ∫ x, F x ∂stdNormal = (1 / 2) * log (1 / t) := by
    simp_rw [hexp]
    rw [integral_add (integrable_const _) i1, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sq_stdNormal, hg]
    ring
  rw [← Measure.compProd_const, klDiv_common_marginal_eq_lintegral, ← hFv,
    ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)]
  refine lintegral_congr fun x => ?_
  have hc : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  rw [Kernel.const_apply, affineKernel_apply, hv,
    CascadeRateDistortion.cascade_gaussian_scalar_kl _ _ (Real.toNNReal_pos.mpr ht) one_pos, hc]
  simp only [F, NNReal.coe_one, sub_zero]

/-- The joint law of the auxiliary and the pair as an image of three independent normals. -/
theorem auxLaw_eq_map (g ρ : ℝ) :
    auxLaw (corrKernel g) (jointGauss ρ) =
      (stdNormal.prod (stdNormal.prod stdNormal)).map fun q =>
        (g * q.1 + √(1 - g ^ 2) * q.2.1, (q.1, ρ * q.1 + √(1 - ρ ^ 2) * q.2.2)) := by
  have hT : Measurable fun q : ℝ × (ℝ × ℝ) =>
      (g * q.1 + √(1 - g ^ 2) * q.2.1, (q.1, ρ * q.1 + √(1 - ρ ^ 2) * q.2.2)) := by fun_prop
  have hk (c v x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ y, f y ∂affineKernel c v x = ∫⁻ n, f (c * x + √v * n) ∂stdNormal := by
    rw [affineKernel, Kernel.map_apply _ (by fun_prop), lintegral_map hf (by fun_prop),
      Kernel.prod_apply, lintegral_prod _ (by fun_prop), Kernel.id_apply, Kernel.const_apply,
      lintegral_dirac' _ (by fun_prop)]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m1 : Measurable fun p : ℝ × ℝ => ∫⁻ v, f (v, p) ∂corrKernel g p.1 :=
    Measurable.lintegral_kernel_prod_right'
      (κ := (corrKernel g).comap (Prod.fst : ℝ × ℝ → ℝ) measurable_fst)
      (f := fun q : (ℝ × ℝ) × ℝ => f (q.2, q.1)) (by fun_prop)
  rw [auxLaw, lintegral_map hf measurable_swap, Measure.lintegral_compProd (by fun_prop),
    lintegral_map hf hT, lintegral_prod _ (by fun_prop)]
  refine (Measure.lintegral_compProd m1).trans (lintegral_congr fun x => ?_)
  have m2 : Measurable fun y => ∫⁻ v, f (v, (x, y)) ∂corrKernel g x :=
    m1.comp measurable_prodMk_left
  refine (hk _ _ _ m2).trans ?_
  rw [lintegral_prod_symm _ (by fun_prop)]
  exact lintegral_congr fun m => hk _ _ _ (by fun_prop)

/-- Second-degree polynomials in three independent normals. -/
theorem integral_quadratic (A B C D E F c : ℝ) :
    Integrable (fun q : ℝ × (ℝ × ℝ) => A * q.1 ^ 2 + B * q.2.1 ^ 2 + C * q.2.2 ^ 2 +
        D * (q.1 * q.2.1) + E * (q.1 * q.2.2) + F * (q.2.1 * q.2.2) + c)
      (stdNormal.prod (stdNormal.prod stdNormal)) ∧
    ∫ q : ℝ × (ℝ × ℝ), (A * q.1 ^ 2 + B * q.2.1 ^ 2 + C * q.2.2 ^ 2 +
        D * (q.1 * q.2.1) + E * (q.1 * q.2.2) + F * (q.2.1 * q.2.2) + c)
      ∂(stdNormal.prod (stdNormal.prod stdNormal)) = A + B + C + c := by
  let N := stdNormal
  have s := integrable_sq_stdNormal
  have l := integrable_id_stdNormal
  have a1 : Integrable (fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2) (N.prod (N.prod N)) := s.comp_fst _
  have a2 : Integrable (fun q : ℝ × (ℝ × ℝ) => q.2.1 ^ 2) (N.prod (N.prod N)) :=
    (s.comp_fst N).comp_snd N
  have a3 : Integrable (fun q : ℝ × (ℝ × ℝ) => q.2.2 ^ 2) (N.prod (N.prod N)) :=
    (s.comp_snd N).comp_snd N
  have a4 : Integrable (fun q : ℝ × (ℝ × ℝ) => q.1 * q.2.1) (N.prod (N.prod N)) :=
    l.mul_prod (l.comp_fst N)
  have a5 : Integrable (fun q : ℝ × (ℝ × ℝ) => q.1 * q.2.2) (N.prod (N.prod N)) :=
    l.mul_prod (l.comp_snd N)
  have a6 : Integrable (fun q : ℝ × (ℝ × ℝ) => q.2.1 * q.2.2) (N.prod (N.prod N)) :=
    (l.mul_prod l).comp_snd N
  have v1 : ∫ q : ℝ × (ℝ × ℝ), q.1 ^ 2 ∂(N.prod (N.prod N)) = 1 := by
    rw [integral_fun_fst (fun x : ℝ => x ^ 2), integral_sq_stdNormal]; simp
  have v2 : ∫ q : ℝ × (ℝ × ℝ), q.2.1 ^ 2 ∂(N.prod (N.prod N)) = 1 := by
    rw [integral_fun_snd (fun y : ℝ × ℝ => y.1 ^ 2), integral_fun_fst (fun x : ℝ => x ^ 2),
      integral_sq_stdNormal]; simp
  have v3 : ∫ q : ℝ × (ℝ × ℝ), q.2.2 ^ 2 ∂(N.prod (N.prod N)) = 1 := by
    rw [integral_fun_snd (fun y : ℝ × ℝ => y.2 ^ 2), integral_fun_snd (fun x : ℝ => x ^ 2),
      integral_sq_stdNormal]; simp
  have v4 : ∫ q : ℝ × (ℝ × ℝ), q.1 * q.2.1 ∂(N.prod (N.prod N)) = 0 := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ × ℝ => y.1), integral_id_stdNormal, zero_mul]
  have v5 : ∫ q : ℝ × (ℝ × ℝ), q.1 * q.2.2 ∂(N.prod (N.prod N)) = 0 := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ × ℝ => y.2), integral_id_stdNormal, zero_mul]
  have v6 : ∫ q : ℝ × (ℝ × ℝ), q.2.1 * q.2.2 ∂(N.prod (N.prod N)) = 0 := by
    rw [integral_fun_snd (fun y : ℝ × ℝ => y.1 * y.2),
      integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), integral_id_stdNormal]; simp
  have b1 := a1.const_mul A
  have b2 := a2.const_mul B
  have b3 := a3.const_mul C
  have b4 := a4.const_mul D
  have b5 := a5.const_mul E
  have b6 := a6.const_mul F
  have b7 : Integrable (fun _ : ℝ × (ℝ × ℝ) => c) (N.prod (N.prod N)) := integrable_const c
  refine ⟨(((((b1.add b2).add b3).add b4).add b5).add b6).add b7, ?_⟩
  have e6 := integral_add (((((b1.add b2).add b3).add b4).add b5).add b6) b7
  have e5 := integral_add ((((b1.add b2).add b3).add b4).add b5) b6
  have e4 := integral_add (((b1.add b2).add b3).add b4) b5
  have e3 := integral_add ((b1.add b2).add b3) b4
  have e2 := integral_add (b1.add b2) b3
  have e1 := integral_add b1 b2
  simp only [Pi.add_apply] at e1 e2 e3 e4 e5 e6
  rw [e6, e5, e4, e3, e2, e1, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, v1, v2, v3, v4, v5, v6]
  simp

/-- A tilted Gaussian density is another Gaussian density. -/
theorem lintegral_exp_gaussian_ratio {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (m m' : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (-(1 / 2) * log (s / v) - (y - m') ^ 2 / (2 * s) +
      (y - m) ^ 2 / (2 * v))) ∂gaussianReal m v.toNNReal = 1 := by
  have n1 : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have n2 : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  rw [gaussianReal_of_var_ne_zero _ n1, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF _ _) (by fun_prop), ← lintegral_gaussianPDF_eq_one m' n2]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ hv.le]
  have h1 : exp (-(1 / 2) * log (s / v)) = √v / √s := by
    have : -(1 / 2) * log (s / v) = log v / 2 - log s / 2 := by
      rw [log_div hs.ne' hv.ne']; ring
    rw [this, exp_sub, exp_half, exp_half, exp_log hv, exp_log hs]
  have h2 : exp (-(1 / 2) * log (s / v) - (y - m') ^ 2 / (2 * s) + (y - m) ^ 2 / (2 * v)) =
      √v / √s * exp (-(y - m') ^ 2 / (2 * s)) * exp ((y - m) ^ 2 / (2 * v)) := by
    rw [← h1, ← exp_add, ← exp_add]; congr 1; ring
  have h3 : exp (-(y - m) ^ 2 / (2 * v)) * exp ((y - m) ^ 2 / (2 * v)) = 1 := by
    rw [← exp_add, ← exp_zero]; congr 1; ring
  rw [h2, Real.sqrt_mul (by positivity) v, Real.sqrt_mul (by positivity) s, mul_inv, mul_inv]
  have hsv : (√v)⁻¹ * √v = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hv).ne'
  calc (√(2 * π))⁻¹ * (√v)⁻¹ * exp (-(y - m) ^ 2 / (2 * v)) *
        (√v / √s * exp (-(y - m') ^ 2 / (2 * s)) * exp ((y - m) ^ 2 / (2 * v)))
      = (√(2 * π))⁻¹ * (√s)⁻¹ * exp (-(y - m') ^ 2 / (2 * s)) * ((√v)⁻¹ * √v) *
          (exp (-(y - m) ^ 2 / (2 * v)) * exp ((y - m) ^ 2 / (2 * v))) := by ring
    _ = _ := by rw [hsv, h3]; ring

/-- **Gaussian optimality in Han's bound, by duality.** Every feasible triple, Gaussian or not,
has divergence at least the scalar Gaussian functional. -/
theorem gaussianHan_le_klDiv {a b t g : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (ht : 0 < t)
    (hg : g ^ 2 = 1 - t) (S : Measure (ℝ × (ℝ × ℝ))) [IsProbabilityMeasure S]
    (hS : HanFeasible (corrKernel g) (jointGauss a) S) :
    ENNReal.ofReal (gaussianHanValue a b t) ≤ klDiv S (auxLaw (corrKernel g) (jointGauss b)) := by
  by_cases hkl : klDiv S (auxLaw (corrKernel g) (jointGauss b)) = ∞
  · rw [hkl]; exact le_top
  let w := bridgeVariance a t
  let u := bridgeCovariance a b t
  let K := bridgeCoupling b
  let D := t * w - u ^ 2
  have hw : w = 1 - a ^ 2 + a ^ 2 * t := rfl
  have hD : 0 < D := bridgeDeterminant_pos ha ht
  have hu : u = K * D := bridgeCovariance_stationary ha ht
  have hb1 : 0 < 1 - b ^ 2 := by linarith
  let α := u / t
  let γ := g * (a - α)
  let c₁ := -(t / (2 * D))
  let c₂ := 1 / (2 * (1 - b ^ 2))
  let c₀ := -(1 / 2) * log (D / t / (1 - b ^ 2))
  let f : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    c₀ + c₁ * (q.2.2 - (α * q.2.1 + γ * q.1)) ^ 2 + c₂ * (q.2.2 - b * q.2.1) ^ 2
  have hfm : Measurable f := by fun_prop
  -- the cross term between the two observations cancels
  have hcross : α * c₁ + b * c₂ = 0 := by
    have h1 : α * c₁ = -(u / D) / 2 := by simp only [α, c₁]; field_simp
    have h2 : u / D = b / (1 - b ^ 2) := by
      rw [div_eq_iff hD.ne']; exact hu
    rw [h1, h2]; simp only [c₂]; field_simp; ring
  let φ : ℝ × ℝ → ℝ := fun p => c₀ + c₁ * (α * p.2 + γ * p.1) ^ 2 + c₂ * (b * p.2) ^ 2
  let ψ : ℝ × ℝ → ℝ := fun p => c₁ * (p.2 ^ 2 - 2 * γ * (p.1 * p.2)) + c₂ * p.2 ^ 2
  have hφm : Measurable φ := by fun_prop
  have hψm : Measurable ψ := by fun_prop
  have hsplit (q : ℝ × (ℝ × ℝ)) : f q = φ (q.1, q.2.1) + ψ (q.1, q.2.2) := by
    simp only [f, φ, ψ]
    linear_combination (-2 * q.2.1 * q.2.2) * hcross
  let P' := auxLaw (corrKernel g) (jointGauss a)
  have hm1 : Measurable fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1) := by fun_prop
  have hm2 : Measurable fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.2) := by fun_prop
  -- moments under the null law
  let σ := √(1 - g ^ 2)
  let τ := √(1 - a ^ 2)
  have hσ : σ ^ 2 = t := by
    have : 1 - g ^ 2 = t := by linarith
    simp only [σ]; rw [this, Real.sq_sqrt ht.le]
  have hτ : τ ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hT : Measurable fun q : ℝ × (ℝ × ℝ) => (g * q.1 + σ * q.2.1, (q.1, a * q.1 + τ * q.2.2)) := by
    fun_prop
  have hP' : P' = (stdNormal.prod (stdNormal.prod stdNormal)).map fun q =>
      (g * q.1 + σ * q.2.1, (q.1, a * q.1 + τ * q.2.2)) := auxLaw_eq_map g a
  have hφi : Integrable (fun q : ℝ × (ℝ × ℝ) => φ (q.1, q.2.1)) P' := by
    rw [hP', integrable_map_measure (by fun_prop) hT.aemeasurable]
    refine (integral_quadratic (c₁ * (α + γ * g) ^ 2 + c₂ * b ^ 2) (c₁ * (γ * σ) ^ 2) 0
      (2 * c₁ * (α + γ * g) * (γ * σ)) 0 0 c₀).1.congr (ae_of_all _ fun q => ?_)
    simp only [φ, Function.comp_apply]; ring
  have hψi : Integrable (fun q : ℝ × (ℝ × ℝ) => ψ (q.1, q.2.2)) P' := by
    rw [hP', integrable_map_measure (by fun_prop) hT.aemeasurable]
    refine (integral_quadratic ((c₁ + c₂) * a ^ 2 - 2 * c₁ * γ * (g * a)) 0 ((c₁ + c₂) * τ ^ 2)
      (-(2 * c₁ * γ * (σ * a))) (2 * (c₁ + c₂) * a * τ - 2 * c₁ * γ * (g * τ))
      (-(2 * c₁ * γ * (σ * τ))) 0).1.congr (ae_of_all _ fun q => ?_)
    simp only [ψ, Function.comp_apply]; ring
  have hval : ∫ q, f q ∂P' = gaussianHanValue a b t := by
    rw [hP', integral_map hT.aemeasurable (by fun_prop)]
    have hq := (integral_quadratic (c₁ * (a - α - γ * g) ^ 2 + c₂ * (a - b) ^ 2) (c₁ * (γ * σ) ^ 2)
      ((c₁ + c₂) * τ ^ 2) (-(2 * c₁ * (a - α - γ * g) * (γ * σ)))
      (2 * c₁ * (a - α - γ * g) * τ + 2 * c₂ * (a - b) * τ) (-(2 * c₁ * (γ * σ) * τ)) c₀).2
    have e : (fun q : ℝ × (ℝ × ℝ) => f (g * q.1 + σ * q.2.1, (q.1, a * q.1 + τ * q.2.2))) =
        fun q => (c₁ * (a - α - γ * g) ^ 2 + c₂ * (a - b) ^ 2) * q.1 ^ 2 +
          (c₁ * (γ * σ) ^ 2) * q.2.1 ^ 2 + ((c₁ + c₂) * τ ^ 2) * q.2.2 ^ 2 +
          (-(2 * c₁ * (a - α - γ * g) * (γ * σ))) * (q.1 * q.2.1) +
          (2 * c₁ * (a - α - γ * g) * τ + 2 * c₂ * (a - b) * τ) * (q.1 * q.2.2) +
          (-(2 * c₁ * (γ * σ) * τ)) * (q.2.1 * q.2.2) + c₀ := by
      ext q; simp only [f]; ring
    rw [e, hq, hτ, mul_pow, hσ]
    have hlog : c₀ = (1 / 2) * log (t * (1 - b ^ 2) / D) := by
      have h1 : t * (1 - b ^ 2) / D = (D / t / (1 - b ^ 2))⁻¹ := by field_simp
      rw [h1, log_inv]; simp only [c₀]; ring
    have hγg : γ * g = (1 - t) * (a - α) := by simp only [γ]; rw [← hg]; ring
    have hγ2 : γ ^ 2 = (1 - t) * (a - α) ^ 2 := by simp only [γ]; rw [mul_pow, hg]
    have hH : gaussianHanValue a b t = K * (b - a * (1 - t) - u) +
        (1 / 2) * log (t * (1 - b ^ 2) / D) := rfl
    have hquad : (a - α - (1 - t) * (a - α)) ^ 2 + (1 - t) * (a - α) ^ 2 * t + (1 - a ^ 2) =
        (D + 2 * u ^ 2 - 2 * a * t * u) / t := by
      simp only [α, D, hw]; field_simp; ring
    have hKD : u / D = K := by rw [div_eq_iff hD.ne']; exact hu
    have hKb : K * (1 - b ^ 2) = b := div_mul_cancel₀ b hb1.ne'
    have h5 : c₁ * ((D + 2 * u ^ 2 - 2 * a * t * u) / t) =
        -(1 / 2) - K * u + a * t * K := by
      rw [← hKD]; simp only [c₁]; field_simp; ring
    have h6 : c₂ * ((a - b) ^ 2 + (1 - a ^ 2)) = 1 / 2 + K * b - K * a := by
      have : (a - b) ^ 2 + (1 - a ^ 2) = (1 - b ^ 2) * (1 + 2 * K * b - 2 * K * a) := by
        linear_combination (2 * a - 2 * b) * hKb
      rw [this]; simp only [c₂]; field_simp
    rw [hH, hγg, hγ2, hlog]
    linear_combination c₁ * hquad + h5 + h6
  -- the same integral under any feasible law
  have hφS : Integrable (fun q : ℝ × (ℝ × ℝ) => φ (q.1, q.2.1)) S := by
    have h1 := (integrable_map_measure (μ := P') hφm.aestronglyMeasurable hm1.aemeasurable).mpr hφi
    rw [← hS.1] at h1
    exact (integrable_map_measure hφm.aestronglyMeasurable hm1.aemeasurable).mp h1
  have hψS : Integrable (fun q : ℝ × (ℝ × ℝ) => ψ (q.1, q.2.2)) S := by
    have h1 := (integrable_map_measure (μ := P') hψm.aestronglyMeasurable hm2.aemeasurable).mpr hψi
    rw [← hS.2] at h1
    exact (integrable_map_measure hψm.aestronglyMeasurable hm2.aemeasurable).mp h1
  have hfS : Integrable f S :=
    (hφS.add hψS).congr (ae_of_all _ fun q => (hsplit q).symm)
  have hvS : ∫ q, f q ∂S = gaussianHanValue a b t := by
    rw [← hval]
    simp_rw [hsplit]
    rw [integral_add hφS hψS, integral_add hφi hψi,
      ← integral_map (φ := fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1)) hm1.aemeasurable
        hφm.aestronglyMeasurable,
      ← integral_map (φ := fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.2)) hm2.aemeasurable
        hψm.aestronglyMeasurable, hS.1, hS.2,
      integral_map hm1.aemeasurable hφm.aestronglyMeasurable,
      integral_map hm2.aemeasurable hψm.aestronglyMeasurable]
  -- the exponential moment under the alternative
  have hexp : ∫⁻ q, ENNReal.ofReal (exp (f q)) ∂auxLaw (corrKernel g) (jointGauss b) = 1 := by
    have hF : Measurable fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (exp (f q)) := by fun_prop
    have m1 : Measurable fun p : ℝ × ℝ => ∫⁻ v, ENNReal.ofReal (exp (f (v, p))) ∂corrKernel g p.1 :=
      Measurable.lintegral_kernel_prod_right'
        (κ := (corrKernel g).comap (Prod.fst : ℝ × ℝ → ℝ) measurable_fst)
        (f := fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (exp (f (q.2, q.1)))) (by fun_prop)
    rw [auxLaw, lintegral_map hF measurable_swap, Measure.lintegral_compProd (by fun_prop)]
    refine (Measure.lintegral_compProd m1).trans ?_
    have h1 (x : ℝ) : ∫⁻ y, ∫⁻ v, ENNReal.ofReal (exp (f (v, (x, y)))) ∂corrKernel g x
        ∂corrKernel b x = 1 := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      have h2 (v : ℝ) : ∫⁻ y, ENNReal.ofReal (exp (f (v, (x, y)))) ∂corrKernel b x = 1 := by
        rw [affineKernel_apply]
        rw [← lintegral_exp_gaussian_ratio (div_pos hD ht) hb1 (b * x) (α * x + γ * v)]
        refine lintegral_congr fun y => ?_
        congr 2
        simp only [f, c₀, c₁, c₂]
        field_simp
        ring
      simp_rw [h2]; simp
    simp_rw [h1]; simp
  have hQi : Integrable (fun q => exp (f q)) (auxLaw (corrKernel g) (jointGauss b)) :=
    ⟨by fun_prop, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => (exp_pos _).le), hexp]; simp⟩
  have hQv : ∫ q, exp (f q) ∂auxLaw (corrKernel g) (jointGauss b) = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hQi (ae_of_all _ fun q => (exp_pos _).le)
    rwa [hexp, ENNReal.ofReal_eq_one] at h
  have hdv := integral_le_klDiv_add_log_exp hkl hfm hfS hQi
  rw [hvS, hQv, log_one, add_zero] at hdv
  rw [← ENNReal.ofReal_toReal hkl]
  exact ENNReal.ofReal_le_ofReal hdv

/-- Gaussian pairs with correlations in `(-1,1)` have finite divergence. -/
theorem klDiv_jointGauss_ne_top {a b : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) :
    klDiv (jointGauss a) (jointGauss b) ≠ ∞ := by
  have ha1 : 0 < 1 - a ^ 2 := by linarith
  have hb1 : 0 < 1 - b ^ 2 := by linarith
  rw [jointGauss, jointGauss, klDiv_common_marginal_eq_lintegral]
  let F : ℝ → ℝ := fun x => (1 / 2) * (log ((1 - b ^ 2) / (1 - a ^ 2)) +
    ((1 - a ^ 2) + (a * x - b * x) ^ 2) / (1 - b ^ 2) - 1)
  have hexp (x : ℝ) : F x = (1 / 2) * (log ((1 - b ^ 2) / (1 - a ^ 2)) +
      (1 - a ^ 2) / (1 - b ^ 2) - 1) + (a - b) ^ 2 / (2 * (1 - b ^ 2)) * x ^ 2 := by
    simp only [F]; field_simp; ring
  have hFi : Integrable F stdNormal :=
    ((integrable_const _).add (integrable_sq_stdNormal.const_mul _)).congr
      (ae_of_all _ fun x => (hexp x).symm)
  have he (x : ℝ) : klDiv (corrKernel a x) (corrKernel b x) = ENNReal.ofReal (F x) := by
    rw [affineKernel_apply, affineKernel_apply,
      CascadeRateDistortion.cascade_gaussian_scalar_kl _ _ (Real.toNNReal_pos.mpr ha1)
        (Real.toNNReal_pos.mpr hb1), Real.coe_toNNReal _ ha1.le, Real.coe_toNNReal _ hb1.le]
  simp_rw [he]
  exact (hFi.lintegral_lt_top).ne

/-- **Scalar achievability**, given Han's lower bound. -/
theorem scalar_achievable (hHan : HanLowerBound) {a b r : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1)
    (hr : 0 ≤ r) :
    DetAchievable (jointGauss a) (jointGauss b) r (gaussianHanValue a b (exp (-2 * r))) := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · have : gaussianHanValue a b (exp (-2 * 0)) = 0 := by simp [gaussianHanValue_one a hb]
    rw [this]; exact detAchievable_zero _ _ le_rfl
  let t := exp (-2 * r)
  have ht : 0 < t := exp_pos _
  have ht1 : t ≤ 1 := by
    simp only [t]; rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
  let g := √(1 - t)
  have hg : g ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  refine hHan _ _ (corrKernel g) r _ (klDiv_jointGauss_ne_top ha hb) hr ?_
    fun S _ hS => gaussianHan_le_klDiv ha hb ht hg S hS
  rw [jointGauss_fst, corrKernel_comp_stdNormal (by linarith), klDiv_testChannel ht hg]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [one_div t, log_inv]
  simp only [t]; rw [log_exp]; ring

/-- **Exact exponent for parallel Gaussian sources with opposite correlations.** If
`a k * b k ≤ 0` for every component, the largest achievable type-II exponent at rate `r ≥ 0`, with
deterministic or randomized tests, is the best allocation of `r` over the scalar functionals.
Achievability uses the cited lower bound of Han; the converse is unconditional. -/
theorem parallel_exponent (hHan : HanLowerBound) {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ k, a k ^ 2 < 1) (hb : ∀ k, b k ^ 2 < 1) (hab : ∀ k, a k * b k ≤ 0) {r : ℝ}
    (hr : 0 ≤ r) :
    IsGreatest {E | DetAchievable (parallelGauss a) (parallelGauss b) r E}
        (parallelExponent a b r) ∧
      IsGreatest {E | RandAchievable (parallelGauss a) (parallelGauss b) r E}
        (parallelExponent a b r) := by
  obtain ⟨x, hx, hval, -⟩ := exists_optimal_allocation ha hb hr
  have h := (detAchievable_prod fun k => scalar_achievable hHan (ha k) (hb k) (hx.1 k)).mono_rate
    hx.2
  have h2 : DetAchievable (parallelGauss a) (parallelGauss b) r (parallelExponent a b r) := by
    rw [← hval]; exact h
  exact ⟨⟨h2, fun E hE => parallel_converse ha hb hab hr hE.rand⟩,
    ⟨h2.rand, fun E hE => parallel_converse ha hb hab hr hE⟩⟩

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
