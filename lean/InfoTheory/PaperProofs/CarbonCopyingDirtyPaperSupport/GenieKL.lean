import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.KLTools
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.StandardGaussianChannel
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Relative-entropy calculus for the genie converses

General facts about relative entropy (KL divergence, in nats) used by the operational
converses of the carbon-copying paper:

* `klDiv_pi_pi`: relative entropy between finite products is the sum of the factor divergences;
* `klDiv_cond_superadd`: conditional superadditivity with respect to a product reference
  (the sum over receivers of the conditional divergences is at most the joint conditional
  divergence);
* `klDiv_gaussian_regression`: the divergence of an additive Gaussian regression from a
  centered product Gaussian reference, in closed form.

Everything here is proved from Mathlib's chain rule and data-processing inequality.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

open InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open InfoTheory.PaperProofs.MimoIcConstantDof (vectorGaussian)

/-! ### Products -/

/-- Relative entropy between finite product probability laws is the sum of the factor
divergences. -/
theorem klDiv_pi_pi {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (μ Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi μ) (Measure.pi Q) = ∑ i, klDiv (μ i) (Q i) := by
  classical
  have hmap (i : Fin n) : (Measure.pi μ).map (fun x => x i) = μ i :=
    (measurePreserving_eval μ i).map_eq
  rw [klDiv_pi_eq (Measure.pi μ) Q]
  simp_rw [hmap]
  rw [klDiv_self, zero_add]

/-! ### Conditional superadditivity -/

section Superadd

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  {K : ℕ} {Y : Fin K → Type*} [∀ k, MeasurableSpace (Y k)] [∀ k, StandardBorelSpace (Y k)]
  [∀ k, Nonempty (Y k)]

private theorem measurable_kernel_kl {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] (W Q : Kernel A B) [IsMarkovKernel W] [IsMarkovKernel Q] :
    Measurable (fun x => klDiv (W x) (Q x)) := by
  classical
  let f (z : A × B) := ENNReal.ofReal (klFun ((W.rnDeriv Q z.1 z.2).toReal))
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp
      (ENNReal.measurable_toReal.comp (Kernel.measurable_rnDeriv W Q)))
  have h (x : A) : klDiv (W x) (Q x) =
      if W x ≪ Q x then ∫⁻ y, f (x, y) ∂Q x else ⊤ := by
    rw [klDiv_eq_lintegral_klFun]
    split_ifs with ha
    · apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := W) (η := Q) (a := x)] with y hy
      simp only [f, hy]
    · rfl
  simp_rw [h]
  exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous W Q)
    (hf.lintegral_kernel_prod_right' (κ := Q)) measurable_const

/-- Conditional superadditivity of relative entropy with respect to a product reference:
for a joint law `μ` of `(X, Y₁, …, Y_K)`,
`∑ₖ D(P_{X Yₖ} ‖ P_X ⊗ Qₖ) ≤ D(P_{X Y} ‖ P_X ⊗ ∏ₖ Qₖ)`. -/
theorem klDiv_cond_superadd (μ : Measure (X × (∀ k, Y k))) [IsProbabilityMeasure μ]
    (Q : ∀ k, Measure (Y k)) [∀ k, IsProbabilityMeasure (Q k)] :
    ∑ k, klDiv (μ.map (fun p => (p.1, p.2 k))) (μ.fst.prod (Q k)) ≤
      klDiv μ (μ.fst.prod (Measure.pi Q)) := by
  classical
  set κ := μ.condKernel
  have hdis : μ.fst ⊗ₘ κ = μ := Measure.disintegrate μ κ
  have hmk (k : Fin K) : IsMarkovKernel (κ.map (fun y => y k)) :=
    Kernel.IsMarkovKernel.map _ (measurable_pi_apply k)
  have hk (k : Fin K) : μ.map (fun p => (p.1, p.2 k)) = μ.fst ⊗ₘ κ.map (fun y => y k) := by
    rw [Measure.compProd_map (measurable_pi_apply k), hdis]
    rfl
  have hL (k : Fin K) : klDiv (μ.map (fun p => (p.1, p.2 k))) (μ.fst.prod (Q k)) =
      ∫⁻ x, klDiv ((κ.map (fun y => y k)) x) (Q k) ∂μ.fst := by
    rw [hk, ← Measure.compProd_const, GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
    rfl
  have hR : klDiv μ (μ.fst.prod (Measure.pi Q)) =
      ∫⁻ x, klDiv (κ x) (Measure.pi Q) ∂μ.fst := by
    calc klDiv μ (μ.fst.prod (Measure.pi Q))
        = klDiv (μ.fst ⊗ₘ κ) (μ.fst ⊗ₘ Kernel.const X (Measure.pi Q)) := by
          rw [Measure.compProd_const, hdis]
      _ = _ := by rw [GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]; rfl
  simp_rw [hL, hR]
  have hmeas (k : Fin K) : Measurable (fun x => klDiv ((κ.map (fun y => y k)) x) (Q k)) := by
    have := measurable_kernel_kl (κ.map (fun y => y k)) (Kernel.const X (Q k))
    simpa only [Kernel.const_apply] using this
  rw [← lintegral_finsetSum _ (fun k _ => hmeas k)]
  apply lintegral_mono
  intro x
  simp only
  rw [klDiv_pi_eq (κ x) Q]
  refine le_trans ?_ le_add_self
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k _
  rw [Kernel.map_apply _ (measurable_pi_apply k)]

end Superadd

/-! ### Gaussian regression -/

/-- Closed-form relative entropy between two centered-or-shifted scalar Gaussians, in the
form used below. -/
theorem klDiv_gaussianReal_toReal (m : ℝ) {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    (klDiv (gaussianReal m s.toNNReal) (gaussianReal 0 v.toNNReal)).toReal =
      (1/2 : ℝ) * (Real.log (v / s) + s / v - 1) + m ^ 2 / (2 * v) := by
  rw [CascadeRateDistortion.cascade_gaussian_scalar_kl m 0 (Real.toNNReal_pos.mpr hs)
    (Real.toNNReal_pos.mpr hv), Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ hv.le]
  have hnn : 0 ≤ (1/2 : ℝ) * (Real.log (v / s) + (s + (m - 0) ^ 2) / v - 1) := by
    have h1 : Real.log (v / s) ≥ 1 - s / v := by
      have := Real.add_one_le_exp (Real.log (s / v))
      rw [Real.exp_log (div_pos hs hv)] at this
      have h2 : Real.log (v / s) = - Real.log (s / v) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have : (s + (m - 0) ^ 2) / v ≥ s / v := by
      apply div_le_div_of_nonneg_right _ hv.le; nlinarith [sq_nonneg m]
    nlinarith
  rw [ENNReal.toReal_ofReal hnn]
  field_simp
  ring

/-- The scalar Gaussian divergence term is nonnegative. -/
theorem gaussKLconst_nonneg {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    0 ≤ (1/2 : ℝ) * (Real.log (v / s) + s / v - 1) := by
  have := Real.add_one_le_exp (Real.log (s / v))
  rw [Real.exp_log (div_pos hs hv)] at this
  have h2 : Real.log (v / s) = - Real.log (s / v) := by rw [← Real.log_inv, inv_div]
  nlinarith

/-- Relative entropy between product Gaussians with common variance and a shifted mean. -/
theorem klDiv_vectorGaussian_toReal {n : ℕ} (m : Fin n → ℝ) {s v : ℝ} (hs : 0 < s)
    (hv : 0 < v) :
    klDiv (vectorGaussian m s.toNNReal) (vectorGaussian 0 v.toNNReal) =
      ENNReal.ofReal (n * ((1/2 : ℝ) * (Real.log (v / s) + s / v - 1)) +
        (∑ i, m i ^ 2) / (2 * v)) := by
  unfold vectorGaussian
  rw [klDiv_pi_pi]
  have hfin (i : Fin n) : klDiv (gaussianReal (m i) s.toNNReal)
      (gaussianReal ((0 : Fin n → ℝ) i) v.toNNReal) =
      ENNReal.ofReal ((1/2 : ℝ) * (Real.log (v / s) + s / v - 1) + m i ^ 2 / (2 * v)) := by
    have h := klDiv_gaussianReal_toReal (m i) hs hv
    have hne : klDiv (gaussianReal (m i) s.toNNReal) (gaussianReal 0 v.toNNReal) ≠ ⊤ := by
      rw [CascadeRateDistortion.cascade_gaussian_scalar_kl (m i) 0 (Real.toNNReal_pos.mpr hs)
        (Real.toNNReal_pos.mpr hv)]
      exact ENNReal.ofReal_ne_top
    simp only [Pi.zero_apply]
    rw [← h, ENNReal.ofReal_toReal hne]
  simp_rw [hfin]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (gaussKLconst_nonneg hs hv)
    (div_nonneg (sq_nonneg _) (by positivity)))]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div]

/-- The law of `(U, a(U) + E)` with `E` an independent centered product Gaussian is the
composition-product with a shifted Gaussian kernel. -/
theorem gaussian_regression_compProd {U : Type*} [MeasurableSpace U] {n : ℕ}
    (ν : Measure U) [IsProbabilityMeasure ν] (a : U → Fin n → ℝ) (ha : Measurable a)
    (s : ℝ≥0) :
    (ν.prod (vectorGaussian 0 s)).map (fun p => (p.1, a p.1 + p.2)) =
      ν ⊗ₘ ((Kernel.id ×ₖ Kernel.const U (vectorGaussian 0 s)).map
        (fun p => a p.1 + p.2)) := by
  have hm : Measurable (fun p : U × (Fin n → ℝ) => a p.1 + p.2) := (ha.comp measurable_fst).add
    measurable_snd
  ext A hA
  rw [Measure.map_apply (measurable_fst.prodMk hm) hA, Measure.prod_apply
    ((measurable_fst.prodMk hm) hA), Measure.compProd_apply hA]
  apply lintegral_congr
  intro x
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm (by fun_prop),
    Measure.map_apply (hm.comp (by fun_prop)) (measurable_prodMk_left hA)]
  rfl

/-- The shifted Gaussian kernel evaluates to the product Gaussian centered at `a u`. -/
theorem gaussian_shift_kernel_apply {U : Type*} [MeasurableSpace U] {n : ℕ}
    (a : U → Fin n → ℝ) (ha : Measurable a) (s : ℝ≥0) (u : U) :
    ((Kernel.id ×ₖ Kernel.const U (vectorGaussian 0 s)).map (fun p => a p.1 + p.2)) u =
      vectorGaussian (a u) s := by
  have hm : Measurable (fun p : U × (Fin n → ℝ) => a p.1 + p.2) := (ha.comp measurable_fst).add
    measurable_snd
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm (by fun_prop)]
  change (vectorGaussian (0 : Fin n → ℝ) s).map (fun z i => a u i + z i) = _
  unfold vectorGaussian
  rw [Measure.pi_map_pi (f := fun i (z : ℝ) => a u i + z)
    (fun i => (measurable_const.add measurable_id).aemeasurable)]
  have h (i : Fin n) : (gaussianReal ((0 : Fin n → ℝ) i) s).map (fun z => a u i + z) =
      gaussianReal (a u i) s := by
    simpa only [Pi.zero_apply, zero_add] using gaussianReal_map_const_add (μ := 0) (v := s) (a u i)
  exact congrArg (fun f : Fin n → Measure ℝ => Measure.pi f) (funext h)

/-- **Gaussian regression divergence.** If `E` is an independent `N(0, s I_n)` vector, the
relative entropy of the law of `(U, a(U) + E)` from `P_U ⊗ N(0, v I_n)` equals
`n · ½(ln(v/s) + s/v − 1) + E‖a(U)‖² / (2v)`. -/
theorem klDiv_gaussian_regression {U : Type*} [MeasurableSpace U] {n : ℕ}
    (ν : Measure U) [IsProbabilityMeasure ν] (a : U → Fin n → ℝ) (ha : Measurable a)
    {s v : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hint : Integrable (fun u => ∑ i, a u i ^ 2) ν) :
    klDiv ((ν.prod (vectorGaussian 0 s.toNNReal)).map (fun p => (p.1, a p.1 + p.2)))
        (ν.prod (vectorGaussian 0 v.toNNReal)) =
      ENNReal.ofReal (n * ((1/2 : ℝ) * (Real.log (v / s) + s / v - 1)) +
        (∫ u, ∑ i, a u i ^ 2 ∂ν) / (2 * v)) := by
  have hm : Measurable (fun p : U × (Fin n → ℝ) => a p.1 + p.2) := (ha.comp measurable_fst).add
    measurable_snd
  have : IsMarkovKernel ((Kernel.id ×ₖ Kernel.const U (vectorGaussian 0 s.toNNReal)).map
      (fun p => a p.1 + p.2)) := Kernel.IsMarkovKernel.map _ hm
  rw [gaussian_regression_compProd ν a ha, ← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
  simp_rw [gaussian_shift_kernel_apply a ha, Kernel.const_apply,
    klDiv_vectorGaussian_toReal _ hs hv]
  have hc := gaussKLconst_nonneg hs hv
  have hint' : Integrable (fun u => n * ((1/2 : ℝ) * (Real.log (v / s) + s / v - 1)) +
      (∑ i, a u i ^ 2) / (2 * v)) ν :=
    (integrable_const _).add (hint.div_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint'
    (Filter.Eventually.of_forall fun u => add_nonneg (by positivity)
      (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)))]
  congr 1
  rw [integral_add (integrable_const _) (hint.div_const _), integral_const, integral_div]
  simp

open Lean in
run_cmd do
  for decl in #[``klDiv_pi_pi, ``klDiv_cond_superadd, ``klDiv_gaussianReal_toReal,
      ``klDiv_vectorGaussian_toReal, ``klDiv_gaussian_regression] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
