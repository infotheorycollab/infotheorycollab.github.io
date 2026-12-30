import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Pi
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.StandardGaussianChannel

/-!
# Gaussian law identities used in the converse constructions

Letter level (one time index):
* `charFun_pi_lin`: characteristic function of `∑ⱼ xⱼ cⱼ` with independent `xⱼ ~ N(0, vⱼ)`;
* `pi_lin_eq_of_quad`, `pi_lin_eq_mvG`, `pi_lin_eq_gaussianReal`: such a linear image is
  determined by its quadratic form `t ↦ ∑ⱼ vⱼ (∑ₖ Bⱼₖ tₖ)²`.

Block level (`n` time indices):
* `pi_vG_add`: coordinatewise sums of independent product Gaussians;
* `pi_pi_swap`: exchanging the two indices of a double product;
* `block_letter`: a letter-by-letter map of an i.i.d. block.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal InnerProductSpace Matrix

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

open InfoTheory.PaperProofs.MimoIcConstantDof (vectorGaussian)

section letter

theorem measurable_lin {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (c : ι → F) :
    Measurable (fun x : ι → ℝ => ∑ j, x j • c j) :=
  (continuous_finsetSum _ (fun j _ => (continuous_apply j).smul continuous_const)).measurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Characteristic function of a linear image of independent centered Gaussians. -/
theorem charFun_pi_lin {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (c : ι → E) (t : E) :
    charFun ((Measure.pi fun j => gaussianReal 0 (v j)).map (fun x => ∑ j, x j • c j)) t =
      cexp (-(∑ j, (v j : ℝ) * ⟪c j, t⟫_ℝ ^ 2) / 2) := by
  have hm : Measurable (fun x : ι → ℝ => ∑ j, x j • c j) := measurable_lin c
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have hprod : ∀ x : ι → ℝ, cexp (⟪∑ j, x j • c j, t⟫_ℝ * I) =
      ∏ j, cexp ((x j * ⟪c j, t⟫_ℝ : ℝ) * I) := by
    intro x
    rw [sum_inner, ← Complex.exp_sum]
    congr 1
    simp only [inner_smul_left, conj_trivial, ofReal_sum, ofReal_mul, Finset.sum_mul]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (f := fun j (y : ℝ) => cexp ((y * ⟪c j, t⟫_ℝ : ℝ) * I))]
  have h1 : ∀ j, ∫ y, cexp ((y * ⟪c j, t⟫_ℝ : ℝ) * I) ∂(gaussianReal 0 (v j)) =
      cexp (-((v j : ℝ) * ⟪c j, t⟫_ℝ ^ 2) / 2) := by
    intro j
    have h := charFun_gaussianReal (μ := 0) (v := v j) (⟪c j, t⟫_ℝ)
    rw [charFun_apply_real] at h
    rw [show (fun y : ℝ => cexp ((y * ⟪c j, t⟫_ℝ : ℝ) * I)) =
      fun y : ℝ => cexp (⟪c j, t⟫_ℝ * y * I) by funext y; push_cast; ring_nf, h]
    congr 1
    push_cast
    ring
  simp_rw [h1, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Characteristic function of a centered multivariate Gaussian. -/
theorem charFun_multivariateGaussian_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (t : EuclideanSpace ℝ κ) :
    charFun (multivariateGaussian 0 S) t = cexp (-(t ⬝ᵥ S *ᵥ t : ℝ) / 2) := by
  rw [charFun_multivariateGaussian hS]
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub]
  congr 1
  push_cast
  ring

private theorem inner_toLp_real {κ : Type*} [Fintype κ] (B : κ → ℝ) (t : EuclideanSpace ℝ κ) :
    ⟪(WithLp.toLp 2 B : EuclideanSpace ℝ κ), t⟫_ℝ = ∑ k, B k * t k := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem toLp_map_pi_lin {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → ℝ≥0)
    (B : ι → κ → ℝ) :
    ((Measure.pi fun j => gaussianReal 0 (v j)).map (fun x k => ∑ j, x j * B j k)).map
        (WithLp.toLp 2) =
      (Measure.pi fun j => gaussianReal 0 (v j)).map
        (fun x => ∑ j, x j • (WithLp.toLp 2 (B j) : EuclideanSpace ℝ κ)) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  ext k
  simp [Finset.sum_apply]

private theorem isProb_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

/-- Two linear images of independent centered Gaussians coincide when their quadratic forms
coincide. -/
theorem pi_lin_eq_of_quad {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    (v : ι → ℝ≥0) (B : ι → κ → ℝ) (v' : ι' → ℝ≥0) (B' : ι' → κ → ℝ)
    (hq : ∀ t : κ → ℝ, ∑ j, (v j : ℝ) * (∑ k, B j k * t k) ^ 2 =
      ∑ j, (v' j : ℝ) * (∑ k, B' j k * t k) ^ 2) :
    (Measure.pi fun j => gaussianReal 0 (v j)).map (fun x k => ∑ j, x j * B j k) =
      (Measure.pi fun j => gaussianReal 0 (v' j)).map (fun x k => ∑ j, x j * B' j k) := by
  apply (MeasurableEquiv.toLp 2 (κ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, toLp_map_pi_lin, toLp_map_pi_lin]
  have : IsProbabilityMeasure ((Measure.pi fun j => gaussianReal 0 (v j)).map
      (fun x => ∑ j, x j • (WithLp.toLp 2 (B j) : EuclideanSpace ℝ κ))) :=
    isProb_map' _ (measurable_lin _)
  have : IsProbabilityMeasure ((Measure.pi fun j => gaussianReal 0 (v' j)).map
      (fun x => ∑ j, x j • (WithLp.toLp 2 (B' j) : EuclideanSpace ℝ κ))) :=
    isProb_map' _ (measurable_lin _)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_pi_lin, charFun_pi_lin]
  simp_rw [inner_toLp_real]
  rw [hq (fun k => t k)]

/-- A linear image of independent centered Gaussians is the centered multivariate Gaussian with
the same quadratic form. -/
theorem pi_lin_eq_mvG {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : ι → ℝ≥0) (B : ι → κ → ℝ) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hq : ∀ t : κ → ℝ, ∑ j, (v j : ℝ) * (∑ k, B j k * t k) ^ 2 = t ⬝ᵥ S *ᵥ t) :
    (Measure.pi fun j => gaussianReal 0 (v j)).map (fun x k => ∑ j, x j * B j k) =
      (multivariateGaussian 0 S).map WithLp.ofLp := by
  apply (MeasurableEquiv.toLp 2 (κ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, toLp_map_pi_lin, Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : (WithLp.toLp 2 ∘ WithLp.ofLp : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) = id := by
    funext x; rfl
  rw [hid, Measure.map_id]
  have : IsProbabilityMeasure ((Measure.pi fun j => gaussianReal 0 (v j)).map
      (fun x => ∑ j, x j • (WithLp.toLp 2 (B j) : EuclideanSpace ℝ κ))) :=
    isProb_map' _ (measurable_lin _)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_pi_lin, charFun_multivariateGaussian_zero hS]
  simp_rw [inner_toLp_real]
  rw [hq (fun k => t k)]

/-- A linear image of independent centered Gaussians on the real line. -/
theorem pi_lin_eq_gaussianReal {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (c : ι → ℝ) (w : ℝ≥0)
    (hw : (w : ℝ) = ∑ j, (v j : ℝ) * c j ^ 2) :
    (Measure.pi fun j => gaussianReal 0 (v j)).map (fun x => ∑ j, x j * c j) =
      gaussianReal 0 w := by
  have hm : Measurable (fun x : ι → ℝ => ∑ j, x j * c j) := by fun_prop
  have : IsProbabilityMeasure
      ((Measure.pi fun j => gaussianReal 0 (v j)).map (fun x => ∑ j, x j * c j)) :=
    isProb_map' _ hm
  apply Measure.ext_of_charFun
  funext t
  have h := charFun_pi_lin v c t
  simp only [smul_eq_mul] at h
  rw [h, charFun_gaussianReal]
  simp only [RCLike.inner_apply, conj_trivial, ofReal_zero, mul_zero, zero_mul, zero_sub]
  congr 1
  rw [hw]
  push_cast
  rw [neg_div]
  congr 2
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

end letter

/-! ### Blocks -/

/-- Coordinatewise sum of two independent product laws. -/
theorem pi_add_prod {ι E : Type*} [Fintype ι] [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] (μ ν : ι → Measure E) [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, IsProbabilityMeasure (ν j)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun p => p.1 + p.2) =
      Measure.pi fun j => ((μ j).prod (ν j)).map (fun p => p.1 + p.2) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow E E ι μ ν
  rw [← hmp.map_eq, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  have hf : (fun p : (ι → E) × (ι → E) => p.1 + p.2) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow E E ι) = fun x j => (x j).1 + (x j).2 := by
    funext x j; rfl
  rw [hf, Measure.pi_map_pi (f := fun _ (p : E × E) => p.1 + p.2) (fun j => by fun_prop)]

/-- Sum of two independent centered Gaussian blocks. -/
theorem vG_add {n : ℕ} (u w : ℝ≥0) :
    ((vectorGaussian (0 : Fin n → ℝ) u).prod (vectorGaussian 0 w)).map (fun p => p.1 + p.2) =
      vectorGaussian 0 (u + w) := by
  unfold vectorGaussian
  rw [pi_add_prod]
  congr 1
  funext i
  have h := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := u) (v₂ := w)
  unfold Measure.conv at h
  simpa using h

/-- Sum of two independent families of centered Gaussian blocks. -/
theorem pi_vG_add {ι : Type*} [Fintype ι] {n : ℕ} (u w : ι → ℝ≥0) :
    ((Measure.pi fun j => vectorGaussian (0 : Fin n → ℝ) (u j)).prod
        (Measure.pi fun j => vectorGaussian (0 : Fin n → ℝ) (w j))).map (fun p => p.1 + p.2) =
      Measure.pi fun j => vectorGaussian (0 : Fin n → ℝ) (u j + w j) := by
  rw [pi_add_prod]
  congr 1
  funext j
  exact vG_add _ _

/-- Reindexing a product over `κ × ι` by the swap. -/
theorem pi_swap_index {ι κ : Type*} [Fintype ι] [Fintype κ] (μ : κ → ι → Measure ℝ)
    [∀ j i, IsProbabilityMeasure (μ j i)] :
    (Measure.pi fun p : κ × ι => μ p.1 p.2).map (fun f (p : ι × κ) => f p.swap) =
      Measure.pi fun p : ι × κ => μ p.2 p.1 := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun f (p : ι × κ) => f p.swap) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun p : κ × ι => s p.swap) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h p => h p.swap, fun h p => h p.swap⟩
  rw [hpre, Measure.pi_pi]
  exact Fintype.prod_equiv (Equiv.prodComm κ ι) _ _ (fun p => rfl)

/-- Exchanging the two indices of a double product. -/
theorem pi_pi_swap {ι κ : Type*} [Fintype ι] [Fintype κ] (μ : κ → ι → Measure ℝ)
    [∀ j i, IsProbabilityMeasure (μ j i)] :
    (Measure.pi fun j => Measure.pi fun i => μ j i).map (fun V i j => V j i) =
      Measure.pi fun i => Measure.pi fun j => μ j i := by
  classical
  have h1 := Measure.infinitePi_map_curry (X := ℝ) (fun j i => μ j i)
  have h2 := Measure.infinitePi_map_curry (X := ℝ) (fun i j => μ j i)
  simp only [Measure.infinitePi_eq_pi] at h1 h2
  rw [← h1, ← h2, ← pi_swap_index μ, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- A letter-by-letter map of an i.i.d. block, written receiver-major. -/
theorem block_letter {κ β : Type*} [Fintype κ] [MeasurableSpace β] {n : ℕ}
    (μ : κ → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (L : (κ → ℝ) → β)
    (hL : Measurable L) :
    (Measure.pi fun j : κ => Measure.pi fun _ : Fin n => μ j).map
        (fun V (i : Fin n) => L (fun j => V j i)) =
      Measure.pi fun _ : Fin n => (Measure.pi μ).map L := by
  have hcomp : (fun V (i : Fin n) => L (fun j => V j i)) =
      (fun x (i : Fin n) => L (x i)) ∘ (fun (V : κ → Fin n → ℝ) i j => V j i) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    pi_pi_swap (fun j (_ : Fin n) => μ j)]
  exact Measure.pi_map_pi (fun _ => hL.aemeasurable)

open Lean in
run_cmd do
  for decl in #[``charFun_pi_lin, ``pi_lin_eq_of_quad, ``pi_lin_eq_mvG, ``pi_lin_eq_gaussianReal,
      ``pi_add_prod, ``vG_add, ``pi_vG_add, ``pi_swap_index, ``pi_pi_swap, ``block_letter] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
