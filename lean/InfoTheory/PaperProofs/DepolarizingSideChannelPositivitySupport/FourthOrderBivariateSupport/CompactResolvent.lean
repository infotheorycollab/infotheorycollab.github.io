import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The BKM resolvent integral on a compact parameter interval. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open MeasureTheory Set
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private def compactShift (σ : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  (t : ℂ) • σ + ((1 - t : ℝ) : ℂ) • 1

private noncomputable def compactResolvent (σ : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  (compactShift σ t)⁻¹

private theorem compactShift_isUnit {σ : Matrix I I ℂ} (hσ : IsStrictlyPos σ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsUnit (compactShift σ t) := by
  have h : IsStrictlyPos (compactShift σ t) := by
    rcases ht.2.lt_or_eq with ht1 | ht1
    · exact posSemidef_add_smul_one_strictlyPos
        (hσ.posSemidef.smul (Complex.zero_le_real.mpr ht.1)) (sub_pos.mpr ht1)
    · simpa [compactShift, ht1] using hσ
  exact ((h.isHermitian.posDef_iff_eigenvalues_pos).2 h.eigenvalues_pos).isUnit

private theorem resolvent_inv_change {σ : Matrix I I ℂ} (hσ : IsStrictlyPos σ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    posResolvent σ (t⁻¹ - 1) = (t : ℂ) • compactResolvent σ t := by
  have ht0 := ht.1.ne'
  have ha : 0 ≤ t⁻¹ - 1 := sub_nonneg.mpr ((one_lt_inv₀ ht.1).2 ht.2).le
  have hScalar : t * (t⁻¹ - 1) = 1 - t := by field_simp
  have hQ : compactShift σ t = (t : ℂ) • (σ + ((t⁻¹ - 1 : ℝ) : ℂ) • 1) := by
    rw [compactShift, smul_add, smul_smul, ← Complex.ofReal_mul, hScalar]
  have hR : compactResolvent σ t = ((t⁻¹ : ℝ) : ℂ) • posResolvent σ (t⁻¹ - 1) := by
    apply Matrix.inv_eq_left_inv
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht0, Complex.ofReal_one, one_smul, posResolvent_mul_left hσ ha]
  rw [hR, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht0, Complex.ofReal_one, one_smul]

/-- The reciprocal substitution cancels the two resolvent factors against the Jacobian. -/
theorem bkmMetric_eq_compact_resolvent {X σ : Matrix I I ℂ}
    (hX : X.IsHermitian) (hσ : IsStrictlyPos σ) :
    bkmMetric X σ =
      ∫ t in Ioo (0 : ℝ) 1, (X * compactResolvent σ t * X * compactResolvent σ t).trace.re := by
  let T : ℝ → ℝ := fun t => t⁻¹ - 1
  have hImage : T '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact sub_pos.mpr ((one_lt_inv₀ ht.1).2 ht.2)
    · intro hs
      have hs1 : 1 < s + 1 := by linarith only [show 0 < s from hs]
      have hs0 : 0 < s + 1 := zero_lt_one.trans hs1
      refine ⟨(s + 1)⁻¹, ⟨inv_pos.mpr hs0, inv_lt_one_of_one_lt₀ hs1⟩, ?_⟩
      simp [T]
  have hInj : InjOn T (Ioo (0 : ℝ) 1) := by
    intro s _ t _ hEq
    change s⁻¹ - 1 = t⁻¹ - 1 at hEq
    exact inv_injective (by linarith)
  have hDeriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt T (-(t ^ 2)⁻¹) (Ioo 0 1) t := fun t ht =>
    ((hasDerivAt_inv ht.1.ne').sub_const 1).hasDerivWithinAt
  rw [bkmMetric_eq_resolvent_integral hX hσ, ← hImage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hDeriv hInj]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  change |-(t ^ 2)⁻¹| •
    (X * posResolvent σ (t⁻¹ - 1) * X * posResolvent σ (t⁻¹ - 1)).trace.re = _
  rw [resolvent_inv_change hσ ht]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, abs_neg, abs_inv,
    abs_of_nonneg (sq_nonneg t), ← pow_two]
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ ht.1.ne'), one_mul]

/-- The BKM metric along a smooth Hermitian family with faithful reference states is smooth. -/
theorem bkmMetric_contDiffOn {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {u : Set D} (hu : IsOpen u) {n : ℕ} {X σ : D → Matrix I I ℂ}
    (hX : ContDiffOn ℝ n X u) (hσ : ContDiffOn ℝ n σ u)
    (hHerm : ∀ z ∈ u, (X z).IsHermitian) (hPos : ∀ z ∈ u, IsStrictlyPos (σ z)) :
    ContDiffOn ℝ n (fun z => bkmMetric (X z) (σ z)) u := by
  let traceReal : Matrix I I ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp (LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap I ℂ ℂ).restrictScalars ℝ))
  let integrand (z : D) (t : ℝ) :=
    (X z * compactResolvent (σ z) t * X z * compactResolvent (σ z) t).trace.re
  have hIntegrand : ContDiffOn ℝ n integrand.uncurry (u ×ˢ Icc (0 : ℝ) 1) := by
    intro w hw
    have hXw : ContDiffAt ℝ n (fun a : D × ℝ => X a.1) w :=
      (hX.contDiffAt (hu.mem_nhds hw.1)).comp w contDiff_fst.contDiffAt
    have hσw : ContDiffAt ℝ n (fun a : D × ℝ => σ a.1) w :=
      (hσ.contDiffAt (hu.mem_nhds hw.1)).comp w contDiff_fst.contDiffAt
    have ht : ContDiffAt ℝ n (fun a : D × ℝ => (a.2 : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w contDiff_snd.contDiffAt
    have ht' : ContDiffAt ℝ n (fun a : D × ℝ => ((1 - a.2 : ℝ) : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_const.sub contDiff_snd.contDiffAt)
    have hShift : ContDiffAt ℝ n (fun a : D × ℝ => compactShift (σ a.1) a.2) w :=
      (ht.smul hσw).add (ht'.smul contDiffAt_const)
    have hUnit := compactShift_isUnit (hPos w.1 hw.1) hw.2
    have hInv : ContDiffAt ℝ n (Inv.inv : Matrix I I ℂ → Matrix I I ℂ)
        (compactShift (σ w.1) w.2) := by
      rw [show (Inv.inv : Matrix I I ℂ → Matrix I I ℂ) = Ring.inverse from
        funext fun m => Matrix.nonsing_inv_eq_ringInverse m]
      simpa only [hUnit.unit_spec] using
        (contDiffAt_ringInverse ℝ hUnit.unit :
          ContDiffAt ℝ n Ring.inverse (↑hUnit.unit : Matrix I I ℂ))
    have hR : ContDiffAt ℝ n (fun a : D × ℝ => compactResolvent (σ a.1) a.2) w :=
      hInv.comp w hShift
    exact (traceReal.contDiff.contDiffAt.comp w (((hXw.mul hR).mul hXw).mul hR)).contDiffWithinAt
  have hSmooth : ContDiffOn ℝ n (fun z => ∫ t in Ioo (0 : ℝ) 1, integrand z t) u :=
    hIntegrand.parametric_integral hu isCompact_Icc Ioo_subset_Icc_self
      (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Ioo_subset_Icc_self))
  exact hSmooth.congr fun z hz => bkmMetric_eq_compact_resolvent (hHerm z hz) (hPos z hz)

run_cmd do
  for result in #[``bkmMetric_eq_compact_resolvent, ``bkmMetric_contDiffOn] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
