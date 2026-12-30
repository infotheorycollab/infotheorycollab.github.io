import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A bounded holomorphic function on a rectangle has a primitive
which extends continuously to the closed rectangle. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Metric MeasureTheory Set
open scoped Interval NNReal

private theorem wedge_additivity_on_box {S T : Set ℝ} (hS : OrdConnected S)
    (hT : OrdConnected T) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (S ×ℂ T))
    {p z w : ℂ} (hp : p ∈ S ×ℂ T) (hz : z ∈ S ×ℂ T) (hw : w ∈ S ×ℂ T) :
    wedgeIntegral p w f - wedgeIntegral p z f = wedgeIntegral z w f := by
  have hH {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ T) :
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume a b := by
    refine (hf.continuousOn.comp (by fun_prop) ?_).intervalIntegrable
    intro x hx
    exact ⟨by simpa [Complex.add_re, Complex.mul_re] using hS.uIcc_subset ha hb hx,
      by simpa [Complex.add_im, Complex.mul_im] using hc⟩
  have hV {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ T) (hc : c ∈ T) :
      IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume b c := by
    refine (hf.continuousOn.comp (by fun_prop) ?_).intervalIntegrable
    intro y hy
    exact ⟨by simpa [Complex.add_re, Complex.mul_re] using ha,
      by simpa [Complex.add_im, Complex.mul_im] using hT.uIcc_subset hb hc hy⟩
  have hr : Rectangle ⟨z.re, p.im⟩ ⟨w.re, z.im⟩ ⊆ S ×ℂ T := by
    intro t ht
    exact ⟨hS.uIcc_subset hz.1 hw.1 ht.1, hT.uIcc_subset hp.2 hz.2 ht.2⟩
  have hzer := hf.isConservativeOn ⟨z.re, p.im⟩ ⟨w.re, z.im⟩ hr
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] at hzer
  change (∫ x in z.re..w.re, f ((x : ℂ) + (p.im : ℂ) * I)) -
    (∫ x in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * I)) +
    I • (∫ y in p.im..z.im, f ((w.re : ℂ) + (y : ℂ) * I)) -
    I • (∫ y in p.im..z.im, f ((z.re : ℂ) + (y : ℂ) * I)) = 0 at hzer
  unfold wedgeIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals (hH hp.1 hz.1 hp.2) (hH hz.1 hw.1 hp.2),
    ← intervalIntegral.integral_add_adjacent_intervals (hV hw.1 hp.2 hz.2) (hV hw.1 hz.2 hw.2),
    smul_add]
  linear_combination hzer

/-- A bounded holomorphic function on an open box is the derivative of a
continuous function on the whole plane, with the derivative asserted on
the open box. -/
theorem aloha_bounded_box_primitive {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d))
    {M : ℝ≥0} (hM : ∀ z ∈ Ioo a b ×ℂ Ioo c d, ‖f z‖₊ ≤ M) :
    ∃ F : ℂ → ℂ, Continuous F ∧ ∀ z ∈ Ioo a b ×ℂ Ioo c d, HasDerivAt F (f z) z := by
  let U := Ioo a b ×ℂ Ioo c d
  let p : ℂ := ⟨(a + b) / 2, (c + d) / 2⟩
  have hp : p ∈ U := by change _ ∧ _; constructor <;> constructor <;> dsimp [p] <;> linarith
  have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  let G := fun z => wedgeIntegral p z f
  have hDer (z : ℂ) (hz : z ∈ U) : HasDerivAt G (f z) z := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    have hDf := hf.mono hball
    have hLoc := hDf.isConservativeOn.hasDerivAt_wedgeIntegral hDf.continuousOn (mem_ball_self hr)
    have hL := hLoc.const_add (G z)
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz] with w hw
    have he := wedge_additivity_on_box ordConnected_Ioo ordConnected_Ioo hf hp hz hw
    change G w - G z = wedgeIntegral z w f at he
    change G w = G z + wedgeIntegral z w f
    rw [← he]
    abel
  have hconv : Convex ℝ U := by
    change Convex ℝ (Ioo a b ×ℂ Ioo c d)
    rw [← convexHull_eq_self, Complex.convexHull_reProdIm,
      (convex_Ioo a b).convexHull_eq, (convex_Ioo c d).convexHull_eq]
  have hLip : LipschitzOnWith M G U := hconv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun z hz => (hDer z hz).hasDerivWithinAt) hM
  obtain ⟨F, hF, hEq⟩ := hLip.extend_finite_dimension
  refine ⟨F, hF.continuous, fun z hz => (hDer z hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [hU.mem_nhds hz] with w hw
  exact (hEq hw).symm

open Lean Elab Command in
run_cmd do
  let n := ``aloha_bounded_box_primitive
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
