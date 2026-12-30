import Mathlib.Analysis.Complex.HasPrimitives

/-! Holomorphic gluing across a real interval by splitting Cauchy
rectangles. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex MeasureTheory Set
open scoped Interval

private def rectangleIntegral (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * I)) +
    I • (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) -
    I • (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * I))

/-- A continuous function which is holomorphic off the real line is
holomorphic on the whole open set. -/
theorem aloha_analytic_line_glue {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : ContinuousOn F U)
    (hD : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ F z) : DifferentiableOn ℂ F U := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨fun z w hw => ?_, hF⟩
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  change rectangleIntegral F z.re w.re z.im w.im = 0
  let a := z.re
  let b := w.re
  let c := z.im
  let d := w.im
  change [[a, b]] ×ℂ [[c, d]] ⊆ U at hw
  change rectangleIntegral F a b c d = 0
  have hz (s t : ℝ) (hs : [[s, t]] ⊆ [[c, d]])
      (hne : ∀ y ∈ Ioo (min s t) (max s t), y ≠ 0) :
      rectangleIntegral F a b s t = 0 := by
    have hrect : [[a, b]] ×ℂ [[s, t]] ⊆ U :=
      fun _ h => hw ⟨h.1, hs h.2⟩
    exact Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      F ⟨a, s⟩ ⟨b, t⟩ (hF.mono hrect)
      (fun q hq => (hD q
        (hrect ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩) (hne q.im hq.2)).differentiableWithinAt)
  by_cases hmid : (0 : ℝ) ∈ Ioo (min c d) (max c d)
  · have hm : (0 : ℝ) ∈ [[c, d]] := Ioo_subset_Icc_self hmid
    have hc := hz c 0 (uIcc_subset_uIcc_left hm) (by
      intro y hy he
      rw [he] at hy
      rcases le_or_gt c 0 with hn | hp
      · exact (not_lt_of_ge (max_le hn le_rfl)) hy.2
      · exact (not_lt_of_ge (le_min hp.le le_rfl)) hy.1)
    have hd := hz 0 d (uIcc_subset_uIcc_right hm) (by
      intro y hy he
      rw [he] at hy
      rcases le_or_gt d 0 with hn | hp
      · exact (not_lt_of_ge (max_le le_rfl hn)) hy.2
      · exact (not_lt_of_ge (le_min le_rfl hp.le)) hy.1)
    have hInt {x : ℝ} (hx : x ∈ [[a, b]]) {s t : ℝ} (hst : [[s, t]] ⊆ [[c, d]]) :
        IntervalIntegrable (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * I)) volume s t := by
      refine (hF.comp (by fun_prop) ?_).intervalIntegrable
      intro y hy
      apply hw
      exact ⟨by simpa [Complex.add_re, Complex.mul_re] using hx,
        by simpa [Complex.add_im, Complex.mul_im] using hst hy⟩
    have hsplit {x : ℝ} (hx : x ∈ [[a, b]]) :
        (∫ y in c..0, F ((x : ℂ) + (y : ℂ) * I)) +
          (∫ y in 0..d, F ((x : ℂ) + (y : ℂ) * I)) =
          ∫ y in c..d, F ((x : ℂ) + (y : ℂ) * I) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hInt hx (uIcc_subset_uIcc_left hm)) (hInt hx (uIcc_subset_uIcc_right hm))
    unfold rectangleIntegral at hc hd ⊢
    rw [← hsplit (x := a) left_mem_uIcc, ← hsplit (x := b) right_mem_uIcc]
    simp only [smul_add]
    linear_combination hc + hd
  · exact hz c d Subset.rfl (by intro y hy he; exact hmid (he ▸ hy))

open Lean Elab Command in
run_cmd do
  let n := ``aloha_analytic_line_glue
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
