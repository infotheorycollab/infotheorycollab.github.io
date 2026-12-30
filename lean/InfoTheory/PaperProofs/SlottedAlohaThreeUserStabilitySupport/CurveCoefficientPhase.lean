import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveJordanDomain
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.IndexZero
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.MonomialBarrierArc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The exact kernel coefficient has index zero on the complete
asymmetric Jordan contour, including its two real endpoints. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

open Complex Set

theorem aloha_asymmetric_coefficient_phase {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < P.yMax law)
    (hneg : ∀ y ∈ Ioo l r, P.discX law y < 0)
    (hL : ∃ t : ℝ, t < 0 ∧ P.xPlusCurve law l = (t : ℂ))
    (hR : ∃ t : ℝ, 1 < t ∧ P.xPlusCurve law r = (t : ℂ)) :
    (∀ y ∈ Icc l r,
      let c := P.bcCoeff (P.xPlusCurve law y) y
      0 < c.re ∧ 0 < (P.bcCoeff (starRingEnd ℂ (P.xPlusCurve law y)) y).re ∧
        |Complex.arg c| < Real.pi / 2 ∧
        Complex.arg (P.bcCoeff (starRingEnd ℂ (P.xPlusCurve law y)) y) = -Complex.arg c) ∧
    Complex.arg (P.bcCoeff (P.xPlusCurve law l) l) = 0 ∧
    Complex.arg (P.bcCoeff (P.xPlusCurve law r) r) = 0 := by
  have hConj (x : ℂ) (y : ℝ) :
      P.bcCoeff (starRingEnd ℂ x) y = starRingEnd ℂ (P.bcCoeff x y) := by
    simp [bcCoeff, map_inv₀, map_div₀, map_sub, map_mul]
  have hEnd (x y : ℝ) (hx : x < 0 ∨ 1 < x) (hy : y ∈ Ioo (0 : ℝ) 1) :
      0 < (P.bcCoeff (x : ℂ) y).re ∧ Complex.arg (P.bcCoeff (x : ℂ) y) = 0 := by
    obtain ⟨hp, hi⟩ := lemma3_coeff_real_positive_at_endpoints (P := P) hx hy
    refine ⟨hp, ?_⟩
    have he : (((P.bcCoeff (x : ℂ) y).re : ℝ) : ℂ) = P.bcCoeff (x : ℂ) y :=
      Complex.ext (by simp) (by simp [hi])
    rw [← he]
    exact Complex.arg_ofReal_of_nonneg hp.le
  have hr1 := hr.trans_le (yMax_le_one law)
  obtain ⟨xL, hxL, hxLeq⟩ := hL
  obtain ⟨xR, hxR, hxReq⟩ := hR
  have hLeft := hEnd xL l (Or.inl hxL) ⟨hl, hlr.trans hr1⟩
  have hRight := hEnd xR r (Or.inr hxR) ⟨hl.trans hlr, hr1⟩
  refine ⟨?_, by simpa only [hxLeq] using hLeft.2, by simpa only [hxReq] using hRight.2⟩
  intro y hy
  dsimp only
  have hc : 0 < (P.bcCoeff (P.xPlusCurve law y) (y : ℂ)).re := by
    rcases eq_or_lt_of_le hy.1 with he | he
    · simpa only [← he, hxLeq] using hLeft.1
    rcases eq_or_lt_of_le hy.2 with he' | he'
    · simpa only [he', hxReq] using hRight.1
    have hxy := thm2_kernel_upper_arc hB1 law (hl.trans he) (he'.trans hr1)
      (hneg y ⟨he, he'⟩)
    exact lemma3_re_coeff_pos hB1 law hxy.1 (hl.trans he) (he'.trans hr) hxy.2.1
  rw [hConj, Complex.conj_re, Complex.arg_conj]
  have hp := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc)
  refine ⟨hc, hc, hp, if_neg ?_⟩
  intro h
  rw [h, abs_of_pos Real.pi_pos] at hp
  linarith [Real.pi_pos]

open Lean Elab Command in
run_cmd do
  let n := ``aloha_asymmetric_coefficient_phase
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
