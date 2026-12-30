import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveRadialDomain
import Mathlib.Topology.Piecewise

/-! A radius-preserving homeomorphism between radial sector domains with
the same extreme radii. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.RadialContour

noncomputable section

open Complex Filter Metric Set Topology

private def width (C : RadialContour) (r : ℝ) : ℝ := r - C.threshold r

private def gain (C D : RadialContour) (z : ℂ) : ℝ := D.width ‖z‖ / C.width ‖z‖

private def imageReal (C D : RadialContour) (z : ℂ) : ℝ :=
  ‖z‖ - gain C D z * (‖z‖ - z.re)

private def heightFactor (C D : RadialContour) (z : ℂ) : ℝ :=
  gain C D z * (‖z‖ + imageReal C D z) / (‖z‖ + z.re)

private def sectorMap (C D : RadialContour) (z : ℂ) : ℂ :=
  (imageReal C D z : ℂ) + ((z.im * Real.sqrt (heightFactor C D z) : ℝ) : ℂ) * Complex.I

private lemma sectorMap_re (C D : RadialContour) (z : ℂ) : (sectorMap C D z).re = imageReal C D z := by
  simp [sectorMap, Complex.mul_re]

private lemma sectorMap_im (C D : RadialContour) (z : ℂ) :
    (sectorMap C D z).im = z.im * Real.sqrt (heightFactor C D z) := by
  simp [sectorMap, Complex.mul_im]

/-- The inner disk is fixed, and each intermediate circle is mapped by
linearly rescaling its horizontal width. -/
def rescale (C D : RadialContour) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ C.inner then z else sectorMap C D z

private lemma threshold_bounds (C : RadialContour) {r : ℝ} (hr : r ∈ Ico C.inner C.outer) :
    -r ≤ C.threshold r ∧ C.threshold r < r := by
  rcases eq_or_lt_of_le hr.1 with h | h
  · rw [← h, C.threshold_inner]
    exact ⟨le_rfl, by linarith [C.inner_pos]⟩
  · obtain ⟨h1, h2⟩ := C.threshold_between r ⟨h, hr.2⟩
    exact ⟨h1.le, h2⟩

private lemma width_pos (C : RadialContour) {r : ℝ} (hr : r ∈ Ico C.inner C.outer) :
    0 < C.width r := sub_pos.mpr (C.threshold_bounds hr).2

private lemma threshold_lt_re (C : RadialContour) {z : ℂ} (hz : z ∈ C.interiorSet)
    (hr : C.inner ≤ ‖z‖) : C.threshold ‖z‖ < z.re :=
  hz.2.resolve_left hr.not_gt

private lemma radius_add_re_pos (C : RadialContour) {z : ℂ} (hz : z ∈ C.interiorSet)
    (hr : C.inner ≤ ‖z‖) : 0 < ‖z‖ + z.re := by
  linarith [(C.threshold_bounds ⟨hr, hz.1⟩).1, C.threshold_lt_re hz hr]

private lemma sectorMap_data (C D : RadialContour) (hI : C.inner = D.inner)
    (hO : C.outer = D.outer) {z : ℂ} (hz : z ∈ C.interiorSet) (hr : C.inner ≤ ‖z‖) :
    ‖sectorMap C D z‖ = ‖z‖ ∧ sectorMap C D z ∈ D.interiorSet ∧
      0 < gain C D z ∧ 0 < heightFactor C D z := by
  let r := ‖z‖
  let a := z.re
  let w := sectorMap C D z
  let k := gain C D z
  let A := imageReal C D z
  let B := heightFactor C D z
  have hC : r ∈ Ico C.inner C.outer := ⟨hr, hz.1⟩
  have hD : r ∈ Ico D.inner D.outer := by simpa [← hI, ← hO] using hC
  have hCW := C.width_pos hC
  have hDW := D.width_pos hD
  have hk : 0 < k := div_pos hDW hCW
  have hkw : k * C.width r = D.width r := div_mul_cancel₀ _ hCW.ne'
  have hAa : A = r - k * (r - a) := rfl
  have hAle : A ≤ r := by
    rw [hAa]
    linarith [mul_nonneg hk.le (sub_nonneg.mpr (Complex.re_le_norm z))]
  have hAD : D.threshold r < A := by
    have hlt : r - a < C.width r := by dsimp [width, a]; linarith [C.threshold_lt_re hz hr]
    dsimp only [width] at hkw hlt
    have hmul := mul_lt_mul_of_pos_left hlt hk
    rw [hkw] at hmul
    linarith
  have hAP : 0 < r + A := by linarith [(D.threshold_bounds hD).1]
  have haP : 0 < r + a := C.radius_add_re_pos hz hr
  have hB : 0 < B := div_pos (mul_pos hk hAP) haP
  have haSq : z.im ^ 2 = (r - a) * (r + a) := by
    have he : r ^ 2 = a ^ 2 + z.im ^ 2 := by
      dsimp only [r, a]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    linear_combination -he
  have hIm : w.im ^ 2 = (r - A) * (r + A) := by
    rw [sectorMap_im, mul_pow, Real.sq_sqrt hB.le, haSq]
    change (r - a) * (r + a) * (k * (r + A) / (r + a)) = (r - A) * (r + A)
    rw [hAa]
    field_simp [haP.ne']
    ring
  have hN : ‖w‖ = r := by
    have hsq : ‖w‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sectorMap_re]
      change A * A + w.im * w.im = r ^ 2
      linear_combination hIm
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.ge)
  refine ⟨hN, ?_, hk, hB⟩
  change ‖w‖ < D.outer ∧ (‖w‖ < D.inner ∨ D.threshold ‖w‖ < w.re)
  rw [hN, sectorMap_re]
  exact ⟨hD.2, Or.inr hAD⟩

private lemma sectorMap_at_inner (C D : RadialContour) (hI : C.inner = D.inner)
    {z : ℂ} (hz : z ∈ C.interiorSet) (h : ‖z‖ = C.inner) : sectorMap C D z = z := by
  have hpos := C.width_pos (show ‖z‖ ∈ Ico C.inner C.outer from ⟨h.ge, hz.1⟩)
  have hK : gain C D z = 1 := by
    have heq : D.threshold ‖z‖ = C.threshold ‖z‖ := by
      rw [h, C.threshold_inner, hI, D.threshold_inner]
    unfold gain width
    rw [heq]
    exact div_self hpos.ne'
  have hA : imageReal C D z = z.re := by unfold imageReal; rw [hK, one_mul]; ring
  have hB : heightFactor C D z = 1 := by
    unfold heightFactor
    rw [hK, hA, one_mul, div_self (C.radius_add_re_pos hz h.ge).ne']
  exact Complex.ext ((sectorMap_re C D z).trans hA) (by rw [sectorMap_im, hB, Real.sqrt_one, mul_one])

private lemma sectorMap_continuousAt (C D : RadialContour)
    {z : ℂ} (hz : z ∈ C.interiorSet) (hr : C.inner ≤ ‖z‖) :
    ContinuousAt (sectorMap C D) z := by
  have hC := (C.continuous_threshold.comp continuous_norm).continuousAt (x := z)
  have hD := (D.continuous_threshold.comp continuous_norm).continuousAt (x := z)
  have hden : ‖z‖ - C.threshold ‖z‖ ≠ 0 := (C.width_pos ⟨hr, hz.1⟩).ne'
  have hpos := (C.radius_add_re_pos hz hr).ne'
  unfold sectorMap heightFactor imageReal gain width
  fun_prop (disch := first | assumption | positivity)

private lemma continuousOn_rescale (C D : RadialContour) (hI : C.inner = D.inner) :
    ContinuousOn (rescale C D) C.interiorSet := by
  let T : Set ℂ := {z | ‖z‖ ≤ C.inner}
  have hT : IsClosed T := isClosed_le continuous_norm continuous_const
  have hge : closure Tᶜ ⊆ {z : ℂ | C.inner ≤ ‖z‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro z hz
    change ¬ ‖z‖ ≤ C.inner at hz
    exact (lt_of_not_ge hz).le
  unfold rescale
  apply ContinuousOn.if (s := C.interiorSet) (p := fun z => ‖z‖ ≤ C.inner)
  · rintro z ⟨hz, hfr⟩
    change z ∈ frontier T at hfr
    rw [frontier_eq_closure_inter_closure, hT.closure_eq] at hfr
    exact (sectorMap_at_inner C D hI hz (le_antisymm hfr.1 (hge hfr.2))).symm
  · exact continuous_id.continuousOn
  · intro z hz
    exact (sectorMap_continuousAt C D hz.1 (hge hz.2)).continuousWithinAt

private lemma rescale_mem (C D : RadialContour) (hI : C.inner = D.inner)
    (hO : C.outer = D.outer) {z : ℂ} (hz : z ∈ C.interiorSet) : rescale C D z ∈ D.interiorSet := by
  rcases lt_trichotomy ‖z‖ C.inner with h | h | h
  · rw [rescale, if_pos h.le]
    exact D.inner_ball_subset (mem_ball_zero_iff.mpr (h.trans_eq hI))
  · rw [rescale, if_pos h.le, ← sectorMap_at_inner C D hI hz h]
    exact (sectorMap_data C D hI hO hz h.ge).2.1
  · rw [rescale, if_neg h.not_ge]
    exact (sectorMap_data C D hI hO hz h.le).2.1

private lemma sectorMap_inverse (C D : RadialContour) (hI : C.inner = D.inner)
    (hO : C.outer = D.outer) {z : ℂ} (hz : z ∈ C.interiorSet) (hr : C.inner ≤ ‖z‖) :
    sectorMap D C (sectorMap C D z) = z := by
  let w := sectorMap C D z
  obtain ⟨hN, hw, hk, hB⟩ := sectorMap_data C D hI hO hz hr
  have hrW : D.inner ≤ ‖w‖ := by rwa [← hI, hN]
  obtain ⟨_, _, hk', hB'⟩ := sectorMap_data D C hI.symm hO.symm hw hrW
  have hCW := (C.width_pos ⟨hr, hz.1⟩).ne'
  have hDW : D.width ‖z‖ ≠ 0 := (D.width_pos ⟨hI ▸ hr, hO ▸ hz.1⟩).ne'
  have hK : gain D C w * gain C D z = 1 := by
    unfold gain
    rw [hN]
    field_simp [hCW, hDW]
  have hA : imageReal D C w = z.re := by
    unfold imageReal
    rw [hN, sectorMap_re]
    change ‖z‖ - gain D C w * (‖z‖ - (‖z‖ - gain C D z * (‖z‖ - z.re))) = z.re
    rw [sub_sub_cancel, ← mul_assoc, hK, one_mul, sub_sub_cancel]
  have hpz := (C.radius_add_re_pos hz hr).ne'
  have hpw := (D.radius_add_re_pos hw hrW).ne'
  have hP : heightFactor C D z * heightFactor D C w = 1 := by
    unfold heightFactor
    rw [hN, hA, ← sectorMap_re C D z]
    have hpw' : ‖z‖ + w.re ≠ 0 := by rwa [← hN]
    calc
      _ = D.gain C w * C.gain D z := by field_simp [hpz, hpw']; ring
      _ = 1 := hK
  apply Complex.ext
  · exact (sectorMap_re D C w).trans hA
  · rw [sectorMap_im D C w, sectorMap_im C D z, mul_assoc, ← Real.sqrt_mul hB.le, hP,
      Real.sqrt_one, mul_one]

private lemma rescale_inverse (C D : RadialContour) (hI : C.inner = D.inner)
    (hO : C.outer = D.outer) {z : ℂ} (hz : z ∈ C.interiorSet) :
    rescale D C (rescale C D z) = z := by
  by_cases h : ‖z‖ ≤ C.inner
  · have h' : ‖z‖ ≤ D.inner := h.trans_eq hI
    simp only [rescale, if_pos h, if_pos h']
  · obtain ⟨hN, _, _, _⟩ := sectorMap_data C D hI hO hz (le_of_not_ge h)
    have h' : ¬ ‖sectorMap C D z‖ ≤ D.inner := by rwa [hN, ← hI]
    simpa only [rescale, if_neg h, if_neg h'] using
      sectorMap_inverse C D hI hO hz (le_of_not_ge h)

/-- Two radial sector domains with matching inner and outer radii are
homeomorphic by the explicit width rescaling. -/
def rescaleHomeomorph (C D : RadialContour) (hI : C.inner = D.inner)
    (hO : C.outer = D.outer) : C.interiorSet ≃ₜ D.interiorSet :=
  { toFun := fun z => ⟨rescale C D z.1, rescale_mem C D hI hO z.2⟩
    invFun := fun z => ⟨rescale D C z.1, rescale_mem D C hI.symm hO.symm z.2⟩
    left_inv := fun z => Subtype.ext (rescale_inverse C D hI hO z.2)
    right_inv := fun z => Subtype.ext (rescale_inverse D C hI.symm hO.symm z.2)
    continuous_toFun :=
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_rescale C D hI)).subtype_mk _
    continuous_invFun :=
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_rescale D C hI.symm)).subtype_mk _ }

open Lean Elab Command in
run_cmd do
  let n := ``rescaleHomeomorph
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.RadialContour
