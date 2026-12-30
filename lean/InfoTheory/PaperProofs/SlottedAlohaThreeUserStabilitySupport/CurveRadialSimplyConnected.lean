import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveRadialEquivalence
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveJordanDomain
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! The asymmetric radial domain is homeomorphic to a shifted disk. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.RadialContour

noncomputable section

open Complex Metric Set

variable (C : RadialContour)

private def diskCenter : ℝ := (C.outer - C.inner) / 2

private def diskRadius : ℝ := (C.outer + C.inner) / 2

private lemma diskCenter_pos : 0 < C.diskCenter :=
  div_pos (sub_pos.mpr C.inner_lt_outer) (by norm_num)

private lemma diskRadius_pos : 0 < C.diskRadius :=
  div_pos (add_pos (C.inner_pos.trans C.inner_lt_outer) C.inner_pos) (by norm_num)

private def diskThreshold (r : ℝ) : ℝ :=
  (r ^ 2 + C.diskCenter ^ 2 - C.diskRadius ^ 2) / (2 * C.diskCenter)

private def diskContour : RadialContour where
  inner := C.inner
  outer := C.outer
  threshold := C.diskThreshold
  inner_pos := C.inner_pos
  inner_lt_outer := C.inner_lt_outer
  continuous_threshold := by unfold diskThreshold; fun_prop
  threshold_inner := by
    unfold diskThreshold
    apply (div_eq_iff (mul_ne_zero (by norm_num) C.diskCenter_pos.ne')).mpr
    unfold diskCenter diskRadius
    ring
  threshold_outer := by
    unfold diskThreshold
    apply (div_eq_iff (mul_ne_zero (by norm_num) C.diskCenter_pos.ne')).mpr
    unfold diskCenter diskRadius
    ring
  threshold_between := by
    intro r hr
    have hden : 0 < 2 * C.diskCenter := mul_pos (by norm_num) C.diskCenter_pos
    have hL : C.diskRadius < r + C.diskCenter := by
      unfold diskRadius diskCenter
      linarith [hr.1]
    have hR : |r - C.diskCenter| < C.diskRadius := by
      apply abs_lt.mpr
      unfold diskRadius diskCenter
      constructor <;> linarith [hr.1, hr.2, C.inner_pos]
    have hLs : C.diskRadius ^ 2 < (r + C.diskCenter) ^ 2 :=
      (sq_lt_sq₀ C.diskRadius_pos.le (C.diskRadius_pos.trans hL).le).mpr hL
    have hRs : (r - C.diskCenter) ^ 2 < C.diskRadius ^ 2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) C.diskRadius_pos.le).mpr hR
    unfold diskThreshold
    exact ⟨(lt_div_iff₀ hden).mpr (by nlinarith), (div_lt_iff₀ hden).mpr (by nlinarith)⟩

private theorem diskContour_interior : C.diskContour.interiorSet =
    ball ((C.diskCenter : ℝ) : ℂ) C.diskRadius := by
  ext z
  let c := C.diskCenter
  let R := C.diskRadius
  let r := ‖z‖
  have hdist : dist z (c : ℂ) ^ 2 = r ^ 2 - 2 * c * z.re + c ^ 2 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    dsimp only [r]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hthreshold : C.diskThreshold r < z.re ↔ dist z (c : ℂ) < R := by
    rw [diskThreshold, div_lt_iff₀ (mul_pos (by norm_num) C.diskCenter_pos),
      ← sq_lt_sq₀ dist_nonneg C.diskRadius_pos.le, hdist]
    change r ^ 2 + c ^ 2 - R ^ 2 < z.re * (2 * c) ↔ r ^ 2 - 2 * c * z.re + c ^ 2 < R ^ 2
    constructor <;> intro h <;> linarith
  have hnorm : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg C.diskCenter_pos.le
  have hupper : r ≤ dist z (c : ℂ) + c := by
    calc
      r = ‖(z - (c : ℂ)) + (c : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (c : ℂ)‖ + ‖(c : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [dist_eq_norm, hnorm]
  have hlower : dist z (c : ℂ) ≤ r + c := by
    calc
      dist z (c : ℂ) = ‖z + -(c : ℂ)‖ := by rw [dist_eq_norm, sub_eq_add_neg]
      _ ≤ ‖z‖ + ‖-(c : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_neg, hnorm]
  change (r < C.outer ∧ (r < C.inner ∨ C.diskThreshold r < z.re)) ↔ dist z (c : ℂ) < R
  constructor
  · rintro ⟨_, h | h⟩
    · have he : R = C.inner + c := by dsimp [R, c, diskRadius, diskCenter]; ring
      linarith
    · exact hthreshold.mp h
  · intro h
    have he : C.outer = R + c := by dsimp [R, c, diskRadius, diskCenter]; ring
    exact ⟨by linarith, Or.inr (hthreshold.mpr h)⟩

/-- The radial domain is simply connected by its explicit homeomorphism
to a Euclidean disk. -/
theorem interiorSet_simplyConnected : IsSimplyConnected C.interiorSet := by
  have hball : ContractibleSpace (ball ((C.diskCenter : ℝ) : ℂ) C.diskRadius) :=
    (convex_ball _ _).contractibleSpace ⟨_, mem_ball_self C.diskRadius_pos⟩
  let _ : ContractibleSpace C.diskContour.interiorSet := by rw [C.diskContour_interior]; exact hball
  exact (C.rescaleHomeomorph C.diskContour rfl rfl).toHomotopyEquiv.simplyConnectedSpace

open Lean Elab Command in
run_cmd do
  let n := ``interiorSet_simplyConnected
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.RadialContour

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

open Complex Metric Set

/-- The bounded domain of the actual asymmetric kernel arcs is open and
simply connected and contains the normalization point of the disk map. -/
theorem lemma1_asymmetric_domain_simplyConnected {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      ∃ C : RadialContour, IsOpen C.interiorSet ∧ IsSimplyConnected C.interiorSet ∧
        (0 : ℂ) ∈ C.interiorSet ∧ (1 : ℂ) ∈ C.interiorSet ∧
        frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) := by
  obtain ⟨l, r, hl, hlr, hr, _, C, _, _, _, _, _, hO, _, h1, _, _, _, hF⟩ :=
    lemma1_asymmetric_jordan_domain hB1 law
  exact ⟨l, r, hl, hlr, hr, C, hO, C.interiorSet_simplyConnected,
    C.inner_ball_subset (mem_ball_self C.inner_pos), h1, hF⟩

open Lean Elab Command in
run_cmd do
  let n := ``lemma1_asymmetric_domain_simplyConnected
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
