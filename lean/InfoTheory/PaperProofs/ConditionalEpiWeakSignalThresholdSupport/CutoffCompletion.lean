import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CutoffWitness
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.OneGaussian
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GapScaling
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianSplitAlgebra
import Lean.Util.CollectAxioms

/-!
Completion of the explicit cutoff in Theorem 3(b) and the matrix Stam corollary.

* `cutoff_fields_exist`: for non-Gaussian `W`, test fields with `δ₀ > 0` exist.
* `trace_pos_of_positive`: the trace hypothesis of `cutoff_for_tests` always holds.
* `cutoff_for_tests_right`: the explicit cutoff when the second summand is Λ-smooth.
* `matrix_stam`: `N((X+X')/√2)/N(X) ≤ N(X) det(J(X))^{1/d}` for an i.i.d. copy `X'`.

Note on the cited input `courtade E`: when `E` is the zero space the right side of the
inequality divides by `finrank ℝ E = 0`, so the proposition is false there; every result
here and in the other support modules carries `[Nontrivial E]`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real Potential Weak Ent CR
open scoped RealInnerProductSpace ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q P W : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure W]

/-- A positive definite covariance has positive trace. -/
theorem trace_pos_of_positive {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive) :
    0 < LinearMap.trace ℝ E S.toLinearMap := by
  have hd : 0 < S.toLinearMap.det :=
    lt_of_le_of_ne (det_nonneg hs) (S.isUnit_det').ne_zero.symm
  have hr : 0 < rootDet S.toLinearMap := Real.rpow_pos_of_pos hd _
  have ha := (arithmetic hs).1
  have hn : (0:ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have := hr.trans_le ha
  rwa [div_pos_iff_of_pos_right hn] at this

/-- Theorem 3(b), cutoff: for non-Gaussian `W` there are compactly supported smooth test
fields with positive objectives and `δ₀ > 0`, as required by `cutoff_for_tests`. -/
theorem cutoff_fields_exist (h : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    (hw : finiteLaw W) {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap) (hn : ¬ GaussianShape W) :
    let C := S.toLinearMap.toContinuousLinearMap
    ∃ φ ψ : E → E, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      0 < objective Q C φ ∧ 0 < objective P C ψ ∧
      0 < power Q * power P *
        ((objective Q C φ + objective P C ψ) / finrank ℝ E) - power W * power (Q ∗ P) := by
  obtain ⟨hle,heq⟩ := gaussian_maximum hw hs hc
  have hlt : power W < rootDet S.toLinearMap := lt_of_le_of_ne hle fun he => hn (heq he)
  exact choose_strict_tests (extend_scalar h) hp hq hs hlt

/-- Theorem 3(b), cutoff with the second summand Λ-smooth: the roles of the two outer
summands in `cutoff_for_tests` are exchanged, using the symmetry of the gap. -/
theorem cutoff_for_tests_right {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hq : finiteLaw Q) (hp : finiteLaw P) (hw : finiteLaw W)
    (hC : Moments (center W) S.toLinearMap.toContinuousLinearMap)
    (ht : 0 < LinearMap.trace ℝ E S.toLinearMap)
    {V : E → ℝ} (hV : Law V P) {A : E →L[ℝ] E} (hA : Upper V A)
    {p : ℝ} (hp₂ : 2 < p) (hp₃ : p ≤ 3)
    (hpM : Integrable (fun x => ‖x‖^p) (center W))
    {φ ψ : E → E} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hsφ : HasCompactSupport φ) (hsψ : HasCompactSupport ψ)
    (hx : 0 < objective Q S.toLinearMap.toContinuousLinearMap φ)
    (hy : 0 < objective P S.toLinearMap.toContinuousLinearMap ψ) :
    let C := S.toLinearMap.toContinuousLinearMap
    let τ := LinearMap.trace ℝ E (C.toLinearMap.comp A.toLinearMap)
    let δ := power P * power Q *
      ((objective P C ψ + objective Q C φ)/finrank ℝ E) - power W * power (P ∗ Q)
    let B₁ := supNorm ψ
    let B₂ := supNorm φ
    let D₁ := supNorm (fderiv ℝ ψ)
    let D₂ := supNorm (fderiv ℝ φ)
    let H₁ := supNorm (fderiv ℝ (fderiv ℝ ψ))
    let H₂ := supNorm (fderiv ℝ (fderiv ℝ φ))
    let A₁ := (rateK p B₁ D₁ H₁ + rateK p B₂ D₂ H₂) * moment (center W) p
    let A₂ := 2*(B₁*D₁+B₂*D₂)*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap)
    let t₀ := cutoff (finrank ℝ E) τ (power P * power Q) (power W * power (P ∗ Q)) A₁ A₂ p δ
    0 < δ → 0 < t₀ ∧ ∀ t > 0, t ≤ t₀ → δ/4 ≤ commonGap Q P W t := by
  intro C τ δ B₁ B₂ D₁ D₂ H₁ H₂ A₁ A₂ t₀ hδ
  obtain ⟨h₁,h₂⟩ := cutoff_for_tests (Q := P) (P := Q) (W := W) hs hp hq hw hC ht hV hA
    hp₂ hp₃ hpM hψ hφ hsψ hsφ hy hx hδ
  exact ⟨h₁, fun t ht₀ htt => (h₂ t ht₀ htt).trans_eq (commonGap_comm (Q := P) (P := Q) W t)⟩

/-- Matrix Stam corollary of the matrix reverse EPI: for an i.i.d. copy `X'` of `X`,
`N((X+X')/√2) / N(X) ≤ N(X) det(J(X))^{1/d}`. -/
theorem matrix_stam (hC : courtade E) (hq : finiteLaw Q) {J : E →ₗ[ℝ] E}
    (hJ : fisherMatrix Q J) :
    power (scaleLaw (Q ∗ Q) (√2)⁻¹) / power Q ≤ power Q * rootDet J := by
  have hb := determinant_bound hC hq hq hJ hJ
  have hpos := (hJ.positive hq).1
  have h2 : J + J = (2:ℝ) • J := (two_smul ℝ J).symm
  rw [h2, rootDet_smul hpos (by norm_num)] at hb
  have hs := scaled_power (hq.conv hq) (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)))
  rw [hs, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), div_le_iff₀ (power_pos Q)]
  have he : power Q * rootDet J * power Q = (power Q * power Q * (2 * rootDet J)) / 2 := by ring
  rw [he]
  linarith

open Lean in
run_cmd do
  for n in #[``trace_pos_of_positive, ``cutoff_fields_exist, ``cutoff_for_tests_right,
      ``matrix_stam] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
