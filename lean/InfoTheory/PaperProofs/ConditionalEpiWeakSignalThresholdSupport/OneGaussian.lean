import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianOneSummand
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.StrictDeficits
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real ProbabilityTheory Potential Weak Ent Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q P : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]

/-- The strong-EPI gap is symmetric in the two outer summands. -/
theorem commonGap_comm (W : Measure E) [IsProbabilityMeasure W] (t : ℝ) :
    commonGap Q P W t = commonGap P Q W t := by
  unfold commonGap
  rw [Measure.conv_comm Q P, mul_comm (power (signal W Q t).snd), mul_comm (power Q)]

/-- Theorem 3(a), strict form: if the right summand is Gaussian and the left one is
not, the matrix reverse EPI is strict. -/
theorem gaussian_right_strict (hC : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    [IsGaussian P] {S : E ≃ₗ[ℝ] E} (hS : S.toLinearMap.IsPositive)
    (hCov : Moments (center P) S.toLinearMap.toContinuousLinearMap)
    {J K : E →ₗ[ℝ] E} (hJ : fisherMatrix Q J) (hK : fisherMatrix P K) (hn : ¬ IsGaussian Q) :
    power (Q ∗ P) < power Q * power P * rootDet (J + K) :=
  lt_of_le_of_ne (determinant_bound hC hq hp hJ hK)
    (fun he => hn (gaussian_right_rigidity hC hq hp hS hCov hJ hK he))

/-- Theorem 3(b): with one Gaussian and one non-Gaussian outer summand, the quadratic
slope of the strong-EPI gap is strictly positive, for every common summand with
positive definite covariance (Gaussian or not). -/
theorem strict_slope_one_gaussian (hC : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    [IsGaussian P] {S : E ≃ₗ[ℝ] E} (hS : S.toLinearMap.IsPositive)
    (hCov : Moments (center P) S.toLinearMap.toContinuousLinearMap)
    {J K : E →ₗ[ℝ] E} (hJ : fisherMatrix Q J) (hK : fisherMatrix P K) (hn : ¬ IsGaussian Q)
    {W : Measure E} [IsProbabilityMeasure W] (hw : finiteLaw W)
    {C : E ≃ₗ[ℝ] E} (hc : C.toLinearMap.IsPositive)
    (hcW : Moments (center W) C.toLinearMap.toContinuousLinearMap) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), a ≤ commonGap Q P W t := by
  obtain ⟨T,hT,hTe⟩ := sum_equiv hq hp hJ hK
  exact strict_slope_of_deficit hC hq hp hJ hK hw hc hT hTe hcW
    (Or.inl (gaussian_right_strict hC hq hp hS hCov hJ hK hn))

open Lean in
run_cmd do
  for n in #[``commonGap_comm, ``gaussian_right_strict, ``strict_slope_one_gaussian] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
