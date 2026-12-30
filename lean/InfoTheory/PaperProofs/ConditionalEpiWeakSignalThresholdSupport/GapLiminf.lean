import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FullSlope
import Mathlib.Data.EReal.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Filter Real Weak Ent
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q P W : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure W]

theorem coe_le_liminf_of_eventual_lower {Ω : Type*} {l : Filter Ω} {f : Ω → ℝ} {c : ℝ}
    (h : ∀ r < c, ∀ᶠ t in l, r ≤ f t) :
    (c : EReal) ≤ liminf (fun t => (f t : EReal)) l := by
  by_contra! hbad
  obtain ⟨r,hr,hc⟩ := EReal.exists_between_coe_real hbad
  apply (not_lt_of_ge ?_) hr
  rw [liminf_eq]
  exact le_sSup ((h r (EReal.coe_lt_coe_iff.mp hc)).mono
    (fun _ hle => EReal.coe_le_coe_iff.mpr hle))

theorem finite_fisher_gap_liminf (hp : finiteLaw P) (hq : finiteLaw Q) (hw : finiteLaw W)
    {C : E →L[ℝ] E} (hc : Moments (center W) C) (hC : C.IsPositive) (hn : C ≠ 0)
    (hX : CR.fisher Q C ≠ ∞) (hY : CR.fisher P C ≠ ∞) :
    (↑(power Q * power P * (((CR.fisher Q C).toReal + (CR.fisher P C).toReal) /
      finrank ℝ E) - power W * power (Q ∗ P)) : EReal) ≤
      liminf (fun t => (commonGap Q P W t : EReal)) (𝓝[>] (0:ℝ)) :=
  coe_le_liminf_of_eventual_lower fun _ hr => finite_slope_exact hp hq hw hc hC hn hX hY hr

theorem infinite_fisher_gap_liminf (hp : finiteLaw P) (hq : finiteLaw Q) (hw : finiteLaw W)
    {C : E →L[ℝ] E} (hc : Moments (center W) C) (hC : C.IsPositive) (hn : C ≠ 0)
    (hT : CR.fisher Q C = ∞ ∨ CR.fisher P C = ∞) :
    liminf (fun t => (commonGap Q P W t : EReal)) (𝓝[>] (0:ℝ)) = ⊤ := by
  apply eq_top_iff.mpr
  by_contra! hbad
  obtain ⟨r,hr,_⟩ := EReal.exists_between_coe_real hbad
  apply (not_lt_of_ge ?_) hr
  rw [liminf_eq]
  exact le_sSup ((infinite_slope_exact hp hq hw hc hC hn hT r).mono
    (fun _ hle => EReal.coe_le_coe_iff.mpr hle))

theorem covariance_gap_liminf (h : courtade E) (hp : finiteLaw P) (hq : finiteLaw Q)
    (hw : finiteLaw W) {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap) :
    (↑(power (Q ∗ P) * (rootDet S.toLinearMap - power W)) : EReal) ≤
      liminf (fun t => (commonGap Q P W t : EReal)) (𝓝[>] (0:ℝ)) :=
  coe_le_liminf_of_eventual_lower fun _ hr => covariance_slope_floor h hp hq hw hs hc hr

open Lean in
run_cmd do
  for n in #[``coe_le_liminf_of_eventual_lower, ``finite_fisher_gap_liminf,
      ``infinite_fisher_gap_liminf, ``covariance_gap_liminf] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
