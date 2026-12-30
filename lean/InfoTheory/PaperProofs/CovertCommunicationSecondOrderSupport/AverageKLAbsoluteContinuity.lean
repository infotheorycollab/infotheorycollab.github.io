import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageKLCapacity
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageKLSupport
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FiniteBerryEsseen

/-! The average-error KL theorem with the manuscript's absolute-continuity
assumptions and the verified finite-product approximation. -/

open InfoTheory InfoTheory.Bridge Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u v

variable {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z] [DecidableEq Y]

/-- The positive-divergence KL assertion of the average-error theorem
with unrestricted finite keys and the stated support assumptions. -/
theorem average_kl_capacity (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : AbsCont (dmcRow B true) (dmcRow B false))
    (hW : AbsCont (dmcRow W true) (dmcRow W false))
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε δ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    let C := klNats (dmcRow B true) (dmcRow B false) /
      Real.sqrt (chiSqDivergence (dmcRow W true) (dmcRow W false)) * phiRoot (1-ε) δ
    Tendsto (fun n : ℕ => Real.log (averageCovertMax B W n ε (averageKLCover W n δ)) /
      Real.sqrt (n : ℝ)) atTop (𝓝 C) := by
  classical
  let B' := restrictInnocentOutput B hB
  let W' := restrictInnocentOutput W hW
  obtain ⟨z,hz⟩ : ∃ z, W.trans true z ≠ W.trans false z := by
    by_contra! h
    apply hne
    have eq_dist (P Q : ProbDist Z) (he : P.pmf = Q.pmf) : P = Q := by
      cases P with
      | mk p hp hpsum =>
        cases Q with
        | mk q hq hqsum =>
          cases he
          rfl
    exact eq_dist _ _ (funext h)
  have hzpos : 0 < W.trans false z := by
    by_contra h
    exact hz ((dmc_row_zero_outside_innocent W hW true z h).trans
      (dmc_row_zero_outside_innocent W hW false z h).symm)
  have hrne : dmcRow W' true ≠ dmcRow W' false := by
    intro h
    exact hz (congrArg (fun Q : ProbDist (InnocentOutput W) => Q.pmf ⟨z,hzpos⟩) h)
  have hB' (y : InnocentOutput B) : 0 < B'.trans false y := y.2
  have hW' (z' : InnocentOutput W) : 0 < W'.trans false z' := z'.2
  have hχ' := chi_pos_of_ne (dmcRow W' true) (dmcRow W' false) hW' hrne
  have hD' : 0 < klNats (dmcRow B' true) (dmcRow B' false) := by
    simpa only [B', restrictInnocentOutput_kl] using hD
  simpa only [B', W', restrictInnocentOutput_kl, restrictInnocentOutput_chi,
    averageKLMax_restrict_support] using
      average_kl_capacity_full_support petrov_berryEsseen_finite petrov_berryEsseen_finite
        B' W' hB' hW' hD' hχ' hε hδ

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``average_kl_capacity
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "average_kl_capacity depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
