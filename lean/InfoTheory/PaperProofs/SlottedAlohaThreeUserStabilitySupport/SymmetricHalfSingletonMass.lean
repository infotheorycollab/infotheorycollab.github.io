import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Lean.Util.CollectAxioms

/-! At access probability one half the stationary empty-state balance
gives the exact mass of a state with one packet. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem symmetric_half_singleton_of_empty_balance {q lam ρ singleMass : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hl : 0 < lam) (hρ : ρ < 1)
    (hscale : 4*lam = q*ρ)
    (hempty : 1-ρ = (1-ρ+q*singleMass)*(1-lam)^2) :
    singleMass = ρ*(1-ρ)*(2-lam)/(4*(1-lam)^2) ∧
      singleMass ≤ ρ*(2-lam)*Real.sqrt (1-ρ)/(4*(1-lam)) := by
  have hρ0 : 0 < ρ := by
    exact pos_of_mul_pos_right (show 0 < q*ρ by rw [← hscale]; positivity) hq.le
  have hLamRho : 4*lam ≤ ρ := by
    rw [hscale]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 hρ0.le
  have hL : 0 < 1-lam := by linarith only [hLamRho,hρ]
  have hL2 : 0 < 2-lam := by linarith only [hL]
  let t := Real.sqrt (1-ρ)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = 1-ρ := Real.sq_sqrt (sub_nonneg.mpr hρ.le)
  have hT : t ≤ 1-lam := by
    by_contra! hh
    have hsq := pow_lt_pow_left₀ hh hL.le (show 2 ≠ 0 by decide)
    nlinarith only [ht,hsq,hLamRho,sq_nonneg lam,hl]
  have hid : singleMass = ρ*(1-ρ)*(2-lam)/(4*(1-lam)^2) := by
    apply (eq_div_iff (show 0 < 4*(1-lam)^2 by positivity).ne').2
    apply mul_left_cancel₀ hl.ne'
    linear_combination singleMass*(1-lam)^2*hscale - ρ*hempty
  refine ⟨hid,?_⟩
  change singleMass ≤ ρ*(2-lam)*t/(4*(1-lam))
  rw [hid,← ht]
  apply (div_le_div_iff₀ (show 0 < 4*(1-lam)^2 by positivity)
    (show 0 < 4*(1-lam) by positivity)).2
  have hmult := mul_le_mul_of_nonneg_left hT
    (show 0 ≤ ρ*(2-lam)*t*4*(1-lam) by positivity)
  nlinarith only [hmult]

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_half_singleton_of_empty_balance] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
