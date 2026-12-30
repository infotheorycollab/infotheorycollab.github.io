import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Lean.Util.CollectAxioms

/-! The strict Bernoulli decoupling gap at equal access probability one half,
assuming the stationary axis mass has been bounded by the barrier. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- On the symmetric Bernoulli (p=1/2) slice, the axis-mass bound from
the analytic barrier is strictly below its independent-queue value. -/
theorem symmetric_bernoulli_half_gap (p₁ lam ρ π10 μ μind : ℝ)
    (hp : 0 < p₁) (hp1 : p₁ < 1) (hl : 0 < lam)
    (hρeq : ρ = 4*lam/(1-p₁)) (hρ1 : ρ < 1)
    (haxis : π10 ≤ ρ*(2-lam)*Real.sqrt (1-ρ)/(4*(1-lam)))
    (hμ : μind-μ = p₁/2*(ρ*Real.sqrt (1-ρ)/(1+Real.sqrt (1-ρ))-π10)) :
    0 < (p₁*ρ*Real.sqrt (1-ρ)/2)*
      ((1+Real.sqrt (1-ρ))⁻¹ - (2-lam)/(4*(1-lam))) ∧
    (p₁*ρ*Real.sqrt (1-ρ)/2)*
      ((1+Real.sqrt (1-ρ))⁻¹ - (2-lam)/(4*(1-lam))) ≤ μind-μ := by
  have hq : 0 < 1-p₁ := sub_pos.mpr hp1
  have hρ : 0 < ρ := by rw [hρeq]; positivity
  have hrel : 4*lam ≤ ρ := by
    rw [hρeq, le_div_iff₀ hq]
    nlinarith only [mul_nonneg hl.le hp.le]
  have hl1 : lam < 1/4 := by linarith only [hrel,hρ1]
  let t := Real.sqrt (1-ρ)
  have ht : 0 < t := Real.sqrt_pos.2 (sub_pos.mpr hρ1)
  have htq : t^2=1-ρ := Real.sq_sqrt (sub_nonneg.mpr hρ1.le)
  have hR : 0 < 2-3*lam := by linarith only [hl1]
  have h2 : 0 < 2-lam := by linarith only [hl1]
  have hm : 0 < 1-lam := by linarith only [hl1]
  have hpoly : ((2-lam)*t)^2 < (2-3*lam)^2 := by
    have hmono := mul_le_mul_of_nonneg_right hrel (sq_nonneg (2-lam))
    have hp : 0 < 4*lam*((1-lam)^2+1) := by positivity
    rw [mul_pow,htq]
    nlinarith only [hmono, hp]
  have htR : (2-lam)*t < 2-3*lam := by
    by_contra! h
    have hle := pow_le_pow_left₀ hR.le h 2
    linarith only [hle,hpoly]
  have hpos : 0 < (1+t)⁻¹-(2-lam)/(4*(1-lam)) := by
    apply sub_pos.mpr
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [htR]
  refine ⟨mul_pos (by dsimp only [t] at ht; positivity) hpos,?_⟩
  change (p₁*ρ*t/2)*((1+t)⁻¹-(2-lam)/(4*(1-lam))) ≤ μind-μ
  rw [hμ]
  have hb := mul_le_mul_of_nonneg_left (sub_le_sub_left haxis (ρ*t/(1+t)))
    (show 0 ≤ p₁/2 by positivity)
  calc
    _ = p₁/2*(ρ*t/(1+t)-ρ*(2-lam)*t/(4*(1-lam))) := by ring
    _ ≤ _ := hb

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_bernoulli_half_gap
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
