import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! A uniform entropy bound for the randomized binary tail gate. -/

open Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Information carried by a binary gate that always fires on the rare
event and otherwise fires with probability ρ is at most p(log(1/ρ)+log 2). -/
theorem binary_tail_gate_entropy_bound {p ρ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    Real.binEntropy (ρ+(1-ρ)*p) - (1-p)*Real.binEntropy ρ ≤
      p * (-Real.log ρ + Real.log 2) := by
  let f := fun x : ℝ => Real.binEntropy x + Real.log ρ * x
  have hd (x : ℝ) (hx : x ∈ Ioo ρ 1) :
      HasDerivAt f (Real.log (1-x) - Real.log x + Real.log ρ) x := by
    have hh := (Real.hasDerivAt_binEntropy (hρ₀.trans hx.1).ne' hx.2.ne).add
      ((hasDerivAt_id x).const_mul (Real.log ρ))
    change HasDerivAt f (Real.log (1-x) - Real.log x + Real.log ρ * 1) x at hh
    simpa only [mul_one] using hh
  have ha : AntitoneOn f (Icc ρ 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (Real.binEntropy_continuous.add (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      have hl := Real.log_le_log hρ₀ hx.1.le
      have hn := Real.log_nonpos (sub_nonneg.mpr hx.2.le)
        (sub_le_self _ (hρ₀.trans hx.1).le)
      linarith
  let q := ρ+(1-ρ)*p
  have hq₀ : ρ ≤ q := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hρ₁.le) hp₀)
  have hq₁ : q ≤ 1 := by
    dsimp [q]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hρ₁.le) (sub_nonneg.mpr hp₁)]
  have h := ha ⟨le_rfl,hρ₁.le⟩ ⟨hq₀,hq₁⟩ hq₀
  change Real.binEntropy q + Real.log ρ*q ≤ Real.binEntropy ρ + Real.log ρ*ρ at h
  have hm : 0 ≤ -(Real.log ρ) := neg_nonneg.mpr (Real.log_nonpos hρ₀.le hρ₁.le)
  have hcoef : q-ρ ≤ p := by
    dsimp [q]
    nlinarith only [mul_nonneg hρ₀.le hp₀]
  have hc := mul_le_mul_of_nonneg_right hcoef hm
  have hh := mul_le_mul_of_nonneg_left (Real.binEntropy_le_log_two (p := ρ)) hp₀
  nlinarith only [h,hc,hh]

/-- With the manuscript's choice of ρ, the normalized gate entropy is
uniformly bounded by β+1 once the threshold is at least two. -/
theorem normalized_tail_gate_entropy_bound {β Δ p : ℝ}
    (hβ : 0 < β) (hΔ : 2 ≤ Δ) (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    let ρ := Real.exp (-(β*Δ^2/2))
    (Real.binEntropy (ρ+(1-ρ)*p) - (1-p)*Real.binEntropy ρ) /
      (Δ^2*p/2) ≤ β+1 := by
  let ρ := Real.exp (-(β*Δ^2/2))
  have hΔ₀ : 0 < Δ := by linarith
  have hρ₀ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := by
    dsimp [ρ]
    apply Real.exp_lt_one_iff.mpr
    exact neg_neg_of_pos (by positivity)
  have h := binary_tail_gate_entropy_bound hp₀.le hp₁ hρ₀ hρ₁
  have hρlog : Real.log ρ = -(β*Δ^2/2) := Real.log_exp _
  rw [hρlog, neg_neg] at h
  have hD : 0 < Δ^2*p/2 := by positivity
  apply (div_le_iff₀ hD).mpr
  refine h.trans ?_
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hsq : Real.log 2 ≤ Δ^2/2 := by
    nlinarith only [hlog, sq_le_sq' (show -Δ ≤ 2 by linarith) hΔ]
  have hmul := mul_le_mul_of_nonneg_left hsq hp₀.le
  nlinarith only [hmul]

open Lean in
run_cmd do
  for result in #[``binary_tail_gate_entropy_bound, ``normalized_tail_gate_entropy_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
