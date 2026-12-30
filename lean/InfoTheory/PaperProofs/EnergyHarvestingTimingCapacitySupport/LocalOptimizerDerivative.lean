import Mathlib.Analysis.Calculus.MeanValue

/-! A local envelope argument for the rate at a continuously varying optimizer.
The two comparison rates freeze the optimizer at each end of the interval. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The derivative of an optimal value is the partial derivative at the
optimizer when the partial derivative depends continuously on the optimizing
and evaluation parameters. The two comparison inequalities are local. -/
theorem hasDerivAt_value_of_continuous_partialDeriv
    {A : Type*} (rate slope : A → ℝ → ℝ) (opt : ℝ → A) {q : ℝ}
    (hSlopeCont : ContinuousAt (fun p : ℝ × ℝ => slope (opt p.1) p.2) (q, q))
    (hDeriv : ∀ᶠ x in 𝓝 q, ∀ t ∈ Set.uIcc q x,
      HasDerivAt (rate (opt q)) (slope (opt q) t) t ∧
      HasDerivAt (rate (opt x)) (slope (opt x) t) t)
    (hCompare : ∀ᶠ x in 𝓝 q, rate (opt q) x ≤ rate (opt x) x ∧
      rate (opt x) q ≤ rate (opt q) q) :
    HasDerivAt (fun x => rate (opt x) x) (slope (opt q) q) q := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let d := slope (opt q) q
  have hClose : ∀ᶠ p : ℝ × ℝ in 𝓝 (q, q), |slope (opt p.1) p.2 - d| ≤ ε := by
    filter_upwards [Metric.tendsto_nhds.mp hSlopeCont.tendsto ε hε] with p hp
    exact (show |slope (opt p.1) p.2 - d| < ε from by simpa only [Real.dist_eq, d] using hp).le
  rw [nhds_prod_eq] at hClose
  obtain ⟨P, hP, S, hS, hBound⟩ := eventually_prod_iff.mp hClose
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [Metric.ball_mem_nhds q hδ, hP, hDeriv, hCompare]
    with x hx hPx hDiff hComp
  have hS' (t : ℝ) (ht : t ∈ Set.uIcc q x) : S t := by
    apply hδS
    rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
    exact (Set.abs_sub_left_of_mem_uIcc ht).trans_lt hx
  have hEstimate (y : ℝ) (hy : P y)
      (hD : ∀ t ∈ Set.uIcc q x, HasDerivAt (rate (opt y)) (slope (opt y) t) t) :
      |rate (opt y) x - rate (opt y) q - (x - q) * d| ≤ ε * |x - q| := by
    have hShift (t : ℝ) (ht : t ∈ Set.uIcc q x) :
        HasDerivWithinAt (fun u => rate (opt y) u - u * d) (slope (opt y) t - d)
          (Set.uIcc q x) t := by
      have h := ((hD t ht).sub ((hasDerivAt_id t).mul_const d)).hasDerivWithinAt
        (s := Set.uIcc q x)
      change HasDerivWithinAt (fun u => rate (opt y) u - u * d) (slope (opt y) t - 1 * d)
        (Set.uIcc q x) t at h
      simpa only [one_mul] using h
    have hNorm (t : ℝ) (ht : t ∈ Set.uIcc q x) : ‖slope (opt y) t - d‖ ≤ ε := by
      simpa only [Real.norm_eq_abs] using hBound hy (hS' t ht)
    have h := (convex_uIcc q x).norm_image_sub_le_of_norm_hasDerivWithin_le
      hShift hNorm Set.left_mem_uIcc Set.right_mem_uIcc
    rw [show rate (opt y) x - rate (opt y) q - (x - q) * d =
      (rate (opt y) x - x * d) - (rate (opt y) q - q * d) by ring]
    simpa only [Real.norm_eq_abs] using h
  have hLower := abs_le.mp (hEstimate q (mem_of_mem_nhds hP) (fun t ht => (hDiff t ht).1))
  have hUpper := abs_le.mp (hEstimate x hPx (fun t ht => (hDiff t ht).2))
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_le]
  exact ⟨by linarith [hLower.1, hComp.1], by linarith [hUpper.2, hComp.2]⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``hasDerivAt_value_of_continuous_partialDeriv
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "hasDerivAt_value_of_continuous_partialDeriv depends on disallowed axioms: {extra}"
