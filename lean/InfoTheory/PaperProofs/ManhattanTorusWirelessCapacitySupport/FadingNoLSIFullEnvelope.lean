import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingNoLSIUniformCapacity
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingRatioComparison
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassOrbitAchievable

/-! Full no-LSI envelope for the reciprocal independent-bond model.
The four MPR orders use the checked periodic compass representatives. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

private def printedStarRate : ℕ → Fin 4 → ℝ
  | 1 => ![1/4, 1/4, 0, 0]
  | 2 => ![1/3, 1/3, 0, 0]
  | 3 => ![1/4, 1/4, 1/8, 1/8]
  | 4 => ![1/5, 1/5, 1/5, 1/5]
  | _ => 0

private theorem printedStarRate_mem (k : ℕ) (hk₀ : 1 ≤ k) (hk₄ : k ≤ 4) :
    printedStarRate k ∈ printedCompassRepresentatives k := by
  interval_cases k <;> simp [printedStarRate, printedCompassRepresentatives]

private theorem printedStarRate_total (k : ℕ) (hk₀ : 1 ≤ k) (hk₄ : k ≤ 4) :
    (∑ d, printedStarRate k d) = (k : ℝ) / (k + 1) := by
  interval_cases k <;> norm_num [printedStarRate, Fin.sum_univ_four]

private theorem compassRegion_constant_of_total (m k : ℕ) [NeZero m] {r : Fin 4 → ℝ}
    (hr : r ∈ manhattanCompassRegion m k) :
    (fun _ => (∑ d, r d) / 4) ∈ manhattanCompassRegion m k := by
  let v : Fin 4 → Fin 4 → ℝ := ![r,
      fun d => r ((compassOrientation true true false).symm d),
      fun d => r ((compassOrientation true false true).symm d),
      fun d => r ((compassOrientation false true true).symm d)]
  have hv (i : Fin 4) : v i ∈ manhattanCompassRegion m k := by
    fin_cases i
    · exact hr
    · exact manhattanCompassRegion_orientation_mem m k true true false hr
    · exact manhattanCompassRegion_orientation_mem m k true false true hr
    · exact manhattanCompassRegion_orientation_mem m k false true true hr
  have hconv : Convex ℝ (manhattanCompassRegion m k) := convex_convexHull ℝ _
  have havg := hconv.sum_mem (t := Finset.univ) (z := v) (w := fun _ : Fin 4 => (4 : ℝ)⁻¹)
    (by norm_num) (by norm_num) (fun i _ => hv i)
  have hconst : (∑ i, (4 : ℝ)⁻¹ • v i) = fun _ => (∑ d, r d) / 4 := by
    funext d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    fin_cases d <;>
      simp [v, compassOrientation, Equiv.swap, Equiv.swapCore] <;> ring
  exact hconst ▸ havg

private theorem noLsi_optimal_order {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧
      fadingNoLsiEnvelope p = ((k : ℝ) / (k + 1)) * noLsiNeighborSuccess p k := by
  obtain ⟨h₄, h₃, h₂, h₁⟩ := fadingNoLsiEnvelope_maximizer_intervals hp₀ hp₁
  by_cases h4 : p ≤ 1/16
  · refine ⟨4, by decide, by decide, ?_⟩
    convert h₄.mpr h4 using 1
    norm_num [noLsiNeighborSuccess, mul_assoc]
  by_cases h3 : p ≤ 1/9
  · refine ⟨3, by decide, by decide, ?_⟩
    convert h₃.mpr ⟨(lt_of_not_ge h4).le, h3⟩ using 1
    norm_num [noLsiNeighborSuccess, mul_assoc]
  by_cases h2 : p ≤ 1/4
  · refine ⟨2, by decide, by decide, ?_⟩
    convert h₂.mpr ⟨(lt_of_not_ge h3).le, h2⟩ using 1
    norm_num [noLsiNeighborSuccess, mul_assoc]
  · refine ⟨1, by decide, by decide, ?_⟩
    convert h₁.mpr (lt_of_not_ge h2).le using 1
    norm_num [noLsiNeighborSuccess, mul_assoc]

private theorem noLsi_transport_of_scaled_star (hm : 3 ≤ m) {s p : ℝ} {k : ℕ}
    (hs : 0 ≤ s) (hp₀ : 0 < p) (hp₁ : p < 1) (hk₀ : 1 ≤ k) (hk₄ : k ≤ 4)
    (hE : fadingNoLsiEnvelope p = ((k : ℝ) / (k + 1)) * noLsiNeighborSuccess p k)
    (hr : s • printedStarRate k ∈ manhattanCompassRegion m k) :
    s * fadingNoLsiEnvelope p ≤ fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ∧
    fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ≤ fadingNoLsiEnvelope p := by
  let a := s * ((k : ℝ) / (k + 1)) / 4
  have havg := compassRegion_constant_of_total m k hr
  have he : (∑ d, (s • printedStarRate k) d) / 4 = a := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, printedStarRate_total k hk₀ hk₄, a]
  rw [he] at havg
  change (fun _ => a) ∈ convexHull ℝ
    (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) k) at havg
  rw [← compassServiceRegion_eq_convexHull] at havg
  obtain ⟨c, hc, ha⟩ := havg
  have havgC := averageLinkService_mem_convexHull _ (collisionScheduleServices_translate _ _) hc
  obtain ⟨z, hz, hza⟩ := noLsiServiceRegion_dominates_collision k hp₀.le hp₁.le havgC
  apply fadingNoLsiUniformCapacity_bounds_of_feasible hm hp₀.le hp₁.le
  · rw [hE]
    unfold noLsiNeighborSuccess
    positivity
  · intro rate hrate hload
    refine fadingNoLsiUniformFeasible_of_uniform_links hm hp₀.le hp₁.le hrate hz
      (a := noLsiNeighborSuccess p k * a) (fun u d => ?_) ?_
    · have hv := hza (u, u + manhattanStep m d)
      rw [averageLinkService_at_direction, ha] at hv
      exact hv
    · refine hload.trans_eq ?_
      rw [hE]
      dsimp only [a]
      ring

/-- The verified full MPR envelope upper bounds finite-torus no-LSI
uniform transport and is attained up to the one-cell seam factor. -/
theorem fadingNoLsiUniformCapacity_transport_full_bracket (hm : 3 ≤ m) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    compassSeamFactor m * fadingNoLsiEnvelope p ≤
      fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ∧
    fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ≤ fadingNoLsiEnvelope p := by
  obtain ⟨k, hk₀, hk₄, hE⟩ := noLsi_optimal_order hp₀ hp₁
  have hs : 0 ≤ compassSeamFactor m := by unfold compassSeamFactor; positivity
  exact noLsi_transport_of_scaled_star hm hs hp₀ hp₁ hk₀ hk₄ hE
    (printedCompassRepresentatives_seam_mem m k hm (printedStarRate_mem k hk₀ hk₄))

/-- When all four star periods divide the torus side, the full static
envelope is the exact no-LSI uniform transport. -/
theorem fadingNoLsiUniformCapacity_transport_eq_of_sixty_dvd (hm : 3 ≤ m)
    (hperiod : 60 ∣ m) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    fadingNoLsiUniformCapacity m p * twoHopMeanDistance m = fadingNoLsiEnvelope p := by
  obtain ⟨k, hk₀, hk₄, hE⟩ := noLsi_optimal_order hp₀ hp₁
  have hkper : printedCompassPeriod k ∣ 60 := by
    interval_cases k <;> decide
  obtain ⟨P, Q, hP, hQ, A, hPd, hQd, hA, hr⟩ :=
    printedCompassRepresentatives_periodic k (printedStarRate k) (printedStarRate_mem k hk₀ hk₄)
  have hphase := periodicCompassRate_mem_of_dvd m P Q k hm
    (hPd.trans (hkper.trans hperiod)) (hQd.trans (hkper.trans hperiod)) A hA
  rw [hr] at hphase
  have hbare : (1 : ℝ) • printedStarRate k ∈ manhattanCompassRegion m k := by
    simpa only [one_smul, manhattanCompassRegion] using hphase
  obtain ⟨hl, hu⟩ := noLsi_transport_of_scaled_star hm zero_le_one hp₀ hp₁ hk₀ hk₄ hE hbare
  rw [one_mul] at hl
  exact le_antisymm hu hl

open Lean Elab Command in
run_cmd do
  for n in [``fadingNoLsiUniformCapacity_transport_full_bracket,
      ``fadingNoLsiUniformCapacity_transport_eq_of_sixty_dvd] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
