import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaFixedRateBoundary
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltConvergence
import Lean.Util.CollectAxioms

/-! The fixed-access inclusion from the physical stationary law and its
contention-epoch embedding, using checked common-mark convergence. -/

open MeasureTheory Filter Finset unitInterval
open scoped Topology BigOperators NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- For every three-user access vector, the physical stationary queue
law and its contention-epoch embedding give membership in the
fixed-access persistent region and the persistent throughput region.
The normalized silence tilts are handled by finite-gate convergence. -/
theorem aloha_ct_three_fixed_rate_of_physical_stationarity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (rates : Fin 3 → ℝ≥0) (p : Fin 3 → I)
    (Q A : Ω → Fin 3 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ 0 p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ l, Integrable (fun ω => (A ω l : ℝ)) μ)
    (hmean : ∀ l, (∫ ω, (A ω l : ℝ) ∂μ) = (rates l : ℝ))
    (π : ProbabilityMeasure (AlohaCTState 3))
    (hπ : (π : Measure (AlohaCTState 3)) = μ.map Q)
    (hstable : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p))
    (hclass : AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p)) :
    (fun l => (rates l : ℝ)) ∈ hatLambda (fun l => (p l : ℝ)) ∧
      (fun l => (rates l : ℝ)) ∈ regionM 3 := by
  have hπ₀ : 0 < (π : Measure (AlohaCTState 3)).real {0} :=
    (hclass.1 0).mpr Relation.ReflTransGen.refl
  by_cases hz : ∃ k, rates k = 0
  · obtain ⟨k, hk⟩ := hz
    have hEmpty := aloha_ct_zero_rate_empty_on_stationary_class rates 0 p k hk π hclass
    have hassoc := aloha_ct_stationary_association rates 0 p hstable
    have hothers : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases k
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨i, j, hij, hik, hjk⟩ := hothers
    exact aloha_ct_three_fixed_rate_of_empty_coordinate μ rates p Q A hQ hA hstat hint hmean
      π hπ hassoc hπ₀ i j k hij hik hjk hEmpty
  · have hpos (l : Fin 3) : 0 < rates l :=
      lt_of_le_of_ne zero_le (fun h => hz ⟨l, h.symm⟩)
    have hone {i j : Fin 3} (hij : i ≠ j) (hi : (p i : ℝ) = 1) (hj : (p j : ℝ) = 1) :
        False := aloha_ct_two_unit_positive_rates_incompatible rates 0 p hij hi hj (hpos i) (hpos j) π hclass
    have htwo : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (p i : ℝ) < 1 ∧ (p j : ℝ) < 1 := by
      by_cases h0 : (p 0 : ℝ) < 1
      · by_cases h1 : (p 1 : ℝ) < 1
        · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1⟩
        · have hu1 : (p 1 : ℝ) = 1 := le_antisymm (p 1).2.2 (le_of_not_gt h1)
          have h2 : (p 2 : ℝ) < 1 := lt_of_le_of_ne (p 2).2.2 (hone (by decide) hu1)
          exact ⟨0, 2, 1, by decide, by decide, by decide, h0, h2⟩
      · have hu0 : (p 0 : ℝ) = 1 := le_antisymm (p 0).2.2 (le_of_not_gt h0)
        have h1 : (p 1 : ℝ) < 1 := lt_of_le_of_ne (p 1).2.2 (hone (by decide) hu0)
        have h2 : (p 2 : ℝ) < 1 := lt_of_le_of_ne (p 2).2.2 (hone (by decide) hu0)
        exact ⟨1, 2, 0, by decide, by decide, by decide, h1, h2⟩
    obtain ⟨i, j, k, hij, hik, hjk, hip, hjp⟩ := htwo
    exact aloha_ct_three_fixed_rate_of_normalized_tilts μ rates p Q A hQ hA hstat hint hmean
      π hπ hstable hπ₀ i j k hij hik hjk hip hjp
      (aloha_ct_normalized_tilt_associated rates 0 p i hip π hflux hclass)
      (aloha_ct_normalized_tilt_associated rates 0 p j hjp π hflux hclass)

open Lean Elab Command in
run_cmd do
  let n := ``aloha_ct_three_fixed_rate_of_physical_stationarity
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
