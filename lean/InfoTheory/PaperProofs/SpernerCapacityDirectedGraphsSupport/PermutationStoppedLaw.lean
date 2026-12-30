import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationSwappingProcess

/-! The distribution of the stopping state of the permutation swapping process. -/

noncomputable section

open Filter
open scoped BigOperators Classical ENNReal Topology

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The mass that has stopped at a specified tuple by time `t`. -/
def permutationSwapStoppedMass {n k : ℕ} {ι : Type*} (P : ι → Finset (Fin k × Fin n × Fin n))
    (select : (Fin k → Equiv.Perm (Fin n)) → Option ι) (t : ℕ)
    (π : Fin k → Equiv.Perm (Fin n)) : ℝ≥0∞ :=
  if select π = none then permutationSwapLaw P select t π else 0

theorem permutationSwapStoppedMass_monotone {n k : ℕ} {ι : Type*}
    (P : ι → Finset (Fin k × Fin n × Fin n)) (select : (Fin k → Equiv.Perm (Fin n)) → Option ι)
    (π : Fin k → Equiv.Perm (Fin n)) : Monotone (fun t => permutationSwapStoppedMass P select t π) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases hπ : select π = none
  · simp only [permutationSwapStoppedMass, hπ, ite_true, permutationSwapLaw, PMF.bind_apply]
    calc
      _ = permutationSwapLaw P select t π * (match select π with
            | none => PMF.pure π
            | some a => resamplePermutationAtom (P a) π) π := by simp [hπ]
      _ ≤ _ := le_tsum (fun a => permutationSwapLaw P select t a *
        (match select a with
          | none => PMF.pure a
          | some b => resamplePermutationAtom (P b) a) π) π
  · simp [permutationSwapStoppedMass, hπ]

theorem permutationSwapStoppedMass_sum_add_active {n k : ℕ} {ι : Type*}
    (P : ι → Finset (Fin k × Fin n × Fin n)) (select : (Fin k → Equiv.Perm (Fin n)) → Option ι)
    (t : ℕ) :
    (∑ π, permutationSwapStoppedMass P select t π) +
      (permutationSwapLaw P select t).toOuterMeasure {π | (select π).isSome = true} = 1 := by
  rw [PMF.toOuterMeasure_apply_fintype, ← Finset.sum_add_distrib]
  calc
    _ = ∑ π, permutationSwapLaw P select t π := by
      apply Finset.sum_congr rfl
      intro π _
      cases h : select π <;> simp [permutationSwapStoppedMass, h, Set.indicator]
    _ = 1 := by simpa only [tsum_fintype] using (permutationSwapLaw P select t).tsum_coe

theorem permutationSwapStoppedMass_normalized {n k : ℕ} {ι : Type*}
    (P : ι → Finset (Fin k × Fin n × Fin n)) (select : (Fin k → Equiv.Perm (Fin n)) → Option ι)
    (h : permutationSwapExpectedIterations P select < ∞) :
    (∑ π, ⨆ t, permutationSwapStoppedMass P select t π) = 1 := by
  have hStopped := tendsto_finsetSum Finset.univ fun π _ =>
    tendsto_atTop_iSup (permutationSwapStoppedMass_monotone P select π)
  have hActive := permutationSwapLaw_continuation_tendsto_zero P select h
  have hBoth := hStopped.add hActive
  simp only [add_zero] at hBoth
  have hConstant : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop
      (𝓝 (∑ π, ⨆ t, permutationSwapStoppedMass P select t π)) :=
    (funext (permutationSwapStoppedMass_sum_add_active P select)) ▸ hBoth
  exact tendsto_nhds_unique hConstant tendsto_const_nhds

/-- The law of the actual stopping state, obtained from the increasing
mass of the stopped tuples. -/
def permutationSwapStoppedLaw {n k : ℕ} {ι : Type*} (P : ι → Finset (Fin k × Fin n × Fin n))
    (select : (Fin k → Equiv.Perm (Fin n)) → Option ι)
    (h : permutationSwapExpectedIterations P select < ∞) : PMF (Fin k → Equiv.Perm (Fin n)) :=
  PMF.ofFintype (fun π => ⨆ t, permutationSwapStoppedMass P select t π)
    (permutationSwapStoppedMass_normalized P select h)

theorem permutationSwapStoppedLaw_stops {n k : ℕ} {ι : Type*}
    (P : ι → Finset (Fin k × Fin n × Fin n)) (select : (Fin k → Equiv.Perm (Fin n)) → Option ι)
    (h : permutationSwapExpectedIterations P select < ∞) {π : Fin k → Equiv.Perm (Fin n)}
    (hπ : π ∈ (permutationSwapStoppedLaw P select h).support) : select π = none := by
  by_contra hn
  exact hπ (by simp [permutationSwapStoppedLaw, permutationSwapStoppedMass, hn])

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
