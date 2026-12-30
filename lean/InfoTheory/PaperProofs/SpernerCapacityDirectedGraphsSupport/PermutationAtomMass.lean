import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStageLocalLemma
import Mathlib.Data.Fintype.BigOperators

/-! Reindexing bad-atom probability mass by the center of the demand star. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Summing the bad atoms by center recovers the sum of the high-degree probabilities. -/
theorem highDegreeStarAtoms_sum_by_center {n k t : ℕ} (T H : DiGraph (Fin n))
    (U : Finset (Fin n)) :
    (∑ a : HighDegreeAtomIndex k T H t,
      if a.1 ∈ U then permProb n k (permCanonicalEvent a.2.1) else 0) =
      ∑ v ∈ U, permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) := by
  let tail (v : Fin n) := permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v)
  have hFiber (v : Fin n) :
      (∑ A : highDegreeStarAtoms (k := k) T H v t, permProb n k (permCanonicalEvent A.1)) = tail v := by
    have h := highDegreeStarAtoms_sum_prob (k := k) T H v t (fun _ => True)
    simp only [and_true] at h
    exact (Finset.sum_coe_sort (highDegreeStarAtoms (k := k) T H v t)
      (fun A => permProb n k (permCanonicalEvent A))).trans h
  have hU : (Finset.univ.filter (· ∈ U)) = U := by ext v; simp
  calc
    _ = ∑ v : Fin n, if v ∈ U then tail v else 0 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ U
      · simpa only [ite_eq_left hv] using hFiber v
      · simp [hv]
    _ = ∑ v ∈ Finset.univ.filter (· ∈ U), tail v := (Finset.sum_filter _ _).symm
    _ = _ := by rw [hU]

/-- Domain intersections can involve at most `(d+1)²` centers, so a uniform
degree-tail bound also bounds the mass of all atoms at those centers. -/
theorem highDegreeStarAtoms_domain_mass_le {n k t d : ℕ} (T H : DiGraph (Fin n))
    (v : Fin n) (hDeg : ∀ w, demandIncidentDegree H w ≤ d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hTail : ∀ w, permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) w) ≤ δ) :
    (∑ a : HighDegreeAtomIndex k T H t,
      if ((demandClosedStar H v) ∩ (demandClosedStar H a.1)).Nonempty
      then permProb n k (permCanonicalEvent a.2.1) else 0) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * δ := by
  let U := Finset.univ.filter (fun w => ((demandClosedStar H v) ∩ (demandClosedStar H w)).Nonempty)
  have hU (w : Fin n) : w ∈ U ↔ ((demandClosedStar H v) ∩ (demandClosedStar H w)).Nonempty := by
    simp [U]
  simp only [← hU]
  rw [highDegreeStarAtoms_sum_by_center T H U]
  calc
    _ ≤ ∑ _w ∈ U, δ := Finset.sum_le_sum fun w _ => hTail w
    _ = (U.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hδ
      have hBound := demandClosedStar_intersecting_centers H hDeg v
      have hCard : U.card ≤ (d + 1) ^ 2 := by
        refine (le_of_eq (congrArg Finset.card ?_)).trans hBound
        ext w
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.nonempty_def, Finset.mem_inter]
      exact_mod_cast hCard

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
