import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationRangeMass

/-! Combining the domain and range contributions to closed-neighborhood mass. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Every atom in a closed neighborhood intersects the given star in the
domain or shares a prescribed range element in some permutation. -/
theorem highDegreeAtom_intersects_of_mem_closedNhd {n k t : ℕ} {T H : DiGraph (Fin n)}
    {a b : HighDegreeAtomIndex k T H t}
    (hb : b ∈ permClosedNhd (fun c : HighDegreeAtomIndex k T H t => c.2.1) a) :
    ((demandClosedStar H a.1) ∩ (demandClosedStar H b.1)).Nonempty ∨
      ∃ r ∈ a.2.1, ∃ x : Fin n, (r.1, x, r.2.2) ∈ b.2.1 := by
  let P (c : HighDegreeAtomIndex k T H t) := c = a ∨ permEventConflict a.2.1 c.2.1
  have getMember (decide : DecidablePred P)
      (hc : b ∈ @Finset.filter _ P decide Finset.univ) : P b :=
    (@Finset.mem_filter _ P decide Finset.univ b).mp hc |>.2
  rcases getMember _ hb with heq | h
  · subst b
    have ha : a.1 ∈ demandClosedStar H a.1 := (mem_demandClosedStar_iff H a.1 a.1).mpr (Or.inl rfl)
    exact Or.inl ⟨a.1, Finset.mem_inter.mpr ⟨ha, ha⟩⟩
  · obtain ⟨r, hr, s, hs, hi, hd | hy⟩ := h
    · refine Or.inl ⟨r.2.1, Finset.mem_inter.mpr ⟨highDegreeAtom_domain_mem a hr, ?_⟩⟩
      rw [hd]
      exact highDegreeAtom_domain_mem b hs
    · refine Or.inr ⟨r, hr, s.2.1, ?_⟩
      simpa only [hi, hy, Prod.eta] using hs

/-- Uniform ordinary and single-assignment tails give the exact mass bound
for the asymmetric permutation local lemma. -/
theorem highDegreeAtom_closedNhdMass_le {n k t d : ℕ} (T H : DiGraph (Fin n))
    (hn : 0 < n) (hDeg : ∀ v, demandIncidentDegree H v ≤ d) (a : HighDegreeAtomIndex k T H t)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hTail : ∀ v, permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) ≤ δ)
    (hJoint : ∀ v (i : Fin k) x y, x ∈ demandClosedStar H v →
      permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v ∧ π i x = y) ≤ δ / (n : ℝ)) :
    permClosedNhdMass (fun b : HighDegreeAtomIndex k T H t => b.2.1) a ≤
      2 * ((1 + (k : ℝ)) * ((d + 1 : ℕ) : ℝ) ^ 2 * δ) := by
  let dom (b : HighDegreeAtomIndex k T H t) :=
    ((demandClosedStar H a.1) ∩ (demandClosedStar H b.1)).Nonempty
  let ran (b : HighDegreeAtomIndex k T H t) :=
    ∃ r ∈ a.2.1, ∃ x : Fin n, (r.1, x, r.2.2) ∈ b.2.1
  let weight (b : HighDegreeAtomIndex k T H t) :=
    permProb n k (permCanonicalEvent b.2.1)
  let nhd := permClosedNhd (fun b : HighDegreeAtomIndex k T H t => b.2.1) a
  have hw (b : HighDegreeAtomIndex k T H t) : 0 ≤ weight b := by
    unfold weight permProb
    positivity
  have hDom :
      (∑ b : HighDegreeAtomIndex k T H t, if dom b then weight b else 0) ≤
        ((d + 1 : ℕ) : ℝ) ^ 2 * δ :=
    highDegreeStarAtoms_domain_mass_le T H a.1 hDeg hδ hTail
  have hRan :
      (∑ b : HighDegreeAtomIndex k T H t, if ran b then weight b else 0) ≤
        (k : ℝ) * ((d + 1 : ℕ) : ℝ) ^ 2 * δ :=
    highDegreeStarAtoms_range_mass_le T H hn hDeg a hδ hJoint
  have hSum :
      (∑ b ∈ nhd, weight b) ≤
        (∑ b : HighDegreeAtomIndex k T H t, if dom b then weight b else 0) +
        (∑ b : HighDegreeAtomIndex k T H t, if ran b then weight b else 0) := by
    have heq : Finset.univ.filter (fun b => b ∈ nhd) = nhd := by ext b; simp
    rw [← Finset.sum_add_distrib, ← heq, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro b _
    by_cases hb : b ∈ nhd
    · have h : dom b ∨ ran b := highDegreeAtom_intersects_of_mem_closedNhd hb
      rw [ite_eq_left hb]
      rcases h with hd | hr
      · rw [ite_eq_left hd]
        split_ifs <;> linarith only [hw b]
      · rw [ite_eq_left hr]
        split_ifs <;> linarith only [hw b]
    · rw [ite_eq_right hb]
      split_ifs <;> linarith only [hw b]
  change (∑ b ∈ nhd, 2 * weight b) ≤ _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ _ := hSum
    _ ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * δ + (k : ℝ) * ((d + 1 : ℕ) : ℝ) ^ 2 * δ :=
      add_le_add hDom hRan
    _ = _ := by ring

/-- The condition on the two explicit tail bounds suffices for a reducing stage. -/
theorem perm_stage_of_uniform_tails (hLLL : HarrisSrinivasanLLLInput.{0}) {n k t d : ℕ}
    (T H : DiGraph (Fin n)) (hn : 0 < n) (hDeg : ∀ v, demandIncidentDegree H v ≤ d)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hSize : (1 + (k : ℝ)) * ((d + 1 : ℕ) : ℝ) ^ 2 * δ ≤ 1 / 4)
    (hTail : ∀ v, permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) ≤ δ)
    (hJoint : ∀ v (i : Fin k) x y, x ∈ demandClosedStar H v →
      permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v ∧ π i x = y) ≤ δ / (n : ℝ)) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ v : Fin n,
      demandIncidentDegree (residualDemand T H π) v < t :=
  perm_stage_of_atom_mass hLLL T H fun a =>
    (highDegreeAtom_closedNhdMass_le T H hn hDeg a hδ hTail hJoint).trans (by linarith)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
