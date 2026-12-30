import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationAtomMass

/-! Range-intersection mass for canonical bad-star atoms. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Every domain coordinate prescribed by an atom lies in its center's closed star. -/
theorem highDegreeAtom_domain_mem {n k t : ℕ} {T H : DiGraph (Fin n)}
    (a : HighDegreeAtomIndex k T H t) {u : Fin k × Fin n × Fin n} (hu : u ∈ a.2.1) :
    u.2.1 ∈ demandClosedStar H a.1 := by
  obtain ⟨π, _, hπ⟩ := Finset.mem_image.mp a.2.2
  rw [← hπ] at hu
  obtain ⟨⟨i, x⟩, hix, rfl⟩ := Finset.mem_image.mp hu
  exact (Finset.mem_product.mp hix).2

/-- Each atom prescribes at most one image for each vertex and each permutation. -/
theorem highDegreeAtom_card_le {n k t d : ℕ} {T H : DiGraph (Fin n)}
    (hDeg : ∀ v, demandIncidentDegree H v ≤ d) (a : HighDegreeAtomIndex k T H t) :
    a.2.1.card ≤ k * (d + 1) := by
  obtain ⟨π, _, hπ⟩ := Finset.mem_image.mp a.2.2
  rw [← hπ]
  unfold demandStarAssignments
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left k ((demandClosedStar_card_le H a.1).trans (Nat.add_le_add_right (hDeg a.1) _))

/-- The mass of atoms at a fixed center prescribing an image assignment is
bounded by the tail probability intersected with that assignment. -/
theorem highDegreeStarAtoms_fixed_image_mass_le {n k t : ℕ} (T H : DiGraph (Fin n))
    (v : Fin n) (i : Fin k) (x y : Fin n) :
    (∑ A ∈ highDegreeStarAtoms (k := k) T H v t,
      if (i, x, y) ∈ A then permProb n k (permCanonicalEvent A) else 0) ≤
      permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v ∧ π i x = y) := by
  calc
    _ ≤ ∑ A ∈ highDegreeStarAtoms (k := k) T H v t,
        permProb n k (fun π => permCanonicalEvent A π ∧ π i x = y) := by
      apply Finset.sum_le_sum
      intro A _
      by_cases hA : (i, x, y) ∈ A
      · rw [ite_eq_left hA]
        have hP : permCanonicalEvent A = (fun π => permCanonicalEvent A π ∧ π i x = y) := by
          funext π
          exact propext ⟨fun hπ => ⟨hπ, hπ (i, x, y) hA⟩, And.left⟩
        exact le_of_eq (congrArg (permProb n k) hP)
      · rw [ite_eq_right hA]
        unfold permProb
        positivity
    _ = _ := highDegreeStarAtoms_sum_prob T H v t (fun π => π i x = y)


/-- The mass of atoms using a prescribed image in one permutation is bounded
by the sum of the corresponding conditional tails over center and domain. -/
theorem highDegreeStarAtoms_one_range_mass_le {n k t d : ℕ} (T H : DiGraph (Fin n))
    (hn : 0 < n) (hDeg : ∀ v, demandIncidentDegree H v ≤ d) (i : Fin k) (y : Fin n)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hTail : ∀ v x, x ∈ demandClosedStar H v →
      permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v ∧ π i x = y) ≤ δ / (n : ℝ)) :
    (∑ a : HighDegreeAtomIndex k T H t,
      if ∃ x : Fin n, (i, x, y) ∈ a.2.1 then permProb n k (permCanonicalEvent a.2.1) else 0) ≤
      ((d + 1 : ℕ) : ℝ) * δ := by
  let weight (A : Finset (Fin k × Fin n × Fin n)) := permProb n k (permCanonicalEvent A)
  let indicator (x : Fin n) (A : Finset (Fin k × Fin n × Fin n)) :=
    if (i, x, y) ∈ A then weight A else 0
  have hIndicator (x : Fin n) (A : Finset (Fin k × Fin n × Fin n)) : 0 ≤ indicator x A := by
    unfold indicator
    split_ifs <;> (try unfold weight permProb) <;> positivity
  have hδn : 0 ≤ δ / (n : ℝ) := by positivity
  calc
    _ ≤ ∑ a : HighDegreeAtomIndex k T H t,
        ∑ x ∈ demandClosedStar H a.1, indicator x a.2.1 := by
      apply Finset.sum_le_sum
      intro a _
      by_cases h : ∃ x : Fin n, (i, x, y) ∈ a.2.1
      · obtain ⟨x, hx⟩ := h
        have hx' : x ∈ demandClosedStar H a.1 := highDegreeAtom_domain_mem a hx
        rw [ite_eq_left ⟨x, hx⟩]
        simpa only [indicator, ite_eq_left hx, weight] using
          (Finset.single_le_sum (fun u _ => hIndicator u a.2.1) hx')
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun x _ => hIndicator x a.2.1
    _ = ∑ v : Fin n, ∑ x ∈ demandClosedStar H v,
        ∑ A ∈ highDegreeStarAtoms (k := k) T H v t, indicator x A := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro v _
      refine (Finset.sum_coe_sort (highDegreeStarAtoms (k := k) T H v t)
        (fun A => ∑ x ∈ demandClosedStar H v, indicator x A)).trans ?_
      exact Finset.sum_comm
    _ ≤ ∑ v : Fin n, ∑ _x ∈ demandClosedStar H v, δ / (n : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro x hx
      exact (highDegreeStarAtoms_fixed_image_mass_le (t := t) T H v i x y).trans (hTail v x hx)
    _ ≤ ∑ _v : Fin n, ((d + 1 : ℕ) : ℝ) * (δ / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro v _
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (demandClosedStar_card_le H v).trans (Nat.add_le_add_right (hDeg v) _)) hδn
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hn'] <;> ring


/-- An atom can conflict by range at one image for each of its assignments. -/
theorem highDegreeStarAtoms_range_mass_le {n k t d : ℕ} (T H : DiGraph (Fin n))
    (hn : 0 < n) (hDeg : ∀ v, demandIncidentDegree H v ≤ d) (a : HighDegreeAtomIndex k T H t)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hTail : ∀ v (i : Fin k) x y, x ∈ demandClosedStar H v →
      permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v ∧ π i x = y) ≤ δ / (n : ℝ)) :
    (∑ b : HighDegreeAtomIndex k T H t,
      if ∃ r ∈ a.2.1, ∃ x : Fin n, (r.1, x, r.2.2) ∈ b.2.1
      then permProb n k (permCanonicalEvent b.2.1) else 0) ≤
      (k : ℝ) * ((d + 1 : ℕ) : ℝ) ^ 2 * δ := by
  let indicator (r : Fin k × Fin n × Fin n) (b : HighDegreeAtomIndex k T H t) :=
    if ∃ x : Fin n, (r.1, x, r.2.2) ∈ b.2.1 then permProb n k (permCanonicalEvent b.2.1) else 0
  have hIndicator (r : Fin k × Fin n × Fin n) (b : HighDegreeAtomIndex k T H t) :
      0 ≤ indicator r b := by
    unfold indicator
    split_ifs <;> (try unfold permProb) <;> positivity
  have hBound (r : Fin k × Fin n × Fin n) :
      (∑ b : HighDegreeAtomIndex k T H t, indicator r b) ≤ ((d + 1 : ℕ) : ℝ) * δ :=
    highDegreeStarAtoms_one_range_mass_le T H hn hDeg r.1 r.2.2 hδ
      (fun v x hx => hTail v r.1 x r.2.2 hx)
  calc
    _ ≤ ∑ b : HighDegreeAtomIndex k T H t, ∑ r ∈ a.2.1, indicator r b := by
      apply Finset.sum_le_sum
      intro b _
      by_cases h : ∃ r ∈ a.2.1, ∃ x : Fin n, (r.1, x, r.2.2) ∈ b.2.1
      · obtain ⟨r, hr, hx⟩ := h
        rw [ite_eq_left ⟨r, hr, hx⟩]
        simpa only [indicator, ite_eq_left hx] using (Finset.single_le_sum (fun u _ => hIndicator u b) hr)
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun r _ => hIndicator r b
    _ = ∑ r ∈ a.2.1, ∑ b : HighDegreeAtomIndex k T H t, indicator r b := Finset.sum_comm
    _ ≤ ∑ _r ∈ a.2.1, ((d + 1 : ℕ) : ℝ) * δ := Finset.sum_le_sum fun r _ => hBound r
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hCard : (a.2.1.card : ℝ) ≤ (k : ℝ) * ((d + 1 : ℕ) : ℝ) := by
        exact_mod_cast highDegreeAtom_card_le hDeg a
      calc
        _ ≤ ((k : ℝ) * ((d + 1 : ℕ) : ℝ)) * (((d + 1 : ℕ) : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = _ := by ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
