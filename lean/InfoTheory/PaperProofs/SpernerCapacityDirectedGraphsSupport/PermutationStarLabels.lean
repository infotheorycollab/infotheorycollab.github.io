import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationDemandStars
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationFixedLeaf

/-! Forbidden image labels for the leaves of an oriented demand star. -/

noncomputable section

open scoped Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The labels witnessing a miss for a star arc. A `true` direction means
that the demand points from its center to the leaf. -/
def starReverseLabels {V : Type*} [Fintype V] (T : DiGraph V)
    (direction : V → Bool) (y x : V) : Finset V :=
  if direction x then Finset.univ.filter (fun z => T.edge z y) else Finset.univ.filter (T.edge y)

/-- The same degree bound controls all leaf-label sets. -/
theorem starReverseLabels_card_le {V : Type*} [Fintype V] (T : DiGraph V)
    {D : ℝ} (hOut : ∀ y, ((Finset.univ.filter (T.edge y)).card : ℝ) ≤ D)
    (hIn : ∀ y, ((Finset.univ.filter (fun z => T.edge z y)).card : ℝ) ≤ D)
    (direction : V → Bool) (y x : V) : ((starReverseLabels T direction y x).card : ℝ) ≤ D := by
  unfold starReverseLabels
  split_ifs <;> first | exact hIn y | exact hOut y

/-- When the leaf image is fixed, the same bound controls allowable center images. -/
theorem starReverseCenterLabels_card_le {V : Type*} [Fintype V] (T : DiGraph V)
    {D : ℝ} (hOut : ∀ y, ((Finset.univ.filter (T.edge y)).card : ℝ) ≤ D)
    (hIn : ∀ y, ((Finset.univ.filter (fun z => T.edge z y)).card : ℝ) ≤ D)
    (direction : V → Bool) (x z : V) :
    ((Finset.univ.filter (fun y => z ∈ starReverseLabels T direction y x)).card : ℝ) ≤ D := by
  by_cases h : direction x
  · have hEq : (Finset.univ.filter (fun y => z ∈ starReverseLabels T direction y x)) =
        Finset.univ.filter (T.edge z) := by
      ext y
      simp [starReverseLabels, h]
    rw [hEq]
    exact hOut z
  · have hEq : (Finset.univ.filter (fun y => z ∈ starReverseLabels T direction y x)) =
        Finset.univ.filter (fun y => T.edge y z) := by
      ext y
      simp [starReverseLabels, h]
    rw [hEq]
    exact hIn z

/-- With distinct labels, a miss is equivalent to membership in the appropriate
reverse-edge label set. -/
theorem mem_starReverseLabels_iff_missed {V : Type*} [Fintype V] {T : DiGraph V}
    (hT : IsTournament T) (direction : V → Bool) (x y z : V) (hne : y ≠ z) :
    z ∈ starReverseLabels T direction y x ↔
      (if direction x then ¬ T.edge y z else ¬ T.edge z y) := by
  have hOrder := hT.2 y z hne
  by_cases h : direction x
  · rw [starReverseLabels, if_pos h, if_pos h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hzy hyz => hT.1 y z hyz hzy, fun hn => hOrder.resolve_left hn⟩
  · rw [starReverseLabels, if_neg h, if_neg h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hyz hzy => hT.1 y z hyz hzy, fun hn => hOrder.resolve_right hn⟩


/-- A restriction involving at most one vertex outside the leaves preserves
all leaf factors in the exposure bound. -/
theorem perm_exposure_star_le_of_fresh_leaves {V : Type*} [Fintype V]
    (base : Equiv.Perm V) (D L : Finset V) (v : V) (hv : v ∉ L)
    (hDL : Disjoint D L) (hD : D.card ≤ 1) (A : V → V → Finset V) {q : ℝ} (hq : 0 ≤ q)
    (hLeaves : ∀ y : V, ∀ x ∈ L,
      ((A y x).card : ℝ) ≤ q * ((Fintype.card V - (L.card + 1) : ℕ) : ℝ)) :
    let S := agreementPerms base D
    ((S.filter (fun π => ∀ x ∈ L, π x ∈ A (π v) x)).card : ℝ) ≤ q ^ L.card * (S.card : ℝ) := by
  intro S
  have hd : Disjoint (insert v D) L := by
    apply Finset.disjoint_left.mpr
    intro y hy hL
    rcases Finset.mem_insert.mp hy with rfl | hD'
    · exact hv hL
    · exact Finset.disjoint_left.mp hDL hD' hL
  have hSize : (insert v D).card + L.card - 1 ≤ L.card + 1 := by
    have hIns : (insert v D).card ≤ D.card + 1 := Finset.card_insert_le _ _
    omega
  have hBound : ∀ y ∈ (Finset.univ : Finset V), ∀ x ∈ L,
      ((A y x).card : ℝ) ≤ q * ((Fintype.card V - ((insert v D).card + L.card - 1) : ℕ) : ℝ) := by
    intro y _ x hx
    exact (hLeaves y x hx).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_left hSize _) hq)
  have hExposure := perm_exposure_with_center base D L v hd Finset.univ A hq hBound
  simpa only [Finset.mem_univ, true_and, Finset.filter_true] using hExposure

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
