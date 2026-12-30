import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Counting uniformly chosen supports with a prescribed minimum overlap. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A support intersecting a fixed set in at least `b` elements contains one
of its `b`-element subsets. -/
theorem card_powersetCard_inter_ge_le {V : Type*} [DecidableEq V] (S A : Finset V)
    (hAS : A ⊆ S) {m b : ℕ} (hb : b ≤ m) :
    ((S.powersetCard m).filter (fun U => b ≤ (A ∩ U).card)).card ≤
      A.card.choose b * (S.card - b).choose (m - b) := by
  let family (C : Finset V) := (S.powersetCard m).filter (C ⊆ ·)
  have hcover : (S.powersetCard m).filter (fun U => b ≤ (A ∩ U).card) ⊆
      (A.powersetCard b).biUnion family := by
    intro U hU
    obtain ⟨hsize, hinter⟩ := Finset.mem_filter.mp hU
    obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq hinter
    exact Finset.mem_biUnion.mpr ⟨C,
      Finset.mem_powersetCard.mpr ⟨hC.trans Finset.inter_subset_left, hcard⟩,
      Finset.mem_filter.mpr ⟨hsize, hC.trans Finset.inter_subset_right⟩⟩
  calc
    _ ≤ ((A.powersetCard b).biUnion family).card := Finset.card_le_card hcover
    _ ≤ ∑ C ∈ A.powersetCard b, (family C).card := Finset.card_biUnion_le
    _ = _ := by
      have hsize (C : Finset V) (hC : C ∈ A.powersetCard b) :
          (family C).card = (S.card - b).choose (m - b) := by
        rcases Finset.mem_powersetCard.mp hC with ⟨hCA, hcard⟩
        have hCm : C.card ≤ m := by simpa only [hcard] using hb
        change ((S.powersetCard m).filter (C ⊆ ·)).card = _
        rw [Finset.card_filter_powersetCard_subset C S m (hCA.trans hAS) hCm, hcard]
      rw [Finset.sum_const_nat hsize, Finset.card_powersetCard]

/-- The proportion of size-`m` supports meeting a given size-`m` support in
at least `b` positions is bounded by the square of the number of witnesses
inside the fixed support divided by the number in the ambient set. -/
theorem fraction_powersetCard_inter_ge_le {V : Type*} [DecidableEq V] (S A : Finset V)
    (hAS : A ⊆ S) {m b : ℕ} (hA : A.card = m) (hb : b ≤ m) :
    (((S.powersetCard m).filter (fun U => b ≤ (A ∩ U).card)).card : ℝ) /
        (S.card.choose m : ℝ) ≤ (m.choose b : ℝ) ^ 2 / (S.card.choose b : ℝ) := by
  let n := S.card
  have hm : m ≤ n := hA ▸ Finset.card_le_card hAS
  have hcard : (((S.powersetCard m).filter (fun U => b ≤ (A ∩ U).card)).card : ℝ) ≤
      (m.choose b : ℝ) * ((n - b).choose (m - b) : ℝ) := by
    exact_mod_cast (hA ▸ card_powersetCard_inter_ge_le S A hAS hb)
  have hn_m : 0 < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hn_b : 0 < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos (hb.trans hm)
  have hchoose : (n.choose m : ℝ) * (m.choose b : ℝ) =
      (n.choose b : ℝ) * ((n - b).choose (m - b) : ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := n) hb)
  calc
    _ ≤ (m.choose b : ℝ) * ((n - b).choose (m - b) : ℝ) / (n.choose m : ℝ) :=
      div_le_div_of_nonneg_right hcard hn_m.le
    _ = _ := by
      apply (div_eq_div_iff hn_m.ne' hn_b.ne').mpr
      simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using
        (congrArg (fun z : ℝ => z * (m.choose b : ℝ)) hchoose).symm

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
