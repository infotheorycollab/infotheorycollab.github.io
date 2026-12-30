import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.BasicTools
import InfoTheory.PaperProofs.ShannonComplementProductC7

/-!
# Corollary 1: The Seven-Cycle Barrier at `s* ≤ 14`, `n₀ ≤ 7`

Reuses `InfoTheory.PaperProofs.ShannonComplementProductC7` (`theta_product_cycle7_le`,
`capacity_eq_theta_of_product_ge`, `lovaszTheta_compl_cycle7_le`), adds the symmetric
complement equality and exact `ϑ(C̄₇) = (1 + cos(π/7)) / cos(π/7)`, and combines with
Lemma 2 (`unbalanced_binomial_lower`) to prove Corollary 1 (`cor:c7-barrier`).
-/

namespace InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest

open InfoTheory InfoTheory.Known
open InfoTheory.Problems.ShannonCapacityComplementProduct (graphCompl)
open InfoTheory.Known.Certificates.ShannonCapacityComplementProduct (card_le_indepNumber_strongProd_compl)
open InfoTheory.PaperProofs.ShannonComplementProductC7
open InfoTheory.PaperProofs.ShannonCapacityC7ThetaExact

private theorem graphCompl_eq_compl {V : Type*} (G : SimpleGraph V) :
    graphCompl G = Gᶜ := by
  ext x y; rfl

/-- Exact Lovász theta of the complement of `C₇`:
`ϑ(C̄₇) = (1 + cos(π/7)) / cos(π/7)`. -/
theorem lovaszTheta_compl_cycle7_eq :
    lovaszTheta (graphCompl (cycleGraph 7)) =
      (1 + Real.cos (Real.pi / 7)) / Real.cos (Real.pi / 7) := by
  refine le_antisymm lovaszTheta_compl_cycle7_le ?_
  set γ := Real.cos (Real.pi / 7)
  have hpi := Real.pi_pos
  have hγpos : 0 < γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1γ : 0 < 1 + γ := by linarith
  have hprod := lovaszTheta_mul_compl_ge_card (cycleGraph 7)
  rw [← graphCompl_eq_compl, lovaszTheta_cycle7_eq] at hprod
  simp only [ZMod.card, Nat.cast_ofNat] at hprod
  have hpos : 0 < 7 * γ / (1 + γ) := by positivity
  rw [div_le_iff₀ hγpos]
  have h1 : (7 : ℝ) * (1 + γ) ≤ 7 * γ * lovaszTheta (graphCompl (cycleGraph 7)) := by
    have := mul_le_mul_of_nonneg_right hprod h1γ.le
    have hmul : 7 * γ / (1 + γ) * lovaszTheta (graphCompl (cycleGraph 7)) * (1 + γ) =
        7 * γ * lovaszTheta (graphCompl (cycleGraph 7)) := by field_simp
    linarith
  nlinarith

/-- Symmetric mirror of `capacity_eq_theta_of_product_ge`:
if `7 ≤ Θ(C₇) · Θ(C̄₇)`, then `Θ(C̄₇) = ϑ(C̄₇)`. -/
theorem capacity_compl_eq_theta_of_product_ge
    (h : 7 ≤ shannonCapacity (cycleGraph 7) * shannonCapacity (graphCompl (cycleGraph 7))) :
    shannonCapacity (graphCompl (cycleGraph 7)) = lovaszTheta (graphCompl (cycleGraph 7)) := by
  refine le_antisymm (shannonCapacity_le_lovaszTheta _) ?_
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < shannonCapacity (cycleGraph 7) :=
    zero_lt_one.trans_le (one_le_shannonCapacity _)
  have h1 : shannonCapacity (cycleGraph 7) * shannonCapacity (graphCompl (cycleGraph 7)) <
      lovaszTheta (cycleGraph 7) * lovaszTheta (graphCompl (cycleGraph 7)) :=
    calc _ < shannonCapacity (cycleGraph 7) * lovaszTheta (graphCompl (cycleGraph 7)) :=
          mul_lt_mul_of_pos_left hlt hpos
      _ ≤ _ := mul_le_mul_of_nonneg_right (shannonCapacity_le_lovaszTheta _)
          ((shannonCapacity_nonneg _).trans hlt.le)
  linarith [theta_product_cycle7_le]

/-- Corollary 1 (`cor:c7-barrier`, direct form):
If either `Θ(C₇) < ϑ(C₇)` or `Θ(C̄₇) < ϑ(C̄₇)`, then `(C₇, C̄₇)` is strictly supermultiplicative
(`n₀ ≤ 7`) and strictly superadditive on `7 + 7 = 14` vertices (`s* ≤ 14`). -/
theorem corollary_c7_barrier
    (h : shannonCapacity (cycleGraph 7) < lovaszTheta (cycleGraph 7) ∨
         shannonCapacity (graphCompl (cycleGraph 7)) < lovaszTheta (graphCompl (cycleGraph 7))) :
    shannonCapacity (cycleGraph 7) * shannonCapacity (graphCompl (cycleGraph 7)) < 7 ∧
    shannonCapacity (cycleGraph 7) + shannonCapacity (graphCompl (cycleGraph 7)) <
      shannonCapacity (disjointUnionGraph (cycleGraph 7) (graphCompl (cycleGraph 7))) := by
  have hprod_lt : shannonCapacity (cycleGraph 7) * shannonCapacity (graphCompl (cycleGraph 7)) < 7 := by
    by_contra hge
    push_neg at hge
    rcases h with h1 | h2
    · exact h1.ne (capacity_eq_theta_of_product_ge hge)
    · exact h2.ne (capacity_compl_eq_theta_of_product_ge hge)
  have hdiag : (7 : ℝ) ≤ indepNumber (strongProd (cycleGraph 7) (graphCompl (cycleGraph 7))) := by
    have hd := card_le_indepNumber_strongProd_compl (cycleGraph 7)
    simpa only [ZMod.card, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hd
  have hC7_ge3 : (3 : ℝ) ≤ shannonCapacity (cycleGraph 7) := by
    have hα : indepNumber (cycleGraph 7) = 3 := indepNumber_cycle7
    simpa [hα] using le_shannonCapacity (cycleGraph 7)
  have hC7_pos : 0 < shannonCapacity (cycleGraph 7) := by linarith
  have hPsq : (7 : ℝ) ≤ shannonCapacity (cycleGraph 7) ^ 2 := by nlinarith
  have hunion := unbalanced_binomial_lower (cycleGraph 7) (graphCompl (cycleGraph 7))
    (P := 7) (by norm_num) hdiag hPsq
  have hstrict : shannonCapacity (graphCompl (cycleGraph 7)) <
      7 / shannonCapacity (cycleGraph 7) := by
    rw [lt_div_iff₀' hC7_pos]
    exact hprod_lt
  exact ⟨hprod_lt, by linarith⟩

/-- Corollary 1 (`cor:c7-barrier`, contrapositive form):
If no pair of graphs on at most 14 total vertices is strictly superadditive (i.e., `s* ≥ 15`),
then both `Θ(C₇) = ϑ(C₇) = 7 cos(π/7)/(1 + cos(π/7))` and
`Θ(C̄₇) = ϑ(C̄₇) = (1 + cos(π/7))/cos(π/7)`. -/
theorem corollary_c7_barrier_contrapositive
    (hs15 : shannonCapacity (disjointUnionGraph (cycleGraph 7) (graphCompl (cycleGraph 7))) ≤
            shannonCapacity (cycleGraph 7) + shannonCapacity (graphCompl (cycleGraph 7))) :
    shannonCapacity (cycleGraph 7) = 7 * Real.cos (Real.pi / 7) / (1 + Real.cos (Real.pi / 7)) ∧
    shannonCapacity (graphCompl (cycleGraph 7)) =
      (1 + Real.cos (Real.pi / 7)) / Real.cos (Real.pi / 7) := by
  have h1 : shannonCapacity (cycleGraph 7) = lovaszTheta (cycleGraph 7) := by
    refine le_antisymm (shannonCapacity_le_lovaszTheta _) ?_
    by_contra hlt
    push_neg at hlt
    exact absurd (corollary_c7_barrier (Or.inl hlt)).2 (not_lt_of_ge hs15)
  have h2 : shannonCapacity (graphCompl (cycleGraph 7)) = lovaszTheta (graphCompl (cycleGraph 7)) := by
    refine le_antisymm (shannonCapacity_le_lovaszTheta _) ?_
    by_contra hlt
    push_neg at hlt
    exact absurd (corollary_c7_barrier (Or.inr hlt)).2 (not_lt_of_ge hs15)
  rw [h1, h2, lovaszTheta_cycle7_eq, lovaszTheta_compl_cycle7_eq]
  exact ⟨rfl, rfl⟩

end InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest
