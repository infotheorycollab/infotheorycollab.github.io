import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredLinearProgram
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.StrictlyFeasibleLinearDual

/-! Complementary slackness for the strictly feasible censored program. -/

noncomputable section

open Classical
open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

variable {q : ℝ} {n : ℕ}

theorem constraintEval_coords_eq (F G : CensoredFlow q n)
    (h : ∀ j, 1 ≤ j → j ≤ n + 1 → F.outP j = G.outP j) :
    constraintEval q n F.coordinates = constraintEval q n G.coordinates := by
  apply Prod.ext
  · funext i
    change conservationEval n (i : ℕ) F.coordinates = conservationEval n (i : ℕ) G.coordinates
    rw [F.conservationEval_coordinates _ (Nat.le_of_lt_succ i.isLt),
      G.conservationEval_coordinates _ (Nat.le_of_lt_succ i.isLt)]
  · funext j
    change outputEval q n ((j : ℕ) + 1) F.coordinates = outputEval q n ((j : ℕ) + 1) G.coordinates
    rw [F.outputEval_coordinates, G.outputEval_coordinates]
    exact h _ (by omega) (by have := j.isLt; omega)

def unitEdge (e : Edge n) : Edge n → ℝ := Pi.single e 1

/-- Reduced cost of an edge for a multiplier on the constraint-map range. -/
def edgeSlack (q : ℝ) (n : ℕ) (y : (constraintEval q n).range →ₗ[ℝ] ℝ) (e : Edge n) : ℝ :=
  y ((constraintEval q n).rangeRestrict (unitEdge e)) - objectiveEval q n (unitEdge e)

private theorem coords_sum_unitEdge (x : Edge n → ℝ) : x = ∑ e, x e • unitEdge e := by
  funext e
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single e]
  · simp [unitEdge]
  · intro r _ hr
    simp [unitEdge, Pi.single_eq_of_ne hr.symm]
  · simp

private theorem edgeSlack_sum (y : (constraintEval q n).range →ₗ[ℝ] ℝ) (x : Edge n → ℝ) :
    (∑ e, x e * edgeSlack q n y e) = y ((constraintEval q n).rangeRestrict x) - objectiveEval q n x := by
  rw [show (∑ e, x e * edgeSlack q n y e) =
      (∑ e, x e * y ((constraintEval q n).rangeRestrict (unitEdge e))) -
      ∑ e, x e * objectiveEval q n (unitEdge e) by simp only [edgeSlack, mul_sub, Finset.sum_sub_distrib]]
  conv_rhs => rw [coords_sum_unitEdge x]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- A strictly feasible censored output admits an optimal unit flow and
an exact dual certificate. Reduced costs are nonnegative, vanish on
positive optimal edges, and sum to the cost gap for every feasible flow. -/
theorem exists_optimal_with_dual (F : CensoredFlow q n)
    (hF : ∀ i j, i < j → j ≤ n + 1 → 0 < F.pi i j) :
    ∃ (G : CensoredFlow q n) (y : (constraintEval q n).range →ₗ[ℝ] ℝ),
      (∀ j, 1 ≤ j → j ≤ n + 1 → G.outP j = F.outP j) ∧
      (∀ e, 0 ≤ edgeSlack q n y e) ∧
      (∀ e, 0 < G.coordinates e → edgeSlack q n y e = 0) ∧
      ∀ H : CensoredFlow q n, (∀ j, 1 ≤ j → j ≤ n + 1 → H.outP j = F.outP j) →
        H.condEnt - G.condEnt = ∑ e, H.coordinates e * edgeSlack q n y e := by
  let A := constraintEval q n
  let c := objectiveEval q n
  obtain ⟨x, hx, hAx, hmax⟩ := F.exists_maximizing_coordinates
  obtain ⟨G, hG, hout⟩ := F.exists_coordinates_of_constraintEval x hx hAx
  have hFpos (e : Edge n) : 0 < F.coordinates e := by
    obtain ⟨⟨i, j⟩, hij⟩ := e
    exact hF i j hij (by have := j.isLt; omega)
  obtain ⟨y, hweak, heq⟩ := linear_dual_of_positive_feasible A c F.coordinates x hFpos hAx.symm hx
    (fun z hz hAz => hmax z hz (hAz.trans hAx))
  have hs (e : Edge n) : 0 ≤ edgeSlack q n y e := by
    apply sub_nonneg.mpr
    exact hweak (unitEdge e) (fun f => by
      by_cases h : e = f
      · subst f; simp [unitEdge]
      · simp [unitEdge, Pi.single_eq_of_ne (Ne.symm h)])
  have hGap (H : CensoredFlow q n) (hp : ∀ j, 1 ≤ j → j ≤ n + 1 → H.outP j = F.outP j) :
      H.condEnt - G.condEnt = ∑ e, H.coordinates e * edgeSlack q n y e := by
    have ha : A.rangeRestrict H.coordinates = A.rangeRestrict x :=
      Subtype.ext ((H.constraintEval_coords_eq F hp).trans hAx.symm)
    rw [edgeSlack_sum, ha, heq, ← hG]
    change H.condEnt - G.condEnt = objectiveEval q n G.coordinates - objectiveEval q n H.coordinates
    rw [G.objectiveEval_coordinates, H.objectiveEval_coordinates]
    ring
  refine ⟨G, y, hout, hs, ?_, hGap⟩
  intro e he
  have hs0 : (∑ f, G.coordinates f * edgeSlack q n y f) = 0 := by simpa using (hGap G hout).symm
  have hNonneg (f : Edge n) : 0 ≤ G.coordinates f * edgeSlack q n y f :=
    mul_nonneg (G.nonneg _ _) (hs f)
  have hle : G.coordinates e * edgeSlack q n y e ≤ ∑ f, G.coordinates f * edgeSlack q n y f :=
    Finset.single_le_sum (fun f _ => hNonneg f) (Finset.mem_univ e)
  rw [hs0] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle he) (hs e)

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``CensoredFlow.exists_optimal_with_dual
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "CensoredFlow.exists_optimal_with_dual depends on disallowed axioms: {extra}"
