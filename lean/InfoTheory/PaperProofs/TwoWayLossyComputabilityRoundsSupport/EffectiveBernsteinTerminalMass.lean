import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalEntropyVisit
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveInputBitBounds

/-! # Uniform bit heights and range bounds for every likelihood mass query -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalEntropy

open scoped BigOperators
open Finset
open ReducerEntropyQueries (Query)

theorem mass_range {k l : ℕ} (w : Fin k → Fin l → ℚ)
    (nonneg : ∀ i j, 0 ≤ w i j) (total : (∑ x, ∑ y, w x y) ≤ 1) (q : Query k l) :
    0 ≤ mass w q ∧ mass w q ≤ 1 := by
  have row_nonneg (i : Fin k) : 0 ≤ ∑ j, w i j := sum_nonneg fun j _ => nonneg i j
  have row_le (i : Fin k) : (∑ j, w i j) ≤ 1 :=
    (single_le_sum (fun j (_ : j ∈ univ) => row_nonneg j) (mem_univ i)).trans total
  cases q with
  | joint p =>
    exact ⟨nonneg p.1 p.2, (single_le_sum (fun j (_ : j ∈ univ) => nonneg p.1 j) (mem_univ p.2)).trans
      (row_le p.1)⟩
  | col j =>
    refine ⟨sum_nonneg (fun i _ => nonneg i j), ?_⟩
    apply le_trans _ total
    exact sum_le_sum fun i _ => single_le_sum (fun y (_ : y ∈ univ) => nonneg i y) (mem_univ j)
  | row i => exact ⟨row_nonneg i, row_le i⟩

def massWidth (k l B : ℕ) : ℕ := (k + l + 1) * (B + 1)

theorem mass_height {k l B : ℕ} (w : Fin k → Fin l → ℚ)
    (fits : ∀ i j, BernsteinRatHeight (w i j) B) (q : Query k l) : BernsteinRatHeight (mass w q) (massWidth k l B) := by
  cases q with
  | joint p =>
    exact (fits p.1 p.2).mono ((Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ (by omega)))
  | col j =>
    have h := BernsteinRatHeight.sum (univ : Finset (Fin k)) (fun i => w i j) (fun i _ => fits i j)
    simp only [card_univ, Fintype.card_fin] at h
    exact h.mono (Nat.mul_le_mul_right (B + 1) (by omega))
  | row i =>
    have h := BernsteinRatHeight.sum (univ : Finset (Fin l)) (fun j => w i j) (fun j _ => fits i j)
    simp only [card_univ, Fintype.card_fin] at h
    exact h.mono (Nat.mul_le_mul_right (B + 1) (by omega))

theorem affine_mass_bounds {k l N H B : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : Fin k × Fin l → ℚ) (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1)
    (hp : ∀ z, BernsteinRatHeight (p z) B) (m : BernsteinSimplexNumerators k l N) (hN : N ≤ 2 ^ H)
    (hz : (fun i => (bernsteinSimplexPoint m i : ℝ)) ∈ affineSet k l) :
    let w := rationalAffineLikelihood p (bernsteinSimplexPoint m)
    ∀ q, BernsteinRatHeight (mass w q) (massWidth k l (B + (k + 1) * (2 * H + 1) + (l + 1) * (2 * H + 1))) ∧
      0 ≤ mass w q ∧ mass w q ≤ 1 := by
  let P := probDistOfRationals p hP hSum
  let z := bernsteinSimplexPoint m
  let w := rationalAffineLikelihood p z
  have exact_input : ∀ a, (p a : ℝ) = P.pmf a := fun _ => rfl
  have nonnegative := rationalAffineLikelihood_nonneg hk hl P p exact_input z hz
  have sum_le := rationalAffineLikelihood_mass_le_one hk hl P p exact_input z hz
  change ∀ q, BernsteinRatHeight (mass w q) _ ∧ 0 ≤ mass w q ∧ mass w q ≤ 1
  intro q
  exact ⟨mass_height w (rationalAffineLikelihood_height hp hN m) q, mass_range w nonnegative sum_le q⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalEntropy
