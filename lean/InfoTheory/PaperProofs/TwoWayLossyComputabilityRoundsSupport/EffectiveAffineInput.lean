import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPEncoding

/-! # Rational likelihood tables for evaluating the Bernstein right-hand side -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators

/-- Interpret rational probability data as the real probability model. -/
def probDistOfRationals {α : Type} [Fintype α] (p : α → ℚ)
    (hn : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) : ProbDist α where
  pmf a := (p a : ℝ)
  nonneg a := Rat.cast_nonneg.mpr (hn a)
  sum_one := by exact_mod_cast hs

/-- Complete rational simplex coordinates by filling in the last coordinate. -/
def rationalAffineComplete {m : ℕ} (u : Fin (m - 1) → ℚ) (j : Fin m) : ℚ :=
  if hj : j.val < m - 1 then u ⟨j.val, hj⟩ else 1 - ∑ i, u i

theorem rationalAffineComplete_cast {m : ℕ} (hm : 1 ≤ m) (u : Fin (m - 1) → ℚ)
    (hu : (fun i => (u i : ℝ)) ∈ affineSimplex m) (j : Fin m) :
    (rationalAffineComplete u j : ℝ) = (probDistOfAffine hm (fun i => (u i : ℝ)) hu).pmf j := by
  unfold rationalAffineComplete probDistOfAffine
  dsimp only
  split_ifs <;> push_cast <;> rfl

/-- Form the exact rational likelihood weights from the two affine blocks. -/
def rationalAffineLikelihood {k l : ℕ} (p : Fin k × Fin l → ℚ)
    (z : Fin ((k - 1) + (l - 1)) → ℚ) (x : Fin k) (y : Fin l) : ℚ :=
  p (x, y) * rationalAffineComplete (fun i => z (Fin.castAdd (l - 1) i)) x *
    rationalAffineComplete (fun j => z (Fin.natAdd (k - 1) j)) y

theorem rationalAffineLikelihood_cast {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (P : ProbDist (Fin k × Fin l)) (p : Fin k × Fin l → ℚ)
    (hp : ∀ v, (p v : ℝ) = P.pmf v)
    (z : Fin ((k - 1) + (l - 1)) → ℚ)
    (hz : (fun i => (z i : ℝ)) ∈ affineSet k l) (x : Fin k) (y : Fin l) :
    (rationalAffineLikelihood p z x y : ℝ) =
      likelihoodTable P (probDistOfAffine hk (splitA (fun i => (z i : ℝ))) hz.1)
        (probDistOfAffine hl (splitB (fun i => (z i : ℝ))) hz.2) x y := by
  unfold rationalAffineLikelihood likelihoodTable
  push_cast
  rw [hp, rationalAffineComplete_cast hk _ hz.1, rationalAffineComplete_cast hl _ hz.2]
  rfl

theorem rationalAffineLikelihood_nonneg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (P : ProbDist (Fin k × Fin l)) (p : Fin k × Fin l → ℚ) (hp : ∀ v, (p v : ℝ) = P.pmf v)
    (z : Fin ((k - 1) + (l - 1)) → ℚ)
    (hz : (fun i => (z i : ℝ)) ∈ affineSet k l) (x : Fin k) (y : Fin l) :
    0 ≤ rationalAffineLikelihood p z x y := by
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [rationalAffineLikelihood_cast hk hl P p hp z hz]
  exact likelihoodTable_nonneg _ _ _ _ _

theorem rationalAffineLikelihood_mass_le_one {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (P : ProbDist (Fin k × Fin l)) (p : Fin k × Fin l → ℚ) (hp : ∀ v, (p v : ℝ) = P.pmf v)
    (z : Fin ((k - 1) + (l - 1)) → ℚ)
    (hz : (fun i => (z i : ℝ)) ∈ affineSet k l) :
    (∑ x, ∑ y, rationalAffineLikelihood p z x y) ≤ 1 := by
  have h : (∑ x, ∑ y, (rationalAffineLikelihood p z x y : ℝ)) ≤ 1 := by
    simp_rw [rationalAffineLikelihood_cast hk hl P p hp z hz]
    exact totalMass_le_one _ _ _
  exact_mod_cast h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
