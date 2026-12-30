import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralIdentity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The exact Hamming-layer counts and weighted form of the spectral cutoff obstruction. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private def wordSupportEquiv (n : ℕ) : Word n ≃ Finset (Fin n) where
  toFun w := Finset.univ.filter fun i => w i = true
  invFun s i := decide (i ∈ s)
  left_inv w := by
    funext i
    cases h : w i <;> simp [h]
  right_inv s := by
    ext i
    simp

private theorem wordSupport_card {n : ℕ} (w : Word n) :
    (wordSupportEquiv n w).card = wordWeight w := by
  change (Finset.univ.filter fun i => w i = true).card = wordWeight w
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

/-- The number of binary words in an exact weight layer is the binomial coefficient. -/
theorem wordWeight_fintypeCard (n j : ℕ) : Fintype.card {w : Word n // wordWeight w = j} = n.choose j := by
  classical
  let e := (wordSupportEquiv n).subtypeEquiv (p := fun w => wordWeight w = j)
    (q := fun s => s.card = j) (fun w => by rw [wordSupport_card])
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

/-- A lower bound on the weight of each layer converts a weighted error
budget into the exact obstruction on the number of thresholds. -/
theorem thresholdBand_weighted_card_bound {F : Type*} [Field F] [DecidableEq F] (α : F)
    (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (K : Finset ℕ) (c : ℕ → F) (lo hi : ℕ)
    (weight : ℕ → ℝ) {lower budget : ℝ} (hlower : 0 < lower)
    (hweight : ∀ j ∈ Finset.Icc lo hi, lower ≤ weight j)
    (hmatch : let bad := (Finset.Icc lo hi).filter fun j =>
        (∑ k ∈ K, if j ≤ k then c k else 0) ≠ α ^ j
      (∑ j ∈ bad, weight j) ≤ budget) :
    ((hi - lo : ℕ) : ℝ) ≤ K.card + 2 * (budget / lower) := by
  classical
  let bad := (Finset.Icc lo hi).filter fun j => (∑ k ∈ K, if j ≤ k then c k else 0) ≠ α ^ j
  have hsum : (bad.card : ℝ) * lower ≤ ∑ j ∈ bad, weight j := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := bad) (fun j hj => hweight j (Finset.mem_filter.mp hj).1))
  have hbad : (bad.card : ℝ) ≤ budget / lower := (le_div_iff₀ hlower).2 (hsum.trans hmatch)
  have hcard : hi - lo ≤ K.card + 2 * bad.card := thresholdBand_card_bound α hα₀ hα₁ K c lo hi
  have hcast : ((hi - lo : ℕ) : ℝ) ≤ K.card + 2 * (bad.card : ℝ) := by exact_mod_cast hcard
  linarith only [hcast, hbad]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
