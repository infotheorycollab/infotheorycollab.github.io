import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.InnerCodeExistence
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalPrefixPotential
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalSuffixLaw
import Lean.Util.CollectAxioms

/-! The low-rate greedy matrix realizes the inner-code existence bounds. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Interpret the list produced by the rational scan as a binary matrix. -/
def lowRateGreedyMatrix (k m : ℕ) (s : ℚ) : Matrix (Fin k) (Fin m) (ZMod 2) :=
  let columns := lowRateGreedyColumns k m s
  fun i j => columns.get (Fin.cast (lowRateGreedyColumns_spec k m s).1.symm j) i

private theorem lowRateGreedyMatrix_columns (k m : ℕ) (s : ℚ) :
    (List.ofFn fun j : Fin m => fun i : Fin k => lowRateGreedyMatrix k m s i j) =
      lowRateGreedyColumns k m s := by
  apply List.ext_getElem
  · rw [List.length_ofFn, (lowRateGreedyColumns_spec k m s).1]
  · intro j hj jBound
    rw [List.getElem_ofFn]
    rfl

private theorem lowRateGreedy_initial_bound {k m : ℕ} (hm : 0 < m) {s : ℚ}
    (hs : 0 < (s : ℝ)) :
    (lowRatePrefixPotential (k := k) m s [] : ℝ) ≤
      ((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) := by
  have hsRat : 0 < s := by exact_mod_cast hs
  rw [lowRatePrefixPotential_empty k m (show 1 + s ≠ 0 by positivity)]
  rw [fairSuffixExpectation_eq_binary_average]
  let bad := (Finset.univ : Finset (Fin m → ZMod 2)).filter (fun y =>
    (hammingWt y : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))))
  have hCount : (∑ y : Fin m → ZMod 2,
      (if lowRateBadWeight k m (0 + hammingWt y) then (1 : ℚ) else 0)) = bad.card := by
    simp only [zero_add, lowRateBadWeight_iff hm, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one, bad]
  rw [hCount]
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, div_eq_inv_mul, UParam]
  have hHoeff := unif_bin_hoeffding_lt m (Real.sqrt_nonneg ((k : ℝ) / (m : ℝ)))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hExponent : -2 * (m : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ)) ^ 2 = -2 * (k : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hmR.ne']
  rw [hExponent] at hHoeff
  have hQ : 0 ≤ (2 : ℝ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hNonneg : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  linarith only [mul_le_mul_of_nonneg_left hHoeff hQ, hNonneg]

/-- The explicit rational matrix has the Walsh and minimum-weight bounds
under the same hypothesis as the probabilistic inner-code existence proof. -/
theorem lowRateGreedyMatrix_spec {k m : ℕ} (hm : 0 < m) {s : ℚ} (hs : 0 < (s : ℝ))
    (hBound : ((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) < 1) :
    let G := lowRateGreedyMatrix k m s
    EsVal G s ≤ ((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) ∧
      ∀ a : Fin k → ZMod 2, a ≠ 0 →
        (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ≤ hammingWt (innerEncode G a) := by
  intro G
  let bad := (Finset.univ : Finset (Fin k → ZMod 2)).filter (fun a => a ≠ 0 ∧
    (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))))
  have hCast : (lowRatePrefixPotential m s (lowRateGreedyColumns k m s) : ℝ) ≤
      (lowRatePrefixPotential (k := k) m s [] : ℝ) := by exact_mod_cast (lowRateGreedyColumns_spec k m s).2
  have hStep : EsVal G s + (bad.card : ℝ) ≤ (lowRatePrefixPotential (k := k) m s [] : ℝ) := by
    rw [← lowRateGreedyMatrix_columns k m s, lowRatePrefixPotential_terminal hm (by positivity)] at hCast
    exact hCast
  have hUpper := hStep.trans (lowRateGreedy_initial_bound (k := k) hm hs)
  have hEs : 0 ≤ EsVal G s := EsVal_nonneg G hs.le
  refine ⟨(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hUpper, ?_⟩
  intro a ha
  by_contra! hWeight
  have haMem : a ∈ bad := mem_filter.mpr ⟨mem_univ _, ha, hWeight⟩
  have hPos : (1 : ℝ) ≤ bad.card := by exact_mod_cast card_pos.mpr ⟨a, haMem⟩
  linarith only [hUpper, hBound, hEs, hPos]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRateGreedyMatrix, ``lowRateGreedyMatrix_spec] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
