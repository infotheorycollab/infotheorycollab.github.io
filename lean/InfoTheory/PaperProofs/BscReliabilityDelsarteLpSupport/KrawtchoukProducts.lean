import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Barrier
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.KrawtchoukBound
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.Krawtchouk
import Lean.Util.CollectAxioms

/-! # Nonnegative products of the binary Krawtchouk basis on the Hamming shells -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

/-- The real-argument polynomial agrees with the Walsh shell polynomial at
each integer distance in the block. -/
theorem krawtchouk_eq_discrete {n i : ℕ} (hi : i ≤ n) (j : ℕ) :
    krawtchouk n j i = CompoundBscZReliability.krawtchouk n j i := by
  unfold krawtchouk CompoundBscZReliability.krawtchouk
  simp only [← Nat.cast_sub hi, realChoose_nat]

private theorem krawtchouk_eq_airy {n i : ℕ} (hi : i ≤ n) (j : ℕ) :
    krawtchouk n j i = DelsarteLpAirySecondOrder.krawtchouk n j i := by
  unfold krawtchouk DelsarteLpAirySecondOrder.krawtchouk
  simp only [← Nat.cast_sub hi, realChoose_nat]

private theorem krawtchouk_transpose_to_normalized {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    krawtchouk n i j = (n.choose i : ℝ) * krawtchoukNorm n j i := by
  have h := DelsarteLpAirySecondOrder.krawtchouk_symmetry hi hj
  rw [← krawtchouk_eq_airy hj i, ← krawtchouk_eq_airy hi j] at h
  unfold krawtchoukNorm
  rw [← mul_div_assoc]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hj))).mpr
  rw [mul_comm]
  exact h

private def subsetWord {n : ℕ} (S : Finset (Fin n)) (t : Fin n) : Fin 2 :=
  if t ∈ S then 1 else 0

private theorem hammingWeight_subsetWord {n : ℕ} (S : Finset (Fin n)) :
    CompoundBscZReliability.hammingWeight (subsetWord S) = S.card := by
  unfold CompoundBscZReliability.hammingWeight
  congr 1
  ext t
  by_cases ht : t ∈ S <;> simp [subsetWord, ht]

private theorem walshChar_subsetWord {n : ℕ} (S T : Finset (Fin n)) :
    CompoundBscZReliability.walshChar S (subsetWord T) = (-1 : ℝ) ^ (S ∩ T).card := by
  unfold CompoundBscZReliability.walshChar
  have hFactor (t : Fin n) : (if subsetWord T t = 1 then (-1 : ℝ) else 1) =
      if t ∈ T then -1 else 1 := by
    by_cases ht : t ∈ T <;> simp [subsetWord, ht]
  simp_rw [hFactor]
  rw [← prod_filter, filter_mem_eq_inter, prod_const]

private theorem krawtchouk_eq_sum_walshChar_subsetWord {n j : ℕ} (S : Finset (Fin n)) :
    krawtchouk n j (S.card : ℝ) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard j,
        CompoundBscZReliability.walshChar T (subsetWord S) := by
  rw [CompoundBscZReliability.sum_walshChar_eq_krawtchouk, hammingWeight_subsetWord]
  exact krawtchouk_eq_discrete (by simpa using card_le_univ S) j

private def basisProductPairs (n j l : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard j ×ˢ (univ : Finset (Fin n)).powersetCard l

/-- Averaging the two Walsh sums on a Hamming shell gives one normalized
Krawtchouk term for each pair of subsets of the prescribed cardinalities. -/
private theorem krawtchouk_mul_eq_pair_sum {n i : ℕ} (hi : i ≤ n) (j l : ℕ) :
    krawtchouk n j i * krawtchouk n l i =
      ∑ p ∈ basisProductPairs n j l, krawtchoukNorm n (symmDiff p.1 p.2).card i := by
  let shell := (univ : Finset (Fin n)).powersetCard i
  let pairs := basisProductPairs n j l
  have hCard : (shell.card : ℝ) = (n.choose i : ℝ) := by
    simp [shell, card_powersetCard]
  have hExpand (T : Finset (Fin n)) (hT : T ∈ shell) :
      krawtchouk n j i * krawtchouk n l i = ∑ p ∈ pairs,
        CompoundBscZReliability.walshChar (symmDiff p.1 p.2) (subsetWord T) := by
    have hTi := (mem_powersetCard.mp hT).2
    rw [← hTi, krawtchouk_eq_sum_walshChar_subsetWord, krawtchouk_eq_sum_walshChar_subsetWord,
      sum_mul_sum]
    unfold pairs basisProductPairs
    rw [sum_product]
    simp only [CompoundBscZReliability.walshChar_mul]
  have hAverage (U : Finset (Fin n)) :
      (∑ T ∈ shell, CompoundBscZReliability.walshChar U (subsetWord T)) =
        (n.choose i : ℝ) * krawtchoukNorm n U.card i := by
    calc
      _ = ∑ T ∈ shell, CompoundBscZReliability.walshChar T (subsetWord U) := by
        exact sum_congr rfl fun T _ => by rw [walshChar_subsetWord, walshChar_subsetWord, inter_comm]
      _ = krawtchouk n i (U.card : ℝ) := (krawtchouk_eq_sum_walshChar_subsetWord U).symm
      _ = _ := krawtchouk_transpose_to_normalized hi (by simpa using card_le_univ U)
  have hMul : (n.choose i : ℝ) * (krawtchouk n j i * krawtchouk n l i) =
      (n.choose i : ℝ) * ∑ p ∈ pairs, krawtchoukNorm n (symmDiff p.1 p.2).card i := by
    calc
      _ = ∑ _T ∈ shell, krawtchouk n j i * krawtchouk n l i := by rw [sum_const, nsmul_eq_mul, hCard]
      _ = ∑ T ∈ shell, ∑ p ∈ pairs,
          CompoundBscZReliability.walshChar (symmDiff p.1 p.2) (subsetWord T) := sum_congr rfl hExpand
      _ = ∑ p ∈ pairs, (n.choose i : ℝ) * krawtchoukNorm n (symmDiff p.1 p.2).card i := by
        rw [sum_comm]
        exact sum_congr rfl fun p _ => hAverage _
      _ = _ := (mul_sum ..).symm
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hi)) hMul

/-- Nonnegative basis coefficients for the product, based on the cardinality
of the symmetric difference of the two subsets in its Walsh expansion. -/
def krawtchoukProductCoeffs (n j l : ℕ) (k : Fin (n + 1)) : ℝ :=
  ((basisProductPairs n j l).filter (fun p => (symmDiff p.1 p.2).card = k.1)).card

theorem krawtchoukProductCoeffs_nonneg (n j l : ℕ) (k : Fin (n + 1)) :
    0 ≤ krawtchoukProductCoeffs n j l k := Nat.cast_nonneg _

/-- The constant coefficient counts equal pairs of subsets. -/
theorem krawtchoukProductCoeffs_zero (n j l : ℕ) :
    krawtchoukProductCoeffs n j l 0 = if j = l then (n.choose j : ℝ) else 0 := by
  let pairs := (basisProductPairs n j l).filter
    (fun p => (symmDiff p.1 p.2).card = 0)
  have hEqual {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ pairs) : p.1 = p.2 :=
    Finset.symmDiff_eq_empty.mp (card_eq_zero.mp (mem_filter.mp hp).2)
  change (pairs.card : ℝ) = _
  split_ifs with hjl
  · subst l
    let shell := (univ : Finset (Fin n)).powersetCard j
    have hCard : pairs.card = shell.card := by
      refine card_bij' (fun p _ => p.1) (fun T _ => (T, T)) ?_ ?_ ?_ ?_
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro T hT
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hT, hT⟩,
          card_eq_zero.mpr (Finset.symmDiff_eq_empty.mpr rfl)⟩
      · intro p hp
        exact Prod.ext rfl (hEqual hp)
      · intro T _
        rfl
    rw [hCard]
    simp [shell, card_powersetCard]
  · have hEmpty : pairs = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hFirst, hSecond⟩ := mem_product.mp (mem_filter.mp hp).1
      have hFirstCard := (mem_powersetCard.mp hFirst).2
      have hSecondCard := (mem_powersetCard.mp hSecond).2
      exact hjl (hFirstCard.symm.trans ((congrArg card (hEqual hp)).trans hSecondCard))
    simp [hEmpty]

/-- Products of unnormalized Krawtchouk basis elements have nonnegative
coefficients in the normalized basis on the entire integer grid. -/
theorem krawtchouk_mul_eq_norm_sum {n i : ℕ} (hi : i ≤ n) (j l : ℕ) :
    krawtchouk n j i * krawtchouk n l i =
      ∑ k : Fin (n + 1), krawtchoukProductCoeffs n j l k * krawtchoukNorm n k.1 i := by
  rw [krawtchouk_mul_eq_pair_sum hi]
  let difference (p : Finset (Fin n) × Finset (Fin n)) : Fin (n + 1) :=
    ⟨(symmDiff p.1 p.2).card, Nat.lt_succ_of_le (by simpa using card_le_univ (symmDiff p.1 p.2))⟩
  change (∑ p ∈ basisProductPairs n j l, krawtchoukNorm n (difference p).1 i) = _
  rw [← sum_fiberwise_of_maps_to (g := difference) (t := (univ : Finset (Fin (n + 1))))
    (fun p _ => mem_univ (difference p)) (fun p => krawtchoukNorm n (difference p).1 i)]
  refine sum_congr rfl fun k _ => ?_
  have hFilter : (basisProductPairs n j l).filter (fun p => difference p = k) =
      (basisProductPairs n j l).filter (fun p => (symmDiff p.1 p.2).card = k.1) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  rw [hFilter]
  calc
    _ = ∑ p ∈ (basisProductPairs n j l).filter (fun p => (symmDiff p.1 p.2).card = k.1),
        krawtchoukNorm n k.1 i := by
      exact sum_congr rfl fun p hp => by rw [show (difference p).1 = k.1 from (mem_filter.mp hp).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, krawtchoukProductCoeffs]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``krawtchouk_mul_eq_norm_sum, ``krawtchoukProductCoeffs_zero] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
