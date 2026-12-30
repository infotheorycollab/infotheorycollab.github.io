import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalWeightGreedy
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalSuffixLaw
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.InnerCodeExistence

/-! The two-sided weight-window objective for the constant-distance inner code. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A bad row has either its weight or its complement below the cutoff. -/
def constantDistancePenalty (m minimumWeight weight : ℕ) : ℚ :=
  if weight < minimumWeight ∨ m - weight < minimumWeight then 1 else 0

private theorem constantDistancePenalty_cast {m weight : ℕ} (hw : weight ≤ m) (distance : ℝ) :
    (constantDistancePenalty m ⌈distance * (m : ℝ)⌉₊ weight : ℝ) =
      if (weight : ℝ) < distance * (m : ℝ) ∨ (1 - distance) * (m : ℝ) < (weight : ℝ)
      then 1 else 0 := by
  have hUpper : ((m - weight : ℕ) : ℝ) < distance * (m : ℝ) ↔
      (1 - distance) * (m : ℝ) < (weight : ℝ) := by
    rw [Nat.cast_sub hw]
    constructor <;> intro h <;> linarith only [h]
  simp only [constantDistancePenalty, Nat.lt_ceil, hUpper, apply_ite, Rat.cast_one, Rat.cast_zero]
  split_ifs <;> rfl

private theorem fairSuffixExpectation_expPenalty (penalty : ℕ → ℚ) (z : ℚ) (m w : ℕ) :
    fairSuffixExpectation (fun i => z ^ i / 2 + penalty i) m w =
      z ^ w * ((1 + z) / 2) ^ m / 2 + fairSuffixExpectation penalty m w := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    simp only [fairSuffixExpectation_succ, ih, pow_succ]
    ring

private theorem constantDistancePenalty_average (m : ℕ) {distance : ℝ}
    (hd0 : 0 < distance) (hd1 : distance < 1 / 2) :
    (fairSuffixExpectation (constantDistancePenalty m ⌈distance * (m : ℝ)⌉₊) m 0 : ℝ) ≤
      2 * (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt distance)) := by
  have hAverage : (fairSuffixExpectation (constantDistancePenalty m ⌈distance * (m : ℝ)⌉₊) m 0 : ℝ) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ y : Fin m → ZMod 2,
        (constantDistancePenalty m ⌈distance * (m : ℝ)⌉₊ (hammingWt y) : ℝ) := by
    rw [fairSuffixExpectation_eq_binary_average]
    simp only [zero_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sum]
    ring
  rw [hAverage]
  have hCast (y : Fin m → ZMod 2) := constantDistancePenalty_cast (hammingWt_le y) distance
  simp_rw [hCast]
  let small := (univ : Finset (Fin m → ZMod 2)).filter (fun y => (hammingWt y : ℝ) < distance * m)
  let large := (univ : Finset (Fin m → ZMod 2)).filter (fun y => (1 - distance) * m < (hammingWt y : ℝ))
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hUnion : univ.filter (fun y : Fin m → ZMod 2 =>
      (hammingWt y : ℝ) < distance * m ∨ (1 - distance) * m < (hammingWt y : ℝ)) = small ∪ large := by
    ext y; simp [small, large]
  rw [hUnion]
  have hCard : ((small ∪ large).card : ℝ) ≤ (small.card : ℝ) + (large.card : ℝ) := by
    exact_mod_cast card_union_le small large
  have hLow := unif_bin_chernoff_lt m hd0 hd1
  have hHigh := unif_bin_chernoff_gt m hd0 hd1
  calc
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * ((small.card : ℝ) + (large.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hCard (by positivity)
    _ ≤ _ := by rw [mul_add]; exact (add_le_add hLow hHigh).trans_eq (by ring)

/-- Select the constant-distance inner matrix by exact rational scores. -/
def constDeltaGreedyMatrix (k m : ℕ) (s : ℚ) (minimumWeight : ℕ) : Matrix (Fin k) (Fin m) (ZMod 2) :=
  let z := (1 - s) / (1 + s)
  let mass := (2 : ℚ) ^ k * ((1 + s) ^ m)⁻¹
  weightGreedyMatrix k m ((1 - mass) / 2) (fun i => z ^ i / 2 + constantDistancePenalty m minimumWeight i)

/-- The generated matrix meets exactly the two-sided weight and Walsh targets. -/
theorem constDeltaGreedyMatrix_spec {k m : ℕ} {s : ℚ} {distance : ℝ}
    (hs : 0 < (s : ℝ)) (hd0 : 0 < distance) (hd1 : distance < 1 / 2)
    (hBad : 2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt distance)) < 1 / 2) :
    let G := constDeltaGreedyMatrix k m s ⌈distance * (m : ℝ)⌉₊
    EsVal G s < 2 * ((2 : ℝ) ^ k * UParam m s)⁻¹ ∧
      ∀ a : Fin k → ZMod 2, a ≠ 0 →
        distance * (m : ℝ) ≤ (hammingWt (innerEncode G a) : ℝ) ∧
        (hammingWt (innerEncode G a) : ℝ) ≤ (1 - distance) * (m : ℝ) := by
  intro G
  let Q := (2 : ℝ) ^ k
  let U := UParam m s
  let z : ℚ := (1 - s) / (1 + s)
  let penalty := constantDistancePenalty m ⌈distance * (m : ℝ)⌉₊
  let w := fun a : Fin k → ZMod 2 => hammingWt (innerEncode G a)
  let rows := (univ : Finset (Fin k → ZMod 2)).filter (· ≠ 0)
  let bad := rows.filter (fun a => (w a : ℝ) < distance * m ∨ (1 - distance) * m < (w a : ℝ))
  have hsQ : 0 < s := by exact_mod_cast hs
  have hMean : (1 + z) / 2 = (1 + s)⁻¹ := by
    dsimp only [z]
    field_simp <;> ring
  have hQR : 0 < Q := by dsimp only [Q]; positivity
  have hU : 0 < U := by dsimp only [U, UParam]; positivity
  have hPenalty := constantDistancePenalty_average m hd0 hd1
  change (fairSuffixExpectation penalty m 0 : ℝ) ≤ _ at hPenalty
  have hScore := weightGreedyMatrix_spec k m
    ((1 - (2 : ℚ) ^ k * ((1 + s) ^ m)⁻¹) / 2) (fun i => z ^ i / 2 + penalty i)
  change _ + (∑ a ∈ rows, (z ^ w a / 2 + penalty (w a))) ≤ _ at hScore
  rw [fairSuffixExpectation_expPenalty, pow_zero, one_mul, hMean, inv_pow] at hScore
  have hReal := (Rat.cast_le (K := ℝ)).mpr hScore
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sum,
    Rat.cast_inv, Rat.cast_one, Rat.cast_ofNat] at hReal
  change (1 - Q * U) / 2 + (∑ a ∈ rows, ((z : ℝ) ^ w a / 2 + (penalty (w a) : ℝ))) ≤
    (1 - Q * U) / 2 + (Q - 1) * (U / 2 + (fairSuffixExpectation penalty m 0 : ℝ)) at hReal
  have hPenaltySum : (∑ a ∈ rows, (penalty (w a) : ℝ)) = bad.card := by
    have hCast (a : Fin k → ZMod 2) := constantDistancePenalty_cast (hammingWt_le (innerEncode G a)) distance
    simp_rw [show ∀ a : Fin k → ZMod 2, (penalty (w a) : ℝ) =
      (if (w a : ℝ) < distance * m ∨ (1 - distance) * m < (w a : ℝ) then 1 else 0) from hCast]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hWalsh : 1 + (∑ a ∈ rows, (z : ℝ) ^ w a) = Q * U * (1 + EsVal G s) := by
    have hRows : rows = univ.erase 0 := by ext a; simp [rows]
    have hZero : (z : ℝ) ^ w 0 = 1 := by simp [w, innerEncode, hammingWt_zero]
    have hSplit := sum_erase_add (s := (univ : Finset (Fin k → ZMod 2)))
      (f := fun a => (z : ℝ) ^ w a) (mem_univ 0)
    rw [← hRows, hZero, add_comm] at hSplit
    rw [hSplit]
    have h := lemma1_walsh_Z G (show 1 + (s : ℝ) ≠ 0 by positivity)
    have hz : (z : ℝ) = zParam (s : ℝ) := by simp [z, zParam]
    rw [hz]
    change Q⁻¹ * (∑ a, zParam (s : ℝ) ^ w a) = U * (1 + EsVal G s) at h
    exact ((inv_mul_eq_iff_eq_mul₀ hQR.ne').mp h).trans (by ring)
  rw [sum_add_distrib, ← sum_div, hPenaltySum] at hReal
  change 2 * (Q - 1) * (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt distance)) < 1 / 2 at hBad
  have hEs : 0 ≤ EsVal G s := EsVal_nonneg G hs.le
  have hBound : Q * U / 2 * EsVal G s + (bad.card : ℝ) < 1 := by
    have hPenaltyBound := mul_le_mul_of_nonneg_left hPenalty (sub_nonneg.mpr
      (show 1 ≤ Q from one_le_pow₀ (by norm_num)))
    nlinarith only [hReal, hWalsh, hPenaltyBound, hBad, hU]
  have hFactor : 0 < Q * U / 2 := by positivity
  have hEmpty : bad.card = 0 := by
    by_contra! h
    have hCard : (1 : ℝ) ≤ bad.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith only [hCard, hBound, mul_nonneg hFactor.le hEs]
  refine ⟨?_, ?_⟩
  · rw [hEmpty, Nat.cast_zero, add_zero] at hBound
    change EsVal G s < 2 * (Q * U)⁻¹
    have hCancel : (Q * U / 2) * (2 * (Q * U)⁻¹) = 1 := by
      calc
        _ = (Q * U)⁻¹ * (Q * U) := by ring
        _ = 1 := inv_mul_cancel₀ (mul_ne_zero hQR.ne' hU.ne')
    exact (mul_lt_mul_iff_left₀ hFactor).mp (by simpa only [mul_comm] using hBound.trans_eq hCancel.symm)
  · intro a ha
    have hNot : a ∉ bad := by rw [card_eq_zero.mp hEmpty]; simp
    have hBadA : ¬((w a : ℝ) < distance * m ∨ (1 - distance) * m < (w a : ℝ)) := by
      intro h
      exact hNot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha⟩, h⟩)
    exact ⟨not_lt.mp fun h => hBadA (Or.inl h), not_lt.mp fun h => hBadA (Or.inr h)⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``constDeltaGreedyMatrix_spec
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for constDeltaGreedyMatrix_spec: {axioms}"
