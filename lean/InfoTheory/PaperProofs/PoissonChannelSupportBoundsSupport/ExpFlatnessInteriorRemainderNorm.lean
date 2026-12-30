import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessKKT

/-!
# Summing the pointwise weighted KKT remainder

An exponentially damped large-count weight controls both sequences beyond
`4B`. A bounded weight on the other boundary counts costs at most `B⁵` in
the square of the norm.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem summable_count_polynomial_tail :
    Summable (fun y : ℕ => (1 + (y : ℝ)) ^ 4 * Real.exp (-(y : ℝ) / 4)) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 4 (show (0 : ℝ) < 1 / 4 by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hs
  refine (hshift.mul_left (Real.exp (1 / 4))).congr (fun y => ?_)
  push_cast
  rw [show Real.exp (1 / 4) * (((y : ℝ) + 1) ^ 4 *
        Real.exp (-(1 / 4 : ℝ) * ((y : ℝ) + 1))) =
      (1 + (y : ℝ)) ^ 4 * (Real.exp (1 / 4) *
        Real.exp (-(1 / 4 : ℝ) * ((y : ℝ) + 1))) by ring, ← Real.exp_add]
  congr 2
  ring

/-- Summability and the `B^(5/2)` error term follow from the pointwise bulk
bound and the independently specified weight bounds on the boundary. -/
theorem weighted_kkt_remainder_norm_of_pointwise {K c δ : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hδ : 0 ≤ δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {B : ℝ}, 1 ≤ B → ∀ (s : ℕ → Prop) [DecidablePred s]
      (η g d : ℕ → ℝ),
      (∀ y, 0 ≤ η y) → (∀ y, |g y| ≤ K * (1 + (y : ℝ)) ^ 2) →
      (∀ y, |d y| ≤ K * B) →
      (∀ y : ℕ, (y : ℝ) ≤ 4 * B → ¬ s y → η y ≤ 2) →
      (∀ y : ℕ, 4 * B < (y : ℝ) → η y ≤ Real.exp (-(y : ℝ) / 4)) →
      let W := fun y => Real.sqrt (η y * centralBinomWeight y) * d y
      let R := fun y => Real.sqrt (η y / centralBinomWeight y) * g y + c⁻¹ * W y
      (∀ y : ℕ, (y : ℝ) ≤ 4 * B → s y → R y ^ 2 ≤ δ ^ 2 * W y ^ 2 + 2) →
      Summable (fun y => W y ^ 2) ∧ Summable (fun y => R y ^ 2) ∧
      Real.sqrt (∑' y, R y ^ 2) ≤ δ * Real.sqrt (∑' y, W y ^ 2) + M * B ^ (5 / 2 : ℝ) := by
  let e := fun y : ℕ => (1 + (y : ℝ)) ^ 4 * Real.exp (-(y : ℝ) / 4)
  have hes : Summable e := summable_count_polynomial_tail
  have he (y : ℕ) : 0 ≤ e y := by dsimp [e]; positivity
  let D := 2 + 2500 * K ^ 2 + 20 * c⁻¹ ^ 2 * K ^ 2
  let L := 2 * K ^ 2 + 2 * c⁻¹ ^ 2 * K ^ 2
  let C := 5 * D + L * (∑' y, e y) + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have ht : 0 ≤ ∑' y, e y := tsum_nonneg he
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro B hB s _ η g d hη hg hd hbdy hhigh W R hbulk
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hB2 : B ^ (2 : ℕ) ≤ B ^ (5 : ℕ) := pow_le_pow_right₀ hB (by norm_num)
  have hB3 : B ^ (3 : ℕ) ≤ B ^ (4 : ℕ) := pow_le_pow_right₀ hB (by norm_num)
  have hB4 : 1 ≤ B ^ (4 : ℕ) := one_le_pow₀ hB
  have hd2 (y : ℕ) : d y ^ 2 ≤ K ^ 2 * B ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd y) 2
  have hg2 (y : ℕ) : g y ^ 2 ≤ K ^ 2 * (1 + (y : ℝ)) ^ 4 := by
    calc g y ^ 2 = |g y| ^ 2 := (sq_abs _).symm
      _ ≤ (K * (1 + (y : ℝ)) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg y) 2
      _ = _ := by ring
  have hWsq (y : ℕ) : W y ^ 2 = η y * centralBinomWeight y * d y ^ 2 := by
    dsimp [W]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hη y) (centralBinomWeight_pos y).le)]
  have hRsplit (y : ℕ) : R y ^ 2 ≤
      2 * η y * g y ^ 2 + 2 * c⁻¹ ^ 2 * W y ^ 2 := by
    let v := Real.sqrt (η y / centralBinomWeight y) * g y
    change (v + c⁻¹ * W y) ^ 2 ≤ _
    have hsplit : (v + c⁻¹ * W y) ^ 2 ≤ 2 * v ^ 2 + 2 * c⁻¹ ^ 2 * W y ^ 2 := by
      nlinarith only [sq_nonneg (v - c⁻¹ * W y)]
    have hv : v ^ 2 ≤ η y * g y ^ 2 := by
      dsimp [v]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (hη y) (centralBinomWeight_pos y).le)]
      exact mul_le_mul_of_nonneg_right (div_le_self (hη y) (centralBinomWeight_ge_one y)) (sq_nonneg _)
    linarith only [hsplit, hv]
  have hWlarge (y : ℕ) (hy : 4 * B < (y : ℝ)) : W y ^ 2 ≤ K ^ 2 * B ^ 2 * e y := by
    have hw : centralBinomWeight y ≤ (1 + (y : ℝ)) ^ 4 := by
      apply (centralBinomWeight_le_succ y).trans
      rw [add_comm]
      simpa using (pow_le_pow_right₀ (show 1 ≤ 1 + (y : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) y])
        (show (1 : ℕ) ≤ 4 by norm_num))
    rw [hWsq]
    calc
      _ ≤ Real.exp (-(y : ℝ) / 4) * (1 + (y : ℝ)) ^ 4 * (K ^ 2 * B ^ 2) :=
        mul_le_mul (mul_le_mul (hhigh y hy) hw (centralBinomWeight_pos y).le
          (Real.exp_pos _).le) (hd2 y) (sq_nonneg _) (by positivity)
      _ = _ := by dsimp [e]; ring
  have hRlarge (y : ℕ) (hy : 4 * B < (y : ℝ)) : R y ^ 2 ≤ L * B ^ 2 * e y := by
    have hg' : 2 * η y * g y ^ 2 ≤ 2 * K ^ 2 * e y := by
      calc
        _ ≤ 2 * Real.exp (-(y : ℝ) / 4) * (K ^ 2 * (1 + (y : ℝ)) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hhigh y hy) (by norm_num))
            (hg2 y) (sq_nonneg _) (by positivity)
        _ = _ := by dsimp [e]; ring
    have hg'' := le_mul_of_one_le_right (show 0 ≤ 2 * K ^ 2 * e y by positivity) (one_le_pow₀ hB (n := 2))
    have hwm := mul_le_mul_of_nonneg_left (hWlarge y hy) (show 0 ≤ 2 * c⁻¹ ^ 2 by positivity)
    dsimp [L]
    nlinarith only [hRsplit y, hg', hg'', hwm]
  have hRboundary (y : ℕ) (hy : (y : ℝ) ≤ 4 * B) (hyb : ¬ s y) : R y ^ 2 ≤ D * B ^ 4 := by
    have hyl : 1 + (y : ℝ) ≤ 5 * B := by linarith only [hy, hB]
    have hg' : 2 * η y * g y ^ 2 ≤ 2500 * K ^ 2 * B ^ 4 := by
      calc
        _ ≤ 2 * 2 * (K ^ 2 * (1 + (y : ℝ)) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hbdy y hy hyb) (by norm_num))
            (hg2 y) (sq_nonneg _) (by norm_num)
        _ ≤ 2 * 2 * (K ^ 2 * (5 * B) ^ 4) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hyl 4) (sq_nonneg K)) (by norm_num)
        _ = _ := by ring
    have hw : centralBinomWeight y ≤ 5 * B := (centralBinomWeight_le_succ y).trans (by linarith)
    have hW' : W y ^ 2 ≤ 10 * K ^ 2 * B ^ 3 := by
      rw [hWsq]
      calc
        _ ≤ 2 * (5 * B) * (K ^ 2 * B ^ 2) :=
          mul_le_mul (mul_le_mul (hbdy y hy hyb) hw (centralBinomWeight_pos y).le
            (by norm_num)) (hd2 y) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hW'' : 2 * c⁻¹ ^ 2 * W y ^ 2 ≤ 20 * c⁻¹ ^ 2 * K ^ 2 * B ^ 4 := by
      have h := mul_le_mul_of_nonneg_left (hW'.trans (mul_le_mul_of_nonneg_left hB3 (by positivity)))
        (show 0 ≤ 2 * c⁻¹ ^ 2 by positivity)
      nlinarith only [h]
    dsimp [D]
    nlinarith only [hRsplit y, hg', hW'', pow_nonneg hB₀.le 4]
  let N := Nat.floor (4 * B) + 1
  have hNy (y : ℕ) : y ∈ Finset.range N ↔ (y : ℝ) ≤ 4 * B := by
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity)]
  have hlarge (y : ℕ) (hy : N ≤ y) : 4 * B < (y : ℝ) :=
    lt_of_not_ge (mt (hNy y).mpr (by simpa using hy))
  have hWs : Summable (fun y => W y ^ 2) := by
    apply (summable_nat_add_iff N).mp
    refine ((hes.comp_injective (add_left_injective N)).mul_left (K ^ 2 * B ^ 2)).of_nonneg_of_le
      (fun _ => sq_nonneg _) (fun y => ?_)
    exact hWlarge (y + N) (hlarge _ (Nat.le_add_left N y))
  let J := fun y : ℕ => if y ∈ Finset.range N then D * B ^ 4 else 0
  have hJs : Summable J := summable_of_ne_finset_zero (s := Finset.range N) (fun y hy => if_neg hy)
  have hJ (y : ℕ) : 0 ≤ J y := by dsimp [J]; split_ifs <;> positivity
  have hJsum : (∑' y, J y) = (N : ℝ) * (D * B ^ 4) := by
    rw [tsum_eq_sum (s := Finset.range N) (fun y hy => if_neg hy)]
    exact (Finset.sum_congr rfl (fun y hy => if_pos hy)).trans (by simp [nsmul_eq_mul])
  have hN : (N : ℝ) ≤ 5 * B := by
    dsimp [N]; push_cast
    linarith only [Nat.floor_le (show 0 ≤ 4 * B by positivity), hB]
  have hdom (y : ℕ) : R y ^ 2 ≤ δ ^ 2 * W y ^ 2 + J y + L * B ^ 2 * e y := by
    by_cases hy : y ∈ Finset.range N
    · have hJ' : J y = D * B ^ 4 := if_pos hy
      by_cases hs : s y
      · have hd : 2 ≤ D := by dsimp [D]; linarith [show 0 ≤ 2500 * K ^ 2 by positivity,
          show 0 ≤ 20 * c⁻¹ ^ 2 * K ^ 2 by positivity]
        have ht := le_mul_of_one_le_right hD hB4
        linarith only [hbulk y ((hNy y).mp hy) hs, hd, ht, hJ',
          show 0 ≤ L * B ^ 2 * e y by positivity]
      · linarith only [hRboundary y ((hNy y).mp hy) hs, hJ',
          show 0 ≤ δ ^ 2 * W y ^ 2 by positivity, show 0 ≤ L * B ^ 2 * e y by positivity]
    · exact (hRlarge y (lt_of_not_ge (mt (hNy y).mpr hy))).trans
        (le_add_of_nonneg_left (add_nonneg (by positivity) (hJ y)))
  have henv := ((hWs.mul_left (δ ^ 2)).add hJs).add (hes.mul_left (L * B ^ 2))
  have hRs : Summable (fun y => R y ^ 2) := henv.of_nonneg_of_le (fun _ => sq_nonneg _) hdom
  have hsum := hRs.tsum_le_tsum hdom henv
  rw [Summable.tsum_add ((hWs.mul_left (δ ^ 2)).add hJs) (hes.mul_left (L * B ^ 2)),
    Summable.tsum_add (hWs.mul_left (δ ^ 2)) hJs, tsum_mul_left, hJsum, tsum_mul_left] at hsum
  have hJbd : (N : ℝ) * (D * B ^ 4) ≤ (5 * D) * B ^ 5 :=
    (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq (by ring)
  have hEbd : L * B ^ 2 * (∑' y, e y) ≤ (L * (∑' y, e y)) * B ^ 5 := by
    have h := mul_le_mul_of_nonneg_left hB2 (show 0 ≤ L * (∑' y, e y) by positivity)
    nlinarith only [h]
  have htotal : (∑' y, R y ^ 2) ≤ δ ^ 2 * (∑' y, W y ^ 2) + C * B ^ 5 := by
    dsimp [C]
    nlinarith only [hsum, hJbd, hEbd, pow_nonneg hB₀.le 5]
  refine ⟨hWs, hRs, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  have hCpow : (Real.sqrt C * B ^ (5 / 2 : ℝ)) ^ 2 = C * B ^ (5 : ℕ) := by
    rw [mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_natCast, ← Real.rpow_mul hB₀.le]
    norm_num
  rw [add_sq, mul_pow δ, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _), hCpow]
  exact htotal.trans (by nlinarith only [show 0 ≤ 2 * (δ * Real.sqrt (∑' y, W y ^ 2)) *
    (Real.sqrt C * B ^ (5 / 2 : ℝ)) by positivity])

run_cmd do
  for declaration in #[``weighted_kkt_remainder_norm_of_pointwise] do
    let extra := (← Lean.collectAxioms declaration).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
