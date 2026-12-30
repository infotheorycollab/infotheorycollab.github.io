import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms

/-!
# Adding the two count tails to the weighted bulk norm
-/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem count_exponential_tail_summable :
    Summable (fun y : ℕ => ((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4)) := by
  let q := Real.exp (-(1 / 4 : ℝ))
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hqabs : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq₀.le]; exact hq₁
  have hgeom : Summable (fun y : ℕ => q ^ y) := summable_geometric_of_lt_one hq₀.le hq₁
  have hpoly : Summable (fun y : ℕ => (y : ℝ) * q ^ y) := by
    apply (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hqabs).congr
    intro y
    rw [pow_one, Real.norm_of_nonneg (by positivity)]
  refine (hpoly.add hgeom).congr fun y => ?_
  have hpower (n : ℕ) : q ^ n = Real.exp (-(n : ℝ) / 4) := by
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpower, add_mul, one_mul]

set_option maxHeartbeats 600000 in
/-- A bound on the finite matched window extends to the full squared norm
once the remaining terms have a polynomial lower-tail envelope and a
geometric upper-tail envelope. -/
theorem weighted_count_norm_of_window {B d M : ℝ} (hB : 1 ≤ B)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) {W : ℕ → ℝ}
    (hleft : ∀ y : ℕ, (y : ℝ) < d * B → W y ^ 2 ≤ M ^ 2 * ((y : ℝ) + 1))
    (hright : ∀ y : ℕ, 4 * B < (y : ℝ) →
      W y ^ 2 ≤ M ^ 2 * (((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4))) :
    let n := Nat.floor (4 * B) + 1
    let mid := (Finset.range n).filter fun y : ℕ => ¬ (y : ℝ) < d * B
    Summable (fun y => W y ^ 2) ∧
      (∑' y, W y ^ 2) ≤ (∑ y ∈ mid, W y ^ 2) +
        M ^ 2 * (4 * B ^ 2 + ∑' y : ℕ, ((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4)) := by
  intro n mid
  let low := (Finset.range n).filter fun y : ℕ => (y : ℝ) < d * B
  let tail (y : ℕ) := ((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4)
  have htail : Summable tail := count_exponential_tail_summable
  have hn : 4 * B < (n : ℝ) := by
    dsimp [n]
    push_cast
    exact Nat.lt_floor_add_one _
  have hfar (j : ℕ) : 4 * B < ((j + n : ℕ) : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (Nat.le_add_left n j))
  have htail_shift := htail.comp_injective (add_left_injective n)
  have hsum_shift : Summable (fun j : ℕ => W (j + n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => hright _ (hfar j))
      (htail_shift.mul_left (M ^ 2))
  have hsum : Summable (fun y : ℕ => W y ^ 2) :=
    (summable_nat_add_iff (f := fun y : ℕ => W y ^ 2) n).mp hsum_shift
  refine ⟨hsum, ?_⟩
  have hhigh : (∑' j : ℕ, W (j + n) ^ 2) ≤ M ^ 2 * ∑' y, tail y := by
    have hf := hsum_shift.tsum_le_tsum (fun j => hright _ (hfar j)) (htail_shift.mul_left (M ^ 2))
    rw [tsum_mul_left] at hf
    refine hf.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [← htail.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by dsimp [tail]; positivity)
  have hBd : d * B ≤ B := by
    have := mul_le_mul_of_nonneg_right hd₁ (by linarith : 0 ≤ B)
    simpa only [one_mul] using this
  have hlowCard : (low.card : ℝ) ≤ 2 * B := by
    have hsub : low ⊆ Finset.range (Nat.ceil (d * B)) := by
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr hy')
    have hc : (low.card : ℝ) ≤ Nat.ceil (d * B) := by
      exact Nat.cast_le.mpr (by simpa only [Finset.card_range] using Finset.card_le_card hsub)
    exact hc.trans ((Nat.ceil_lt_add_one (mul_nonneg hd₀ (by linarith))).le.trans (by linarith))
  have hlow_le : (∑ y ∈ low, W y ^ 2) ≤ M ^ 2 * (4 * B ^ 2) := by
    calc
      _ ≤ ∑ _ ∈ low, M ^ 2 * (2 * B) := Finset.sum_le_sum fun y hy => by
        have hy' := (Finset.mem_filter.mp hy).2
        exact (hleft y hy').trans
          (mul_le_mul_of_nonneg_left (by linarith only [hy', hBd, hB]) (sq_nonneg _))
      _ = (low.card : ℝ) * (M ^ 2 * (2 * B)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * B) * (M ^ 2 * (2 * B)) :=
        mul_le_mul_of_nonneg_right hlowCard (by positivity)
      _ = _ := by ring
  rw [← hsum.sum_add_tsum_nat_add n,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun y : ℕ => (y : ℝ) < d * B)]
  change (∑ y ∈ low, W y ^ 2) + (∑ y ∈ mid, W y ^ 2) + (∑' j : ℕ, W (j + n) ^ 2) ≤
    (∑ y ∈ mid, W y ^ 2) + M ^ 2 * (4 * B ^ 2 + ∑' y, tail y)
  linarith only [hlow_le, hhigh, mul_add (M ^ 2) (4 * B ^ 2) (∑' y, tail y)]

run_cmd do
  let result := ``weighted_count_norm_of_window
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
