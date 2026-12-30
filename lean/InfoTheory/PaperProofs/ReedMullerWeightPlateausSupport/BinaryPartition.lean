import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.CssGF
import Lean.Util.CollectAxioms

/-! Hamming lists and the translated partition function in Section II-A. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset
open scoped BigOperators Classical
open CssStabilizerGvBarriers

noncomputable def translatedPartition {n : ℕ} (C : BitSubspace n) (y : BitVector n) (z : ℝ) :=
  ∑ c : C, z ^ bitWeight (c.val + y)

noncomputable def weightCount {n : ℕ} (C : BitSubspace n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun c : C => bitWeight c.val = j).card

noncomputable def listCount {n : ℕ} (C : BitSubspace n) (y : BitVector n) (w : ℕ) : ℕ :=
  (Finset.univ.filter fun c : C => bitWeight (c.val + y) ≤ w).card

theorem translatedPartition_zero {n : ℕ} (C : BitSubspace n) (z : ℝ) :
    translatedPartition C 0 z = binWeightEnum C z := by
  simp [translatedPartition, binWeightEnum]

theorem listCount_zero_pos {n : ℕ} (C : BitSubspace n) (w : ℕ) :
    0 < listCount C 0 w := by
  unfold listCount
  exact Finset.card_pos.mpr ⟨0, by simp [bitWeight_zero]⟩

theorem weightCount_partition_bound {n : ℕ} (C : BitSubspace n) (j : ℕ)
    {z : ℝ} (hz : 0 < z) :
    (weightCount C j : ℝ) * z ^ j ≤ binWeightEnum C z := by
  classical
  have he :
      (weightCount C j : ℝ) * z ^ j =
        ∑ c ∈ (Finset.univ : Finset C).filter (fun c => bitWeight c.val = j),
          z ^ bitWeight c.val := by
    calc
      _ = ∑ _c ∈ (Finset.univ : Finset C).filter (fun c => bitWeight c.val = j), z ^ j := by
        simp [weightCount, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
  rw [he, binWeightEnum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun c _ _ => pow_nonneg hz.le _)

theorem listCount_partition_bound {n : ℕ} (C : BitSubspace n) (y : BitVector n)
    (w : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    (listCount C y w : ℝ) * z ^ w ≤ translatedPartition C y z := by
  classical
  calc
    _ = ∑ _c ∈ (Finset.univ : Finset C).filter (fun c => bitWeight (c.val + y) ≤ w), z ^ w := by
      simp [listCount, nsmul_eq_mul]
    _ ≤ ∑ c ∈ (Finset.univ : Finset C).filter (fun c => bitWeight (c.val + y) ≤ w),
          z ^ bitWeight (c.val + y) :=
      Finset.sum_le_sum fun c hc =>
        pow_le_pow_of_le_one hz.le hz1 (Finset.mem_filter.mp hc).2
    _ ≤ translatedPartition C y z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun c _ _ => pow_nonneg hz.le _)

private theorem bitVector_add_add_cancel {n : ℕ} (x y : BitVector n) :
    (x+y)+y = x := by
  funext j
  have hb : ∀ z : ZMod 2, z + z = 0 := by decide
  change x j + y j + y j = x j
  rw [add_assoc, hb, add_zero]

private theorem weighted_character_sum {n : ℕ} (u : BitVector n) {z : ℝ}
    (hz : 0 < z) :
    ∑ x : BitVector n, signChar (u ⬝ᵥ x) * z ^ bitWeight x =
      (1 + z) ^ n * (cssT z) ^ bitWeight u := by
  have hprod (x : BitVector n) :
      signChar (u ⬝ᵥ x) * z ^ bitWeight x =
        ∏ j : Fin n, (signChar (u j * x j) * z ^ bitWt1 (x j)) := by
    unfold bitWeight
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    unfold dotProduct
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [signChar_zero]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, signChar_add, ih]
  simp_rw [hprod]
  rw [sum_bitVec_prod (fun j b => signChar (u j * b) * z ^ bitWt1 b)]
  simp_rw [singleBit_fourier _ hz]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  rfl

/-- The translated MacWilliams identity includes its sign character. -/
theorem translated_macwilliams {n : ℕ} (C : BitSubspace n) (y : BitVector n)
    {z : ℝ} (hz : 0 < z) :
    translatedPartition C y z =
      (Fintype.card (bitDual C) : ℝ)⁻¹ * (1+z)^n *
        ∑ v : bitDual C, signChar (v.val ⬝ᵥ y) * (cssT z) ^ bitWeight v.val := by
  classical
  let D := bitDual C
  have horth : bitDual D = C := bitDual_bitDual C
  have hcard : (Fintype.card D : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hfilter : (Fintype.card D : ℝ) * translatedPartition C y z =
      ∑ x : BitVector n, (∑ v : D, signChar (v.val ⬝ᵥ (x+y))) * z ^ bitWeight x := by
    simp_rw [sum_signChar_dot, horth, ite_mul, zero_mul, ← Finset.sum_filter]
    unfold translatedPartition
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun c _ => c.val+y) ?_ ?_ ?_ ?_
    · intro c _
      simp [bitVector_add_add_cancel, c.property]
    · intro a b _ _ he
      exact Subtype.ext (add_right_cancel he)
    · intro x hx
      refine ⟨⟨x+y, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, ?_⟩
      exact bitVector_add_add_cancel x y
    · intro c _
      rfl
  have hsum : (∑ x : BitVector n, (∑ v : D, signChar (v.val ⬝ᵥ (x+y))) * z ^ bitWeight x) =
      (1+z)^n * ∑ v : D, signChar (v.val ⬝ᵥ y) * (cssT z) ^ bitWeight v.val := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp_rw [dotProduct_add, signChar_add, mul_right_comm _ (signChar (v.val ⬝ᵥ y))]
    rw [← Finset.sum_mul, weighted_character_sum v.val hz]
    ring
  rw [hsum] at hfilter
  change translatedPartition C y z =
    (Fintype.card D : ℝ)⁻¹ * (1+z)^n *
      ∑ v : D, signChar (v.val ⬝ᵥ y) * (cssT z) ^ bitWeight v.val
  rw [mul_assoc, ← hfilter, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

theorem translatedPartition_le_zero {n : ℕ} (C : BitSubspace n) (y : BitVector n)
    {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    translatedPartition C y z ≤ binWeightEnum C z := by
  rw [← translatedPartition_zero C z, translated_macwilliams C y hz, translated_macwilliams C 0 hz]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro v _
  have hv : signChar (v.val ⬝ᵥ y) ≤ 1 := by unfold signChar; split_ifs <;> norm_num
  simp only [dotProduct_zero, signChar_zero, one_mul]
  exact (mul_le_mul_of_nonneg_right hv
    (pow_nonneg (div_nonneg (sub_nonneg.mpr hz1) (by positivity)) _)).trans_eq (one_mul _)

open Lean in
run_cmd do
  for name in #[``translatedPartition_zero, ``listCount_zero_pos, ``weightCount_partition_bound,
      ``listCount_partition_bound, ``translated_macwilliams, ``translatedPartition_le_zero] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
