import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.CssGF

/-! Finite sign averages for independent blocks and bilinear pairs. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset
open scoped BigOperators Classical
open CssStabilizerGvBarriers

noncomputable def booleanBias {α : Type*} [Fintype α] (f : α → ZMod 2) : ℝ :=
  (∑ a, signChar (f a)) / Fintype.card α

private theorem signChar_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signChar (∑ i ∈ s, f i) = ∏ i ∈ s, signChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signChar_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, signChar_add, ih]

theorem booleanBias_product {α γ : Type*} [Fintype α] [Fintype γ]
    (f : α → ZMod 2) (g : γ → ZMod 2) :
    booleanBias (fun p : α × γ => f p.1 + g p.2) = booleanBias f * booleanBias g := by
  unfold booleanBias
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [signChar_add, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem booleanBias_repeated {α : Type*} [Fintype α] (f : α → ZMod 2) (k : ℕ) :
    booleanBias (fun x : Fin k → α => ∑ i, f (x i)) = booleanBias f ^ k := by
  unfold booleanBias
  simp_rw [signChar_sum]
  rw [show (∑ x : Fin k → α, ∏ i : Fin k, signChar (f (x i))) =
      ∏ _i : Fin k, ∑ a : α, signChar (f a) from
        (Fintype.prod_sum (fun (_ : Fin k) (a : α) => signChar (f a))).symm]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_pow, div_pow]

theorem booleanBias_eq_one_sub_fraction {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ZMod 2) :
    booleanBias f = 1 - 2 *
      ((Finset.univ.filter fun x => f x = 1).card : ℝ) / Fintype.card α := by
  classical
  have h1s : signChar (1 : ZMod 2) = -1 := by
    unfold signChar; exact if_neg (by decide)
  have h2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have h : ∀ x, signChar (f x) = 1 - 2 * (if f x = 1 then (1:ℝ) else 0) := by
    intro x
    rcases h2 (f x) with hb | hb
    · rw [hb, signChar_zero, if_neg (by decide : (0 : ZMod 2) ≠ 1)]; norm_num
    · rw [hb, h1s, if_pos rfl]; norm_num
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold booleanBias
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp [hc]

private theorem all_bit_product_eq_one_iff {d : ℕ} (x : BitVector d) :
    (∏ i, x i) = 1 ↔ x = 1 := by
  constructor
  · intro h
    ext i
    have hne : x i ≠ 0 := by
      intro H
      rw [Finset.prod_eq_zero (Finset.mem_univ i) H] at h
      exact zero_ne_one h
    generalize hx : x i = b at *
    fin_cases b
    · exact absurd rfl hne
    · rfl
  · intro h
    simp [h]

theorem all_bit_product_bias (d : ℕ) :
    booleanBias (fun x : BitVector d => ∏ i, x i) = 1 - 2/(2:ℝ)^d := by
  rw [booleanBias_eq_one_sub_fraction]
  simp only [all_bit_product_eq_one_iff]
  have hone : ((Finset.univ : Finset (BitVector d)).filter (fun x => x = 1)).card = 1 := by
    have he : (Finset.univ : Finset (BitVector d)).filter (fun x => x = 1) = {1} := by
      ext x
      simp
    rw [he, Finset.card_singleton]
  rw [hone, show Fintype.card (BitVector d) = 2^d by simp [BitVector,Fintype.card_fun,ZMod.card]]
  push_cast
  ring

theorem disjoint_monomial_bias (d k : ℕ) :
    booleanBias (fun x : Fin k → BitVector d => ∑ a, ∏ i, x a i) = (1 - 2/(2:ℝ)^d)^k := by
  rw [booleanBias_repeated, all_bit_product_bias]

private theorem bit_pair_bias :
    booleanBias (fun p : ZMod 2 × ZMod 2 => p.1 * p.2) = 1/2 := by
  unfold booleanBias
  rw [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card]
  have h1s : signChar (1 : ZMod 2) = -1 := by
    unfold signChar; exact if_neg (by decide)
  change ((∑ a : Fin 2, ∑ b : Fin 2, signChar ((a : ZMod 2) * (b : ZMod 2))) : ℝ) / _ = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, zero_mul, mul_one]
  change (signChar (0 : ZMod 2) + signChar (0 : ZMod 2) +
    (signChar (0 : ZMod 2) + signChar (1 : ZMod 2))) / ((2 * 2 : ℕ) : ℝ) = 1 / 2
  rw [signChar_zero, h1s]
  norm_num

theorem disjoint_pair_bias (r : ℕ) :
    booleanBias (fun x : Fin r → ZMod 2 × ZMod 2 => ∑ a, (x a).1 * (x a).2) =
      (1/2:ℝ)^r := by
  rw [booleanBias_repeated (fun p : ZMod 2 × ZMod 2 => p.1 * p.2) r, bit_pair_bias]

theorem bilinear_pair_padding_bias (d k r : ℕ) :
    booleanBias (fun x : (Fin k → BitVector d) × (Fin r → ZMod 2 × ZMod 2) =>
      (∑ a, ∏ i, x.1 a i) + ∑ j, (x.2 j).1 * (x.2 j).2) =
      (1/2:ℝ)^r * (1 - 2/(2:ℝ)^d)^k := by
  rw [booleanBias_product (fun x : Fin k → BitVector d => ∑ a, ∏ i, x a i)
    (fun y : Fin r → ZMod 2 × ZMod 2 => ∑ j, (y j).1 * (y j).2),
    disjoint_monomial_bias, disjoint_pair_bias, mul_comm]

open Lean in
run_cmd do
  for name in #[``booleanBias_product, ``booleanBias_repeated, ``booleanBias_eq_one_sub_fraction,
      ``all_bit_product_bias, ``disjoint_monomial_bias, ``disjoint_pair_bias,
      ``bilinear_pair_padding_bias] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
