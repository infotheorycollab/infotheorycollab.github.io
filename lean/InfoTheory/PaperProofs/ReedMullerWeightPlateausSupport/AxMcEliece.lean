import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Divisibility of the weight of a squarefree binary polynomial, by
expanding the integer sign of its parity. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset
open scoped BigOperators

noncomputable def xorMonomialSum {m : ℕ} (s : Finset (Finset (Fin m)))
    (x : Fin m → ZMod 2) : ZMod 2 := ∑ T ∈ s, ∏ i ∈ T, x i

noncomputable def xorMonomialWeight {m : ℕ} (s : Finset (Finset (Fin m))) : ℕ :=
  (Finset.univ.filter fun x : Fin m → ZMod 2 => xorMonomialSum s x ≠ 0).card

private def signedBit (a : ZMod 2) : ℤ := 1 - 2 * (a.val : ℤ)

private theorem signedBit_zero : signedBit 0 = 1 := by decide

private theorem signedBit_add (a b : ZMod 2) : signedBit (a+b) = signedBit a * signedBit b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem signedBit_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signedBit (∑ t ∈ s, f t) = ∏ t ∈ s, signedBit (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signedBit_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, signedBit_add, ih]

private theorem zmod_two_ne_one_eq_zero (b : ZMod 2) : b ≠ 1 → b = 0 := by
  fin_cases b
  · intro _
    rfl
  · intro h
    exact (h rfl).elim

private def integerMonomial {m : ℕ} (T : Finset (Fin m)) (x : Fin m → ZMod 2) : ℤ :=
  ∏ i ∈ T, (x i).val

private theorem integerMonomial_eq_condition {m : ℕ} (T : Finset (Fin m))
    (x : Fin m → ZMod 2) :
    integerMonomial T x = if ∀ i ∈ T, x i = 1 then 1 else 0 := by
  classical
  unfold integerMonomial
  split_ifs with h
  · exact prod_eq_one fun i hi => by rw [h i hi]; decide
  · push Not at h
    obtain ⟨i,hi,hn⟩ := h
    have he : x i = 0 := zmod_two_ne_one_eq_zero (x i) hn
    exact Finset.prod_eq_zero hi (by rw [he]; decide)

private theorem monomial_val {m : ℕ} (T : Finset (Fin m)) (x : Fin m → ZMod 2) :
    (((∏ i ∈ T, x i).val : ℤ)) = integerMonomial T x := by
  rw [integerMonomial_eq_condition]
  split_ifs with h
  · rw [show (∏ i ∈ T, x i) = 1 from prod_eq_one h]
    decide
  · push Not at h
    obtain ⟨i,hi,hn⟩ := h
    have he : x i = 0 := zmod_two_ne_one_eq_zero (x i) hn
    rw [Finset.prod_eq_zero hi he]
    decide

private theorem multiply_integer_monomials {m : ℕ} (s : Finset (Finset (Fin m)))
    (x : Fin m → ZMod 2) :
    (∏ T ∈ s, integerMonomial T x) = integerMonomial (s.biUnion id) x := by
  classical
  simp_rw [integerMonomial_eq_condition]
  split_ifs with h
  · apply prod_eq_one
    intro T hT
    exact ite_eq_left (show ∀ i ∈ T, x i = 1 from
      fun i hi => h i (mem_biUnion.2 ⟨T,hT,hi⟩))
  · push Not at h
    obtain ⟨i,hi,hn⟩ := h
    obtain ⟨T,hT,hiT⟩ := mem_biUnion.1 hi
    exact prod_eq_zero hT (ite_eq_right fun hT' => hn (hT' i hiT))

private theorem sum_integer_monomial {m : ℕ} (T : Finset (Fin m)) :
    (∑ x : Fin m → ZMod 2, integerMonomial T x) = (2:ℤ)^(m-T.card) := by
  classical
  have hpad (x : Fin m → ZMod 2) :
      integerMonomial T x = ∏ i : Fin m, if i ∈ T then ((x i).val:ℤ) else 1 := by
    rw [← Finset.prod_filter]
    simp [integerMonomial]
  simp_rw [hpad]
  rw [← Fintype.prod_sum (fun i : Fin m => fun b : ZMod 2 => if i ∈ T then (b.val:ℤ) else 1)]
  have hf (i : Fin m) :
      (∑ b : ZMod 2, if i ∈ T then (b.val:ℤ) else 1) = if i ∈ T then 1 else 2 := by
    by_cases hi : i ∈ T <;> simp only [hi, ite_true, ite_false] <;> decide
  simp_rw [hf]
  have hprod :
      (∏ i : Fin m, if i ∈ T then (1:ℤ) else 2) =
        ∏ _i ∈ (Finset.univ.filter fun i => i ∉ T), (2:ℤ) := by
    rw [Finset.prod_filter]
    simp [ite_not]
  rw [hprod, Finset.prod_const]
  congr 1
  have he : (Finset.univ.filter fun i => i ∉ T) = Finset.univ \ T := by ext i; simp
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

/-- Integer inclusion–exclusion for the weight of an XOR of monomials. -/
theorem xor_monomial_weight_expansion {m : ℕ} (s : Finset (Finset (Fin m))) :
    (2:ℤ) * xorMonomialWeight s =
      -(∑ T ∈ s.powerset.erase ∅, (-2:ℤ)^T.card * (2:ℤ)^(m-(T.biUnion id).card)) := by
  classical
  have hterm (x : Fin m → ZMod 2) :
      1 - signedBit (xorMonomialSum s x) =
        -(∑ T ∈ s.powerset.erase ∅, (-2:ℤ)^T.card * integerMonomial (T.biUnion id) x) := by
    rw [xorMonomialSum, signedBit_sum]
    simp only [signedBit, monomial_val]
    have hexp : (∏ T ∈ s, (1 - 2 * integerMonomial T x)) =
        ∑ T ∈ s.powerset, (-2:ℤ)^T.card * integerMonomial (T.biUnion id) x := by
      rw [Finset.prod_sub]
      apply Finset.sum_congr rfl
      intro T _
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
        Finset.prod_const, multiply_integer_monomials]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [hexp]
    have he := sum_erase_add s.powerset
      (fun T => (-2:ℤ)^T.card * integerMonomial (T.biUnion id) x)
      (show ∅ ∈ s.powerset by simp)
    have hEmpty : (-2:ℤ)^(∅ : Finset (Finset (Fin m))).card *
        integerMonomial ((∅ : Finset (Finset (Fin m))).biUnion id) x = 1 := by
      simp [integerMonomial]
    rw [hEmpty] at he
    linarith
  calc
    _ = ∑ x : Fin m → ZMod 2, (1 - signedBit (xorMonomialSum s x)) := by
      unfold xorMonomialWeight
      simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum]
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro x _
      generalize xorMonomialSum s x = a
      fin_cases a <;> decide
    _ = -(∑ x : Fin m → ZMod 2, ∑ T ∈ s.powerset.erase ∅,
        (-2:ℤ)^T.card * integerMonomial (T.biUnion id) x) := by
      rw [← sum_neg_distrib]
      simp_rw [hterm]
    _ = -(∑ T ∈ s.powerset.erase ∅, (-2:ℤ)^T.card * (2:ℤ)^(m-(T.biUnion id).card)) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_integer_monomial]

private theorem expansion_valuation {m r : ℕ} {s : Finset (Finset (Fin m))}
    (hr : 0 < r) (hs : ∀ T ∈ s, T.card ≤ r) (T : Finset (Finset (Fin m)))
    (hT : T ∈ s.powerset) : m ⌈/⌉ r ≤ T.card + (m-(T.biUnion id).card) := by
  have hcard : (T.biUnion id).card ≤ r * T.card := by
    calc
      _ ≤ ∑ a ∈ T, a.card := card_biUnion_le
      _ ≤ ∑ _a ∈ T, r := sum_le_sum fun a ha => hs a (mem_powerset.1 hT ha)
      _ = r * T.card := by simp [mul_comm]
  apply (ceilDiv_le_iff_le_mul hr).2
  rw [Nat.mul_add]
  have hmul := Nat.mul_le_mul_right (m-(T.biUnion id).card) (show 1 ≤ r by omega)
  rw [one_mul] at hmul
  omega

theorem ax_mceliece_monomial_weight {m r : ℕ}
    (s : Finset (Finset (Fin m))) (hr : 0 < r) (hs : ∀ T ∈ s, T.card ≤ r) :
    2^(m ⌈/⌉ r - 1) ∣ xorMonomialWeight s := by
  have hd : (2:ℤ)^(m ⌈/⌉ r) ∣ (2:ℤ) * xorMonomialWeight s := by
    rw [xor_monomial_weight_expansion, Int.dvd_neg]
    apply Finset.dvd_sum
    intro T hT
    have hv := expansion_valuation hr hs T (mem_of_mem_erase hT)
    have hpow : (2:ℤ)^(m ⌈/⌉ r) ∣ (2:ℤ)^(T.card+(m-(T.biUnion id).card)) :=
      pow_dvd_pow _ hv
    rw [pow_add] at hpow
    rw [show (-2:ℤ) = (-1)*2 by norm_num, mul_pow, mul_assoc]
    exact dvd_mul_of_dvd_right hpow _
  norm_cast at hd
  by_cases h : m ⌈/⌉ r = 0
  · simp [h]
  have he : m ⌈/⌉ r = (m ⌈/⌉ r - 1) + 1 := by omega
  rw [he, pow_succ, mul_comm ((2:ℕ)^(m ⌈/⌉ r - 1)) 2] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) hd

open Lean in
run_cmd do
  for name in #[``xor_monomial_weight_expansion, ``ax_mceliece_monomial_weight] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
