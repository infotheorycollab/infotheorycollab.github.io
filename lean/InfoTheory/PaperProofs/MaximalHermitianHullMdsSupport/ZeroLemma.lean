module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Fibers

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] {q : ℕ} {P : F[X]}

theorem hermitian_iff (hq : 1 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q) (hd : P.natDegree < q*q) :
    (∀ x, P.eval x ^ q = P.eval x) ↔
    ∀ i < q*q, P.coeff (swap q i) = P.coeff i ^ q := by
  have hq' : 0 < q := by omega
  constructor
  · intro h i hi
    have he : twisted q P = P := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := id) Function.injective_id
      · exact fun x => (twisted_eval hc σ hp hd x).trans (h x)
      · rw [hc]
        exact max_lt (twisted_degree hq' P) hd
    simpa only [he] using coeff_swap hq' hi P
  · intro h x
    have he : twisted q P = P := by
      ext i
      by_cases hi : i < q*q
      · have hs := swap_lt hq' hi
        have he := (coeff_swap hq' hs P).trans (h _ hs).symm
        rwa [swap_swap hq' hi] at he
      · have hd' := twisted_degree hq' P
        rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (show (twisted q P).natDegree < i by omega)]
    rw [← twisted_eval hc σ hp hd, he]

omit [Fintype F] in
theorem form (hq : 1 < q) (hd : P.natDegree = q+1)
    (hc : ∀ i < q*q, P.coeff (swap q i) = P.coeff i ^ q) (x : F) :
    P.eval x = P.coeff 0 + P.coeff q ^ q * x + P.coeff q * x^q + P.coeff (q+1) * x^q*x := by
  have hsq := Nat.mul_le_mul_right q hq
  rw [Nat.succ_mul, one_mul] at hsq
  have he := hc q (by omega)
  simp only [swap, Nat.div_self (by omega : 0 < q), Nat.mod_self, mul_zero, add_zero] at he
  have hs : ∑ i ∈ range q, P.coeff i * x ^ i =
      ∑ i ∈ range 2, P.coeff i * x ^ i := by
    symm
    apply sum_subset (range_mono hq)
    intro i hi hi'
    rw [mem_range] at hi hi'
    have hc' := hc i (by omega)
    have hmul := Nat.mul_le_mul_left q (show 1+1 ≤ i by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [swap, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, zero_add,
      coeff_eq_zero_of_natDegree_lt (by omega)] at hc'
    rw [eq_zero_of_pow_eq_zero hc'.symm, zero_mul]
  rw [eval_eq_sum_range, hd, sum_range_succ, sum_range_succ, hs,
    sum_range_succ, sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    he, pow_succ, ← mul_assoc (P.coeff (q+1))]

theorem degree_succ_roots [DecidableEq F] (hq : 1 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q)
    (h : ∀ x, P.eval x ^ q = P.eval x) (hd : P.natDegree = q+1) :
    (fiber P 0).card = 1 ∨ (fiber P 0).card = q+1 := by
  have hsq := Nat.mul_le_mul_right q hq
  rw [Nat.succ_mul, one_mul] at hsq
  have hs := (hermitian_iff hq hc σ hp (by omega : P.natDegree < q*q)).mp h
  let a := P.coeff (q+1)
  let r := -P.coeff q / a
  have ha : a ≠ 0 := by
    unfold a
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega))
  have hs' : swap q (q+1) = q+1 := by
    rw [swap, Nat.add_comm q, Nat.add_div_right _ (by omega : 0 < q),
      Nat.div_eq_of_lt hq, Nat.add_mod_right, Nat.mod_eq_of_lt hq,
      zero_add, mul_one, Nat.add_comm]
  have he : a = a^q := by simpa only [hs', a] using hs (q+1) (by omega)
  have hb : P.coeff q = -(r*a) := by rw [show r*a = -P.coeff q from div_mul_cancel₀ _ ha, neg_neg]
  have hb' : P.coeff q ^ q = -(r^q*a) := by
    rw [← hp, hb, map_neg, map_mul, hp, hp, ← he]
  apply degree_succ_roots_aux hq hc h hd r
  ext x
  simp only [fiber, mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun hx => ?_, fun hx => by rw [hx]⟩
  have hzero : a*(x-r)*(x^q-r^q) = 0 := by
    rw [← sub_eq_zero] at hx
    rw [← hx, form hq hd hs x, form hq hd hs r, hb', hb]
    change a * (x-r) * (x^q-r^q) = _ + a*x^q*x - (_ + a*r^q*r)
    ring
  rcases mul_eq_zero.mp hzero with h1 | h1
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha)
  · apply σ.injective
    rw [hp, hp]
    exact sub_eq_zero.mp h1

end InfoTheory.PaperProofs.MaximalHermitianHullMds
