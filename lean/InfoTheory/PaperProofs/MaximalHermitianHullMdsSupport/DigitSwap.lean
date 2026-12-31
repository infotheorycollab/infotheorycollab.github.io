module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset
variable {q n : ℕ} {F : Type*} [Field F] [Fintype F]

def swap (q n : ℕ) := n / q + q * (n % q)

def twisted (q : ℕ) (P : F[X]) : F[X] :=
  ∑ n ∈ range (q*q), monomial (swap q n) (P.coeff n ^ q)

theorem swap_lt (hq : 0 < q) (hn : n < q*q) : swap q n < q*q := by
  have hd := (Nat.div_lt_iff_lt_mul hq).mpr hn
  have h := Nat.mul_le_mul_left q (show n%q+1 ≤ q from Nat.mod_lt n hq)
  rw [Nat.mul_succ] at h
  unfold swap
  omega

theorem swap_swap (hq : 0 < q) (hn : n < q*q) : swap q (swap q n) = n := by
  have hd := (Nat.div_lt_iff_lt_mul hq).mpr hn
  unfold swap
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hd, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.mod_add_div]

theorem power_swap (hc : Fintype.card F = q*q) (x : F) (n : ℕ) :
    (x^n)^q = x^(swap q n) := by
  have hx : x^(q*q) = x := hc ▸ FiniteField.pow_card x
  rw [← pow_mul]
  have he : n*q = (q*q)*(n/q) + q*(n%q) := by
    calc
      _ = (n%q + q*(n/q))*q := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [he, pow_add, pow_mul x (q*q), hx, swap, pow_add]

omit [Fintype F] in
theorem coeff_swap (hq : 0 < q) (hn : n < q*q) (P : F[X]) :
    (twisted q P).coeff (swap q n) = P.coeff n ^ q := by
  rw [twisted, finsetSum_coeff, sum_eq_single_of_mem n (mem_range.mpr hn)]
  · exact coeff_monomial_same _ _
  · intro m hm hmn
    apply coeff_monomial_of_ne
    intro he
    apply hmn
    simpa only [swap_swap hq (mem_range.mp hm), swap_swap hq hn] using congrArg (swap q) he.symm

omit [Fintype F] in
theorem twisted_degree (hq : 0 < q) (P : F[X]) : (twisted q P).natDegree < q*q := by
  have hpos := Nat.mul_pos hq hq
  suffices h : (twisted q P).natDegree ≤ q*q - 1 by omega
  unfold twisted
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (swap_lt hq (mem_range.mp hi)))

theorem twisted_eval (hc : Fintype.card F = q*q) (σ : F →+* F) (hp : ∀ x, σ x = x^q)
    {P : F[X]} (hP : P.natDegree < q*q) (x : F) :
    (twisted q P).eval x = (P.eval x)^q := by
  rw [twisted, eval_finsetSum, ← hp, eval_eq_sum_range' hP, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [eval_monomial, hp, mul_pow, power_swap hc]

theorem product_conjugate (hq : 0 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q)
    (f g u v : F[X]) (w : F → F)
    (hw : ∀ x, w x ^ q = w x)
    (hu : ∀ x, u.eval x = w x * f.eval x ^ q)
    (hv : ∀ x, v.eval x = w x * g.eval x ^ q)
    (hfv : (f*v).natDegree < q*q) (hgu : (g*u).natDegree < q*q) :
    twisted q (f*v) = g*u := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := id) Function.injective_id
  · intro x
    change (twisted q (f*v)).eval x = (g*u).eval x
    have hx : (g.eval x ^ q) ^ q = g.eval x := by
      rw [← pow_mul, ← hc, FiniteField.pow_card]
    rw [twisted_eval hc σ hp hfv, eval_mul, eval_mul, hu, hv, mul_pow, mul_pow, hw, hx]
    ring
  · rw [hc]
    exact max_lt (twisted_degree hq _) hgu

omit [Fintype F] in
theorem degree_swap (hq : 0 < q) {P Q : F[X]}
    (hn : P.natDegree < q*q) (hp : P ≠ 0) (he : twisted q P = Q) :
    swap q P.natDegree ≤ Q.natDegree := by
  subst Q
  by_contra! h
  have hz := coeff_eq_zero_of_natDegree_lt h
  rw [coeff_swap hq hn, coeff_natDegree] at hz
  exact (pow_ne_zero q (leadingCoeff_ne_zero.mpr hp)) hz
end InfoTheory.PaperProofs.MaximalHermitianHullMds
