import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Krawtchouk–Jacobi Hyperplane Peeling (Lemma 3)

Formalizes Lemma 3 (`lem:krawtchouk-peeling`):
- Definition and orthogonality of binary Krawtchouk polynomials `K_j^{(s)}` under `Bin(s, 1/2)`
- Three-term recurrence and symmetric tridiagonal Jacobi matrix `J_{p+1}^{(s)}`
- Coincidence of the eigenvalues of `J_{p+1}^{(s)}` with the roots of `K_{p+1}^{(s)}`
- Hyperplane peeling bound `|S ∩ ker(ψ)| ≤ ⌊x₁(s, p+1)⌋` (`eq:krawtchouk-exact`)
- Rayleigh quotient upper bounds (`eq:rayleigh-L` and `eq:rayleigh-sqrt`)
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open scoped BigOperators Classical
open Finset Polynomial

section Krawtchouk

/-- Falling factorial polynomial `X (X - 1) ⋯ (X - (k - 1)) / k!` over `ℝ`. -/
noncomputable def choosePoly (k : ℕ) : Polynomial ℝ :=
  ((∏ i ∈ range k, (X - C (i : ℝ))) : Polynomial ℝ) * C ((k.factorial : ℝ)⁻¹)

lemma choosePoly_natDegree_le (k : ℕ) : (choosePoly k).natDegree ≤ k := by
  unfold choosePoly
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C, add_zero]
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ i ∈ range k, (X - C (i : ℝ)).natDegree ≤ 1 := fun i _ =>
    (natDegree_sub_le _ _).trans (by simp)
  exact (sum_le_sum h).trans (by simp)

lemma choosePoly_eval_nat (k w : ℕ) : (choosePoly k).eval (w : ℝ) = (w.choose k : ℝ) := by
  unfold choosePoly
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have hdesc : ∏ i ∈ range k, ((w : ℝ) - (i : ℝ)) = (w.descFactorial k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hk : k ≤ w
      · rw [Nat.cast_mul, Nat.cast_sub hk]; ring
      · have h0 : w.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]
  rw [hdesc, Nat.choose_eq_descFactorial_div_factorial]
  have hdvd : k.factorial ∣ w.descFactorial k := Nat.factorial_dvd_descFactorial w k
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Nat.cast_div hdvd hfac, div_eq_mul_inv]

/-- Binary Krawtchouk polynomial `K_j^{(s)}(X) = ∑_{i=0}^j (-1)^i C(X, i) C(s - X, j - i)`. -/
noncomputable def krawtchoukPoly (s j : ℕ) : Polynomial ℝ :=
  ∑ i ∈ range (j + 1),
    C ((-1 : ℝ) ^ i) * choosePoly i * (choosePoly (j - i)).comp (C (s : ℝ) - X)

lemma krawtchoukPoly_zero (s : ℕ) : krawtchoukPoly s 0 = 1 := by
  simp [krawtchoukPoly, choosePoly]

lemma krawtchoukPoly_natDegree_le (s j : ℕ) : (krawtchoukPoly s j).natDegree ≤ j := by
  unfold krawtchoukPoly
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le j, fun i hi => ?_⟩
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
  refine (natDegree_mul_le).trans ?_
  have h1 : (C ((-1 : ℝ) ^ i) * choosePoly i).natDegree ≤ i :=
    (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact choosePoly_natDegree_le i)
  have h2 : ((choosePoly (j - i)).comp (C (s : ℝ) - X)).natDegree ≤ j - i := by
    refine natDegree_comp_le.trans ?_
    have hlin : (C (s : ℝ) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    calc (choosePoly (j - i)).natDegree * (C (s : ℝ) - X).natDegree
        ≤ (j - i) * 1 := Nat.mul_le_mul (choosePoly_natDegree_le (j - i)) hlin
      _ = j - i := mul_one _
  omega

private lemma coeff_sum_eq {α R : Type*} [Semiring R] (s : Finset α) (f : α → Polynomial R) (n : ℕ) :
    (∑ a ∈ s, f a).coeff n = ∑ a ∈ s, (f a).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma eval_sum_eq {α : Type*} (s : Finset α) (f : α → Polynomial ℝ) (x : ℝ) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma krawtchoukPoly_eval_nat (s j w : ℕ) (hw : w ≤ s) :
    (krawtchoukPoly s j).eval (w : ℝ) =
    ∑ i ∈ range (j + 1), (-1 : ℝ) ^ i * (w.choose i : ℝ) * ((s - w).choose (j - i) : ℝ) := by
  unfold krawtchoukPoly
  rw [eval_sum_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_mul, eval_C, eval_comp, eval_sub, eval_C, eval_X,
    choosePoly_eval_nat, ← Nat.cast_sub hw, choosePoly_eval_nat]

/-- Generating function identity for `K_j^{(s)}(w)` at integer `w ≤ s`:
`(1 - X)^w * (1 + X)^{s - w} = ∑_{j=0}^s K_j^{(s)}(w) X^j`. -/
lemma krawtchouk_genfun (s w : ℕ) (hw : w ≤ s) :
    ((1 - X : Polynomial ℝ) ^ w) * ((1 + X : Polynomial ℝ) ^ (s - w)) =
    ∑ j ∈ range (s + 1), C ((krawtchoukPoly s j).eval (w : ℝ)) * X ^ j := by
  have h1 : (1 - X : Polynomial ℝ) ^ w =
      ∑ i ∈ range (w + 1), C ((-1 : ℝ) ^ i * (w.choose i : ℝ)) * X ^ i := by
    rw [sub_eq_add_neg, add_comm 1 (-X), add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← C_eq_natCast, map_mul, map_pow, map_neg, map_one]
    ring
  have h2 : (1 + X : Polynomial ℝ) ^ (s - w) =
      ∑ k ∈ range (s - w + 1), C (((s - w).choose k : ℝ)) * X ^ k := by
    rw [add_comm 1 X, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, ← C_eq_natCast]
    ring
  rw [h1, h2]
  ext j
  rw [coeff_mul, coeff_sum_eq]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [mem_range]
  by_cases hj : j < s + 1
  · rw [if_pos hj, krawtchoukPoly_eval_nat s j w hw]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun i _ => ?_
    simp only [coeff_sum_eq, coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_range]
    split_ifs with h1' h2' h2'
    · ring
    · have : (s - w).choose (j - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    · have : w.choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    · have : w.choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    simp only [coeff_sum_eq, coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_range]
    by_cases h1' : p.1 < w + 1
    · have h2' : ¬ (p.2 < s - w + 1) := by omega
      simp [h1', h2']
    · simp [h1']

/-- Orthogonality of binary Krawtchouk polynomials under `Bin(s, 1/2)`:
`∑_{w=0}^s C(s, w) K_j^{(s)}(w) K_ℓ^{(s)}(w) = 2^s C(s, j) δ_{jℓ}`. -/
lemma krawtchouk_orthogonality (s j ℓ : ℕ) (hj : j ≤ s) (hℓ : ℓ ≤ s) :
    ∑ w ∈ range (s + 1),
      (s.choose w : ℝ) * (krawtchoukPoly s j).eval (w : ℝ) * (krawtchoukPoly s ℓ).eval (w : ℝ) =
    if j = ℓ then (2 : ℝ) ^ s * (s.choose j : ℝ) else 0 := by
  let U : Polynomial (Polynomial ℝ) := X
  let V : Polynomial (Polynomial ℝ) := C X
  have hlhs : ∀ w ∈ range (s + 1),
      (1 - U) ^ w * (1 + U) ^ (s - w) * ((1 - V) ^ w * (1 + V) ^ (s - w)) =
      ∑ a ∈ range (s + 1), ∑ b ∈ range (s + 1),
        C (C ((krawtchoukPoly s a).eval (w : ℝ) * (krawtchoukPoly s b).eval (w : ℝ))) * U ^ a * V ^ b := by
    intro w hw
    have hw' : w ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hw)
    have hU := congrArg (Polynomial.map (C : ℝ →+* Polynomial ℝ)) (krawtchouk_genfun s w hw')
    have hV := congrArg (C : Polynomial ℝ →+* Polynomial (Polynomial ℝ)) (krawtchouk_genfun s w hw')
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_C] at hU
    simp only [map_mul, map_pow, map_sub, map_add, map_one, map_sum] at hV
    rw [show (1 - U) ^ w * (1 + U) ^ (s - w) =
          ∑ a ∈ range (s + 1), C (C ((krawtchoukPoly s a).eval (w : ℝ))) * U ^ a from hU]
    rw [show (1 - V) ^ w * (1 + V) ^ (s - w) =
          ∑ b ∈ range (s + 1), C (C ((krawtchoukPoly s b).eval (w : ℝ))) * V ^ b from hV]
    rw [Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [map_mul]; ring
  have hsum_eq :
      ∑ w ∈ range (s + 1), C (C (s.choose w : ℝ)) *
        ((1 - U) ^ w * (1 + U) ^ (s - w) * ((1 - V) ^ w * (1 + V) ^ (s - w))) =
      ∑ a ∈ range (s + 1), C (C ((2 : ℝ) ^ s * (s.choose a : ℝ))) * U ^ a * V ^ a := by
    have h1 : ∀ w ∈ range (s + 1),
        (1 - U) ^ w * (1 + U) ^ (s - w) * ((1 - V) ^ w * (1 + V) ^ (s - w)) =
        ((1 - U) * (1 - V)) ^ w * ((1 + U) * (1 + V)) ^ (s - w) := fun w _ => by
      rw [mul_pow, mul_pow]; ring
    calc
      ∑ w ∈ range (s + 1), C (C (s.choose w : ℝ)) *
          ((1 - U) ^ w * (1 + U) ^ (s - w) * ((1 - V) ^ w * (1 + V) ^ (s - w)))
          = ∑ w ∈ range (s + 1), ((1 - U) * (1 - V)) ^ w * ((1 + U) * (1 + V)) ^ (s - w) *
              (s.choose w : Polynomial (Polynomial ℝ)) := by
            refine sum_congr rfl fun w hw => ?_
            rw [h1 w hw, show C (C (s.choose w : ℝ)) = (s.choose w : Polynomial (Polynomial ℝ)) by simp]
            ring
      _ = ((1 - U) * (1 - V) + (1 + U) * (1 + V)) ^ s := (add_pow _ _ s).symm
      _ = (C (C (2 : ℝ)) * (1 + U * V)) ^ s := by
            congr 1; simp only [map_ofNat]; ring
      _ = C (C ((2 : ℝ) ^ s)) * (1 + U * V) ^ s := by
            rw [mul_pow, ← map_pow, ← map_pow]
      _ = C (C ((2 : ℝ) ^ s)) * ∑ a ∈ range (s + 1), (U * V) ^ a * 1 ^ (s - a) * (s.choose a : Polynomial (Polynomial ℝ)) := by
            rw [add_comm 1 (U * V), add_pow]
      _ = ∑ a ∈ range (s + 1), C (C ((2 : ℝ) ^ s * (s.choose a : ℝ))) * U ^ a * V ^ a := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun a _ => ?_
            rw [one_pow, mul_one, mul_pow, map_mul, map_mul,
              show C (C (s.choose a : ℝ)) = (s.choose a : Polynomial (Polynomial ℝ)) by simp]
            ring
  have hLHS_rew :
      ∑ w ∈ range (s + 1), C (C (s.choose w : ℝ)) *
        ((1 - U) ^ w * (1 + U) ^ (s - w) * ((1 - V) ^ w * (1 + V) ^ (s - w))) =
      ∑ a ∈ range (s + 1), ∑ b ∈ range (s + 1),
        C (C (∑ w ∈ range (s + 1),
          (s.choose w : ℝ) * (krawtchoukPoly s a).eval (w : ℝ) * (krawtchoukPoly s b).eval (w : ℝ))) *
          U ^ a * V ^ b := by
    calc
      _ = ∑ w ∈ range (s + 1), ∑ a ∈ range (s + 1), ∑ b ∈ range (s + 1),
            C (C ((s.choose w : ℝ) * (krawtchoukPoly s a).eval (w : ℝ) * (krawtchoukPoly s b).eval (w : ℝ))) *
              U ^ a * V ^ b := by
            refine sum_congr rfl fun w hw => ?_
            rw [hlhs w hw, Finset.mul_sum]
            refine sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine sum_congr rfl fun b _ => ?_
            simp only [map_mul]; ring
      _ = _ := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun b _ => ?_
            simp only [map_sum, Finset.sum_mul]
  rw [hLHS_rew] at hsum_eq
  have hcoeff := congrArg (fun P : Polynomial (Polynomial ℝ) => (P.coeff j).coeff ℓ) hsum_eq
  have hL : ((∑ a ∈ range (s + 1), ∑ b ∈ range (s + 1),
      C (C (∑ w ∈ range (s + 1),
        (s.choose w : ℝ) * (krawtchoukPoly s a).eval (w : ℝ) * (krawtchoukPoly s b).eval (w : ℝ))) *
        U ^ a * V ^ b).coeff j).coeff ℓ =
      ∑ w ∈ range (s + 1),
        (s.choose w : ℝ) * (krawtchoukPoly s j).eval (w : ℝ) * (krawtchoukPoly s ℓ).eval (w : ℝ) := by
    have hrew : ∀ a b,
        C (C (∑ w ∈ range (s + 1),
          (s.choose w : ℝ) * (krawtchoukPoly s a).eval (w : ℝ) * (krawtchoukPoly s b).eval (w : ℝ))) *
          U ^ a * V ^ b =
        C (C (∑ w ∈ range (s + 1),
          (s.choose w : ℝ) * (krawtchoukPoly s a).eval (w : ℝ) * (krawtchoukPoly s b).eval (w : ℝ)) * X ^ b) *
          X ^ a := fun a b => by simp only [U, V, map_mul, map_pow]; ring
    simp_rw [hrew]
    have hinner : (∑ a ∈ range (s + 1), ∑ b ∈ range (s + 1),
        C (C (∑ w ∈ range (s + 1),
          (s.choose w : ℝ) * (krawtchoukPoly s a).eval (w : ℝ) * (krawtchoukPoly s b).eval (w : ℝ)) * X ^ b) *
          X ^ a).coeff j =
        ∑ b ∈ range (s + 1),
          C (∑ w ∈ range (s + 1),
            (s.choose w : ℝ) * (krawtchoukPoly s j).eval (w : ℝ) * (krawtchoukPoly s b).eval (w : ℝ)) * X ^ b := by
      rw [coeff_sum_eq]
      simp_rw [coeff_sum_eq, coeff_C_mul_X_pow]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, mem_range, if_pos (Nat.lt_succ_of_le hj)]
    rw [hinner, coeff_sum_eq]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_range, if_pos (Nat.lt_succ_of_le hℓ)]
  have hR : ((∑ a ∈ range (s + 1), C (C ((2 : ℝ) ^ s * (s.choose a : ℝ))) * U ^ a * V ^ a).coeff j).coeff ℓ =
      if j = ℓ then (2 : ℝ) ^ s * (s.choose j : ℝ) else 0 := by
    have hrew : ∀ a,
        C (C ((2 : ℝ) ^ s * (s.choose a : ℝ))) * U ^ a * V ^ a =
        C (C ((2 : ℝ) ^ s * (s.choose a : ℝ)) * X ^ a) * X ^ a := fun a => by
      simp only [U, V, map_mul, map_pow]; ring
    simp only [hrew, coeff_sum_eq, coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_range,
      if_pos (Nat.lt_succ_of_le hj)]
    by_cases hje : j = ℓ
    · simp [hje]
    · simp [hje, Ne.symm hje]
  rw [hL, hR] at hcoeff
  exact hcoeff

/-- Three-term recurrence for binary Krawtchouk polynomials (evaluated at integers `w ≤ s`). -/
lemma krawtchouk_three_term_eval (s j w : ℕ) (hw : w ≤ s) (hj : j < s) :
    ((s : ℝ) - 2 * (w : ℝ)) * (krawtchoukPoly s j).eval (w : ℝ) =
    ((j + 1 : ℕ) : ℝ) * (krawtchoukPoly s (j + 1)).eval (w : ℝ) +
    if j = 0 then 0 else ((s - j + 1 : ℕ) : ℝ) * (krawtchoukPoly s (j - 1)).eval (w : ℝ) := by
  let G : Polynomial ℝ := (1 - X) ^ w * (1 + X) ^ (s - w)
  have hG : G = ∑ k ∈ range (s + 1), C ((krawtchoukPoly s k).eval (w : ℝ)) * X ^ k :=
    krawtchouk_genfun s w hw
  have hderiv : (1 - X ^ 2) * derivative G = (C ((s : ℝ) - 2 * (w : ℝ)) - C (s : ℝ) * X) * G := by
    dsimp [G]
    rw [derivative_mul, derivative_pow, derivative_pow, derivative_sub, derivative_add,
      derivative_one, derivative_X]
    simp only [zero_sub, zero_add, mul_neg, mul_one]
    by_cases hw0 : w = 0
    · subst hw0
      by_cases hs0 : s = 0
      · subst hs0; simp
      · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
        have hpow : (1 + X : Polynomial ℝ) ^ s = (1 + X) ^ (s - 1) * (1 + X) := by
          rw [← pow_succ, Nat.sub_add_cancel hs1]
        rw [pow_zero, Nat.sub_zero, one_mul, one_mul, hpow]
        simp only [Nat.cast_zero, mul_zero, sub_zero, map_zero, map_natCast]
        ring
    · by_cases hws : w = s
      · subst hws
        have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw0
        have hpow : (1 - X : Polynomial ℝ) ^ w = (1 - X) ^ (w - 1) * (1 - X) := by
          rw [← pow_succ, Nat.sub_add_cancel hw1]
        rw [Nat.sub_self, pow_zero, mul_one, hpow]
        simp only [Nat.cast_zero, map_zero, map_sub, map_mul, map_ofNat, map_natCast]
        ring
      · have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw0
        have hsw1 : 1 ≤ s - w := by omega
        have hpow1 : (1 - X : Polynomial ℝ) ^ w = (1 - X) ^ (w - 1) * (1 - X) := by
          rw [← pow_succ, Nat.sub_add_cancel hw1]
        have hpow2 : (1 + X : Polynomial ℝ) ^ (s - w) = (1 + X) ^ (s - w - 1) * (1 + X) := by
          rw [← pow_succ, Nat.sub_add_cancel hsw1]
        rw [hpow1, hpow2]
        have hcast : ((s - w : ℕ) : ℝ) = (s : ℝ) - (w : ℝ) := Nat.cast_sub hw
        rw [hcast]
        simp only [map_sub, map_mul, map_ofNat, map_natCast]
        ring
  have hcoeff := congrArg (fun P : Polynomial ℝ => P.coeff j) hderiv
  have hGcoeff : ∀ k, G.coeff k = if k < s + 1 then (krawtchoukPoly s k).eval (w : ℝ) else 0 := by
    intro k
    rw [hG, coeff_sum_eq]
    simp_rw [coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_range]
  have hL : ((1 - X ^ 2) * derivative G).coeff j =
      ((j + 1 : ℕ) : ℝ) * (krawtchoukPoly s (j + 1)).eval (w : ℝ) -
      if j = 0 then 0 else ((j - 1 : ℕ) : ℝ) * (krawtchoukPoly s (j - 1)).eval (w : ℝ) := by
    rw [sub_mul, one_mul, coeff_sub, coeff_derivative, hGcoeff (j + 1), if_pos (by omega)]
    have h2 : (X ^ 2 * derivative G).coeff j =
        if j = 0 then 0 else ((j - 1 : ℕ) : ℝ) * (krawtchoukPoly s (j - 1)).eval (w : ℝ) := by
      rw [show X ^ 2 * derivative G = derivative G * X ^ 2 by ring]
      cases j with
      | zero => simp
      | succ j' =>
        cases j' with
        | zero =>
          rw [coeff_mul_X_pow', if_neg (by omega)]
          simp
        | succ j'' =>
          rw [coeff_mul_X_pow', if_pos (by omega : 2 ≤ j'' + 2), show j'' + 2 - 2 = j'' by omega,
            coeff_derivative, hGcoeff (j'' + 1), if_pos (by omega)]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          push_cast; ring
    rw [h2]
    push_cast; ring
  have hR : ((C ((s : ℝ) - 2 * (w : ℝ)) - C (s : ℝ) * X) * G).coeff j =
      ((s : ℝ) - 2 * (w : ℝ)) * (krawtchoukPoly s j).eval (w : ℝ) -
      if j = 0 then 0 else (s : ℝ) * (krawtchoukPoly s (j - 1)).eval (w : ℝ) := by
    rw [sub_mul, coeff_sub, coeff_C_mul, hGcoeff j, if_pos (by omega)]
    have h2 : (C (s : ℝ) * X * G).coeff j =
        if j = 0 then 0 else (s : ℝ) * (krawtchoukPoly s (j - 1)).eval (w : ℝ) := by
      rw [mul_assoc, coeff_C_mul, show X * G = G * X by ring]
      cases j with
      | zero => simp
      | succ j' =>
        simp only [coeff_mul_X, hGcoeff j', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [if_pos (by omega)]
    rw [h2]
  rw [hL, hR] at hcoeff
  by_cases hj0 : j = 0
  · simp [hj0] at hcoeff ⊢; linarith
  · simp only [hj0, ↓reduceIte] at hcoeff ⊢
    have hcast1 : ((s - j + 1 : ℕ) : ℝ) = (s : ℝ) - (j : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (le_of_lt hj), Nat.cast_one]
    have hcast2 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj0), Nat.cast_one]
    rw [hcast1]
    rw [hcast2] at hcoeff
    linarith

/-- Polynomial three-term recurrence:
`(s - 2X) K_j^{(s)}(X) = (j + 1) K_{j+1}^{(s)}(X) + (s - j + 1) K_{j-1}^{(s)}(X)`. -/
lemma krawtchouk_three_term (s j : ℕ) (hj : j < s) :
    (C (s : ℝ) - C 2 * X) * krawtchoukPoly s j =
    C ((j + 1 : ℕ) : ℝ) * krawtchoukPoly s (j + 1) +
    if j = 0 then 0 else C ((s - j + 1 : ℕ) : ℝ) * krawtchoukPoly s (j - 1) := by
  let P := (C (s : ℝ) - C 2 * X) * krawtchoukPoly s j -
    (C ((j + 1 : ℕ) : ℝ) * krawtchoukPoly s (j + 1) +
      if j = 0 then 0 else C ((s - j + 1 : ℕ) : ℝ) * krawtchoukPoly s (j - 1))
  suffices hP : P = 0 from sub_eq_zero.mp hP
  by_contra hne
  have hdeg : P.natDegree ≤ s := by
    dsimp [P]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 : (C (s : ℝ) - C 2 * X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
      have h2 := krawtchoukPoly_natDegree_le s j
      omega
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add]
        exact (krawtchoukPoly_natDegree_le s (j + 1)).trans (by omega)
      · split_ifs
        · simp
        · refine natDegree_mul_le.trans ?_
          rw [natDegree_C, zero_add]
          exact (krawtchoukPoly_natDegree_le s (j - 1)).trans (by omega)
  have hroots : ((range (s + 1)).image (fun w : ℕ => (w : ℝ))) ⊆ P.roots.toFinset := by
    intro r hr
    rcases mem_image.mp hr with ⟨w, hw, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    have hw' : w ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hw)
    dsimp [P]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
    have hev := krawtchouk_three_term_eval s j w hw' hj
    split_ifs at hev ⊢
    · simp only [eval_zero] at *; linarith
    · simp only [eval_mul, eval_C] at *; linarith
  have hcard : s + 1 ≤ P.roots.card := by
    calc s + 1 = (range (s + 1)).card := (card_range _).symm
      _ = ((range (s + 1)).image (fun w : ℕ => (w : ℝ))).card :=
          (card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ P.roots.toFinset.card := card_le_card hroots
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle := card_roots' P
  omega

/-- Symmetric tridiagonal Jacobi matrix `J_{p+1}^{(s)}` of size `(p + 1) × (p + 1)`. -/
noncomputable def krawtchoukJacobi (s p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  fun i j =>
    if i = j then (s : ℝ) / 2
    else if i.val + 1 = j.val then -(1 / 2 : ℝ) * Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((s - i.val : ℕ) : ℝ))
    else if j.val + 1 = i.val then -(1 / 2 : ℝ) * Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((s - j.val : ℕ) : ℝ))
    else 0

lemma krawtchoukJacobi_isHermitian (s p : ℕ) : (krawtchoukJacobi s p).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, krawtchoukJacobi]
  by_cases h1 : j = i
  · subst h1; simp
  · have h1' : i ≠ j := Ne.symm h1
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : j.val + 1 = i.val
    · have h3 : ¬ (i.val + 1 = j.val) := by omega
      simp [h2, h3]
    · by_cases h3 : i.val + 1 = j.val
      · simp [h2, h3]
      · simp [h2, h3]

/-- Orthonormal Krawtchouk basis polynomial `p_j(w) = C(s, j)^{-1/2} K_j^{(s)}(w)`. -/
noncomputable def krawtchoukOrtho (s j : ℕ) : Polynomial ℝ :=
  C ((Real.sqrt (s.choose j : ℝ))⁻¹) * krawtchoukPoly s j

/-- Smallest eigenvalue of `J_{p+1}^{(s)}`, coinciding with the smallest root `x₁(s, p+1)`
of `K_{p+1}^{(s)}`. -/
noncomputable def krawtchoukMinRoot (s p : ℕ) : ℝ :=
  ((Finset.univ : Finset (Fin (p + 1))).image
    (krawtchoukJacobi_isHermitian s p).eigenvalues).min'
    (Finset.Nonempty.image Finset.univ_nonempty _)

/-- Rayleigh quotient lower bound: for every `u : Fin (p + 1) → ℝ`,
`x₁(s, p + 1) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (J_{p+1}^{(s)} u)`. -/
lemma krawtchouk_rayleigh_le (s p : ℕ) (u : Fin (p + 1) → ℝ) :
    krawtchoukMinRoot s p * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((krawtchoukJacobi s p).mulVec u) := by
  let H := krawtchoukJacobi_isHermitian s p
  let b := H.eigenvectorBasis
  let uE : EuclideanSpace ℝ (Fin (p + 1)) := WithLp.toLp 2 u
  -- Expand `uE` in the orthonormal eigenbasis `b`
  have huE : uE = ∑ k : Fin (p + 1), (inner ℝ (b k) uE) • b k := (b.sum_repr' uE).symm
  have hnorm_sq : u ⬝ᵥ u = ∑ k : Fin (p + 1), (inner ℝ (b k) uE) ^ 2 := by
    have h1 : u ⬝ᵥ u = inner ℝ uE uE := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [uE, dotProduct_comm]
    have h2 : inner ℝ uE uE = inner ℝ (∑ k : Fin (p + 1), (inner ℝ (b k) uE) • b k) uE := by
      rw [← huE]
    rw [h1, h2, sum_inner]
    refine sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, sq]
  have hquad : u ⬝ᵥ ((krawtchoukJacobi s p).mulVec u) =
      ∑ k : Fin (p + 1), H.eigenvalues k * (inner ℝ (b k) uE) ^ 2 := by
    have hmul : WithLp.toLp 2 ((krawtchoukJacobi s p).mulVec u) =
        ∑ k : Fin (p + 1), (H.eigenvalues k * inner ℝ (b k) uE) • b k := by
      have hlin : (krawtchoukJacobi s p).mulVec u =
          ∑ k : Fin (p + 1), (inner ℝ (b k) uE) • ((krawtchoukJacobi s p).mulVec ⇑(b k)) := by
        have hu_sum : u = ∑ k : Fin (p + 1), (inner ℝ (b k) uE) • (⇑(b k) : Fin (p + 1) → ℝ) := by
          funext i
          have hi := congrArg (fun x : EuclideanSpace ℝ (Fin (p + 1)) => x i) huE
          simpa [uE] using hi
        conv_lhs => rw [hu_sum]
        rw [Matrix.mulVec_sum]
        refine sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul]
      rw [hlin]
      ext i
      change (∑ k : Fin (p + 1), (inner ℝ (b k) uE) • ((krawtchoukJacobi s p).mulVec ⇑(b k))) i =
        (∑ k : Fin (p + 1), (H.eigenvalues k * inner ℝ (b k) uE) • b k).ofLp i
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun k _ => ?_
      have hbk : (krawtchoukJacobi s p).mulVec ⇑(b k) i = H.eigenvalues k * (b k) i := by
        have := congrFun (H.mulVec_eigenvectorBasis k) i
        simpa [b] using this
      rw [hbk]; ring
    have h1 : u ⬝ᵥ ((krawtchoukJacobi s p).mulVec u) =
        inner ℝ uE (WithLp.toLp 2 ((krawtchoukJacobi s p).mulVec u)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [uE, dotProduct_comm]
    rw [h1, hmul, inner_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, real_inner_comm uE (b k)]
    ring
  rw [hnorm_sq, hquad, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hmin : krawtchoukMinRoot s p ≤ H.eigenvalues k :=
    Finset.min'_le _ _ (mem_image_of_mem _ (mem_univ k))
  exact mul_le_mul_of_nonneg_right hmin (sq_nonneg _)

/-- Three-term relation for orthonormal polynomials `p_j` with Jacobi matrix `J_{p+1}^{(s)}`. -/
lemma krawtchoukOrtho_mul_X (s p : ℕ) (hps : p < s) (j : Fin (p + 1)) :
    X * krawtchoukOrtho s j.val =
    (∑ i : Fin (p + 1), C (krawtchoukJacobi s p j i) * krawtchoukOrtho s i.val) +
    if j.val = p then
      C (-(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ))) * krawtchoukOrtho s (p + 1)
    else 0 := by
  have hjs : j.val < s := lt_of_le_of_lt (Nat.lt_succ_iff.mp j.isLt) hps
  have h3 := krawtchouk_three_term s j.val hjs
  have hXK : X * krawtchoukPoly s j.val =
      C ((s : ℝ) / 2) * krawtchoukPoly s j.val -
      C (((j.val + 1 : ℕ) : ℝ) / 2) * krawtchoukPoly s (j.val + 1) -
      if j.val = 0 then 0 else C (((s - j.val + 1 : ℕ) : ℝ) / 2) * krawtchoukPoly s (j.val - 1) := by
    have h2 : C (2 : ℝ) * (X * krawtchoukPoly s j.val) =
        C (s : ℝ) * krawtchoukPoly s j.val -
        (C ((j.val + 1 : ℕ) : ℝ) * krawtchoukPoly s (j.val + 1) +
          if j.val = 0 then 0 else C ((s - j.val + 1 : ℕ) : ℝ) * krawtchoukPoly s (j.val - 1)) := by
      rw [← h3]; ring
    have hhalf := congrArg (C (1 / 2 : ℝ) * ·) h2
    have hL : C (1 / 2 : ℝ) * (C (2 : ℝ) * (X * krawtchoukPoly s j.val)) = X * krawtchoukPoly s j.val := by
      rw [← mul_assoc, ← map_mul]; norm_num
    rw [hL] at hhalf
    rw [hhalf]
    split_ifs <;> simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul, mul_zero] <;> ring_nf
  have hchoose_ratio : ∀ k < s,
      ((k + 1 : ℕ) : ℝ) * Real.sqrt (s.choose (k + 1) : ℝ) / Real.sqrt (s.choose k : ℝ) =
      Real.sqrt (((k + 1 : ℕ) : ℝ) * ((s - k : ℕ) : ℝ)) := by
    intro k hk
    have hpos1 : (0 : ℝ) < (s.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hk)
    have hid : (s.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (s.choose k : ℝ) * ((s - k : ℕ) : ℝ) := by
      have hcast : ((s.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((s.choose k * (s - k) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq s k
      simpa [Nat.cast_mul] using hcast
    have hsq : (((k + 1 : ℕ) : ℝ) * Real.sqrt (s.choose (k + 1) : ℝ) / Real.sqrt (s.choose k : ℝ)) ^ 2 =
        ((k + 1 : ℕ) : ℝ) * ((s - k : ℕ) : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hpos1)]
      have hne : (s.choose k : ℝ) ≠ 0 := ne_of_gt hpos1
      field_simp [hne]; nlinarith [hid]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hchoose_ratio' : ∀ k < s,
      ((s - k : ℕ) : ℝ) * Real.sqrt (s.choose k : ℝ) / Real.sqrt (s.choose (k + 1) : ℝ) =
      Real.sqrt (((k + 1 : ℕ) : ℝ) * ((s - k : ℕ) : ℝ)) := by
    intro k hk
    have hpos1 : (0 : ℝ) < (s.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hid : (s.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (s.choose k : ℝ) * ((s - k : ℕ) : ℝ) := by
      have hcast : ((s.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((s.choose k * (s - k) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq s k
      simpa [Nat.cast_mul] using hcast
    have hsq : (((s - k : ℕ) : ℝ) * Real.sqrt (s.choose k : ℝ) / Real.sqrt (s.choose (k + 1) : ℝ)) ^ 2 =
        ((k + 1 : ℕ) : ℝ) * ((s - k : ℕ) : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hpos1)]
      have hne : (s.choose (k + 1) : ℝ) ≠ 0 := ne_of_gt hpos1
      field_simp [hne]; nlinarith [hid]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hsumJ : ∑ i : Fin (p + 1), C (krawtchoukJacobi s p j i) * krawtchoukOrtho s i.val =
      C ((s : ℝ) / 2) * krawtchoukOrtho s j.val +
      (if hjp : j.val < p then
        C (-(1 / 2 : ℝ) * Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((s - j.val : ℕ) : ℝ))) *
          krawtchoukOrtho s (j.val + 1)
       else 0) +
      (if hj0 : 0 < j.val then
        C (-(1 / 2 : ℝ) * Real.sqrt (((j.val : ℕ) : ℝ) * ((s - (j.val - 1) : ℕ) : ℝ))) *
          krawtchoukOrtho s (j.val - 1)
       else 0) := by
    have hterm : ∀ i : Fin (p + 1),
        C (krawtchoukJacobi s p j i) * krawtchoukOrtho s i.val =
        (if i = j then C ((s : ℝ) / 2) * krawtchoukOrtho s j.val else 0) +
        (if j.val + 1 = i.val then
          C (-(1 / 2 : ℝ) * Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((s - j.val : ℕ) : ℝ))) *
            krawtchoukOrtho s (j.val + 1) else 0) +
        (if i.val + 1 = j.val then
          C (-(1 / 2 : ℝ) * Real.sqrt (((j.val : ℕ) : ℝ) * ((s - (j.val - 1) : ℕ) : ℝ))) *
            krawtchoukOrtho s (j.val - 1) else 0) := by
      intro i
      dsimp [krawtchoukJacobi]
      by_cases h1 : j = i
      · subst h1
        have h2 : ¬ (j.val + 1 = j.val) := by omega
        simp [h2]
      · have h1' : i ≠ j := Ne.symm h1
        by_cases h2 : j.val + 1 = i.val
        · have h3 : ¬ (i.val + 1 = j.val) := by omega
          simp [h1, h1', h2, h3]
        · by_cases h3 : i.val + 1 = j.val
          · have hi_eq : i.val = j.val - 1 := by omega
            simp only [h1, h1', h2, h3, ↓reduceIte, zero_add, add_zero]
            rw [hi_eq]
          · simp [h1, h1', h2, h3]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp
      · by_cases hjp : j.val < p
        · rw [dif_pos hjp]
          let i1 : Fin (p + 1) := ⟨j.val + 1, by omega⟩
          rw [Finset.sum_eq_single i1]
          · simp [i1]
          · intro i _ hi; rw [if_neg]; intro h; exact hi (Fin.ext (by simp [i1, h]))
          · intro h; exact absurd (mem_univ i1) h
        · rw [dif_neg hjp]
          refine Finset.sum_eq_zero fun i _ => by rw [if_neg]; omega
    · by_cases hj0 : 0 < j.val
      · rw [dif_pos hj0]
        let i0 : Fin (p + 1) := ⟨j.val - 1, by omega⟩
        rw [Finset.sum_eq_single i0]
        · simp [i0, Nat.sub_add_cancel hj0]
        · intro i _ hi; rw [if_neg]; intro h; exact hi (Fin.ext (by simp [i0]; omega))
        · intro h; exact absurd (mem_univ i0) h
      · rw [dif_neg hj0]
        refine Finset.sum_eq_zero fun i _ => by rw [if_neg]; omega
  rw [hsumJ]
  have hK_eq : ∀ k ≤ s, krawtchoukPoly s k = C (Real.sqrt (s.choose k : ℝ)) * krawtchoukOrtho s k := by
    intro k hk
    unfold krawtchoukOrtho
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hk))),
      map_one, one_mul]
  have hLHS : X * krawtchoukOrtho s j.val =
      C ((Real.sqrt (s.choose j.val : ℝ))⁻¹) * (X * krawtchoukPoly s j.val) := by
    unfold krawtchoukOrtho; ring
  rw [hLHS, hXK]
  have h1 : C ((Real.sqrt (s.choose j.val : ℝ))⁻¹) * (C ((s : ℝ) / 2) * krawtchoukPoly s j.val) =
      C ((s : ℝ) / 2) * krawtchoukOrtho s j.val := by
    unfold krawtchoukOrtho; ring
  have h2 : C ((Real.sqrt (s.choose j.val : ℝ))⁻¹) *
      (C (((j.val + 1 : ℕ) : ℝ) / 2) * krawtchoukPoly s (j.val + 1)) =
      C ((1 / 2 : ℝ) * Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((s - j.val : ℕ) : ℝ))) *
        krawtchoukOrtho s (j.val + 1) := by
    rw [hK_eq (j.val + 1) (by omega), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    have := hchoose_ratio j.val hjs
    rw [div_eq_mul_inv] at this; linarith
  have h3' : (if j.val = 0 then (0 : Polynomial ℝ) else
      C ((Real.sqrt (s.choose j.val : ℝ))⁻¹) *
        (C (((s - j.val + 1 : ℕ) : ℝ) / 2) * krawtchoukPoly s (j.val - 1))) =
      if 0 < j.val then
        C ((1 / 2 : ℝ) * Real.sqrt (((j.val : ℕ) : ℝ) * ((s - (j.val - 1) : ℕ) : ℝ))) *
          krawtchoukOrtho s (j.val - 1)
      else 0 := by
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      rw [if_neg hj0, if_pos hpos, hK_eq (j.val - 1) (by omega), ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul]
      congr 2
      have := hchoose_ratio' (j.val - 1) (by omega)
      rw [Nat.sub_add_cancel hpos, show s - (j.val - 1) = s - j.val + 1 by omega, div_eq_mul_inv] at this
      rw [show s - (j.val - 1) = s - j.val + 1 by omega]
      linarith
  have hsub_dist : C ((Real.sqrt (s.choose j.val : ℝ))⁻¹) *
      (C ((s : ℝ) / 2) * krawtchoukPoly s j.val -
       C (((j.val + 1 : ℕ) : ℝ) / 2) * krawtchoukPoly s (j.val + 1) -
       if j.val = 0 then 0 else C (((s - j.val + 1 : ℕ) : ℝ) / 2) * krawtchoukPoly s (j.val - 1)) =
      C ((s : ℝ) / 2) * krawtchoukOrtho s j.val -
      C ((1 / 2 : ℝ) * Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((s - j.val : ℕ) : ℝ))) *
        krawtchoukOrtho s (j.val + 1) -
      if 0 < j.val then
        C ((1 / 2 : ℝ) * Real.sqrt (((j.val : ℕ) : ℝ) * ((s - (j.val - 1) : ℕ) : ℝ))) *
          krawtchoukOrtho s (j.val - 1)
      else 0 := by
    rw [mul_sub, mul_sub, h1, h2]
    congr 1
    by_cases h0 : j.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte] at h3' ⊢
      exact h3'
  rw [hsub_dist]
  by_cases hjp : j.val < p
  · have hne : j.val ≠ p := ne_of_lt hjp
    rw [dif_pos hjp, if_neg hne, add_zero]
    by_cases hj0 : 0 < j.val <;> simp [hj0, neg_mul] <;> ring
  · have heq : j.val = p := by omega
    rw [dif_neg hjp, if_pos heq, add_zero, heq]
    by_cases hj0 : 0 < p <;> simp [hj0, neg_mul] <;> ring

/-- Eigenvector polynomial identity: if `J_{p+1}^{(s)} v = λ v`, then
`(X - λ) Q(X) = -(1/2) √((p+1)(s-p)) v_p p_{p+1}(X)`. -/
lemma krawtchouk_eigenvector_poly (s p : ℕ) (hps : p < s)
    (lam : ℝ) (v : Fin (p + 1) → ℝ) (hv : (krawtchoukJacobi s p).mulVec v = lam • v) :
    let Q : Polynomial ℝ := ∑ j : Fin (p + 1), C (v j) * krawtchoukOrtho s j.val
    (X - C lam) * Q =
      C (-(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ)) * v ⟨p, Nat.lt_succ_self p⟩) *
        krawtchoukOrtho s (p + 1) := by
  intro Q
  have hXQ : X * Q =
      (∑ i : Fin (p + 1), C (((krawtchoukJacobi s p).mulVec v) i) * krawtchoukOrtho s i.val) +
      C (-(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ)) * v ⟨p, Nat.lt_succ_self p⟩) *
        krawtchoukOrtho s (p + 1) := by
    calc
      X * Q = ∑ j : Fin (p + 1), C (v j) * (X * krawtchoukOrtho s j.val) := by
            dsimp [Q]; rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin (p + 1), ∑ i : Fin (p + 1),
            C (v j * krawtchoukJacobi s p j i) * krawtchoukOrtho s i.val) +
          (∑ j : Fin (p + 1), if j.val = p then
            C (-(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ)) * v j) *
              krawtchoukOrtho s (p + 1) else 0) := by
            simp_rw [krawtchoukOrtho_mul_X s p hps, mul_add, Finset.sum_add_distrib]
            congr 1
            · refine sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul]
            · refine sum_congr rfl fun j _ => ?_
              split_ifs
              · rw [← mul_assoc, ← map_mul]; congr 2; ring
              · simp
      _ = (∑ i : Fin (p + 1), C (((krawtchoukJacobi s p).mulVec v) i) * krawtchoukOrtho s i.val) +
          C (-(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ)) * v ⟨p, Nat.lt_succ_self p⟩) *
            krawtchoukOrtho s (p + 1) := by
            congr 1
            · rw [Finset.sum_comm]
              refine sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_mul, ← map_sum]
              congr 2
              simp only [Matrix.mulVec, dotProduct]
              refine sum_congr rfl fun j _ => ?_
              have hsym : krawtchoukJacobi s p i j = krawtchoukJacobi s p j i := by
                have := congrFun (congrFun (krawtchoukJacobi_isHermitian s p) i) j
                simpa [Matrix.conjTranspose_apply] using this.symm
              rw [hsym]; ring
            · rw [Finset.sum_eq_single ⟨p, Nat.lt_succ_self p⟩]
              · simp
              · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext h)
              · intro h; exact absurd (mem_univ _) h
  rw [hv] at hXQ
  have hlamQ : ∑ i : Fin (p + 1), C ((lam • v) i) * krawtchoukOrtho s i.val = C lam * Q := by
    dsimp [Q]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  rw [hlamQ] at hXQ
  rw [sub_mul, hXQ]
  ring

/-- `krawtchoukMinRoot s p` is the smallest root of `K_{p+1}^{(s)}`. -/
theorem krawtchoukMinRoot_is_smallest_root (s p : ℕ) (hps : p < s) :
    (krawtchoukPoly s (p + 1)).eval (krawtchoukMinRoot s p) = 0 ∧
    ∀ r : ℝ, (krawtchoukPoly s (p + 1)).eval r = 0 → krawtchoukMinRoot s p ≤ r := by
  let H := krawtchoukJacobi_isHermitian s p
  have hmem : krawtchoukMinRoot s p ∈
      (Finset.univ : Finset (Fin (p + 1))).image H.eigenvalues :=
    Finset.min'_mem _ _
  rcases mem_image.mp hmem with ⟨i₀, _, hi₀⟩
  let v := ⇑(H.eigenvectorBasis i₀)
  have hv_eig : (krawtchoukJacobi s p).mulVec v = H.eigenvalues i₀ • v :=
    H.mulVec_eigenvectorBasis i₀
  have hvp_ne : v ⟨p, Nat.lt_succ_self p⟩ ≠ 0 := by
    intro hvp0
    have hall : ∀ d ≤ p, v ⟨p - d, by omega⟩ = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        cases d with
        | zero => simpa using hvp0
        | succ d' =>
          have hd0 : v ⟨p - d', by omega⟩ = 0 := ih d' (Nat.lt_succ_self d') (by omega)
          have hrow := congrFun hv_eig ⟨p - d', by omega⟩
          simp only [Pi.smul_apply, smul_eq_mul, hd0, mul_zero] at hrow
          have hrow_simp : (krawtchoukJacobi s p).mulVec v ⟨p - d', by omega⟩ =
              krawtchoukJacobi s p ⟨p - d', by omega⟩ ⟨p - (d' + 1), by omega⟩ *
                v ⟨p - (d' + 1), by omega⟩ := by
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single ⟨p - (d' + 1), by omega⟩]
            · intro j _ hj
              by_cases h1 : j.val = p - d'
              · have : j = ⟨p - d', by omega⟩ := Fin.ext h1
                rw [this, hd0, mul_zero]
              · by_cases h2 : j.val = p - d' + 1
                · have hd_pos : 0 < d' := by omega
                  have hzero : v ⟨p - (d' - 1), by omega⟩ = 0 := ih (d' - 1) (by omega) (by omega)
                  have : j = ⟨p - (d' - 1), by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
                  rw [this, hzero, mul_zero]
                · have h0 : krawtchoukJacobi s p ⟨p - d', by omega⟩ j = 0 := by
                    dsimp [krawtchoukJacobi]
                    have ha : (⟨p - d', by omega⟩ : Fin (p + 1)) ≠ j :=
                      fun h => h1 (congrArg Fin.val h).symm
                    have hb : ¬ (p - d' + 1 = j.val) := fun h => h2 h.symm
                    have hc : ¬ (j.val + 1 = p - d') := fun h => hj (Fin.ext (by simp; omega))
                    simp [ha, hb, hc]
                  rw [h0, zero_mul]
            · intro h; exact absurd (mem_univ _) h
          rw [hrow_simp] at hrow
          have hoff_ne : krawtchoukJacobi s p ⟨p - d', by omega⟩ ⟨p - (d' + 1), by omega⟩ ≠ 0 := by
            dsimp [krawtchoukJacobi]
            have ha : (⟨p - d', by omega⟩ : Fin (p + 1)) ≠ ⟨p - (d' + 1), by omega⟩ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hb : ¬ (p - d' + 1 = p - (d' + 1)) := by omega
            have hc : p - (d' + 1) + 1 = p - d' := by omega
            simp only [ha, hb, hc, ↓reduceIte]
            have hpos : 0 < ((p - d' : ℕ) : ℝ) * ((s - (p - (d' + 1)) : ℕ) : ℝ) := by
              have h1 : 0 < p - d' := by omega
              have h2 : 0 < s - (p - (d' + 1)) := by omega
              positivity
            exact mul_ne_zero (by norm_num : -(1 / 2 : ℝ) ≠ 0) (ne_of_gt (Real.sqrt_pos.mpr hpos))
          exact (mul_eq_zero.mp hrow).resolve_left hoff_ne
    have hv0 : v = 0 := funext fun j => by
      have hjlt : j.val < p + 1 := j.isLt
      have := hall (p - j.val) (by omega)
      have hfin : (⟨p - (p - j.val), by omega⟩ : Fin (p + 1)) = j := Fin.ext (by simp only [Fin.val_mk]; omega)
      rwa [hfin] at this
    have hnorm := H.eigenvectorBasis.orthonormal.1 i₀
    have h0 : ‖H.eigenvectorBasis i₀‖ = 0 := by
      rw [norm_eq_zero]; exact WithLp.ofLp_injective _ hv0
    linarith
  constructor
  · have hpoly := krawtchouk_eigenvector_poly s p hps (H.eigenvalues i₀) v hv_eig
    have hev := congrArg (Polynomial.eval (H.eigenvalues i₀)) hpoly
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
    rw [hi₀] at hev
    unfold krawtchoukOrtho at hev
    rw [eval_mul, eval_C] at hev
    have hc1 : -(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ)) *
        v ⟨p, Nat.lt_succ_self p⟩ ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hvp_ne
      exact ne_of_gt (Real.sqrt_pos.mpr (by
        have h1 : 0 < p + 1 := by omega
        have h2 : 0 < s - p := by omega
        positivity))
    have hc2 : (Real.sqrt (s.choose (p + 1) : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left hc1)).resolve_left hc2
  · intro r hr
    let u : Fin (p + 1) → ℝ := fun j => (krawtchoukOrtho s j.val).eval r
    have hu_eig : (krawtchoukJacobi s p).mulVec u = r • u := by
      funext j
      have hrec := congrArg (Polynomial.eval r) (krawtchoukOrtho_mul_X s p hps j)
      simp only [eval_mul, eval_X, eval_add, eval_sum_eq, eval_C] at hrec
      have htail : (if j.val = p then
          C (-(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ))) * krawtchoukOrtho s (p + 1)
          else 0).eval r = 0 := by
        split_ifs
        · simp [krawtchoukOrtho, hr]
        · simp
      rw [htail, add_zero] at hrec
      simpa [Matrix.mulVec, dotProduct, u, mul_comm] using hrec.symm
    have hray := krawtchouk_rayleigh_le s p u
    rw [hu_eig, dotProduct_smul, smul_eq_mul] at hray
    have hu_pos : 0 < u ⬝ᵥ u := by
      have hu0 : u 0 = 1 := by
        simp [u, krawtchoukOrtho, krawtchoukPoly_zero]
      have hge : (u 0) ^ 2 ≤ u ⬝ᵥ u := by
        rw [dotProduct]
        have := Finset.single_le_sum (f := fun i : Fin (p + 1) => u i * u i)
          (fun i _ => mul_self_nonneg (u i)) (mem_univ (0 : Fin (p + 1)))
        simpa [sq] using this
      rw [hu0] at hge; linarith
    nlinarith

/-- `x₁(s, p + 1) ≤ s / 2`. -/
lemma krawtchoukMinRoot_le_half (s p : ℕ) : krawtchoukMinRoot s p ≤ (s : ℝ) / 2 := by
  let u : Fin (p + 1) → ℝ := Pi.single 0 1
  have hray := krawtchouk_rayleigh_le s p u
  have huu : u ⬝ᵥ u = 1 := by
    simp [u, dotProduct, Pi.single_apply]
  have huJu : u ⬝ᵥ ((krawtchoukJacobi s p).mulVec u) = (s : ℝ) / 2 := by
    rw [dotProduct, Finset.sum_eq_single (0 : Fin (p + 1))]
    · simp only [u, Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (0 : Fin (p + 1))]
      · simp [krawtchoukJacobi]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (mem_univ _) h
    · intro i _ hi; simp [u, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (mem_univ _) h
  rw [huu, huJu, mul_one] at hray
  exact hray

/-- **Lemma 3 (`eq:rayleigh-L`):** Rayleigh quotient upper bound for any `1 ≤ L ≤ p ≤ (s - 1)/2`. -/
theorem krawtchouk_rayleigh_L (s p L : ℕ) (hL1 : 1 ≤ L) (hLp : L ≤ p) (hp : 2 * p + 1 ≤ s) :
    krawtchoukMinRoot s p ≤
    (s : ℝ) / 2 - ((L : ℝ) / ((L : ℝ) + 1)) * Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ)) := by
  let u : Fin (p + 1) → ℝ := fun j => if p - L ≤ j.val then 1 else 0
  have hray := krawtchouk_rayleigh_le s p u
  have hsupp_card : (Finset.univ.filter (fun j : Fin (p + 1) => p - L ≤ j.val)).card = L + 1 := by
    have hbij : (Finset.univ.filter (fun j : Fin (p + 1) => p - L ≤ j.val)).card = (range (L + 1)).card := by
      refine Finset.card_bij (fun j _ => j.val - (p - L)) ?_ ?_ ?_
      · intro j hj
        have hge : p - L ≤ j.val := (mem_filter.mp hj).2
        have hlt : j.val < p + 1 := j.isLt
        exact mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 : p - L ≤ j₁.val := (mem_filter.mp hj₁).2
        have h2 : p - L ≤ j₂.val := (mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      · intro k hk
        have hk' : k < L + 1 := mem_range.mp hk
        refine ⟨⟨p - L + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp only [Fin.val_mk]; omega⟩, by simp only [Fin.val_mk]; omega⟩
    rw [hbij, card_range]
  have huu : u ⬝ᵥ u = (L : ℝ) + 1 := by
    have h1 : u ⬝ᵥ u = ∑ j ∈ (Finset.univ : Finset (Fin (p + 1))), if p - L ≤ j.val then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun j _ => by dsimp [u]; split_ifs <;> ring
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hsupp_card]
    push_cast; rfl
  -- Compute `u ⬝ᵥ (J u)` = `(L + 1) * (s / 2) - ∑_{j = p - L}^{p - 1} √((j + 1)(s - j))`
  have huJu : u ⬝ᵥ ((krawtchoukJacobi s p).mulVec u) =
      ((L : ℝ) + 1) * ((s : ℝ) / 2) -
      ∑ j ∈ Finset.Ico (p - L) p, Real.sqrt (((j + 1 : ℕ) : ℝ) * ((s - j : ℕ) : ℝ)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    -- Split `J i j` into diagonal + superdiagonal + subdiagonal
    have hJ : ∀ i j : Fin (p + 1),
        u i * (krawtchoukJacobi s p i j * u j) =
        (if i = j then u i * ((s : ℝ) / 2) * u i else 0) +
        (if i.val + 1 = j.val then
          u i * (-(1 / 2 : ℝ) * Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((s - i.val : ℕ) : ℝ))) * u j else 0) +
        (if j.val + 1 = i.val then
          u i * (-(1 / 2 : ℝ) * Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((s - j.val : ℕ) : ℝ))) * u j else 0) := by
      intro i j
      dsimp [krawtchoukJacobi]
      by_cases h1 : i = j
      · subst h1
        have h2 : ¬ (i.val + 1 = i.val) := by omega
        simp only [ite_true, h2, ite_false, add_zero, mul_assoc]
      · by_cases h2 : i.val + 1 = j.val
        · have h3 : ¬ (j.val + 1 = i.val) := by omega
          simp only [h1, h2, h3, ite_true, ite_false, zero_add, add_zero, mul_assoc]
        · by_cases h3 : j.val + 1 = i.val
          · simp only [h1, h2, h3, ite_true, ite_false, zero_add, add_zero, mul_assoc]
          · simp only [h1, h2, h3, ite_false, zero_mul, mul_zero, add_zero]
    simp_rw [hJ, Finset.sum_add_distrib]
    have hdiag : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (if i = j then u i * ((s : ℝ) / 2) * u i else 0) =
        ((L : ℝ) + 1) * ((s : ℝ) / 2) := by
      have : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (if i = j then u i * ((s : ℝ) / 2) * u i else 0) =
          (u ⬝ᵥ u) * ((s : ℝ) / 2) := by
        simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte, dotProduct, Finset.sum_mul]
        refine sum_congr rfl fun i _ => by ring
      rw [this, huu]
    have hsup : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          (if i.val + 1 = j.val then
            u i * (-(1 / 2 : ℝ) * Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((s - i.val : ℕ) : ℝ))) * u j else 0) =
        -(1 / 2 : ℝ) * ∑ k ∈ Finset.Ico (p - L) p, Real.sqrt (((k + 1 : ℕ) : ℝ) * ((s - k : ℕ) : ℝ)) := by
      have hinner : ∀ i : Fin (p + 1),
          ∑ j : Fin (p + 1), (if i.val + 1 = j.val then
            u i * (-(1 / 2 : ℝ) * Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((s - i.val : ℕ) : ℝ))) * u j else 0) =
          if p - L ≤ i.val ∧ i.val < p then
            -(1 / 2 : ℝ) * Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((s - i.val : ℕ) : ℝ)) else 0 := by
        intro i
        by_cases hip : i.val < p
        · let j1 : Fin (p + 1) := ⟨i.val + 1, by omega⟩
          rw [Finset.sum_eq_single j1]
          · simp only [j1, ↓reduceIte, u, hip, and_true]
            by_cases hge : p - L ≤ i.val
            · have hge' : p - L ≤ i.val + 1 := by omega
              simp [hge, hge']
            · simp [hge]
          · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext (by simp [j1, h]))
          · intro h; exact absurd (mem_univ j1) h
        · rw [if_neg (by omega)]
          refine sum_eq_zero fun j _ => by rw [if_neg]; omega
      simp_rw [hinner]
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Ico.mpr (mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        have hk' := Finset.mem_Ico.mp hk
        exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩
      · intro _ _; rfl
    have hsub : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          (if j.val + 1 = i.val then
            u i * (-(1 / 2 : ℝ) * Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((s - j.val : ℕ) : ℝ))) * u j else 0) =
        -(1 / 2 : ℝ) * ∑ k ∈ Finset.Ico (p - L) p, Real.sqrt (((k + 1 : ℕ) : ℝ) * ((s - k : ℕ) : ℝ)) := by
      rw [Finset.sum_comm]
      have : ∀ j i : Fin (p + 1),
          (if j.val + 1 = i.val then
            u i * (-(1 / 2 : ℝ) * Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((s - j.val : ℕ) : ℝ))) * u j else 0) =
          (if j.val + 1 = i.val then
            u j * (-(1 / 2 : ℝ) * Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((s - j.val : ℕ) : ℝ))) * u i else 0) :=
        fun j i => by split_ifs <;> ring
      simp_rw [this]
      exact hsup
    rw [hdiag, hsup, hsub]
    ring
  -- Every term in `∑_{j ∈ Ico (p - L) p} √((j + 1)(s - j))` is `≥ √((p - L + 1)(s - p + L))`!
  have hsum_ge : (L : ℝ) * Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.Ico (p - L) p, Real.sqrt (((j + 1 : ℕ) : ℝ) * ((s - j : ℕ) : ℝ)) := by
    have hcard : (Finset.Ico (p - L) p).card = L := by rw [Nat.card_Ico]; omega
    calc (L : ℝ) * Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ))
        = ∑ _j ∈ Finset.Ico (p - L) p, Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ Finset.Ico (p - L) p, Real.sqrt (((j + 1 : ℕ) : ℝ) * ((s - j : ℕ) : ℝ)) := by
          refine sum_le_sum fun j hj => Real.sqrt_le_sqrt ?_
          have hj' := Finset.mem_Ico.mp hj
          have hnat : (p - L + 1) * (s - p + L) ≤ (j + 1) * (s - j) := by
            have hsub_eq : s - p + L = s - (p - L) := by omega
            rw [hsub_eq]
            -- `(j + 1)(s - j) - (a + 1)(s - a) = (j - a)(s - 1 - j - a) ≥ 0` since `j + a ≤ 2p - 1 ≤ s - 2`!
            set a := p - L
            have ha : a ≤ j := hj'.1
            have hsum_le : j + a + 1 ≤ s := by omega
            have h1 : (j + 1) * (s - j) = (a + 1) * (s - a) + (j - a) * (s - (j + a + 1)) := by
              zify [show j ≤ s by omega, show a ≤ s by omega, ha, hsum_le]; ring
            omega
          exact_mod_cast hnat
  rw [huu, huJu] at hray
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hdiv : krawtchoukMinRoot s p ≤
      ((L : ℝ) + 1)⁻¹ * (((L : ℝ) + 1) * ((s : ℝ) / 2) -
        (L : ℝ) * Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ))) := by
    rw [← le_div_iff₀ hLpos] at hray
    have hstep : (((L : ℝ) + 1) * ((s : ℝ) / 2) -
          ∑ j ∈ Finset.Ico (p - L) p, Real.sqrt (((j + 1 : ℕ) : ℝ) * ((s - j : ℕ) : ℝ))) / ((L : ℝ) + 1) ≤
        (((L : ℝ) + 1) * ((s : ℝ) / 2) -
          (L : ℝ) * Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ))) / ((L : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hLpos)
    exact (hray.trans hstep).trans_eq (div_eq_inv_mul _ _)
  have hsimp : ((L : ℝ) + 1)⁻¹ * (((L : ℝ) + 1) * ((s : ℝ) / 2) -
      (L : ℝ) * Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ))) =
      (s : ℝ) / 2 - ((L : ℝ) / ((L : ℝ) + 1)) * Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ)) := by
    field_simp [ne_of_gt hLpos]
  linarith

/-- **Lemma 3 (`eq:rayleigh-sqrt`):** Specialized Rayleigh bound at `L = ⌊√p⌋`. -/
theorem krawtchouk_rayleigh_sqrt (s p : ℕ) (hp1 : 1 ≤ p) (hp : 2 * p + 1 ≤ s) :
    krawtchoukMinRoot s p ≤
    (s : ℝ) / 2 - (1 - 2 / Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) * ((s - p : ℕ) : ℝ)) := by
  let L := Nat.sqrt p
  have hL1 : 1 ≤ L := by
    dsimp [L]
    rw [Nat.le_sqrt]; omega
  have hLp : L ≤ p := Nat.sqrt_le_self p
  have hray := krawtchouk_rayleigh_L s p L hL1 hLp hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hsp_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hL_le_sqrt : (L : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le p
  have hsqrt_lt_L1 : Real.sqrt (p : ℝ) < (L : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hlt := Nat.lt_succ_sqrt p
    have : (p : ℝ) < (((L + 1 : ℕ) : ℝ)) ^ 2 := by
      have : p < (L + 1) ^ 2 := by simpa [sq] using hlt
      exact_mod_cast this
    simpa [Nat.cast_add] using this
  -- `√(p - L + 1) ≥ √p * (1 - L / p)` and `s - p + L ≥ s - p`
  have hsqrt_pL : Real.sqrt (p : ℝ) * (1 - (L : ℝ) / (p : ℝ)) ≤ Real.sqrt (((p - L + 1 : ℕ) : ℝ)) := by
    have h1 : 0 ≤ 1 - (L : ℝ) / (p : ℝ) := by
      have : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLp
      rw [sub_nonneg, div_le_one hp_pos]; exact this
    have hsq : (Real.sqrt (p : ℝ) * (1 - (L : ℝ) / (p : ℝ))) ^ 2 ≤ ((p - L + 1 : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]
      have hcast : ((p - L + 1 : ℕ) : ℝ) = (p : ℝ) - (L : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hLp, Nat.cast_one]
      rw [hcast]
      have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) * (p : ℝ) := by
        have : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLp
        nlinarith
      have hdiv : (L : ℝ) ^ 2 / (p : ℝ) ≤ (L : ℝ) := (div_le_iff₀ hp_pos).mpr hL2
      have halg : (p : ℝ) * (1 - (L : ℝ) / (p : ℝ)) ^ 2 = (p : ℝ) - 2 * (L : ℝ) + (L : ℝ) ^ 2 / (p : ℝ) := by
        field_simp [ne_of_gt hp_pos]; ring
      linarith
    rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hsp_pos) h1)]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_prod :
      Real.sqrt (p : ℝ) * (1 - (L : ℝ) / (p : ℝ)) * Real.sqrt ((s - p : ℕ) : ℝ) ≤
      Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ)) := by
    rw [Real.sqrt_mul (by positivity)]
    have h2 : Real.sqrt ((s - p : ℕ) : ℝ) ≤ Real.sqrt ((s - p + L : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right (s - p) L)
    exact mul_le_mul hsqrt_pL h2 (by positivity) (by positivity)
  have hfactor :
      1 - 2 / Real.sqrt (p : ℝ) ≤ ((L : ℝ) / ((L : ℝ) + 1)) * (1 - (L : ℝ) / (p : ℝ)) := by
    have h1 : 1 / ((L : ℝ) + 1) ≤ 1 / Real.sqrt (p : ℝ) :=
      one_div_le_one_div_of_le hsp_pos (le_of_lt hsqrt_lt_L1)
    have h2 : (L : ℝ) / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hsp_pos, one_mul]
      have : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (le_of_lt hp_pos)
      nlinarith
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hfrac : (L : ℝ) / ((L : ℝ) + 1) = 1 - 1 / ((L : ℝ) + 1) := by
      field_simp [ne_of_gt hL1_pos]; ring
    rw [hfrac]
    have hprod_nonneg : 0 ≤ (1 / ((L : ℝ) + 1)) * ((L : ℝ) / (p : ℝ)) := by positivity
    have h2div : 2 / Real.sqrt (p : ℝ) = 1 / Real.sqrt (p : ℝ) + 1 / Real.sqrt (p : ℝ) := by ring
    nlinarith
  have hcombine :
      (1 - 2 / Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) * ((s - p : ℕ) : ℝ)) ≤
      ((L : ℝ) / ((L : ℝ) + 1)) * Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ)) := by
    rw [Real.sqrt_mul (by positivity)]
    calc (1 - 2 / Real.sqrt (p : ℝ)) * (Real.sqrt (p : ℝ) * Real.sqrt ((s - p : ℕ) : ℝ))
        ≤ (((L : ℝ) / ((L : ℝ) + 1)) * (1 - (L : ℝ) / (p : ℝ))) *
            (Real.sqrt (p : ℝ) * Real.sqrt ((s - p : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = ((L : ℝ) / ((L : ℝ) + 1)) *
            (Real.sqrt (p : ℝ) * (1 - (L : ℝ) / (p : ℝ)) * Real.sqrt ((s - p : ℕ) : ℝ)) := by ring
      _ ≤ ((L : ℝ) / ((L : ℝ) + 1)) * Real.sqrt (((p - L + 1 : ℕ) : ℝ) * ((s - p + L : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)
  linarith

section HyperplanePeeling

/-- Character sign `(-1)^b` for `b : ZMod 2`. -/
def zmod2Sign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmod2Sign_one : zmod2Sign 1 = -1 := by
  unfold zmod2Sign; rw [if_neg (by decide : (1 : ZMod 2) ≠ 0)]

lemma zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2Sign, show (1 : ZMod 2) + 1 = 0 by decide]

lemma zmod2Sign_zero : zmod2Sign 0 = 1 := by simp [zmod2Sign]

lemma zmod2Sign_sq (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [zmod2Sign]

lemma sum_zmod2Sign_dual {m : ℕ} (v : Fin m → ZMod 2) (hv : v ≠ 0) :
    ∑ ψ : (Fin m → ZMod 2), zmod2Sign (dotProduct ψ v) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push_neg at h; exact hv (funext h)
  have hi1 : v i = 1 := (zmod2_cases (v i)).resolve_left hi
  let e : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) := Equiv.addRight (Pi.single i 1)
  have hflip : ∀ ψ : Fin m → ZMod 2,
      zmod2Sign (dotProduct (e ψ) v) = -zmod2Sign (dotProduct ψ v) := by
    intro ψ
    have hdot : dotProduct (e ψ) v = dotProduct ψ v + 1 := by
      have h1 : dotProduct (e ψ) v = dotProduct ψ v + dotProduct (Pi.single i (1 : ZMod 2)) v := by
        simp [e, add_dotProduct]
      rw [h1]
      congr 1
      simp [dotProduct, Pi.single_apply, hi1]
    rw [hdot, zmod2Sign_add, zmod2Sign_one]; ring
  have hsum : ∑ ψ : Fin m → ZMod 2, zmod2Sign (dotProduct ψ v) =
      ∑ ψ : Fin m → ZMod 2, zmod2Sign (dotProduct (e ψ) v) :=
    (Equiv.sum_comp e (fun ψ => zmod2Sign (dotProduct ψ v))).symm
  simp_rw [hflip, Finset.sum_neg_distrib] at hsum
  linarith

/-- Moment matching: if `S ⊆ 𝔽_2^m \ {0}` has no nonempty zero-sum subset of size `≤ d`,
then for every polynomial `P` of degree `≤ d`, the average of `P(|S ∩ ker(ψ)|)` over uniform
`ψ ∈ 𝔽_2^m` (representing `x ↦ dotProduct ψ x`) equals `E_{W ~ Bin(|S|, 1/2)}[P(W)]`. -/
lemma moment_matching_girth {m : ℕ} (S : Finset (Fin m → ZMod 2)) (d : ℕ)
    (hgirth : ∀ A ⊆ S, A.Nonempty → A.card ≤ d → ∑ x ∈ A, x ≠ 0)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ d) :
    (∑ ψ : Fin m → ZMod 2, P.eval ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ)) /
      (2 : ℝ) ^ m =
    (∑ w ∈ range (S.card + 1), (S.card.choose w : ℝ) * P.eval (w : ℝ)) / (2 : ℝ) ^ S.card := by
  -- First express `Bin(|S|, 1/2)` expectation as an average over `σ : ↥S → ZMod 2`!
  have hbin : (∑ w ∈ range (S.card + 1), (S.card.choose w : ℝ) * P.eval (w : ℝ)) / (2 : ℝ) ^ S.card =
      (∑ σ : ↥S → ZMod 2, P.eval ((Finset.univ.filter (fun x : ↥S => σ x = 0)).card : ℝ)) /
        (2 : ℝ) ^ S.card := by
    congr 1
    -- Group `σ : ↥S → ZMod 2` by `w = |{x | σ x = 0}|`
    have hpart : ∑ σ : ↥S → ZMod 2, P.eval ((Finset.univ.filter (fun x : ↥S => σ x = 0)).card : ℝ) =
        ∑ w ∈ range (S.card + 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : ↥S → ZMod 2 => (Finset.univ.filter (fun x => σ x = 0)).card = w),
            P.eval (w : ℝ) := by
      have hrew : ∀ w ∈ range (S.card + 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : ↥S → ZMod 2 => (Finset.univ.filter (fun x => σ x = 0)).card = w),
            P.eval (w : ℝ) =
          ∑ σ ∈ Finset.univ.filter (fun σ : ↥S → ZMod 2 => (Finset.univ.filter (fun x => σ x = 0)).card = w),
            P.eval ((Finset.univ.filter (fun x : ↥S => σ x = 0)).card : ℝ) := by
        intro w _; refine sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
      rw [sum_congr rfl hrew, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun σ _ => rfl)
        ext σ
        simp only [mem_univ, mem_biUnion, mem_range, mem_filter, true_and, true_iff]
        refine ⟨(Finset.univ.filter (fun x : ↥S => σ x = 0)).card, ?_, rfl⟩
        have := Finset.card_filter_le (Finset.univ : Finset ↥S) (fun x => σ x = 0)
        simp only [Finset.card_univ, Fintype.card_coe] at this
        omega
      · intro w₁ _ w₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro σ h1 h2; exact hne (h1.symm.trans h2)
    rw [hpart]
    refine sum_congr rfl fun w hw => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Number of `σ : ↥S → ZMod 2` with `|{x | σ x = 0}| = w` equals `S.card.choose w`
    have hcard : (Finset.univ.filter (fun σ : ↥S → ZMod 2 =>
          (Finset.univ.filter (fun x => σ x = 0)).card = w)).card =
        (Finset.univ.powersetCard w : Finset (Finset ↥S)).card := by
      refine Finset.card_bij (fun σ _ => Finset.univ.filter (fun x : ↥S => σ x = 0)) ?_ ?_ ?_
      · intro σ hσ
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_filter.mp hσ).2⟩
      · intro σ₁ _ σ₂ _ h
        funext x
        have hx : σ₁ x = 0 ↔ σ₂ x = 0 := by
          have := Finset.ext_iff.mp h x
          simpa using this
        have h1 : σ₁ x = 0 ∨ σ₁ x = 1 := zmod2_cases (σ₁ x)
        have h2 : σ₂ x = 0 ∨ σ₂ x = 1 := zmod2_cases (σ₂ x)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [h1, h2]
        · exact absurd (hx.mp h1) (by rw [h2]; decide)
        · exact absurd (hx.mpr h2) (by rw [h1]; decide)
        · rw [h1, h2]
      · intro A hA
        refine ⟨fun x => if x ∈ A then 0 else 1, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · have heq : Finset.univ.filter (fun x : ↥S => (if x ∈ A then (0 : ZMod 2) else 1) = 0) = A := by
            ext x; simp
          rw [heq]; exact (Finset.mem_powersetCard.mp hA).2
        · ext x; simp
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
  rw [hbin]
  -- Reduce to monomials `X^k` for `k ≤ d` by linearity!
  suffices hmono : ∀ k ≤ d,
      (∑ ψ : Fin m → ZMod 2, ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ) ^ k) / (2 : ℝ) ^ m =
      (∑ σ : ↥S → ZMod 2, ((Finset.univ.filter (fun x : ↥S => σ x = 0)).card : ℝ) ^ k) / (2 : ℝ) ^ S.card by
    rw [P.as_sum_range_C_mul_X_pow]
    simp only [eval_sum_eq, eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.sum_comm, Finset.sum_div, Finset.sum_comm, Finset.sum_div]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hdeg
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_assoc, hmono k hk']
  intro k hk
  -- Expand `(∑ x ∈ S, (1 + zmod2Sign (f x)) / 2)^k` over `t : Fin k → ↥S`!
  have hexp : ∀ (f : ↥S → ZMod 2),
      ((Finset.univ.filter (fun x : ↥S => f x = 0)).card : ℝ) ^ k =
      ((1 / 2 : ℝ) ^ k) * ∑ t : Fin k → ↥S, ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        ∏ i ∈ I, zmod2Sign (f (t i)) := by
    intro f
    have hcard_eq : ((Finset.univ.filter (fun x : ↥S => f x = 0)).card : ℝ) =
        (1 / 2 : ℝ) * ∑ x : ↥S, (1 + zmod2Sign (f x)) := by
      rw [Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases h0 : f x = 0
      · simp [h0, zmod2Sign]; ring
      · simp [h0, zmod2Sign]
    rw [hcard_eq, mul_pow, Fintype.sum_pow]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    have hcomm : ∏ i : Fin k, (1 + zmod2Sign (f (t i))) = ∏ i : Fin k, (zmod2Sign (f (t i)) + 1) :=
      prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine sum_congr rfl fun I _ => by simp [Finset.prod_const_one]
  have hL : ∀ ψ : Fin m → ZMod 2,
      ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ) =
      ((Finset.univ.filter (fun x : ↥S => dotProduct ψ x.1 = 0)).card : ℝ) := by
    intro ψ
    congr 1
    refine Finset.card_bij (fun x hx => (⟨x, (mem_filter.mp hx).1⟩ : ↥S))
      (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun x hx => ⟨x.1, mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩, rfl⟩)
  simp_rw [hL, hexp]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_assoc]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_comm, Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_comm, Finset.sum_div]
  refine sum_congr rfl fun I _ => ?_
  -- Group `t '' I` by parity of multiplicity in `I`: let `A` be the set of `x ∈ S` appearing an odd number of times in `I`!
  let A : Finset (Fin m → ZMod 2) := S.filter (fun x => Odd (I.filter (fun i => (t i).1 = x)).card)
  have hprod_eq : ∀ (f : ↥S → ZMod 2),
      ∏ i ∈ I, zmod2Sign (f (t i)) = ∏ x ∈ A.attach, zmod2Sign (f ⟨x.1, (mem_filter.mp x.2).1⟩) := by
    intro f
    -- Group `i ∈ I` by `x = t i ∈ S`
    have hgroup : ∏ i ∈ I, zmod2Sign (f (t i)) =
        ∏ x : ↥S, (zmod2Sign (f x)) ^ (I.filter (fun i => t i = x)).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := t) (t := Finset.univ) (fun _ _ => mem_univ _)]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Finset.prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]), Finset.prod_const]
    rw [hgroup]
    have hpar : ∀ x : ↥S, (zmod2Sign (f x)) ^ (I.filter (fun i => t i = x)).card =
        if Odd (I.filter (fun i => (t i).1 = x.1)).card then zmod2Sign (f x) else 1 := by
      intro x
      have hfil : I.filter (fun i => t i = x) = I.filter (fun i => (t i).1 = x.1) := by
        ext i; simp only [mem_filter, Subtype.ext_iff]
      rw [hfil]
      have hsq : zmod2Sign (f x) * zmod2Sign (f x) = 1 := zmod2Sign_sq (f x)
      set c := (I.filter (fun i => (t i).1 = x.1)).card
      rcases Nat.even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hnot : ¬ Odd c := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
        rw [if_neg hnot, hr, ← two_mul, pow_mul, sq, hsq, one_pow]
      · rw [if_pos ⟨r, hr⟩, hr, pow_succ, pow_mul, sq, hsq, one_pow, one_mul]
    simp_rw [hpar, ← Finset.prod_filter]
    refine Finset.prod_bij (fun x hx => ⟨x.1, mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩⟩)
      (fun _ _ => mem_attach _ _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun y _ => ⟨⟨y.1, (mem_filter.mp y.2).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp y.2).2⟩, by ext; rfl⟩)
      (fun _ _ => rfl)
  -- Now compare the two averages of `∏ x ∈ A, zmod2Sign (...)`!
  by_cases hA : A = ∅
  · have h1 : ∀ f : ↥S → ZMod 2, ∏ i ∈ I, zmod2Sign (f (t i)) = 1 := fun f => by
      rw [hprod_eq f]
      exact Finset.prod_eq_one fun x _ => by
        have hx : x.1 ∈ (∅ : Finset _) := (Finset.ext_iff.mp hA x.1).mp x.2
        exact absurd hx (Finset.notMem_empty _)
    have hL1 : ∀ ψ : Fin m → ZMod 2, ∏ i ∈ I, zmod2Sign (dotProduct ψ (t i).1) = 1 :=
      fun ψ => h1 (fun y : ↥S => dotProduct ψ y.1)
    simp_rw [hL1, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcm : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_cast
    have hcs : (Fintype.card (↥S → ZMod 2) : ℝ) = (2 : ℝ) ^ S.card := by
      rw [Fintype.card_fun, Fintype.card_coe, ZMod.card]; norm_cast
    rw [hcm, hcs]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    have h2s : (2 : ℝ) ^ S.card ≠ 0 := by positivity
    rw [div_self h2m, div_self h2s]
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hAsub : A ⊆ S := Finset.filter_subset _ _
    have hAcard : A.card ≤ d := by
      have h1 : A.card ≤ I.card := by
        have hsub : A ⊆ I.image (fun i => (t i).1) := by
          intro x hx
          have hodd := (mem_filter.mp hx).2
          have hpos : 0 < (I.filter (fun i => (t i).1 = x)).card :=
            Odd.pos hodd
          rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
          exact mem_image.mpr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
        exact (card_le_card hsub).trans card_image_le
      have h2 : I.card ≤ k := by
        have := card_le_card (mem_powerset.mp (Finset.mem_powerset.mpr (subset_univ I)))
        simpa using this
      omega
    -- Left side: `∏ x ∈ A, zmod2Sign (dotProduct ψ x) = zmod2Sign (dotProduct ψ (∑ x ∈ A, x))`, averages to `0`!
    have hLHS0 : ∑ ψ : Fin m → ZMod 2, ∏ i ∈ I, zmod2Sign (dotProduct ψ (t i).1) = 0 := by
      have hprod_sum : ∀ ψ : Fin m → ZMod 2,
          ∏ i ∈ I, zmod2Sign (dotProduct ψ (t i).1) = zmod2Sign (dotProduct ψ (∑ x ∈ A, x)) := by
        intro ψ
        rw [hprod_eq (fun x : ↥S => dotProduct ψ x.1)]
        have hattach : ∏ x ∈ A.attach, zmod2Sign (dotProduct ψ x.1) = ∏ x ∈ A, zmod2Sign (dotProduct ψ x) :=
          Finset.prod_attach A (fun x => zmod2Sign (dotProduct ψ x))
        rw [hattach]
        induction A using Finset.induction_on with
        | empty => simp [zmod2Sign_zero]
        | @insert a B haB ih =>
          rw [Finset.prod_insert haB, Finset.sum_insert haB, dotProduct_add, zmod2Sign_add, ih]
      simp_rw [hprod_sum]
      exact sum_zmod2Sign_dual (∑ x ∈ A, x) (hgirth A hAsub hAne hAcard)
    -- Right side: pick `a₀ ∈ A` and flip `σ a₀` to show average is `0`!
    have hRHS0 : ∑ σ : ↥S → ZMod 2, ∏ i ∈ I, zmod2Sign (σ (t i)) = 0 := by
      obtain ⟨a₀, ha₀⟩ := hAne
      let a₀' : ↥S := ⟨a₀, hAsub ha₀⟩
      let e : (↥S → ZMod 2) ≃ (↥S → ZMod 2) := Equiv.addRight (Pi.single a₀' 1)
      have hflip : ∀ σ : ↥S → ZMod 2,
          ∏ i ∈ I, zmod2Sign (e σ (t i)) = -(∏ i ∈ I, zmod2Sign (σ (t i))) := by
        intro σ
        rw [hprod_eq (e σ), hprod_eq σ]
        have ha₀_mem : (⟨a₀, ha₀⟩ : ↥A) ∈ A.attach := mem_attach _ _
        rw [← Finset.mul_prod_erase _ _ ha₀_mem, ← Finset.mul_prod_erase _ _ ha₀_mem]
        have hrest : ∏ x ∈ A.attach.erase ⟨a₀, ha₀⟩, zmod2Sign (e σ ⟨x.1, (mem_filter.mp x.2).1⟩) =
            ∏ x ∈ A.attach.erase ⟨a₀, ha₀⟩, zmod2Sign (σ ⟨x.1, (mem_filter.mp x.2).1⟩) := by
          refine prod_congr rfl fun x hx => ?_
          have hne : (⟨x.1, (mem_filter.mp x.2).1⟩ : ↥S) ≠ a₀' := by
            intro h; exact (Finset.ne_of_mem_erase hx) (Subtype.ext (Subtype.mk.inj h))
          simp [e, Pi.single_eq_of_ne hne]
        have hhead : zmod2Sign (e σ a₀') = -zmod2Sign (σ a₀') := by
          have : e σ a₀' = σ a₀' + 1 := by simp [e, Pi.single_eq_same]
          rw [this, zmod2Sign_add, zmod2Sign_one]; ring
        rw [hrest, hhead]; ring
      have hsum : ∑ σ : ↥S → ZMod 2, ∏ i ∈ I, zmod2Sign (σ (t i)) =
          ∑ σ : ↥S → ZMod 2, ∏ i ∈ I, zmod2Sign (e σ (t i)) :=
        (Equiv.sum_comp e (fun σ => ∏ i ∈ I, zmod2Sign (σ (t i)))).symm
      simp_rw [hflip, Finset.sum_neg_distrib] at hsum
      linarith
    rw [hLHS0, hRHS0, zero_div, zero_div]

/-- **Lemma 3 (`eq:krawtchouk-exact`):** Krawtchouk–Jacobi hyperplane peeling.
If `S ⊆ 𝔽_2^m \ {0}` has size `s ≥ 1` and no nonempty zero-sum subset of size `≤ 2p + 1`
(with `2p + 1 ≤ s`), there exists a nonzero vector `ψ ∈ 𝔽_2^m` (defining the hyperplane
`H = {x | dotProduct ψ x = 0}`) such that `|S ∩ H| ≤ ⌊x₁(s, p + 1)⌋`. -/
theorem krawtchouk_hyperplane_peeling {m : ℕ} (S : Finset (Fin m → ZMod 2)) (p : ℕ)
    (hs1 : 1 ≤ S.card) (hp : 2 * p + 1 ≤ S.card)
    (hgirth : ∀ A ⊆ S, A.Nonempty → A.card ≤ 2 * p + 1 → ∑ x ∈ A, x ≠ 0) :
    ∃ ψ : Fin m → ZMod 2, ψ ≠ 0 ∧
      ((S.filter (fun x => dotProduct ψ x = 0)).card : ℤ) ≤ ⌊krawtchoukMinRoot S.card p⌋ := by
  set s := S.card
  have hps : p < s := by omega
  let x₁ := krawtchoukMinRoot s p
  let H := krawtchoukJacobi_isHermitian s p
  have hmem : x₁ ∈ (Finset.univ : Finset (Fin (p + 1))).image H.eigenvalues := Finset.min'_mem _ _
  rcases mem_image.mp hmem with ⟨i₀, _, hi₀⟩
  let v := ⇑(H.eigenvectorBasis i₀)
  have hv_eig : (krawtchoukJacobi s p).mulVec v = x₁ • v := by
    rw [← hi₀]; exact H.mulVec_eigenvectorBasis i₀
  have hv_norm : ∑ j : Fin (p + 1), (v j) ^ 2 = 1 := by
    have h1 := H.eigenvectorBasis.orthonormal.1 i₀
    have h2 : ‖H.eigenvectorBasis i₀‖ ^ 2 = ∑ j : Fin (p + 1), (v j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine sum_congr rfl fun j _ => by simp [v]
    rw [h1, one_pow] at h2
    exact h2.symm
  let Q : Polynomial ℝ := ∑ j : Fin (p + 1), C (v j) * krawtchoukOrtho s j.val
  let ε : ℝ := (1 - (x₁ - (⌊x₁⌋ : ℝ))) / 2
  have hε_pos : 0 < ε := by
    change 0 < (1 - Int.fract x₁) / 2
    have := Int.fract_lt_one x₁; linarith
  have hε_lt : x₁ + ε < (⌊x₁⌋ : ℝ) + 1 := by
    have hfr : x₁ - (⌊x₁⌋ : ℝ) = Int.fract x₁ := rfl
    change x₁ + (1 - Int.fract x₁) / 2 < (⌊x₁⌋ : ℝ) + 1
    have := Int.fract_lt_one x₁; linarith
  let fε : Polynomial ℝ := (C (x₁ + ε) - X) * Q ^ 2
  have hQ_deg : Q.natDegree ≤ p := by
    dsimp [Q]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le p, fun j _ => ?_⟩
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    unfold krawtchoukOrtho
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (krawtchoukPoly_natDegree_le s j.val).trans (Nat.lt_succ_iff.mp j.isLt)
  have hf_deg : fε.natDegree ≤ 2 * p + 1 := by
    dsimp [fε]
    refine natDegree_mul_le.trans ?_
    have h1 : (C (x₁ + ε) - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have h2 : (Q ^ 2).natDegree ≤ 2 * p := (natDegree_pow_le).trans (by omega)
    omega
  -- Express `fε = C ε * Q^2 - C c * krawtchoukOrtho s (p + 1) * Q`
  have hf_decomp : fε = C ε * Q ^ 2 -
      C (-(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ)) * v ⟨p, Nat.lt_succ_self p⟩) *
        krawtchoukOrtho s (p + 1) * Q := by
    have hpoly := krawtchouk_eigenvector_poly s p hps x₁ v hv_eig
    dsimp [fε]
    calc (C (x₁ + ε) - X) * Q ^ 2
        = C ε * Q ^ 2 - ((X - C x₁) * Q) * Q := by rw [map_add]; ring
      _ = C ε * Q ^ 2 -
            C (-(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ)) * v ⟨p, Nat.lt_succ_self p⟩) *
              krawtchoukOrtho s (p + 1) * Q := by rw [hpoly]
  -- Compute `E_{Bin(s, 1/2)}[fε(W)] = ε > 0` using `krawtchouk_orthogonality`!
  have hortho_eval : ∀ j ℓ : ℕ, j ≤ s → ℓ ≤ s →
      (∑ w ∈ range (s + 1), (s.choose w : ℝ) *
        (krawtchoukOrtho s j).eval (w : ℝ) * (krawtchoukOrtho s ℓ).eval (w : ℝ)) / (2 : ℝ) ^ s =
      if j = ℓ then 1 else 0 := by
    intro j ℓ hj hℓ
    unfold krawtchoukOrtho
    simp only [eval_mul, eval_C]
    have hpull : ∑ w ∈ range (s + 1),
          (s.choose w : ℝ) * ((Real.sqrt (s.choose j : ℝ))⁻¹ * (krawtchoukPoly s j).eval (w : ℝ)) *
            ((Real.sqrt (s.choose ℓ : ℝ))⁻¹ * (krawtchoukPoly s ℓ).eval (w : ℝ)) =
        (Real.sqrt (s.choose j : ℝ))⁻¹ * (Real.sqrt (s.choose ℓ : ℝ))⁻¹ *
          ∑ w ∈ range (s + 1),
            (s.choose w : ℝ) * (krawtchoukPoly s j).eval (w : ℝ) * (krawtchoukPoly s ℓ).eval (w : ℝ) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun w _ => by ring
    rw [hpull, krawtchouk_orthogonality s j ℓ hj hℓ]
    by_cases hje : j = ℓ
    · subst hje
      rw [if_pos rfl, if_pos rfl]
      have hpos : (0 : ℝ) < (s.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
      have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
      have hsq : (Real.sqrt (s.choose j : ℝ))⁻¹ * (Real.sqrt (s.choose j : ℝ))⁻¹ = (s.choose j : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
      rw [hsq]
      field_simp [ne_of_gt hpos, h2s]
    · simp [hje]
  have hEQ2 : (∑ w ∈ range (s + 1), (s.choose w : ℝ) * (Q.eval (w : ℝ)) ^ 2) / (2 : ℝ) ^ s = 1 := by
    have hsq : ∀ w : ℕ, (Q.eval (w : ℝ)) ^ 2 =
        ∑ j : Fin (p + 1), ∑ ℓ : Fin (p + 1),
          v j * v ℓ * ((krawtchoukOrtho s j.val).eval (w : ℝ) * (krawtchoukOrtho s ℓ.val).eval (w : ℝ)) := by
      intro w
      dsimp [Q]
      simp only [eval_sum_eq, eval_mul, eval_C, sq, Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun ℓ _ => by ring
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    have hinner : ∀ j : Fin (p + 1),
        (∑ w ∈ range (s + 1), ∑ ℓ : Fin (p + 1),
          (s.choose w : ℝ) * (v j * v ℓ * ((krawtchoukOrtho s j.val).eval (w : ℝ) * (krawtchoukOrtho s ℓ.val).eval (w : ℝ)))) /
          (2 : ℝ) ^ s = (v j) ^ 2 := by
      intro j
      rw [Finset.sum_comm, Finset.sum_div]
      have hterm : ∀ ℓ : Fin (p + 1),
          (∑ w ∈ range (s + 1), (s.choose w : ℝ) *
            (v j * v ℓ * ((krawtchoukOrtho s j.val).eval (w : ℝ) * (krawtchoukOrtho s ℓ.val).eval (w : ℝ)))) /
            (2 : ℝ) ^ s = if j = ℓ then (v j) ^ 2 else 0 := by
        intro ℓ
        have hpull : ∑ w ∈ range (s + 1), (s.choose w : ℝ) *
              (v j * v ℓ * ((krawtchoukOrtho s j.val).eval (w : ℝ) * (krawtchoukOrtho s ℓ.val).eval (w : ℝ))) =
            v j * v ℓ * ∑ w ∈ range (s + 1),
              (s.choose w : ℝ) * (krawtchoukOrtho s j.val).eval (w : ℝ) * (krawtchoukOrtho s ℓ.val).eval (w : ℝ) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun w _ => by ring
        rw [hpull, mul_div_assoc, hortho_eval j.val ℓ.val (by omega) (by omega)]
        by_cases hje : j = ℓ
        · subst hje; simp [sq]
        · have : j.val ≠ ℓ.val := fun h => hje (Fin.ext h)
          simp [hje, this]
      simp [hterm]
    simp_rw [hinner]
    exact hv_norm
  have hEcross : (∑ w ∈ range (s + 1), (s.choose w : ℝ) *
      (krawtchoukOrtho s (p + 1)).eval (w : ℝ) * Q.eval (w : ℝ)) / (2 : ℝ) ^ s = 0 := by
    have hexp : ∀ w : ℕ, (s.choose w : ℝ) * (krawtchoukOrtho s (p + 1)).eval (w : ℝ) * Q.eval (w : ℝ) =
        ∑ j : Fin (p + 1), v j * ((s.choose w : ℝ) *
          (krawtchoukOrtho s (p + 1)).eval (w : ℝ) * (krawtchoukOrtho s j.val).eval (w : ℝ)) := by
      intro w
      dsimp [Q]; simp only [eval_sum_eq, eval_mul, eval_C, Finset.mul_sum]
      refine sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.sum_div]
    refine sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc, hortho_eval (p + 1) j.val (by omega) (by omega),
      if_neg (by omega), mul_zero]
  have hEf : (∑ w ∈ range (s + 1), (s.choose w : ℝ) * fε.eval (w : ℝ)) / (2 : ℝ) ^ s = ε := by
    have heval : ∀ w : ℕ, (s.choose w : ℝ) * fε.eval (w : ℝ) =
        ε * ((s.choose w : ℝ) * (Q.eval (w : ℝ)) ^ 2) -
        (-(1 / 2 : ℝ) * Real.sqrt (((p + 1 : ℕ) : ℝ) * ((s - p : ℕ) : ℝ)) * v ⟨p, Nat.lt_succ_self p⟩) *
          ((s.choose w : ℝ) * (krawtchoukOrtho s (p + 1)).eval (w : ℝ) * Q.eval (w : ℝ)) := by
      intro w
      rw [hf_decomp]
      simp only [eval_sub, eval_mul, eval_C, eval_pow]
      ring
    simp_rw [heval, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc, hEQ2, hEcross]
    ring
  -- Transfer to `ψ` via `moment_matching_girth`!
  have hEψ : (∑ ψ : Fin m → ZMod 2, fε.eval ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ)) /
      (2 : ℝ) ^ m = ε := by
    rw [moment_matching_girth S (2 * p + 1) hgirth fε hf_deg, hEf]
  have hsum_pos : 0 < ∑ ψ : Fin m → ZMod 2, fε.eval ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ) := by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_eq_iff (ne_of_gt h2m)] at hEψ
    nlinarith
  have hψ_ex : ∃ ψ : Fin m → ZMod 2, 0 < fε.eval ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ) := by
    by_contra hall
    push_neg at hall
    have hle0 : ∑ ψ : Fin m → ZMod 2, fε.eval ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ) ≤ 0 :=
      Finset.sum_nonpos (fun ψ _ => hall ψ)
    linarith
  obtain ⟨ψ, hψ_pos⟩ := hψ_ex
  have hlt : ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ) < x₁ + ε := by
    dsimp [fε] at hψ_pos
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_pow] at hψ_pos
    by_contra hge
    push_neg at hge
    have hnonpos : (x₁ + ε - ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ)) *
        (Q.eval ((S.filter (fun x => dotProduct ψ x = 0)).card : ℝ)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hle_floor : ((S.filter (fun x => dotProduct ψ x = 0)).card : ℤ) ≤ ⌊x₁⌋ := by
    have hlt_int : (((S.filter (fun x => dotProduct ψ x = 0)).card : ℤ) : ℝ) < ((⌊x₁⌋ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hlt_z : ((S.filter (fun x => dotProduct ψ x = 0)).card : ℤ) < ⌊x₁⌋ + 1 := by
      exact_mod_cast hlt_int
    omega
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    subst h0
    have hcard_s : (S.filter (fun x => dotProduct (0 : Fin m → ZMod 2) x = 0)).card = s := by
      simp [s]
    rw [hcard_s] at hle_floor
    have hx₁_half : x₁ ≤ (s : ℝ) / 2 := krawtchoukMinRoot_le_half s p
    have hfl_le : (⌊x₁⌋ : ℝ) ≤ x₁ := Int.floor_le x₁
    have hs_le : (s : ℝ) ≤ (⌊x₁⌋ : ℝ) := by exact_mod_cast hle_floor
    have hs_pos : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  exact ⟨ψ, hψ_ne, hle_floor⟩

end HyperplanePeeling

end Krawtchouk

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
