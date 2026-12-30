import Mathlib

/-!
# Core Definitions for Realizing the Tsfasman–Vlăduţ Simplex by PPAVs

Defines the palindromic/reciprocal Frobenius polynomials `palindromicF` and `reciprocalL`,
virtual point and place counts `N_m`, `B_d`, `B_d(ℙ¹)`, the Tsfasman–Vlăduţ simplex `Δ_q`,
the quadratic resultant `Res(P, X² - 4q)`, and the analytic objects `f_a`, `F_a`, `H_a`, `W_a`.
-/

noncomputable section

open Real Complex Polynomial Finset BigOperators ArithmeticFunction

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### Palindromic and Reciprocal Polynomials -/

/-- For a polynomial `P(X) = ∑_{k=0}^g c_k X^k` of degree `g`, the palindromic degree-`2g`
polynomial `f(X) = X^g P(X + q / X) = ∑_{k=0}^g c_k X^{g-k} (X^2 + q)^k`. -/
def palindromicF {R : Type*} [CommRing R] (q : ℕ) (g : ℕ) (P : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (g + 1),
    Polynomial.C (P.coeff k) * Polynomial.X ^ (g - k) * (Polynomial.X ^ 2 + Polynomial.C (q : R)) ^ k

/-- For a polynomial `P(X) = ∑_{k=0}^g c_k X^k` of degree `g`, the reciprocal polynomial
`L(z) = z^g P(z⁻¹ + q z) = ∑_{k=0}^g c_k z^{g-k} (1 + q z^2)^k`. -/
def reciprocalL {R : Type*} [CommRing R] (q : ℕ) (g : ℕ) (P : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (g + 1),
    Polynomial.C (P.coeff k) * Polynomial.X ^ (g - k) *
      (1 + Polynomial.C (q : R) * Polynomial.X ^ 2) ^ k

lemma palindromicF_eval {F : Type*} [Field F] (q g : ℕ) (P : Polynomial F)
    (hdeg : P.natDegree ≤ g) {x : F} (hx : x ≠ 0) :
    (palindromicF q g P).eval x = x ^ g * P.eval (x + (q : F) / x) := by
  unfold palindromicF
  change (Polynomial.evalRingHom x) _ = _
  rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change Polynomial.eval x _ = _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add]
  have h1 : x + (q : F) / x = (x ^ 2 + (q : F)) / x := by
    field_simp [hx]
  rw [h1, div_pow]
  have hpow : x ^ g = x ^ (g - k) * x ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hpow]
  field_simp [pow_ne_zero k hx]

lemma reciprocalL_eval {F : Type*} [Field F] (q g : ℕ) (P : Polynomial F)
    (hdeg : P.natDegree ≤ g) {z : F} (hz : z ≠ 0) :
    (reciprocalL q g P).eval z = z ^ g * P.eval (z⁻¹ + (q : F) * z) := by
  unfold reciprocalL
  change (Polynomial.evalRingHom z) _ = _
  rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change Polynomial.eval z _ = _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_one]
  have h1 : z⁻¹ + (q : F) * z = (1 + (q : F) * z ^ 2) / z := by
    field_simp [hz]
  rw [h1, div_pow]
  have hpow : z ^ g = z ^ (g - k) * z ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hpow]
  field_simp [pow_ne_zero k hz]

lemma reciprocalL_eval_zero {R : Type*} [CommRing R] (q g : ℕ) (P : Polynomial R)
    (hmonic : P.coeff g = 1) :
    (reciprocalL q g P).eval 0 = 1 := by
  unfold reciprocalL
  change (Polynomial.evalRingHom (0 : R)) _ = _
  rw [map_sum]
  rw [Finset.sum_eq_single g]
  · change Polynomial.eval 0 _ = 1; simp [hmonic]
  · intro k hk hne
    have hk' : k < g := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
    have hpos : g - k ≠ 0 := Nat.sub_ne_zero_of_lt hk'
    change Polynomial.eval 0 _ = 0; simp [zero_pow hpos]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self g)) h

lemma reciprocalL_eq_palindromicF_inv {F : Type*} [Field F] (q g : ℕ) (P : Polynomial F)
    (hdeg : P.natDegree ≤ g) {z : F} (hz : z ≠ 0) :
    (reciprocalL q g P).eval z = z ^ (2 * g) * (palindromicF q g P).eval z⁻¹ := by
  rw [reciprocalL_eval q g P hdeg hz, palindromicF_eval q g P hdeg (inv_ne_zero hz)]
  have hdiv : (q : F) / z⁻¹ = (q : F) * z := by rw [div_inv_eq_mul]
  rw [hdiv, ← mul_assoc, two_mul, pow_add, inv_pow]
  have hzg : z ^ g ≠ 0 := pow_ne_zero g hz
  field_simp [hzg]

lemma palindromicF_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q g : ℕ) (P : Polynomial R) :
    (palindromicF q g P).map φ = palindromicF q g (P.map φ) := by
  unfold palindromicF
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.coeff_map]

lemma reciprocalL_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q g : ℕ) (P : Polynomial R) :
    (reciprocalL q g P).map φ = reciprocalL q g (P.map φ) := by
  unfold reciprocalL
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.coeff_map]

/-! ### Even/Odd Decomposition and Quadratic Resultant `Res(P, X² - 4q)` -/

/-- Even-index part `P_even(Y)` such that `P(X) = P_even(X^2) + X * P_odd(X^2)`. -/
def polyEven {R : Type*} [CommRing R] (P : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (P.natDegree / 2 + 1), Polynomial.C (P.coeff (2 * k)) * Polynomial.X ^ k

/-- Odd-index part `P_odd(Y)` such that `P(X) = P_even(X^2) + X * P_odd(X^2)`. -/
def polyOdd {R : Type*} [CommRing R] (P : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (P.natDegree / 2 + 1), Polynomial.C (P.coeff (2 * k + 1)) * Polynomial.X ^ k

lemma eval_eq_even_add_odd {R : Type*} [CommRing R] (P : Polynomial R) (x : R) :
    P.eval x = (polyEven P).eval (x ^ 2) + x * (polyOdd P).eval (x ^ 2) := by
  unfold polyEven polyOdd
  have hev_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial R) (y : R),
      (∑ k ∈ s, f k).eval y = ∑ k ∈ s, (f k).eval y := fun s f y =>
    map_sum (Polynomial.evalRingHom y) f s
  rw [hev_sum, hev_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ k, P.coeff (2 * k) * (x ^ 2) ^ k + x * (P.coeff (2 * k + 1) * (x ^ 2) ^ k) =
      P.coeff (2 * k) * x ^ (2 * k) + P.coeff (2 * k + 1) * x ^ (2 * k + 1) := by
    intro k; rw [← pow_mul, pow_succ]; ring
  simp_rw [h1]
  rw [Polynomial.eval_eq_sum_range' (n := 2 * (P.natDegree / 2 + 1)) (by omega)]
  have hsum2 : ∀ (n : ℕ) (f : ℕ → R),
      ∑ i ∈ Finset.range (2 * n), f i = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, add_assoc]
  exact hsum2 (P.natDegree / 2 + 1) (fun i => P.coeff i * x ^ i)

/-- The integer resultant `Res(P, X² - 4q) = P_even(4q)² - 4q · P_odd(4q)²`. -/
def resultantQuad (P : Polynomial ℤ) (q : ℕ) : ℤ :=
  ((polyEven P).eval (4 * (q : ℤ))) ^ 2 - 4 * (q : ℤ) * ((polyOdd P).eval (4 * (q : ℤ))) ^ 2

lemma resultantQuad_eq_eval_mul_real (P : Polynomial ℤ) (q : ℕ) :
    (resultantQuad P q : ℝ) =
      (P.map (Int.castRingHom ℝ)).eval (2 * Real.sqrt q) *
        (P.map (Int.castRingHom ℝ)).eval (-(2 * Real.sqrt q)) := by
  have hsq : (2 * Real.sqrt q) ^ 2 = (4 * (q : ℤ) : ℝ) := by
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    push_cast
    nlinarith [Real.sq_sqrt hq]
  have hev : ∀ (Q : Polynomial ℤ),
      (Q.map (Int.castRingHom ℝ)).eval (4 * (q : ℤ) : ℝ) = ((Q.eval (4 * (q : ℤ)) : ℤ) : ℝ) := by
    intro Q
    have := Polynomial.eval_map_apply (Int.castRingHom ℝ) (4 * (q : ℤ)) (p := Q)
    simpa using this
  have hpe : polyEven (P.map (Int.castRingHom ℝ)) = (polyEven P).map (Int.castRingHom ℝ) := by
    unfold polyEven
    have hd : (P.map (Int.castRingHom ℝ)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
    rw [hd, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hpo : polyOdd (P.map (Int.castRingHom ℝ)) = (polyOdd P).map (Int.castRingHom ℝ) := by
    unfold polyOdd
    have hd : (P.map (Int.castRingHom ℝ)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
    rw [hd, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [eval_eq_even_add_odd (P.map (Int.castRingHom ℝ)) (2 * Real.sqrt q),
    eval_eq_even_add_odd (P.map (Int.castRingHom ℝ)) (-(2 * Real.sqrt q)), hpe, hpo]
  have hneg : (-(2 * Real.sqrt q)) ^ 2 = (2 * Real.sqrt q) ^ 2 := neg_sq _
  rw [hneg, hsq, hev, hev]
  unfold resultantQuad
  push_cast
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith [Real.sq_sqrt hq]

/-! ### Virtual Point Counts and Virtual Place Counts -/

/-- Power sum `∑_{i=1}^{2g} α_i^m` of the complex roots of `f ∈ ℤ[X]`. -/
def rootPowerSum (f : Polynomial ℤ) (m : ℕ) : ℂ :=
  ((f.aroots ℂ).map (· ^ m)).sum

/-- Virtual point count `N_m(f) = q^m + 1 - ∑ α_i^m`. -/
def virtualPointCountC (q : ℕ) (f : Polynomial ℤ) (m : ℕ) : ℂ :=
  (q : ℂ) ^ m + 1 - rootPowerSum f m

/-- Virtual place count `B_d(f) = (1/d) ∑_{m | d} μ(d/m) N_m(f)` in `ℂ`. -/
def virtualPlaceCountC (q : ℕ) (f : Polynomial ℤ) (d : ℕ) : ℂ :=
  (1 / (d : ℂ)) * ∑ m ∈ Nat.divisors d,
    ((ArithmeticFunction.moebius (d / m) : ℤ) : ℂ) * virtualPointCountC q f m

/-- Real part of `B_d(f)` (which equals `B_d(f)` whenever `f ∈ ℤ[X]`). -/
def virtualPlaceCount (q : ℕ) (f : Polynomial ℤ) (d : ℕ) : ℝ :=
  (virtualPlaceCountC q f d).re

/-- Place count of `ℙ¹_{𝔽_q}`: `B_d(ℙ¹) = (1/d) ∑_{m | d} μ(d/m) (q^m + 1)` in `ℂ`. -/
def p1PlaceCountC (q d : ℕ) : ℂ :=
  (1 / (d : ℂ)) * ∑ m ∈ Nat.divisors d,
    ((ArithmeticFunction.moebius (d / m) : ℤ) : ℂ) * ((q : ℂ) ^ m + 1)

/-- Real place count of `ℙ¹_{𝔽_q}`. -/
def p1PlaceCount (q d : ℕ) : ℝ :=
  (p1PlaceCountC q d).re

/-! ### Tsfasman–Vlăduţ Simplex -/

/-- The closed Tsfasman–Vlăduţ simplex `Δ_q`: nonnegative sequences `(b_d)_{d ≥ 1}` with
`∑_{d=1}^∞ d b_d / (s^d - 1) ≤ 1`, where `s = √q`. -/
def InTvSimplex (q : ℕ) (b : ℕ → ℝ) : Prop :=
  (∀ d ≥ 1, 0 ≤ b d) ∧
    Summable (fun d : ℕ => if d = 0 then (0 : ℝ) else (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1)) ∧
    (∑' d : ℕ, if d = 0 then (0 : ℝ) else (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1)) ≤ 1

/-- Finitely supported nonnegative sequence in the strict interior of `Δ_q`. -/
structure StrictInteriorProfile (q : ℕ) where
  D₀ : ℕ
  hD₀ : 1 ≤ D₀
  b : ℕ → ℝ
  hb_nonneg : ∀ d, 0 ≤ b d
  hb_supp : ∀ d, d = 0 ∨ D₀ < d → b d = 0
  hslack : 0 < 1 - ∑ d ∈ Finset.Icc 1 D₀, (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1)

/-- The slack `ε = 1 - ∑_{d=1}^{D₀} d b_d / (s^d - 1) > 0`. -/
def StrictInteriorProfile.eps {q : ℕ} (prof : StrictInteriorProfile q) : ℝ :=
  1 - ∑ d ∈ Finset.Icc 1 prof.D₀, (d : ℝ) * prof.b d / ((Real.sqrt q) ^ d - 1)

/-- The compact parameter box `𝒦 = ∏_{d=1}^{D₀} [0, b_d]`. -/
def StrictInteriorProfile.InBox {q : ℕ} (prof : StrictInteriorProfile q) (a : ℕ → ℝ) : Prop :=
  (∀ d ∈ Finset.Icc 1 prof.D₀, 0 ≤ a d ∧ a d ≤ prof.b d) ∧
    (∀ d, d = 0 ∨ prof.D₀ < d → a d = 0)

/-- The truncated profile `a^{(g)}_d = ⌊g b_d⌋ / g`. -/
def StrictInteriorProfile.truncProfile {q : ℕ} (prof : StrictInteriorProfile q) (g : ℕ) (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ d ≤ prof.D₀ then (⌊(g : ℝ) * prof.b d⌋ : ℝ) / (g : ℝ) else 0

lemma StrictInteriorProfile.truncProfile_inBox {q : ℕ} (prof : StrictInteriorProfile q)
    {g : ℕ} (hg : 1 ≤ g) : prof.InBox (prof.truncProfile g) := by
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  constructor
  · intro d hd
    have hd1 : 1 ≤ d ∧ d ≤ prof.D₀ := Finset.mem_Icc.mp hd
    simp only [truncProfile, hd1, and_self, ↓reduceIte]
    constructor
    · apply div_nonneg _ hgpos.le
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hgpos.le (prof.hb_nonneg d))
    · rw [div_le_iff₀ hgpos]
      simpa [mul_comm] using Int.floor_le ((g : ℝ) * prof.b d)
  · intro d hd
    have hnot : ¬ (1 ≤ d ∧ d ≤ prof.D₀) := by omega
    simp [truncProfile, hnot]

/-! ### Analytic Strips and Euler-Density Functions -/

/-- Closed horizontal strip `S_σ = {θ ∈ ℂ : |Im θ| ≤ σ}`. -/
def closedStrip (σ : ℝ) : Set ℂ := {θ : ℂ | |θ.im| ≤ σ}

/-- Open horizontal strip `S_σ° = {θ ∈ ℂ : |Im θ| < σ}`. -/
def openStrip (σ : ℝ) : Set ℂ := {θ : ℂ | |θ.im| < σ}

/-- The complex angular density `f_a(θ) = 1 - ∑_{d=1}^{D₀} d a_d ∑_{k=1}^∞ s^{-dk} cos(dkθ)`. -/
def fDensity (q D₀ : ℕ) (a : ℕ → ℝ) (θ : ℂ) : ℂ :=
  1 - ∑ d ∈ Finset.Icc 1 D₀,
    ((d : ℂ) * (a d : ℂ)) *
      ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ))) * Complex.cos ((d * (k + 1) : ℂ) * θ)

/-- The antiderivative `F_a(θ) = θ - ∑_{d=1}^{D₀} a_d ∑_{k=1}^∞ (s^{-dk}/k) sin(dkθ)`. -/
def FMap (q D₀ : ℕ) (a : ℕ → ℝ) (θ : ℂ) : ℂ :=
  θ - ∑ d ∈ Finset.Icc 1 D₀,
    (a d : ℂ) *
      ∑' k : ℕ, ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
        Complex.sin ((d * (k + 1) : ℂ) * θ)

/-- Principal branch of `H_a(z) = ∏_{d=1}^{D₀} (1 - z^d)^{-a_d} = exp(∑_{d=1}^{D₀} (-a_d) log(1 - z^d))`
on `{|z| < 1}`. -/
def HFunc (D₀ : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (∑ d ∈ Finset.Icc 1 D₀, (-(a d : ℂ)) * Complex.log (1 - z ^ d))

/-- Weight function `W_a(θ) = s · |H_a(e^{iθ}/s)|` on `ℝ`. -/
def WFunc (q D₀ : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt q * ‖HFunc D₀ a (Complex.exp (Complex.I * θ) / (Real.sqrt q : ℂ))‖

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
