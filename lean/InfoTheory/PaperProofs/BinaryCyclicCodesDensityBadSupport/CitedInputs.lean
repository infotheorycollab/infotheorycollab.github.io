import Mathlib

/-! Published analytic number theory used as explicit hypotheses.

Three classical theorems enter the proof of the density-one theorem. Each is stated
below as a named proposition in its published form, never as an axiom, and appears
as an explicit hypothesis of the theorems that use it:

* `MertensThird`: Mertens' third theorem (Hardy–Wright, Thm. 429);
* `SiegelWalfisz`: the Siegel–Walfisz theorem (Davenport, *Multiplicative Number
  Theory*, Ch. 22);
* `BrunTitchmarsh`: the Brun–Titchmarsh inequality in the explicit form of
  Montgomery and Vaughan (Mathematika 20 (1973), Thm. 2).

Brun's pure sieve (the Bonferroni inequalities) and everything else in the
deduction are proved, not assumed. The sanity checks at the end show the three
statements are about the intended, non-junk quantities. -/

noncomputable section

open Real Filter Finset ArithmeticFunction
open scoped Topology

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

/-- `ψ(x; q, a) = ∑_{n ≤ x, n ≡ a (mod q)} Λ(n)`. -/
def psiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n

/-- `π(x; q, a)`: the number of primes `p ≤ x` with `p ≡ a (mod q)`. -/
def primeCountAP (x : ℝ) (q a : ℕ) : ℕ :=
  #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]}

/-- The Mertens product `∏_{p ≤ x} (1 - 1/p)`. -/
def mertensProd (x : ℝ) : ℝ :=
  ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))

/-- **Cited input (Mertens' third theorem).** G. H. Hardy and E. M. Wright,
*An Introduction to the Theory of Numbers*, 6th ed., Oxford Univ. Press, 2008,
Theorem 429: `∏_{p ≤ x} (1 - 1/p) ∼ e^{-γ} / log x` as `x → ∞`, where `γ` is
Euler's constant. Stated as the limit `log x · ∏_{p ≤ x}(1 - 1/p) → e^{-γ}`. -/
def MertensThird : Prop :=
  Tendsto (fun x : ℝ => Real.log x * mertensProd x) atTop
    (𝓝 (Real.exp (-eulerMascheroniConstant)))

/-- **Cited input (Siegel–Walfisz theorem).** H. Davenport, *Multiplicative Number
Theory*, 3rd ed., Springer GTM 74, 2000, Chapter 22: for every fixed `A > 0`,
`ψ(x; q, a) = x/φ(q) + O(x exp(-c √(log x)))` uniformly for `q ≤ (log x)^A` and
`gcd(a, q) = 1`, with constants `c > 0` and `K` depending only on `A`.
Stated for all `x ≥ 2`, all moduli `1 ≤ q ≤ (log x)^A` and all residues coprime
to `q`. -/
def SiegelWalfisz : Prop :=
  ∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
    ∀ x : ℝ, 2 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → a.Coprime q →
      |psiAP x q a - x / (q.totient : ℝ)| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))

/-- **Cited input (Brun–Titchmarsh inequality, Montgomery–Vaughan form).**
H. L. Montgomery and R. C. Vaughan, "The large sieve," *Mathematika* 20 (1973),
119–134, Theorem 2: let `x` and `y` be positive real numbers and `k`, `l`
relatively prime positive integers; then
`π(x + y; k, l) - π(x; k, l) < 2y / (φ(k) log(y/k))` provided only that `y > k`. -/
def BrunTitchmarsh : Prop :=
  ∀ x y : ℝ, 0 < x → ∀ k l : ℕ, 0 < k → l.Coprime k → (k : ℝ) < y →
    ((primeCountAP (x + y) k l : ℝ) - primeCountAP x k l) <
      2 * y / ((k.totient : ℝ) * Real.log (y / k))

/-! ### Sanity checks -/

/-- The Mertens product is a genuine product of numbers in `(0, 1]`. -/
theorem mertensProd_mem (x : ℝ) : 0 < mertensProd x ∧ mertensProd x ≤ 1 := by
  unfold mertensProd
  constructor
  · refine prod_pos fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  · refine prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
    · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith

/-- The Mertens limit `e^{-γ}` lies strictly between `0` and `1`. -/
theorem mertens_limit_mem :
    0 < Real.exp (-eulerMascheroniConstant) ∧ Real.exp (-eulerMascheroniConstant) < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  linarith [one_half_lt_eulerMascheroniConstant]

/-- Instance of the quantities in the Siegel–Walfisz statement: Chebyshev's bound
gives the stated inequality with the exponential factor replaced by `1`, so the
statement is about the true, finite arithmetic-progression sums. -/
theorem psiAP_trivial_bound {x : ℝ} (hx : 2 ≤ x) (q a : ℕ) (hq : 1 ≤ q) :
    |psiAP x q a - x / (q.totient : ℝ)| ≤ (Real.log 4 + 5) * x := by
  have hψ : 0 ≤ psiAP x q a := sum_nonneg fun n _ => vonMangoldt_nonneg
  have hle : psiAP x q a ≤ Chebyshev.psi x := by
    unfold psiAP Chebyshev.psi
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => vonMangoldt_nonneg)
  have hc := Chebyshev.psi_le_const_mul_self (x := x) (by linarith)
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hdiv : 0 ≤ x / (q.totient : ℝ) := by positivity
  have hdiv' : x / (q.totient : ℝ) ≤ x := div_le_self (by linarith) hφ
  rw [abs_le]; constructor <;> nlinarith

/-- Instance of the Brun–Titchmarsh statement: `x = 1`, `y = 2`, `k = 1`, `l = 0`.
The two primes `2, 3` in `(1, 3]` number fewer than `2·2/log 2 ≈ 5.77`. -/
theorem brunTitchmarsh_instance :
    ((primeCountAP (1 + 2) 1 0 : ℝ) - primeCountAP 1 1 0) <
      2 * 2 / (((1 : ℕ).totient : ℝ) * Real.log (2 / (1 : ℕ))) := by
  have h3 : primeCountAP (1 + 2) 1 0 = 2 := by
    unfold primeCountAP
    rw [show ((1 : ℝ) + 2) = ((3 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    decide
  have h1 : primeCountAP 1 1 0 = 0 := by
    unfold primeCountAP
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    decide
  rw [h3, h1]
  have hl := Real.log_two_lt_d9
  have hl0 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one]
  rw [lt_div_iff₀ hl0]
  norm_num
  linarith

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
