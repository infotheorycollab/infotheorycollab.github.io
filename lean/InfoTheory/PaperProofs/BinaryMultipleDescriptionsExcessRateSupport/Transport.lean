import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Constants

/-!
# Lemma 7 (binary transport), cell form

In one cell (a coordinate `i` and a value `w` of the final filtration variable) we have a law of
`(Y₀, A, B) ∈ {±1}³`.  Writing `y, μ, ν` for the means, `m = (μ+ν)/2`, `ζ = (μ-ν)/2`, `c` for the
covariance of `(A,B)` and `ϱ = E[1{Y₀≠A} + 1{Y₀≠B}]`, the paper's per-cell inequality is
`ϱ ≥ s - k m y + ½(|m| - s)² + b₀ ζ² - |c|/2`.
Bits are recoded as signs by `false ↦ 1`, `true ↦ -1`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- Sign recoding of a bit: `x ↦ 1 - 2x`. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

/-- Hamming indicator `1{x ≠ y}`. -/
def ind (x y : Bool) : ℝ := if x = y then 0 else 1

/-- The real-variable core of Lemma 7: the two transport bounds
`ϱ ≥ |m - y|` and `ϱ ≥ (1 - m² + ζ² - c)/2` imply the cell inequality. -/
theorem transport_real (m y ζ c ϱ : ℝ) (hm : |m| ≤ 1)
    (h1 : |m - y| ≤ ϱ) (h2 : (1 - m ^ 2 + ζ ^ 2 - c) / 2 ≤ ϱ) :
    sC - kC * m * y + (|m| - sC) ^ 2 / 2 + b0C * ζ ^ 2 - |c| / 2 ≤ ϱ := by
  set r := |m| with hr
  have hr0 : 0 ≤ r := abs_nonneg m
  have hm2 : m ^ 2 = r ^ 2 := (sq_abs m).symm
  have hk0 := kC_pos
  have hk1 := kC_lt_one
  have hkr0 : 0 ≤ kC * r := by positivity
  have hkr1 : kC * r ≤ 1 := by nlinarith
  -- step 1: k r |m - y| ≥ k r² - k m y
  have hA : r * |m - y| ≥ m * (m - y) := by
    rw [hr, ← abs_mul]; exact le_abs_self _
  have hstep1 : kC * r * ϱ ≥ kC * r ^ 2 - kC * m * y := by
    have : kC * r * ϱ ≥ kC * (r * |m - y|) := by
      have := mul_le_mul_of_nonneg_left h1 hkr0; nlinarith
    nlinarith
  -- step 2
  have hstep2 : (1 - kC * r) * ϱ ≥ (1 - kC * r) * ((1 - r ^ 2 + ζ ^ 2 - c) / 2) := by
    rw [← hm2]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
  -- cubic identity and its lower bound
  have hcub := transport_cubic r
  have hks := k_one_add_s
  have hcubge : kC / 2 * (r - sC) ^ 2 * (1 + r + sC) ≥ (r - sC) ^ 2 / 2 := by
    have : kC / 2 * (1 + r + sC) = 1 / 2 + kC * r / 2 := by linear_combination hks / 2
    have hsq : 0 ≤ (r - sC) ^ 2 := sq_nonneg _
    nlinarith
  have hz : (1 - kC * r) * ζ ^ 2 / 2 ≥ b0C * ζ ^ 2 := by
    have hkr : kC * r ≤ kC := by nlinarith
    rw [b0C_eq]; nlinarith [mul_le_mul_of_nonneg_right hkr (sq_nonneg ζ)]
  have hc : (1 - kC * r) * (-c) / 2 ≥ -|c| / 2 := by
    have h1' : -|c| ≤ -c := by linarith [le_abs_self c]
    have h2' : (1 - kC * r) * (-|c|) ≥ -|c| := by nlinarith [abs_nonneg c]
    nlinarith [abs_nonneg c, neg_abs_le c]
  nlinarith

/-- Expectation under a cell law `p` of `(Y₀, A, B)`. -/
def cellE (p : Bool → Bool → Bool → ℝ) (f : Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ y : Bool, ∑ a : Bool, ∑ b : Bool, p y a b * f y a b

/-- **Lemma 7 (cell form).** For every law of `(Y₀, A, B)` on `{±1}³`,
`E[1{Y₀≠A} + 1{Y₀≠B}] ≥ s - k m y + ½(|m| - s)² + b₀ ζ² - |c|/2`. -/
theorem transport_cell (p : Bool → Bool → Bool → ℝ) (hp : ∀ y a b, 0 ≤ p y a b)
    (hsum : cellE p (fun _ _ _ => 1) = 1) :
    let y := cellE p (fun y _ _ => sg y)
    let μ := cellE p (fun _ a _ => sg a)
    let ν := cellE p (fun _ _ b => sg b)
    let c := cellE p (fun _ a b => sg a * sg b) - μ * ν
    let ϱ := cellE p (fun y a b => ind y a + ind y b)
    let m := (μ + ν) / 2
    let ζ := (μ - ν) / 2
    sC - kC * m * y + (|m| - sC) ^ 2 / 2 + b0C * ζ ^ 2 - |c| / 2 ≤ ϱ := by
  intro y μ ν c ϱ m ζ
  simp only [cellE, Fintype.sum_bool] at hsum
  have h0 := hp true true true; have h1 := hp true true false; have h2 := hp true false true
  have h3 := hp true false false; have h4 := hp false true true; have h5 := hp false true false
  have h6 := hp false false true; have h7 := hp false false false
  apply transport_real
  · simp only [m, μ, ν, cellE, Fintype.sum_bool, sg]
    norm_num
    rw [abs_le]; constructor <;> linarith
  · simp only [m, μ, ν, y, ϱ, cellE, Fintype.sum_bool, sg, ind]
    norm_num
    rw [abs_le]; constructor <;> linarith
  · simp only [m, ζ, c, μ, ν, ϱ, cellE, Fintype.sum_bool, sg, ind]
    norm_num
    nlinarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
