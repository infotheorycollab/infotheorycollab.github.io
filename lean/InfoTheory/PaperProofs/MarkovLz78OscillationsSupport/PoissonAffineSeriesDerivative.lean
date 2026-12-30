import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PoissonAffineCoefficients
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Termwise differentiation of the entire Poisson generating series. -/

noncomputable section

open Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- On each bounded interval, the derivative series is dominated by an
exponential series with the same radius of convergence. -/
theorem poissonAffineSeries_derivative {s : ℕ} (M : PosMarkov s)
    (a b : Fin s → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ A) (i : Fin s) (x : ℝ) :
    let d := fun n : ℕ => poissonAffineCoeff M a b (n + 1) i * x ^ n / n.factorial
    Summable d ∧ HasDerivAt (poissonAffineSeries M a b i) (∑' n, d n) x := by
  intro d
  let c := fun n => poissonAffineCoeff M a b n i
  let g := fun (n : ℕ) (y : ℝ) => c n * y ^ n / n.factorial
  let g' : ℕ → ℝ → ℝ
    | 0 => fun _ => 0
    | n + 1 => fun y => c (n + 1) * y ^ n / n.factorial
  let r := |x| + 1
  let U : ℕ → ℝ
    | 0 => 0
    | n + 1 => (A * 3) * ((3 * r) ^ n / n.factorial)
  have hU : Summable U := by
    apply (summable_nat_add_iff 1).mp
    simpa only [U] using (Real.summable_pow_div_factorial (3 * r)).mul_left (A * 3)
  have hr : 0 < r := by dsimp [r]; positivity
  have hg (n : ℕ) (y : ℝ) : HasDerivAt (g n) (g' n y) y := by
    cases n with
    | zero => simpa [g, g', c, poissonAffineCoeff] using hasDerivAt_const y (0 : ℝ)
    | succ n =>
      have h := ((hasDerivAt_pow (n + 1) y).const_mul (c (n + 1))).div_const
        ((n + 1).factorial : ℝ)
      have hd : c (n + 1) * (↑(n + 1 : ℕ) * y ^ (n + 1 - 1)) / ↑(n + 1).factorial =
          c (n + 1) * y ^ n / n.factorial := by
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        field_simp [show (↑(n + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          show (n.factorial : ℝ) ≠ 0 by positivity]
      rw [hd] at h
      exact h
  have hbnd (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-r) r) : ‖g' n y‖ ≤ U n := by
    cases n with
    | zero => simp [g', U]
    | succ n =>
      have hy' : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have hC := poissonAffineCoeff_bound M a b hA ha hb (n + 1) i
      change |c (n + 1)| ≤ A * 3 ^ (n + 1) at hC
      change ‖c (n + 1) * y ^ n / n.factorial‖ ≤ _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial)]
      calc
        _ ≤ (A * 3 ^ (n + 1)) * r ^ n / n.factorial :=
          div_le_div_of_nonneg_right
            (mul_le_mul hC (pow_le_pow_left₀ (abs_nonneg _) hy' _) (pow_nonneg (abs_nonneg _) _)
              (by positivity)) (by positivity)
        _ = U (n + 1) := by
          simp only [U, mul_pow, pow_succ]
          ring
  have hx : x ∈ Ioo (-r) r := by
    constructor <;> dsimp [r]
    · linarith only [neg_abs_le x]
    · linarith only [le_abs_self x]
  have h0 : Summable (fun n => g n 0) :=
    (summable_poissonAffineCoeff_egf M a b hA ha hb i 0).of_norm
  have hsum : Summable (fun n => g' n x) :=
    Summable.of_norm_bounded hU fun n => hbnd n x hx
  have hd := hasDerivAt_tsum_of_isPreconnected hU isOpen_Ioo
    (convex_Ioo (-r) r).isPreconnected (fun n y _ => hg n y) hbnd
    (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩) h0 hx
  refine ⟨(summable_nat_add_iff 1).mpr hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add] at hd
  have hfun : (fun z : ℝ => ∑' n, g n z) = poissonAffineSeries M a b i := rfl
  rw [hfun] at hd
  simpa only [g', d, c, zero_add] using hd

/-- The canonical analytic generating series satisfies the affine
Poisson equation for all real parameters. -/
theorem poissonAffineSeries_equation {s : ℕ} (M : PosMarkov s)
    (a b : Fin s → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ A) (i : Fin s) (x : ℝ) :
    deriv (poissonAffineSeries M a b i) x + poissonAffineSeries M a b i x =
      a i + b i * x + ∑ j, poissonAffineSeries M a b j (M.P i j * x) := by
  let c := poissonAffineCoeff M a b
  let src := fun n : ℕ =>
    (if n = 0 then a i else if n = 1 then b i else 0) * x ^ n / n.factorial
  let w := fun n : ℕ => ∑ j, c n j * (M.P i j * x) ^ n / n.factorial
  have hsrc_zero (n : ℕ) (hn : n ∉ Finset.range 2) : src n = 0 := by
    have h2 : 2 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
    simp [src, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hsrc_summable : Summable src := summable_of_ne_finset_zero hsrc_zero
  have hsrc_sum : (∑' n, src n) = a i + b i * x := by
    rw [tsum_eq_sum (s := Finset.range 2) hsrc_zero]
    simp [src, Finset.sum_range_succ]
  have hj (j : Fin s) :
      Summable (fun n : ℕ => c n j * (M.P i j * x) ^ n / n.factorial) :=
    (summable_poissonAffineCoeff_egf M a b hA ha hb j (M.P i j * x)).of_norm
  have hw : Summable w := summable_sum fun j _ => hj j
  have hw_sum : (∑' n, w n) = ∑ j, poissonAffineSeries M a b j (M.P i j * x) :=
    Summable.tsum_finsetSum fun j _ => hj j
  have hpoint (n : ℕ) :
      c (n + 1) i * x ^ n / n.factorial + c n i * x ^ n / n.factorial = src n + w n := by
    have ht : ((∑ j, M.P i j ^ n * c n j) * x ^ n) / n.factorial = w n := by
      simp only [w, mul_pow, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [← add_div, ← add_mul]
    change (poissonAffineCoeff M a b (n + 1) i + c n i) * x ^ n / n.factorial = _
    rw [poissonAffineCoeff, sub_add_cancel, add_mul, add_div, ht]
  have hD := poissonAffineSeries_derivative M a b hA ha hb i x
  have hs : Summable (fun n : ℕ => c n i * x ^ n / n.factorial) :=
    (summable_poissonAffineCoeff_egf M a b hA ha hb i x).of_norm
  calc
    _ = (∑' n : ℕ, c (n + 1) i * x ^ n / n.factorial) +
        (∑' n : ℕ, c n i * x ^ n / n.factorial) := by rw [hD.2.deriv]; rfl
    _ = ∑' n : ℕ, (c (n + 1) i * x ^ n / n.factorial + c n i * x ^ n / n.factorial) :=
      (hD.1.tsum_add hs).symm
    _ = ∑' n, (src n + w n) := tsum_congr hpoint
    _ = _ := by rw [hsrc_summable.tsum_add hw, hsrc_sum, hw_sum]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
