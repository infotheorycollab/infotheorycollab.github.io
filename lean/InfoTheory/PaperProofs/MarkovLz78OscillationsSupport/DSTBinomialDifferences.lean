import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PoissonAffineCoefficients

/-! Forward differences of binomial sampling connect the finite-count
recurrences to the canonical Poisson coefficients. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Average of `f` at the number of successes in `n` independent
Bernoulli trials, accumulated by one trial at a time. -/
def binomialSampleMean (p : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 =>
    (1 - p) * binomialSampleMean p f n + p * binomialSampleMean p (fun k => f (k + 1)) n
termination_by n => n

private theorem binomialSampleMean_zero (p : ℝ) (f : ℕ → ℝ) :
    binomialSampleMean p f 0 = f 0 := by
  rw [binomialSampleMean]

private theorem binomialSampleMean_succ (p : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    binomialSampleMean p f (n + 1) =
      (1 - p) * binomialSampleMean p f n + p * binomialSampleMean p (fun k => f (k + 1)) n := by
  rw [binomialSampleMean]

/-- Forward difference on sequences. -/
def stackDifference (f : ℕ → ℝ) : ℕ → ℝ := fun k => f (k + 1) - f k

private theorem binomialSampleMean_sub (p : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    binomialSampleMean p (fun k => f k - g k) n =
      binomialSampleMean p f n - binomialSampleMean p g n := by
  induction n generalizing f g with
  | zero => simp only [binomialSampleMean_zero]
  | succ n ih =>
    simp only [binomialSampleMean_succ]
    rw [ih f g, ih (fun k => f (k + 1)) (fun k => g (k + 1))]
    ring

private theorem stackDifference_binomialSampleMean (p : ℝ) (f : ℕ → ℝ) :
    stackDifference (binomialSampleMean p f) = fun n => p * binomialSampleMean p (stackDifference f) n := by
  funext n
  change binomialSampleMean p f (n + 1) - binomialSampleMean p f n =
    p * binomialSampleMean p (fun k => f (k + 1) - f k) n
  rw [binomialSampleMean_succ, binomialSampleMean_sub]
  ring

private theorem stackDifference_mul (p : ℝ) (f : ℕ → ℝ) :
    stackDifference (fun n => p * f n) = fun n => p * stackDifference f n := by
  funext n
  simp only [stackDifference]
  ring

private theorem stackDifference_sum {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ) :
    stackDifference (fun n => ∑ j, f j n) = fun n => ∑ j, stackDifference (f j) n := by
  funext n
  simp only [stackDifference, Finset.sum_sub_distrib]

private theorem stackDifference_add (f g : ℕ → ℝ) :
    stackDifference (fun n => f n + g n) = fun n => stackDifference f n + stackDifference g n := by
  funext n
  simp only [stackDifference]
  ring

private theorem stackDifference_sub (f g : ℕ → ℝ) :
    stackDifference (fun n => f n - g n) = fun n => stackDifference f n - stackDifference g n := by
  funext n
  simp only [stackDifference]
  ring

private theorem iterate_stackDifference_mul (p : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    stackDifference^[n] (fun k => p * f k) = fun k => p * (stackDifference^[n] f) k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, stackDifference_mul]
    rfl

private theorem iterate_stackDifference_add (f g : ℕ → ℝ) (n : ℕ) :
    stackDifference^[n] (fun k => f k + g k) =
      fun k => (stackDifference^[n] f) k + (stackDifference^[n] g) k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, stackDifference_add]
    rfl

private theorem iterate_stackDifference_sub (f g : ℕ → ℝ) (n : ℕ) :
    stackDifference^[n] (fun k => f k - g k) =
      fun k => (stackDifference^[n] f) k - (stackDifference^[n] g) k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, stackDifference_sub]
    rfl

private theorem iterate_stackDifference_sum {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ) (n : ℕ) :
    stackDifference^[n] (fun k => ∑ j, f j k) =
      fun k => ∑ j, (stackDifference^[n] (f j)) k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, stackDifference_sum]
    rfl

private theorem iterate_stackDifference_binomialSampleMean (p : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    stackDifference^[n] (binomialSampleMean p f) =
      fun k => p ^ n * binomialSampleMean p (stackDifference^[n] f) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, stackDifference_mul,
      stackDifference_binomialSampleMean, pow_succ]
    funext k
    rw [mul_assoc]
    rfl

private theorem iterate_stackDifference_affine_zero (a b : ℝ) (n : ℕ) :
    (stackDifference^[n] (fun k => a + b * (k : ℝ))) 0 =
      if n = 0 then a else if n = 1 then b else 0 := by
  have hDiff : stackDifference (fun k => a + b * (k : ℝ)) = fun _ => b := by
    funext k
    simp only [stackDifference, Nat.cast_add, Nat.cast_one]
    ring
  have hConst (c : ℝ) : stackDifference (fun _ => c) = fun _ => 0 := by
    funext k
    exact sub_self c
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply, hDiff]
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply, hConst]
      have hZero : (stackDifference^[n] (fun _ => 0)) = fun _ => 0 :=
        Function.iterate_fixed (hConst 0) n
      simp [hZero]

/-- The finite count recursion of a stack component identifies all
Poissonized Taylor coefficients by binomial thinning and forward difference.
For depth the affine root term is `1 + n`; for a mark coordinate it is its
one-step transition probability. -/
theorem dst_poissonAffineCoeff_of_countRecurrence {s : ℕ} (M : PosMarkov s) (a b : Fin s → ℝ)
    (mean : Fin s → ℕ → ℝ) (hZero : ∀ i, mean i 0 = 0)
    (hRec : ∀ i n, mean i (n + 1) = a i + b i * (n : ℝ) +
      ∑ j, binomialSampleMean (M.P i j) (mean j) n) (n : ℕ) (i : Fin s) :
    (stackDifference^[n] (mean i)) 0 = poissonAffineCoeff M a b n i := by
  induction n generalizing i with
  | zero => exact hZero i
  | succ n ih =>
    have hFun : stackDifference (mean i) = fun k : ℕ =>
        (a i + b i * (k : ℝ) + ∑ j, binomialSampleMean (M.P i j) (mean j) k) - mean i k := by
      funext k
      rw [stackDifference, hRec]
    rw [Function.iterate_succ_apply, hFun, iterate_stackDifference_sub,
      iterate_stackDifference_add, iterate_stackDifference_sum]
    simp_rw [iterate_stackDifference_binomialSampleMean, binomialSampleMean_zero, ih,
      iterate_stackDifference_affine_zero, poissonAffineCoeff]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
