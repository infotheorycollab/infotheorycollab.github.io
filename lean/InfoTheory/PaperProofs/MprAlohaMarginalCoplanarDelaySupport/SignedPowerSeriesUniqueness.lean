import Mathlib
import Lean.Util.CollectAxioms

/-! Identification of absolutely summable coefficients from real PGF values. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem power_series_summable (f : ℕ → ℝ) (hf : Summable (fun n => ‖f n‖))
    {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : Summable (fun n => f n * x^n) := by
  apply hf.of_norm_bounded
  intro n
  rw [norm_mul, Real.norm_eq_abs (x^n), abs_of_nonneg (pow_nonneg hx₀ n)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx₀ hx₁)

private theorem power_series_zero_constant (f : ℕ → ℝ) (hf : Summable (fun n => ‖f n‖))
    (hz : ∀ x ∈ Ioo (0 : ℝ) 1, (∑' n, f n * x^n) = 0) : f 0 = 0 := by
  let x := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)
  have hx (n : ℕ) : x n ∈ Ioo (0 : ℝ) 1 := by
    have hn : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by unfold x; positivity, (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr hn⟩
  have hxt : Tendsto x atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hcompose : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun n => n + 1) = x := by
      funext n
      change (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2)
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hcompose] at h
    exact h
  have hdom : ∀ᶠ n in atTop, ∀ k, ‖f k * (x n)^k‖ ≤ ‖f k‖ := by
    exact Eventually.of_forall fun n k => by
      rw [norm_mul, Real.norm_eq_abs ((x n)^k), abs_of_nonneg (pow_nonneg (hx n).1.le k)]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hx n).1.le (hx n).2.le)
  have hpt (k : ℕ) :
      Tendsto (fun n => f k * (x n)^k) atTop (𝓝 (if k = 0 then f 0 else 0)) := by
    cases k with
    | zero => simpa using (tendsto_const_nhds (x := f 0))
    | succ k =>
      simpa only [zero_pow (Nat.succ_ne_zero k), mul_zero, ite_eq_right (Nat.succ_ne_zero k)] using
        (tendsto_const_nhds (x := f (k+1))).mul (hxt.pow (k+1))
  have ht := tendsto_tsum_of_dominated_convergence hf hpt hdom
  have hz' : (fun t : ℕ => ∑' n, f n * (x t)^n) = fun _ => 0 := funext fun t => hz _ (hx t)
  rw [hz', tsum_ite_eq] at ht
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

private theorem power_series_vanishing_tail (f : ℕ → ℝ) (hf : Summable (fun n => ‖f n‖))
    (hz : ∀ x ∈ Ioo (0 : ℝ) 1, (∑' n, f n * x^n) = 0) :
    ∀ x ∈ Ioo (0 : ℝ) 1, (∑' n, f (n+1) * x^n) = 0 := by
  intro x hx
  have h₀ := power_series_zero_constant f hf hz
  have he := (power_series_summable f hf hx.1.le hx.2.le).tsum_eq_zero_add
  change (∑' n, f n * x^n) = f 0 * x^0 + ∑' n, f (n+1) * x^(n+1) at he
  simp only [h₀, zero_mul, zero_add, pow_succ, ← mul_assoc, tsum_mul_right] at he
  exact (mul_eq_zero.mp (he.symm.trans (hz x hx))).resolve_right hx.1.ne'

/-- An absolutely summable real sequence is determined by its power series
on the open unit interval. -/
theorem mpr_signed_power_series_zero (f : ℕ → ℝ) (hf : Summable (fun n => ‖f n‖))
    (hz : ∀ x ∈ Ioo (0 : ℝ) 1, (∑' n, f n * x^n) = 0) (n : ℕ) : f n = 0 := by
  have ht (m : ℕ) : ∀ x ∈ Ioo (0 : ℝ) 1, (∑' n, f (n+m) * x^n) = 0 := by
    induction m with
    | zero => simpa only [add_zero] using hz
    | succ m ih =>
      have hf' : Summable (fun n => ‖f (n+m)‖) := (summable_nat_add_iff m).mpr hf
      have he (k : ℕ) : k + 1 + m = k + (m + 1) := by omega
      simpa only [Nat.succ_eq_add_one, he] using
        power_series_vanishing_tail (fun n => f (n+m)) hf' ih
  have hf' : Summable (fun j => ‖f (j+n)‖) := (summable_nat_add_iff n).mpr hf
  simpa only [zero_add] using power_series_zero_constant (fun j => f (j+n)) hf' (ht n)

/-- A bivariate absolutely summable series is determined by its values on
the open real unit square. -/
theorem mpr_signed_bivariate_power_series_zero (f : ℕ × ℕ → ℝ) (hf : Summable (fun z => ‖f z‖))
    (hz : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      (∑' z : ℕ × ℕ, f z * (x^z.1 * y^z.2)) = 0) (q : ℕ × ℕ) : f q = 0 := by
  have hprod := (summable_prod_of_nonneg (f := fun z => ‖f z‖)
    (fun z => norm_nonneg (f z))).mp hf
  refine mpr_signed_power_series_zero (fun j => f (q.1, j)) (hprod.1 q.1) (fun y hy => ?_) q.2
  let G := fun i => ∑' j, f (i,j) * y^j
  have hg (i j : ℕ) : ‖f (i,j) * y^j‖ ≤ ‖f (i,j)‖ := by
    rw [norm_mul, Real.norm_eq_abs (y^j), abs_of_nonneg (pow_nonneg hy.1.le j)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hy.1.le hy.2.le)
  have hg₁ (i : ℕ) : Summable (fun j => ‖f (i,j) * y^j‖) :=
    (hprod.1 i).of_nonneg_of_le (fun _ => norm_nonneg _) (hg i)
  have hg₂ : Summable (fun i => ‖G i‖) := by
    refine hprod.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    exact (norm_tsum_le_tsum_norm (hg₁ i)).trans ((hg₁ i).tsum_le_tsum (hg i) (hprod.1 i))
  change G q.1 = 0
  apply mpr_signed_power_series_zero G hg₂ _ q.1
  intro x hx
  have hweighted : Summable (fun z : ℕ × ℕ => ‖f z * (x^z.1 * y^z.2)‖) := by
    refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs (x^z.1 * y^z.2),
      abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg hy.1.le _))]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact (mul_le_mul (pow_le_one₀ hx.1.le hx.2.le) (pow_le_one₀ hy.1.le hy.2.le)
      (pow_nonneg hy.1.le _) zero_le_one).trans_eq (mul_one _)
  rw [← hz x hx y hy, hweighted.of_norm.tsum_prod]
  congr 1
  funext i
  rw [show G i * x^i = ∑' j, (f (i,j) * y^j) * x^i by exact (tsum_mul_right).symm]
  apply tsum_congr
  intro j
  ring

open Lean Elab Command in
run_cmd do
  for n in [``mpr_signed_power_series_zero, ``mpr_signed_bivariate_power_series_zero] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
