import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaPoissonArrivals
import Lean.Util.CollectAxioms

/-! Polynomial moments of the actual Poisson arrival law. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem aloha_poisson_arrival_integrable_pow (lam : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ => (n : ℝ)^k) (alohaPoissonArrivals lam).toMeasure := by
  rw [aloha_poisson_arrival_toMeasure,integrable_poissonMeasure_iff]
  let c := Real.exp (-(lam : ℝ)) * (k.factorial : ℝ)
  have hs : Summable (fun n : ℕ => c*((lam : ℝ)*Real.exp 1)^n/n.factorial) := by
    simp_rw [mul_div_assoc]
    exact (NormedSpace.expSeries_div_hasSum_exp ((lam : ℝ)*Real.exp 1)).summable.mul_left c
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
  intro n
  have hb := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) k
  have h := (div_le_iff₀ (show 0 < (k.factorial : ℝ) by exact_mod_cast Nat.factorial_pos k)).1 hb
  have hp := mul_le_mul_of_nonneg_left h
    (show 0 ≤ Real.exp (-(lam : ℝ)) * (lam : ℝ)^n / n.factorial by positivity)
  rw [Real.norm_of_nonneg (by positivity),mul_pow]
  rw [← Real.exp_nat_mul, mul_one]
  calc
    _ ≤ Real.exp (-(lam : ℝ))*(lam : ℝ)^n/n.factorial*(Real.exp n*k.factorial) := hp
    _ = _ := by dsimp only [c]; ring

private theorem poisson_weight_shift (lam : ℝ≥0) (n : ℕ) :
    (Real.exp (-(lam : ℝ))*(lam : ℝ)^(n+1)/(n+1).factorial)*((n+1 : ℕ) : ℝ) =
      (lam : ℝ)*(Real.exp (-(lam : ℝ))*(lam : ℝ)^n/n.factorial) := by
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have h : ((n : ℝ)+1) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [h,hf]

set_option maxHeartbeats 800000 in
theorem aloha_poisson_arrival_mean (lam : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂(alohaPoissonArrivals lam).toMeasure) = (lam : ℝ) := by
  rw [aloha_poisson_arrival_toMeasure,integral_poissonMeasure]
  let W := fun n : ℕ => Real.exp (-(lam : ℝ))*(lam : ℝ)^n/n.factorial
  change (∑' n, W n * (n : ℝ)) = _
  have hsw : HasSum W 1 := hasSum_one_poissonMeasure lam
  have hs := hsw.summable.mul_left (lam : ℝ)
  have hshift : Summable (fun n : ℕ => W (n+1)*((n+1 : ℕ) : ℝ)) := by
    simp_rw [show ∀ n : ℕ, W (n+1)*((n+1 : ℕ) : ℝ) = (lam : ℝ)*W n
      from poisson_weight_shift lam]
    exact hs
  rw [tsum_eq_zero_add' hshift]
  simp only [Nat.cast_zero,mul_zero,zero_add]
  simp_rw [show ∀ n : ℕ, W (n+1)*((n+1 : ℕ) : ℝ) = (lam : ℝ)*W n
    from poisson_weight_shift lam]
  rw [tsum_mul_left,hsw.tsum_eq,mul_one]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_poisson_arrival_integrable_pow, ``aloha_poisson_arrival_mean] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
