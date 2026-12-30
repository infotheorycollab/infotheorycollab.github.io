import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ExactIdentityClosure
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Lean.Util.CollectAxioms

/-! Arrival atom formulas and a common moment bound for means at most one. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def geometricSuccess (lam : ℝ≥0) : unitInterval :=
  ⟨(1+(lam : ℝ))⁻¹, inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith only [lam.2])⟩

/-- The geometric arrival law on nonnegative integers,
parameterized by its mean. -/
def alohaGeometricArrivals (lam : ℝ≥0) : PMF ℕ :=
  (geometricMeasure (geometricSuccess lam)).toPMF

private theorem geometric_success_ne_zero (lam : ℝ≥0) : geometricSuccess lam ≠ 0 := by
  intro h
  have he : (1+(lam : ℝ))⁻¹ = 0 := congrArg Subtype.val h
  exact inv_ne_zero (by positivity : (1+(lam : ℝ)) ≠ 0) he

private theorem one_sub_geometric_success (lam : ℝ≥0) :
    1 - (geometricSuccess lam : ℝ) = (lam : ℝ)/(1+(lam : ℝ)) := by
  have h : 1+(lam : ℝ) ≠ 0 := by positivity
  change 1 - (1+(lam : ℝ))⁻¹ = _
  field_simp [h]
  ring

theorem aloha_geometric_arrival_atom (lam : ℝ≥0) (n : ℕ) :
    (alohaGeometricArrivals lam n).toReal =
      (1+(lam : ℝ))⁻¹ * ((lam : ℝ)/(1+(lam : ℝ)))^n := by
  change (geometricMeasure (geometricSuccess lam)).real {n} = _
  rw [geometricMeasure_real_singleton (geometric_success_ne_zero lam), one_sub_geometric_success]
  exact mul_comm _ _

theorem aloha_geometric_arrival_mean (lam : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂(alohaGeometricArrivals lam).toMeasure) = (lam : ℝ) := by
  rw [alohaGeometricArrivals, Measure.toPMF_toMeasure,
    integral_geometricMeasure (geometric_success_ne_zero lam)]
  let r : ℝ := (lam : ℝ)/(1+(lam : ℝ))
  have hpos : 0 < 1+(lam : ℝ) := by positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one hpos).2 (by linarith)
  have hr : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  simp only [one_sub_geometric_success, smul_eq_mul]
  change (∑' n : ℕ, (r^n * (1+(lam : ℝ))⁻¹)*(n : ℝ)) = (lam : ℝ)
  calc
    _ = (1+(lam : ℝ))⁻¹ * ∑' n : ℕ, (n : ℝ)*r^n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun _ => by ring
    _ = _ := by
      rw [tsum_coe_mul_geometric_of_norm_lt_one hr]
      dsimp only [r]
      have hden : 1 - (lam : ℝ)/(1+(lam : ℝ)) ≠ 0 := sub_ne_zero.mpr hr1.ne'
      field_simp [hpos.ne', hden]
      ring

theorem aloha_geometric_atoms_tendsto {ι : Type*} {F : Filter ι} (lam : ι → ℝ≥0) (lam₀ : ℝ≥0)
    (h : Tendsto (fun i => (lam i : ℝ)) F (𝓝 (lam₀ : ℝ))) (n : ℕ) :
    Tendsto (fun i => (alohaGeometricArrivals (lam i) n).toReal) F
      (𝓝 (alohaGeometricArrivals lam₀ n).toReal) := by
  simp only [aloha_geometric_arrival_atom]
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).add h
  have hne : 1+(lam₀ : ℝ) ≠ 0 := by positivity
  exact (hs.inv₀ hne).mul ((h.div hs hne).pow n)

theorem aloha_bernoulli_arrival_atom (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ) :
    (alohaBernoulliArrivals lam h0 h1 n).toReal =
      if n = 0 then 1-lam else if n = 1 then lam else 0 := by
  rw [alohaBernoulliArrivals, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hn : n = 0
  · have hn1 : n ≠ 1 := by omega
    simp only [Bool.toNat, Bool.cond_true, Bool.cond_false, ite_eq_right hn1, ite_eq_left hn, zero_add]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr h1)
  · by_cases hn1 : n = 1
    · simp only [Bool.toNat, Bool.cond_true, Bool.cond_false, ite_eq_left hn1, ite_eq_right hn, add_zero]
      exact ENNReal.toReal_ofReal h0
    · simp [Bool.toNat,hn,hn1]

theorem aloha_bernoulli_atoms_tendsto {ι : Type*} {F : Filter ι} (lam : ι → unitInterval)
    (lam₀ : unitInterval) (h : Tendsto (fun i => (lam i : ℝ)) F (𝓝 (lam₀ : ℝ))) (n : ℕ) :
    Tendsto (fun i => (alohaBernoulliArrivals (lam i) (lam i).2.1 (lam i).2.2 n).toReal) F
      (𝓝 (alohaBernoulliArrivals lam₀ lam₀.2.1 lam₀.2.2 n).toReal) := by
  simp only [aloha_bernoulli_arrival_atom]
  split_ifs <;> first
  | exact (tendsto_const_nhds (x := (1 : ℝ))).sub h
  | exact h
  | exact tendsto_const_nhds

/-- The common moment bound obtained by summing a geometric envelope. -/
def alohaArrivalMomentEnvelope (k : ℕ) : ℝ :=
  ∑' n : ℕ, 2*((n : ℝ)^k*(1/2 : ℝ)^n)

theorem aloha_arrival_moments_of_envelope (A : PMF ℕ)
    (ha : ∀ n, (A n).toReal ≤ 2*(1/2 : ℝ)^n) (k : ℕ) :
    Integrable (fun n : ℕ => (n : ℝ)^k) A.toMeasure ∧
      (∫ n : ℕ, (n : ℝ)^k ∂A.toMeasure) ≤ alohaArrivalMomentEnvelope k := by
  let b (n : ℕ) := 2*((n : ℝ)^k*(1/2 : ℝ)^n)
  have hb₀ (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  have hs : Summable b :=
    (summable_pow_mul_geometric_of_norm_lt_one k (r := (1/2 : ℝ)) (by norm_num)).mul_left 2
  have hf : 0 ≤ᵐ[A.toMeasure] (fun n : ℕ => (n : ℝ)^k) :=
    ae_of_all _ fun n => pow_nonneg (Nat.cast_nonneg _) _
  have hbd : (∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ)^k) ∂A.toMeasure) ≤
      ENNReal.ofReal (alohaArrivalMomentEnvelope k) := by
    rw [lintegral_countable', alohaArrivalMomentEnvelope, ENNReal.ofReal_tsum_of_nonneg hb₀ hs]
    apply tsum_le_tsum
    intro n
    change ENNReal.ofReal ((n : ℝ)^k) * A.toMeasure {n} ≤ ENNReal.ofReal (b n)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← ENNReal.ofReal_toReal (A.apply_ne_top n), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (ha n) (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) k)
    dsimp [b]
    nlinarith only [hh]
  have hI : Integrable (fun n : ℕ => (n : ℝ)^k) A.toMeasure :=
    ⟨Measurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hf).2 (hbd.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hb₀)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hI hf]
  exact hbd

theorem aloha_bernoulli_atom_envelope (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ) :
    (alohaBernoulliArrivals lam h0 h1 n).toReal ≤ 2*(1/2 : ℝ)^n := by
  rw [aloha_bernoulli_arrival_atom]
  by_cases hn : n = 0
  · subst n
    norm_num
    linarith only [h0]
  · by_cases hn1 : n = 1
    · subst n
      norm_num
      exact h1
    · simp only [ite_eq_right hn, ite_eq_right hn1]
      positivity

theorem aloha_geometric_atom_envelope (lam : ℝ≥0) (h1 : (lam : ℝ) ≤ 1) (n : ℕ) :
    (alohaGeometricArrivals lam n).toReal ≤ 2*(1/2 : ℝ)^n := by
  rw [aloha_geometric_arrival_atom]
  have hn : (lam : ℝ)/(1+(lam : ℝ)) ≤ (1/2 : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < 1+(lam : ℝ))]
    linarith only [h1]
  have hinv : (1+(lam : ℝ))⁻¹ ≤ 2 := by
    have hp : (1+(lam : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [lam.2])
    linarith only [hp]
  exact mul_le_mul hinv (pow_le_pow_left₀ (by positivity) hn n) (by positivity) (by positivity)

theorem aloha_poisson_atom_value_envelope (lam : ℝ≥0) (h1 : (lam : ℝ) ≤ 1) (n : ℕ) :
    Real.exp (-(lam : ℝ)) * (lam : ℝ)^n / n.factorial ≤ 2*(1/2 : ℝ)^n := by
  have hfac : (2 : ℝ)^n ≤ 2*(n.factorial : ℝ) := by
    cases n with
    | zero => norm_num
    | succ n =>
      have haux : (2 : ℕ)^n ≤ (n+1).factorial := by
        simpa only [Nat.factorial_one,one_mul,Nat.add_comm 1 n] using
          (@Nat.factorial_mul_pow_le_factorial 1 n)
      have hr : (2 : ℝ)^n ≤ ((n+1).factorial : ℝ) := by exact_mod_cast haux
      rw [pow_succ]
      change (2 : ℝ)^n * 2 ≤ 2*((n+1).factorial : ℝ)
      linarith only [hr]
  have hfpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn : Real.exp (-(lam : ℝ)) * (lam : ℝ)^n ≤ 1 := calc
    _ ≤ 1 * (lam : ℝ)^n :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr lam.2)) (by positivity)
    _ ≤ 1 := by simpa using pow_le_one₀ (show 0 ≤ (lam : ℝ) from lam.2) h1
  calc
    _ ≤ 1/(n.factorial : ℝ) := div_le_div_of_nonneg_right hn hfpos.le
    _ ≤ 2/(2 : ℝ)^n := (div_le_div_iff₀ hfpos (by positivity)).2 (by simpa using hfac)
    _ = _ := by simp [div_eq_mul_inv, inv_pow]

open Lean Elab Command in
run_cmd do
  for n in [``alohaGeometricArrivals, ``aloha_geometric_arrival_atom, ``aloha_geometric_arrival_mean,
      ``aloha_geometric_atoms_tendsto, ``aloha_bernoulli_arrival_atom, ``aloha_bernoulli_atoms_tendsto,
      ``alohaArrivalMomentEnvelope, ``aloha_arrival_moments_of_envelope, ``aloha_bernoulli_atom_envelope,
      ``aloha_geometric_atom_envelope, ``aloha_poisson_atom_value_envelope] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
