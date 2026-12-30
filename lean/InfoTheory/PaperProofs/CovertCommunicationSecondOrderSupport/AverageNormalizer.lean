import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageDV
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The null exponential normalization in the average-error KL converse. -/
open InfoTheory InfoTheory.Bridge Finset Real Filter
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section

theorem average_exp_second (b : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (exp (b / √n) - 1 - b / √n))
      atTop (𝓝 (b^2/2)) := by
  have ht : Tendsto (fun n : ℕ => b / √n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl : Tendsto (fun n : ℕ => |b / √n| * b^2) atTop (𝓝 0) := by
    simpa using ht.abs.mul_const (b^2)
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds hε),
    ht.abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))] with n hn hnε hsmall
  let t := b / √n
  have he : (n : ℝ) * t^2 = b^2 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have h : |exp t - (1 + t + t^2/2)| ≤ |t|^3 := by
    have h' := Real.exp_bound (x := t) (le_of_lt hsmall) (n := 3) (by decide)
    norm_num [sum_range_succ, Nat.factorial] at h'
    nlinarith [abs_nonneg (exp t - (1 + t + t^2/2)), pow_nonneg (abs_nonneg t) 3]
  rw [Real.dist_eq]
  change |(n : ℝ) * (exp t - 1 - t) - b^2/2| < ε
  calc
    _ = |(n : ℝ) * (exp t - (1 + t + t^2/2))| := by congr 1; linarith
    _ ≤ (n : ℝ) * |t|^3 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = |t| * b^2 := by rw [pow_succ, sq_abs, ← mul_assoc, he, mul_comm]
    _ < ε := hnε

variable {Z : Type*} [Fintype Z]

theorem average_mgf_limit (P : ProbDist Z) (b : Z → ℝ)
    (hb : finiteMean P b = 0) :
    Tendsto (fun n : ℕ => (finiteMean P (fun z => exp (b z / √n)))^n)
      atTop (𝓝 (exp (finiteMean P (fun z => (b z)^2/2)))) := by
  have ht := tendsto_finsetSum univ (fun z (_ : z ∈ univ) =>
    (average_exp_second (b z)).const_mul (P.pmf z))
  have he (n : ℕ) :
      (∑ z, P.pmf z * ((n : ℝ) * (exp (b z / √n) - 1 - b z / √n))) =
      (n : ℝ) * (finiteMean P (fun z => exp (b z / √n)) - 1) := by
    unfold finiteMean at hb ⊢
    simp only [mul_left_comm (P.pmf _) (n : ℝ), ← mul_sum]
    congr 1
    simp only [mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib, ← sum_div, hb,
      P.sum_one, zero_div, sub_zero]
  have hh : Tendsto (fun n : ℕ => (n : ℝ) * (finiteMean P (fun z => exp (b z / √n)) - 1))
      atTop (𝓝 (finiteMean P (fun z => (b z)^2/2))) := ht.congr (fun n => he n)
  simpa only [show ∀ x : ℝ, 1 + (x - 1) = x by intro x; ring] using Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => finiteMean P (fun z => exp (b z / √n)) - 1) hh

theorem average_normalizer_limit (W : DMC Bool Z)
    (h₀ : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false)) (μ a : ℝ) :
    Tendsto (fun n => averageNormalizer W n μ a) atTop (𝓝 1) := by
  let P := dmcRow W false
  let Q := dmcRow W true
  let χ := chiSqDivergence Q P
  let u (x : Z) := Q.pmf x / P.pmf x - 1
  let b (x : Z) := a * u x / √χ
  have hp (z : Z) : 0 < P.pmf z := h₀ z
  have hv : (∑ x, P.pmf x * (u x)^2) = χ := by
    unfold χ chiSqDivergence
    refine sum_congr rfl fun x _ => ?_
    rw [ite_eq_right (not_le.mpr (hp x))]
    dsimp [u]
    field_simp [(hp x).ne']
  have hu : (∑ x, P.pmf x * u x) = 0 := by
    have he (x : Z) : P.pmf x * u x = Q.pmf x - P.pmf x := by
      dsimp [u]
      field_simp [(hp x).ne']
    simp_rw [he, sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
  change 0 < χ at hχ
  have hb : finiteMean P b = 0 := by
    simp only [finiteMean, b, ← mul_div_assoc, mul_left_comm (P.pmf _) a, ← sum_div,
      ← mul_sum, hu, mul_zero, zero_div]
  have hs : finiteMean P (fun z => (b z)^2/2) = a^2/2 := by
    simp only [finiteMean, b, div_pow, mul_pow, Real.sq_sqrt hχ.le, ← mul_div_assoc,
      mul_left_comm (P.pmf _) (a^2), ← sum_div, ← mul_sum, hv, mul_div_cancel_right₀ _ hχ.ne']
  have ht := average_mgf_limit P b hb
  rw [hs] at ht
  have he (n : ℕ) (z : Z) : a * averageIncrement W n z = b z / √n := by
    unfold averageIncrement b u χ Q P
    rw [Real.sqrt_mul (by positivity)]
    simp only [dmcRow, div_eq_mul_inv, mul_inv_rev]
    ring
  unfold averageNormalizer
  simp_rw [he]
  have h := (ht.const_mul (μ * exp (-(a^2/2)))).const_add (1-μ)
  rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, sub_add_cancel] at h
  exact h

end
open Lean in
run_cmd do
  for decl in #[``average_exp_second, ``average_mgf_limit, ``average_normalizer_limit] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
