import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/-- An exponential tilt avoids integrating a tail bound. -/
lemma exp_rademacher (c : Fin k → ℝ) :
    (∑ x : Word k, Real.exp (∑ i, c i * bitSign (x i))) ≤
      (2:ℝ)^k * Real.exp ((∑ i, (c i)^2) / 2) := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun i b => Real.exp (c i * bitSign b)), sum_div, Real.exp_sum]
  calc
    _ ≤ ∏ i, 2 * Real.exp (c i ^ 2 / 2) := by
      apply prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le))
      intro i _
      rw [Fintype.sum_bool]
      simp only [bitSign, if_true, Bool.false_eq_true, if_false, mul_neg, mul_one]
      have h := Real.cosh_le_exp_half_sq (c i)
      rw [Real.cosh_eq] at h
      linarith
    _ = _ := by simp [prod_mul_distrib]

lemma exp_abs_sum (c : Fin k → ℝ) :
    (∑ x : Word k, Real.exp |∑ i, c i * bitSign (x i)|) ≤
      2 * ((2:ℝ)^k * Real.exp ((∑ i, (c i)^2) / 2)) := by
  have h := exp_rademacher (fun i => - c i)
  simp only [neg_mul, sum_neg_distrib, neg_sq] at h
  rw [two_mul]
  refine le_trans ?_ (add_le_add (exp_rademacher c) h)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rcases le_total 0 (∑ i, c i * bitSign (x i)) with hx|hx
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx]; exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma corr_sum_eq (A : Finset (Word k)) (Y : Word k → ℝ) (ha : A.Nonempty) :
    (∑ x ∈ A, Y x * (∑ i, corr A Y i * bitSign (x i))) =
      (A.card : ℝ) * ∑ i, (corr A Y i)^2 := by
  have h : (0:ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = corr A Y i * ∑ x ∈ A, bitSign (x i) * Y x := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ = _ := by unfold corr; field_simp

/-- Lemma 3(i), with 2 log 2 in place of 5. -/
theorem singletonEnergy (A : Finset (Word k)) (ha : A.Nonempty)
    (Y : Word k → ℝ) (hy : ∀ x ∈ A, |Y x| ≤ 1) :
    (∑ i, (corr A Y i)^2) ≤ 2 * divKL A + 2 * Real.log 2 := by
  let c := corr A Y
  let L : Word k → ℝ := fun x => ∑ i, c i * bitSign (x i)
  let E := ∑ i, (c i)^2
  let u := Real.log 2 + divKL A + E/2
  have hc : (0:ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  have hu : Real.exp u * A.card = 2 * ((2:ℝ)^k * Real.exp (E/2)) := by
    unfold u divKL
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2),
      Real.exp_log (by positivity)]
    field_simp
  have hs : (∑ x ∈ A, (Y x * L x - u + 1)) ≤ (A.card : ℝ) := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos u)
    rw [hu,mul_sum]
    refine le_trans ?_ (exp_abs_sum c)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun _ _ _ => (Real.exp_pos _).le))
    apply sum_le_sum
    intro x hx
    have hY : Y x * L x ≤ |L x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hy x hx)
    calc
      _ ≤ Real.exp u * Real.exp (Y x * L x - u) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (Y x * L x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hY
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  have he : (∑ x ∈ A, Y x * L x) = A.card * E := corr_sum_eq A Y ha
  rw [he] at hs
  have hle : E ≤ u := by apply le_of_mul_le_mul_left _ hc; linarith
  change E ≤ _
  unfold u at hle
  linarith

open Lean in
run_cmd do
  for nm in #[``exp_rademacher, ``exp_abs_sum, ``corr_sum_eq, ``singletonEnergy] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
