import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessBook

/-! Theorem 3. Leave-one-out KL estimate. Adding positive slack to the shell
density avoids divisions by small or vanishing shell likelihoods. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem klBook_regularize {f η : ℝ} (hf : 0 ≤ f) (hη : 0 < η) :
    f*log (f+η) ≤ f*log f + η := by
  rcases hf.eq_or_lt with h|h
  · rw [← h]; simpa using hη.le
  have hl := log_le_sub_one_of_pos (div_pos (add_pos h hη) h)
  rw [log_div (by positivity) h.ne'] at hl
  have ht := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at ht
  linarith only [ht]

theorem klBook_point {x y f η L t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : 0 ≤ f) (hη : 0 < η) (hL : 0 < L) (ht : 0 < t) (ht' : t ≤ 1) :
    x*log (y + x/L) ≤ x*log (f+η) + x*(y-f)/(f+η) +
      x*exp (t * (log x - log L - log η))/t := by
  rcases hx.eq_or_lt with h|hp
  · simp [← h]
  have hu := log_le_log (show 0 < y+x/L by positivity)
    (show y+x/L ≤ (y+η)*(1+x/L/η) by
      rw [mul_add,mul_one,add_mul,show η*(x/L/η) = x/L from mul_div_cancel₀ _ hη.ne']
      linarith only [hη,mul_nonneg hy (show 0 ≤ x/L/η by positivity)])
  rw [log_mul (by positivity) (by positivity)] at hu
  have hlin := log_le_sub_one_of_pos (div_pos (show 0 < y+η by positivity)
    (show 0 < f+η by positivity))
  rw [log_div (by positivity) (by positivity),
    show (y+η)/(f+η)-1 = (y-f)/(f+η) by field_simp; ring] at hlin
  have hr := Real.rpow_add_le_add_rpow (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ x/L/η by positivity) ht.le ht'
  rw [Real.one_rpow,Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos (by positivity),
    log_div (by positivity) hη.ne',log_div hp.ne' hL.ne',mul_comm _ t,
    mul_comm (log x - log L - log η) t] at hr
  have he := Real.add_one_le_exp (t*log (1+x/L/η))
  have hw : log (1+x/L/η) ≤ exp (t * (log x - log L - log η))/t :=
    (le_div_iff₀ ht).mpr (by linarith only [hr,he])
  rw [mul_div_assoc,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_left hlin hp.le,
    mul_le_mul_of_nonneg_left hw hp.le]

end
open Lean in
run_cmd do
  for decl in [``klBook_regularize,
      ``klBook_point] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
