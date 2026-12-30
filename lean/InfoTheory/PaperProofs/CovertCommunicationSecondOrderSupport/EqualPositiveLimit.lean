import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveRound

/-! Converting the exact shell coefficient to n^(1/4) √(log n). -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_limit {A V H : ℝ} {w K : ℕ → ℕ} (ha : 0 < A) (hv : 0 < V)
    (hw : Tendsto w atTop atTop) (h : Tendsto (fun n => (w n:ℝ)/√n) atTop (𝓝 A))
    (hk : ∀ᶠ n : ℕ in atTop, |log (K n) - √(V*w n*log (w n))| ≤ H*√(w n)) :
    Tendsto (fun n => log (K n)/((n:ℝ)^(1/4:ℝ)*√(log n))) atTop (𝓝 (√(A*V/2))) := by
  have hg : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n => log (w n)/log n) atTop (𝓝 (1/2:ℝ)) := by
    have ht := ((h.log ha.ne').div_atTop hg).add_const (1/2:ℝ)
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [hw.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with n hw' hn
    have hn1 : (1:ℝ) < n := by exact_mod_cast hn
    have hl := log_pos hn1
    rw [log_div (by positivity) (by positivity),log_sqrt (Nat.cast_nonneg _)]
    field_simp
    <;> ring
  have ht := (((h.const_mul V).mul hl).sqrt)
  rw [show V*A*(1/2) = A*V/2 by ring] at ht
  have he := (h.sqrt.const_mul H).div_atTop (Real.tendsto_sqrt_atTop.comp hg)
  simp only [Function.comp_apply] at he
  have hlo := ht.sub he
  have hhi := ht.add he
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  suffices hh : ∀ᶠ n : ℕ in atTop,
      |log (K n)/((n:ℝ)^(1/4:ℝ)*√(log n)) - √(V*((w n:ℝ)/√n)*(log (w n)/log n))| ≤
        H*√((w n:ℝ)/√n)/√(log n) by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hh] with n hn
      linarith only [(abs_le.mp hn).1]
    filter_upwards [hh] with n hn
    linarith only [(abs_le.mp hn).2]
  filter_upwards [hk,eventually_gt_atTop 1] with n hn hp
  have hn1 : (1:ℝ) < n := by exact_mod_cast hp
  have hlog := log_pos hn1
  have hq : √(√n) = (n:ℝ)^(1/4:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hroot : √(V*((w n:ℝ)/√n)*(log (w n)/log n)) =
      √(V*w n*log (w n))/((n:ℝ)^(1/4:ℝ)*√(log n)) := by
    rw [show V*((w n:ℝ)/√n)*(log (w n)/log n) = V*w n*log (w n)/(√n*log n) by ring,
      sqrt_div' _ (by positivity),sqrt_mul (sqrt_nonneg _),hq]
  rw [hroot,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^(1/4:ℝ)*√(log n)),
    sqrt_div (Nat.cast_nonneg _),hq,← mul_div_assoc,div_div]
  exact div_le_div_of_nonneg_right hn (by positivity)

end
open Lean in
run_cmd do
  for decl in [``equalPositive_limit] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
