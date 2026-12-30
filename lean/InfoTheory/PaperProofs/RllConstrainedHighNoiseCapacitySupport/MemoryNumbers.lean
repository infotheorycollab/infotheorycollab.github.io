import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalLower
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortConstants
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitLocal

/-! Corollary 3(i). A single quartic majorant at 1/65 suffices
for both strict comparisons. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

lemma renewal_32_estimate {F : ℝ → ℝ} {J : ℝ} (hF : ProfileData F J) (hc : Continuous F)
    (hf : ∀ x, 0 ≤ x → x ≤ 1/2 → F x ≤ x^2/2+x^4) :
    renewalCost F 32 1 ≤ 9/50+65/64*J+((1/65:ℝ)^2/2+(1/65:ℝ)^4)/5 := by
  let δ : ℝ := 1/65
  have hd : 0 < δ := by unfold δ; norm_num
  have ht : (∫ u in (0:ℝ)..1, F (δ*u^2)) ≤ (δ^2/2+δ^4)/5 := by
    calc
      _ ≤ ∫ u in (0:ℝ)..1, (δ^2/2+δ^4)*u^4 := by
        have h1 : Continuous (fun u : ℝ => δ*u^2) := by fun_prop
        have h2 : Continuous (fun u : ℝ => (δ^2/2+δ^4)*u^4) := by fun_prop
        refine intervalIntegral.integral_mono_on zero_le_one ((hc.comp h1).intervalIntegrable _ _)
          (h2.intervalIntegrable _ _) ?_
        intro u hu
        have ha : δ*u^2 ≤ δ := mul_le_of_le_one_right hd.le (pow_le_one₀ hu.1 hu.2)
        apply (hf _ (by positivity) (ha.trans (by unfold δ; norm_num))).trans
        rw [add_mul,mul_pow,mul_pow,← pow_mul,← pow_mul]
        exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hu.1 hu.2 (show 4 ≤ 2*4 by decide)) (by positivity))
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_pow]
        norm_num
  have hi : (∫ u in δ..1, F u) ≤ J := by
    rw [← hF.area,← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ 1)]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hd.le fun u _ => hF.nonneg u)
  rw [renewalCost,renewal_split hc 32 (δ := δ) (by unfold δ; norm_num) (by unfold δ; norm_num)]
  unfold δ at ht hi ⊢
  norm_num [renewalA]
  linarith only [hi,ht]

theorem renewal_32_numbers :
    renewalCost deficit 32 1 < 0.3762 ∧ 0.3762 < profileC erasureArea ∧
    renewalCost (fun u => u^2/2) 32 1 < 0.3493 ∧ 0.3493 < profileC (1/4) := by
  have ha := renewal_32_estimate profile_bec (by unfold deficit; fun_prop)
    (fun _ => deficit_quartic)
  have hb := renewal_32_estimate profile_bsc (by fun_prop)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  exact ⟨by linarith only [ha,Real.log_two_lt_d9],by linarith only [short_constants.1],
    by linarith only [hb],by linarith only [short_constants.2.2.1]⟩

end
run_cmd do
  for result in #[``renewal_32_estimate, ``renewal_32_numbers] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
