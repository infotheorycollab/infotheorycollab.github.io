import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EmpiricalAverage
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
variable {n D L R b : ℕ} {q w δ s T a : ℝ}
noncomputable section

def slack (T : ℝ) := 100 + 4*(T+1)^2 + 2*(T+1)

theorem rankPrice_bound (hq : q ∈ Interior) (ha : 0 < a) (hw : 0 < w)
    (P : ProbDist (Word n))
    (hD : (D:ℝ) ≤ 2*w/a) (hd : (D:ℝ) ≤ a^2*(n*q))
    (hr : rawVariation hq P D ≤ a^2*(n*q))
    (hg : disagreement hq P ≤ a^2*(n*q))
    (hf : (n:ℝ)*q ≤ 2*b*R) :
    2*rankPrice hq P D ≤ 72*a*(b*R*w) := by
  have hq' := hq.1
  have h₁ : rankPrice hq P D ≤ D*(9*(a^2*(n*q))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hD (by positivity))
  have h₃ : 2*w/a*(9*(a^2*(n*q))) = 18*w*a*(n*q) := by field_simp <;> ring
  rw [h₃] at h₂
  linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ 18*w*a by positivity)]

theorem penalty_bound (hq : q ∈ Interior) (ha : 0 < a) (hw : 1 ≤ w)
    (hD : w/a ≤ D) (hn : (n:ℝ)*q*(1-q) ≤ ((T+1)*w)^2) :
    penalty n D q ((√δ+a)*w) (a*w) ≤ (√δ + (7 + 4*(T+1)^2)*a)*w := by
  have hp : 0 < w := by linarith
  have hD' : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD
  have h₁ : (n:ℝ)*q*(1-q)+1 ≤ ((T+1)^2+1)*w^2 := by
    rw [mul_pow] at hn
    nlinarith
  have h₂ : 4*((n:ℝ)*q*(1-q)+1)/D ≤ 4*((T+1)^2+1)*a*w := by
    rw [div_le_iff₀ hD']
    have hh := (div_le_iff₀ ha).mp hD
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*((T+1)^2+1)*w by positivity)]
  unfold penalty
  linarith

theorem budget_bound (hq : q ∈ Interior) (ha : 0 < a) (hw : 1 ≤ w)
    (hT : 2 ≤ T) (ht : (b:ℝ)*δ = T) (hs : 0 < s) (hδ : 0 < δ) (hR : 0 < R)
    (P : ProbDist (Word n))
    (hD : (D:ℝ) ≤ 2*w/a) (hd : (D:ℝ) ≤ a^2*(n*q))
    (hr : rawVariation hq P D ≤ a^2*(n*q))
    (hg : disagreement hq P ≤ a^2*(n*q))
    (hf : (n:ℝ)*q ≤ 2*b*R) (hD' : w/a ≤ D) (hl : (L:ℝ) ≤ a*R)
    (hn : (n:ℝ)*q*(1-q) ≤ ((T+1)*w)^2) :
    (4*δ/(w*s*R))*(2*rankPrice hq P D +
      feeTotal n b R D L q ((√δ+a)*w) (a*w) ((T+1)*w))/2 ≤
      2*T/s*(√δ + slack T*a) := by
  have hp : 0 < w := by linarith
  have hT' : 0 < T := by linarith
  have h₁ := rankPrice_bound hq ha hp P hD hd hr hg hf
  have h₂ := mul_le_mul_of_nonneg_left (penalty_bound (δ := δ) hq ha hw hD' hn)
    (show 0 ≤ (b:ℝ)*R by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (b:ℝ)*2*((T+1)*w) by positivity)
  have h₄ : 2*rankPrice hq P D + feeTotal n b R D L q ((√δ+a)*w) (a*w) ((T+1)*w) ≤
      b*R*w*(√δ + slack T*a) := by
    unfold feeTotal slack
    linarith [show 0 ≤ a*(b*R*w) by positivity]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₄
    (by positivity : 0 ≤ 4*δ/(w*s*R))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [← ht]
  field_simp <;> ring

end

run_cmd do
  for result in #[``rankPrice_bound, ``penalty_bound, ``budget_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
