import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalLower
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryGap

/-! The uniform excess-loss coefficient in Corollary 3(ii). -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

def memoryK (r : ℝ) := 247/(12*r)+2*r^2

lemma memoryK_bound {r : ℝ} (hl : 1.0898 < r) (hu : r < 1.1448) : memoryK r < 22 := by
  have ha : 247/(12*r) ≤ 247/(12*1.0898) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  unfold memoryK
  linarith only [ha,pow_le_pow_left₀ (by linarith : 0 ≤ r) hu.le 2]

theorem memoryK_numbers :
    memoryK (lengthFactor (Real.log 2-1/2)) < 22 ∧ memoryK (lengthFactor (1/6)) < 22 := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := length_factor_decimals
  exact ⟨memoryK_bound h1 (by linarith),memoryK_bound (by linarith) h4⟩

lemma renewal_bias_budget {N : ℕ} (hn : 1 ≤ N) :
    (renewalA N)^2-1/4 ≤ 247/12/(2*N+1) := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  unfold renewalA
  field_simp
  nlinarith

lemma length_factor_opt {F : ℝ → ℝ} {J : ℝ} (hF : ProfileData F J) :
    0 < lengthFactor J ∧ profileC J = 1/(8*(lengthFactor J)^2)+lengthFactor J*J := by
  obtain ⟨ha,_,hb,hc⟩ := biasOpt_bounds J hF.lower hF.upper
  have hp : 0 < biasOpt J := by linarith
  unfold lengthFactor
  refine ⟨by positivity,?_⟩
  rw [hc]
  field_simp
  linarith only [hb]

lemma memory_cost {F : ℝ → ℝ} {J b r : ℝ} {N : ℕ}
    (hn : 1 ≤ N) (hr : 0 < r) (hb : 0 < b) (hN : b/(2*r) ≤ 2*N+1)
    (hc : profileC J = 1/(8*r^2)+r*J)
    (hJ : renewalJ F N < J+1/(2*N+1)) :
    renewalCost F N r-profileC J ≤ memoryK r/b := by
  have he := (div_le_div_of_nonneg_right (renewal_bias_budget hn)
    (by positivity : (0:ℝ) ≤ 2*r^2))
  have hu := mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add'.mpr hJ).le hr.le
  rw [renewalCost,hc]
  calc
    _ ≤ (247/(24*r^2)+r)/(2*N+1) := by
      rw [show (247/(24*r^2)+r)/(2*N+1) = (247/12/(2*N+1))/(2*r^2)+r*(1/(2*N+1))
        by field_simp; ring]
      apply le_trans _ (add_le_add he hu)
      exact le_of_eq (by field_simp <;> ring)
    _ ≤ (247/(24*r^2)+r)/(b/(2*r)) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) hN
    _ = _ := by unfold memoryK; field_simp; ring

end
run_cmd do
  for result in #[``memoryK_bound, ``memoryK_numbers, ``renewal_bias_budget, ``length_factor_opt,
      ``memory_cost] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
