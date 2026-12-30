import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexInitializerMesh

/-! Rational weights for finite spatial windows, rounded down so the
healthy exponential moment remains at most one at the nominal loads. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Set Finset

noncomputable section

def meanScore (p : ℝ) (w : Bool → ℚ) : ℝ :=
  p*(w false:ℝ)+(1-p)*(w true:ℝ)

def expScore (r : ℝ) (w : Bool → ℚ) : ℝ :=
  r*Real.exp (w false:ℝ)+(1-r)*Real.exp (w true:ℝ)

theorem rational_score {p q ε : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (he : 0 < ε) :
    ∃ w : Bool → ℚ, expScore q w ≤ 1 ∧ binaryKL p q - ε ≤ meanScore p w := by
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (sub_lt_self (Real.log (p/q)) he)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (sub_lt_self (Real.log ((1-p)/(1-q))) he)
  let w (y : Bool) := if y then b else a
  refine ⟨w,?_,?_⟩
  · have hn := (Real.lt_log_iff_exp_lt (div_pos hp.1 hq.1)).mp ha'
    have hy := (Real.lt_log_iff_exp_lt (div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2))).mp hb'
    change q*Real.exp (a:ℝ)+(1-q)*Real.exp (b:ℝ) ≤ 1
    linarith only [(lt_div_iff₀ hq.1).mp hn, (lt_div_iff₀ (sub_pos.mpr hq.2)).mp hy]
  · change binaryKL p q - ε ≤ p*(a:ℝ)+(1-p)*(b:ℝ)
    unfold binaryKL
    linarith only [mul_lt_mul_of_pos_left ha hp.1, mul_lt_mul_of_pos_left hb (sub_pos.mpr hp.2)]

def load (x : ℝ) (s j : ℕ) := ((j:ℝ)+1)*(x/s)

def weightedGain (p x : ℝ) (s : ℕ) (w : ℕ → Bool → ℚ) (j : ℕ) :=
  Real.exp (load x s j-x)*meanScore p (w j)

theorem rational_initializer {p x β θ : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hx : 0 < x) (hb : 0 < β) (hi : 1-θ < β*rowInformation p x) :
    ∃ (s : ℕ) (w : ℕ → Bool → ℚ), 0 < s ∧
      (∀ j, expScore (negativeProb p (load x s j)) (w j) ≤ 1) ∧
      1-θ < β*((∑ j ∈ range s, weightedGain p x s w j)*(x/s)) := by
  obtain ⟨s,hs,hr⟩ := initializer_slack hp hx hb hi
  let U := ∑ j ∈ range s, gain p x (load x s j)
  change 1-θ < β*(U*(x/s)) at hr
  obtain ⟨ε,he,hε⟩ := exists_between (div_pos (sub_pos.mpr hr) (mul_pos hb hx))
  have ht (j) : 0 ≤ load x s j := by unfold load; positivity
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hp.1,by linarith [hp.2]⟩
  choose w hw hw' using fun j => rational_score hp' (negativeProb_mem hp (ht j)) he
  refine ⟨s,w,hs,hw,?_⟩
  have hlow (j) (hj : j ∈ range s) :
      gain p x (load x s j) - ε ≤ weightedGain p x s w j := by
    have hle : load x s j ≤ x := by
      unfold load
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_iff.mpr (mem_range.mp hj) : (j:ℝ)+1 ≤ s)
        (by positivity : 0 ≤ x/s)).trans (mul_div_cancel₀ _ (by positivity : (s:ℝ) ≠ 0)).le
    have hq := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hle)
    unfold weightedGain gain
    linarith only [mul_le_mul_of_nonneg_left (hw' j) (Real.exp_nonneg (load x s j - x)),
      mul_le_mul_of_nonneg_right hq he.le]
  have hl := sum_le_sum hlow
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hl
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ x/s)) hb.le
  rw [sub_mul, mul_right_comm (s:ℝ), mul_div_cancel₀ _ (by positivity : (s:ℝ) ≠ 0)] at h
  apply lt_of_lt_of_le _ h
  unfold U at hε
  linarith only [(lt_div_iff₀ (mul_pos hb hx)).mp hε]

end

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``rational_initializer
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
