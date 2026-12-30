import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSelectiveMoment

/-! Uniform lower bound for the no-collision probability across a partial window. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

theorem sparse_clear {m B s d a : ℕ} {x δ : ℝ} (hb : 1 < B)
    (hx : 0 ≤ x) (hd : 0 ≤ δ) (hs : 0 < s)
    (hm : (m:ℝ)/(B-1:ℝ) ≤ (x+δ)/s) (ha : a ≤ s) (hu : d ≤ a*m) :
    Real.exp (-(a*(x/s)+δ)) ≤ (1-1/(B:ℝ))^d := by
  have hb' : (1:ℝ) < B := by exact_mod_cast hb
  have hp : 0 < 1-1/(B:ℝ) :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans hb')).mpr hb')
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have ha' : (a:ℝ) ≤ s := by exact_mod_cast ha
  have hm' : (d:ℝ)/(B-1:ℝ) ≤ a*(x/s)+δ := by
    calc
      _ ≤ (a:ℝ)*m/(B-1:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hu) (by linarith)
      _ = (a:ℝ)*(m/(B-1:ℝ)) := by ring
      _ ≤ (a:ℝ)*((x+δ)/s) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        rw [add_div,mul_add]
        exact add_le_add le_rfl (by rw [← mul_div_assoc, div_le_iff₀ hs',mul_comm δ]
                                    exact mul_le_mul_of_nonneg_right ha' hd)
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) (Nat.cast_nonneg d)
  have hh : (d:ℝ)*(1-(1-1/(B:ℝ))⁻¹) = -(d:ℝ)/(B-1:ℝ) := by
    field_simp
    <;> ring
  rw [hh,neg_div] at h
  have he : (1-1/(B:ℝ))^d = Real.exp (d*Real.log (1-1/(B:ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hp]
  rw [he,Real.exp_le_exp]
  linarith only [h,hm']

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``sparse_clear
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
