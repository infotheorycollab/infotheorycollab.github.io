import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateLog
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.StrictStraight

/-! Rational upper brackets for the two cube roots give a lower bracket
for the noiseless three-message exponent. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real

def floorCheck (p a b L : ℚ) : Bool :=
  decide (0 < p ∧ p < 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ p*(1-p)^2 ≤ a^3 ∧ p^2*(1-p) ≤ b^3)
    && logCheck (a+b) (-L)

theorem cube_bound {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a)
    (h : x*y^2 ≤ a^3) :
    x^((1:ℝ)/3)*y^((2:ℝ)/3) ≤ a := by
  apply (pow_le_pow_iff_left₀ (by positivity) ha (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow,← Real.rpow_natCast (x^((1:ℝ)/3)),← Real.rpow_mul hx.le,
    ← Real.rpow_natCast (y^((2:ℝ)/3)),← Real.rpow_mul hy.le]
  norm_num
  exact h

theorem floor_bound {p a b L : ℚ} (h : floorCheck p a b L = true) :
    (L:ℝ) ≤ noiselessThree p := by
  simp only [floorCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hp',ha,hb,hu,hv⟩,hl⟩ := h
  have h₁ : 0 < (p:ℝ) := by exact_mod_cast hp
  have h₂ : 0 < 1-(p:ℝ) := by exact_mod_cast sub_pos.mpr hp'
  have h₃ := cube_bound h₁ h₂ (Rat.cast_nonneg.mpr ha) (by exact_mod_cast hu)
  have h₄ := cube_bound h₂ h₁ (Rat.cast_nonneg.mpr hb) (by rw [mul_comm]; exact_mod_cast hv)
  rw [mul_comm] at h₄
  have h₅ := Certificate.log_le hl
  push_cast at h₅
  rw [noiselessThree,← neg_le_neg_iff,neg_neg]
  exact (Real.log_le_log (by positivity) (add_le_add h₃ h₄)).trans h₅

open Lean Elab Command in
run_cmd do
  for result in #[``cube_bound,``floor_bound] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
