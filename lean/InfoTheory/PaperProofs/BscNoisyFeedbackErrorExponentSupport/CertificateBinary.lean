import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateLog
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CouplingContraction

/-! A two-logarithm certificate bounds a Bernoulli relative entropy. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real

structure Binary where
  pos : ℚ
  neg : ℚ

def Binary.check (b : Binary) (x y : ℚ) : Bool :=
  decide (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1) &&
    logCheck (x/y) b.pos && logCheck ((1-x)/(1-y)) b.neg

def Binary.cost (b : Binary) (x : ℚ) := x*b.pos+(1-x)*b.neg

theorem Binary.bound {b : Binary} {x y : ℚ} (h : b.check x y = true) :
    bernCost x y ≤ (b.cost x : ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hx',hy,hy'⟩,ha⟩,hb⟩ := h
  have h₁ := Certificate.log_le ha
  have h₂ := Certificate.log_le hb
  have h₃ : 0 < (x:ℝ) := by exact_mod_cast hx
  have h₄ : 0 < (y:ℝ) := by exact_mod_cast hy
  have h₅ : 0 < 1-(x:ℝ) := by exact_mod_cast sub_pos.mpr hx'
  have h₆ : 0 < 1-(y:ℝ) := by exact_mod_cast sub_pos.mpr hy'
  push_cast at h₁ h₂
  rw [log_div h₃.ne' h₄.ne'] at h₁
  rw [log_div h₅.ne' h₆.ne'] at h₂
  unfold bernCost cost
  push_cast
  rw [← mul_sub,← mul_sub]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ h₃.le) (mul_le_mul_of_nonneg_left h₂ h₅.le)

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``Binary.bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Binary.bound depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
