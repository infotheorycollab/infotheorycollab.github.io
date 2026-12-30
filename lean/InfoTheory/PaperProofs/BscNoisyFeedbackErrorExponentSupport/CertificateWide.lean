import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateBinary

/-! A second rational range reduction covers the very small probabilities
in the earlier thresholds of Table IV. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real

structure Wide where
  root : ℚ
  value : ℚ

def Wide.check (c : Wide) (x : ℚ) : Bool :=
  decide (0 < x ∧ x ≤ c.root^64) && logCheck c.root (c.value/64)

theorem Wide.bound {x : ℚ} {c : Wide} (h : c.check x = true) :
    log (x:ℝ) ≤ c.value := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hx,hr⟩,hl⟩ := h
  have hi := Certificate.log_le hl
  push_cast at hi
  apply (log_le_log (by exact_mod_cast hx)
    (show (x:ℝ) ≤ (c.root:ℝ)^64 by exact_mod_cast hr)).trans
  rw [log_pow]
  norm_num
  linarith

structure TwoLogs where
  pos : Wide
  neg : Wide

namespace TwoLogs

def cost (w : TwoLogs) (x : ℚ) := x*w.pos.value+(1-x)*w.neg.value

def check (w : TwoLogs) (x a b : ℚ) : Bool :=
  decide (0 < x ∧ x < 1) && w.pos.check a && w.neg.check b

theorem bound {w : TwoLogs} {x a b : ℚ} (h : w.check x a b = true) :
    (x:ℝ)*log a+(1-(x:ℝ))*log b ≤ (w.cost x:ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hx'⟩,h₁⟩,h₂⟩ := h
  unfold cost
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (Wide.bound h₁) (Rat.cast_nonneg.mpr hx.le))
    (mul_le_mul_of_nonneg_left (Wide.bound h₂) (by exact_mod_cast (sub_nonneg.mpr hx'.le)))

theorem entropy_lo {w : TwoLogs} {x : ℚ} (h : w.check x x (1-x) = true) :
    -(w.cost x:ℝ) ≤ binEntropy x := by
  have h₀ := bound h
  push_cast at h₀
  simp only [binEntropy,log_inv]
  linarith only [h₀]

theorem entropy_hi {w : TwoLogs} {x : ℚ} (h : w.check x x⁻¹ (1-x)⁻¹ = true) :
    binEntropy x ≤ (w.cost x:ℝ) := by
  have h₀ := bound h
  push_cast at h₀
  exact h₀

theorem kl_hi {w : TwoLogs} {x y : ℚ} (hy : 0 < y ∧ y < 1)
    (h : w.check x (x/y) ((1-x)/(1-y)) = true) : bernCost x y ≤ (w.cost x:ℝ) := by
  have h₀ := bound h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ : 0 < (x:ℝ) := by exact_mod_cast h.1.1.1
  have h₂ : 0 < (y:ℝ) := by exact_mod_cast hy.1
  have h₃ : 0 < 1-(x:ℝ) := by exact_mod_cast sub_pos.mpr h.1.1.2
  have h₄ : 0 < 1-(y:ℝ) := by exact_mod_cast sub_pos.mpr hy.2
  push_cast at h₀
  rw [log_div h₁.ne' h₂.ne',log_div h₃.ne' h₄.ne'] at h₀
  rw [bernCost,← mul_sub,← mul_sub]
  exact h₀

end TwoLogs
open Lean Elab Command in
run_cmd do
  for result in #[``Wide.bound,``TwoLogs.bound,``TwoLogs.entropy_lo,
      ``TwoLogs.entropy_hi,``TwoLogs.kl_hi] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
