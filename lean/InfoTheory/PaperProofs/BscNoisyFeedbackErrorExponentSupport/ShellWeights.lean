import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WordOverlap
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m : ℕ}

def wordWeight (u : Word m) := ∑ t, if u t then (1:ℝ) else 0
def shell (d lo hi : ℝ) (u : Word m) :=
  m*(d-lo) ≤ wordWeight u ∧ wordWeight u ≤ m*(d+hi)
def rowProduct (a b : ℝ) (u : Word m) := ∏ t, if u t then b else a
def shellFactor (m : ℕ) (d hi : ℝ) :=
  exp (-(m:ℝ)*(log 2 - binEntropy d - hi*log ((1-d)/d)))

theorem row_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : Word m) :
    0 < rowProduct a b u := Finset.prod_pos fun _ _ => by split <;> assumption

theorem row_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : Word m) :
    log (rowProduct a b u) = (m:ℝ)*log a + wordWeight u*log (b/a) := by
  unfold rowProduct wordWeight
  rw [log_prod (by intro t _; split <;> positivity),Finset.sum_mul,log_div hb.ne' ha.ne']
  rw [show (m:ℝ)*log a = ∑ _t : Fin m, log a by simp,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  cases u t <;> simp

theorem shell_uniform_bound {d lo hi : ℝ} (hd : 0 < d ∧ d < 1/2)
    {u : Word m} (hu : shell d lo hi u) :
    ((2:ℝ)^m)⁻¹ ≤ shellFactor m d hi * rowProduct (1-d) d u := by
  have h := hd.1
  have h' : 0 < 1-d := by linarith [hd.2]
  have hl : 0 ≤ log (1-d)-log d := sub_nonneg.mpr (log_le_log h (by linarith [hd.2]))
  have hh := mul_le_mul_of_nonneg_right hu.2 hl
  have hp : 0 < shellFactor m d hi := exp_pos _
  rw [← log_le_log_iff (by positivity) (mul_pos hp (row_pos h' h u)),log_inv,log_pow,log_mul
    hp.ne' (row_pos h' h u).ne',row_log h' h]
  unfold shellFactor binEntropy
  rw [log_exp,log_div h'.ne' h.ne',log_div h.ne' h'.ne']
  simp only [log_inv]
  linarith only [hh]

theorem shell_row_bound {d lo hi a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : Word m} (hu : shell d lo hi u) :
    rowProduct a b u ≤ exp (-(m:ℝ)*(-(1-d)*log a-d*log b-max lo hi*|log (b/a)|)) := by
  have hw : |wordWeight u - m*d| ≤ (m:ℝ)*max lo hi := by
    have hm : 0 ≤ (m:ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith only [hu.1,mul_le_mul_of_nonneg_left (le_max_left lo hi) hm],
      by linarith only [hu.2,mul_le_mul_of_nonneg_left (le_max_right lo hi) hm]⟩
  have ht := (le_abs_self ((wordWeight u-m*d)*log (b/a))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hw (abs_nonneg _)))
  rw [← log_le_log_iff (row_pos ha hb u) (exp_pos _),log_exp,row_log ha hb]
  rw [log_div hb.ne' ha.ne'] at ht ⊢
  linarith only [ht]

end
open Lean Elab Command in
run_cmd do
  for result in #[``shell_uniform_bound,``shell_row_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
