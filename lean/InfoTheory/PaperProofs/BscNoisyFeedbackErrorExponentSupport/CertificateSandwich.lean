import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WeakConverse
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateAccuracy

/-! Table III at forward crossover 1/10, with the analytical expressions
and both operational zero-rate limits. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real
noncomputable section

def sandwich (q r L U : ℝ) : Prop :=
  r = 1-2*q ∧ L ≤ rivalLimit (bscB (1/10)) (ksGain ((1-2*(1/10))*r)) ∧
  (∀ upper, L ≤ zeroExponent upper (1/10) q ∧ zeroExponent upper (1/10) q ≤ U) ∧
  couplingUpper (1/10) q (1/2) ≤ U

def closedColumn (q r V : ℝ) : Prop :=
  upperZeroRate (1/10) q ≤ bscB (1/10)/2 + weakExcess (1-2*(1/10)) r ∧
    bscB (1/10)/2 + weakExcess (1-2*(1/10)) r ≤ V

theorem sandwich_of_log {q r L U : ℝ} {u s : ℚ} (hq : 0 < q ∧ q < 1/2)
    (hr : r = 1-2*q) (hu : (u:ℝ) = (1-2*(1/10))*r)
    (hs : 0 < (s:ℝ)) (hl : logCheck ((1-u)/(1+u)) (-s) = true)
    (hL : L ≤ (510825623/10^9)/2 + 1/(1/((u:ℝ)^2/(4*(1+2*(u:ℝ)/(s:ℝ)))) +
      7024816/10^6/(510825623/10^9))) (hU : couplingUpper (1/10) q (1/2) ≤ U) :
    sandwich q r L U := by
  have h₀ : 0 < (u:ℝ) ∧ (u:ℝ) < 1 := by rw [hu,hr]; constructor <;> linarith [hq.1,hq.2]
  have h₁ := Certificate.log_le hl
  push_cast at h₁
  have h₂ := proxy_lower h₀ hs h₁
  have h₃ : 0 < (u:ℝ) := h₀.1
  have h₄ := hL.trans (lower_rival (by norm_num) (by positivity) base_bounds.1 h₂ angular_upper)
  rw [hu] at h₄
  refine ⟨hr,h₄,fun upper => ?_,hU⟩
  rw [hr] at h₄
  have h := zero_pair upper (by norm_num : 0 < (1:ℝ)/10 ∧ (1:ℝ)/10 < 1/2) hq
  exact ⟨h₄.trans h.1,h.2.trans hU⟩

theorem closed_of_rounding {q r V : ℝ} (hq : 3/8 ≤ q ∧ q < 1/2)
    (hr : r = 1-2*q)
    (hV : (510825625/10^9)/2 + weakExcess (1-2*(1/10)) r ≤ V) :
    closedColumn q r V := by
  refine ⟨?_,(add_le_add_left (div_le_div_of_nonneg_right base_bounds.2 (by norm_num : (0:ℝ) ≤ 2)) _).trans hV⟩
  rw [hr]
  exact (explicit_weak_converse (by norm_num : 0 < (1:ℝ)/10 ∧ (1:ℝ)/10 < 1/2) hq zero_lt_one).2

end
open Lean Elab Command in
run_cmd do
  for result in #[``sandwich_of_log,``closed_of_rounding] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
