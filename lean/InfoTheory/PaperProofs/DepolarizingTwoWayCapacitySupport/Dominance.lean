import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Envelope
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary
variable {p : ℝ}

theorem closed_form (hp : 0 < p) (hu : p < 1/2) :
    globalBound p = 1 + (p*(3-2*p)*(log (p^2*(3-2*p))/log 2-2) +
      6*(1-p)^2 * (log (1-p)/log 2))/(3*(2-p)) := by
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 2-p := by linarith
  have h3 : 0 < 3-2*p := by linarith
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold globalBound curve θ
  rw [Real.log_mul (by norm_num) hp.ne',Real.log_mul (by norm_num) h1.ne',
    Real.log_div h3.ne' (by norm_num),Real.log_mul (pow_ne_zero 2 hp.ne') h3.ne',Real.log_pow]
  push_cast
  field_simp
  ring

theorem deficit (hp : 0 < p) (hu : p < 1/2) :
    (rains p-globalBound p)*log 2 =
      p^2/(3*(2-p))*log (2*p) + p*(1-p)/(2-p)*log (2*(1-p)) -
      θ p*log ((3-2*p)/2) := by
  have h2 : 0 < 2-p := by linarith
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold globalBound rains curve θ
  field_simp
  ring

theorem advantage (hp : 0 < p) (hu : p < 1/2) :
    rains p - globalBound p < p/2 ∧ p/2 < p*(log 3/log 2) := by
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 2-p := by linarith
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h3 := Real.log_pos (show 1 < (3-2*p)/2 by linarith)
  have h4 := Real.log_nonpos (show 0 ≤ 2*p by positivity) (by linarith)
  have h5 := Real.log_le_log (show 0 < 2*(1-p) by positivity) (show 2*(1-p) ≤ 2 by linarith)
  constructor
  · rw [← mul_lt_mul_iff_left₀ ht,deficit hp hu]
    have hc : p*(1-p)/(2-p) < p/2 := by field_simp; linarith
    have hd := mul_lt_mul_of_pos_right hc ht
    have he := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ p*(1-p)/(2-p))
    linarith only [hd,he,mul_pos (theta_pos hp hu) h3,
      mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ p^2/(3*(2-p))) h4]
  have h6 : 1 < log 3/log 2 := (lt_div_iff₀ ht).mpr (by
    rw [one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num))
  nlinarith

theorem hashing_gap (hp : 0 < p) (hu : p < 1/2) :
    max 0 (rains p - p*(log 3/log 2)) < globalBound p := by
  obtain ⟨h1,h2⟩ := advantage hp hu
  exact max_lt (positive hp hu) (by linarith)

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.closed_form, ``Boundary.deficit, ``Boundary.advantage, ``Boundary.hashing_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
