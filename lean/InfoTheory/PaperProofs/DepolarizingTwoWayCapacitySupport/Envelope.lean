import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.FixedRoot
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary

def θ (p : ℝ) := p*(3-2*p)/(3*(2-p))
def curve (x t : ℝ) :=
  2*t*log (2*x) + (1-3*t)*log (2*(1-x)) + t*log ((3-2*x)/2)
def globalBound (p : ℝ) := curve p (θ p)/log 2
def rains (p : ℝ) := (p*log (2*p)+(1-p)*log (2*(1-p)))/log 2

variable {p x : ℝ}

theorem theta_pos (hp : 0 < p) (hu : p < 1/2) : 0 < θ p := by
  have h3 : 0 < 3-2*p := by linarith
  have h2 : 0 < 2-p := by linarith
  unfold θ
  positivity

theorem theta_lt (hp : 0 < p) (hu : p < 1/2) : θ p < 2/9 := by
  have h2 : 0 < 2-p := by linarith
  unfold θ
  field_simp
  nlinarith [mul_pos (show 0 < 1-2*p by linarith) (show 0 < 4-3*p by linarith)]

theorem stationary (x : ℝ) (hp : 0 < p) (hu : p < 1/2) :
    2*θ p * ((2*x)/(2*p)-1) +
      (1-3*θ p) * ((2*(1-x))/(2*(1-p))-1) +
      θ p * (((3-2*x)/2)/((3-2*p)/2)-1) = 0 := by
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 2-p := by linarith
  have h3 : 0 < 3-2*p := by linarith
  unfold θ
  field_simp
  ring

private theorem log_support {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log a - log b ≤ a/b - 1 := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_sub_one_of_pos (div_pos ha hb)

/-- Supporting-line proof avoiding differentiation of the optimizing weight. -/
theorem peak (hp : 0 < p) (hu : p < 1/2) (hx : 0 < x) (hx' : x < 1) (hne : x ≠ p) :
    curve x (θ p) < curve p (θ p) := by
  have ht := theta_pos hp hu
  have h1 : 0 < 1-3*θ p := by linarith [theta_lt hp hu]
  have ha : log (2*x) - log (2*p) < (2*x)/(2*p) - 1 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    exact Real.log_lt_sub_one_of_pos (by positivity) (by
      rw [ne_eq,div_eq_one_iff_eq (by positivity)]
      exact fun he => hne (by linarith))
  have hb := log_support (show 0 < 2*(1-x) by linarith) (show 0 < 2*(1-p) by linarith)
  have hc := log_support (show 0 < (3-2*x)/2 by linarith) (show 0 < (3-2*p)/2 by linarith)
  unfold curve
  linarith only [stationary x hp hu,mul_lt_mul_of_pos_left ha (by positivity : 0 < 2*θ p),
    mul_le_mul_of_nonneg_left hb h1.le,mul_le_mul_of_nonneg_left hc ht.le]

theorem positive (hp : 0 < p) (hu : p < 1/2) : 0 < globalBound p := by
  have h := peak hp hu (by norm_num : (0:ℝ) < 1/2) (by norm_num) hu.ne'
  have h0 : curve (1/2) (θ p) = 0 := by norm_num [curve]
  rw [h0] at h
  exact div_pos h (Real.log_pos (by norm_num))

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.theta_pos, ``Boundary.theta_lt, ``Boundary.stationary, ``Boundary.peak, ``Boundary.positive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
