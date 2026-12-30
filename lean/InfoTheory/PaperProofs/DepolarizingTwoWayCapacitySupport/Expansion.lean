import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Envelope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary
variable {u x : ℝ}

def quad (x : ℝ) := -x-x^2/2

theorem cubic (hu : 0 < u) (hh : u ≤ 1/4) (hx : |x| ≤ 2*u) :
    |log (1-x)-quad x| ≤ 16*u^3 := by
  have h : |x| < 1 := by linarith
  have he := Real.abs_log_sub_add_sum_range_le h 2
  norm_num [Finset.sum_range_succ] at he
  rw [show log (1-x)-quad x = x+x^2/2+log (1-x) by unfold quad; ring]
  refine he.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [pow_le_pow_left₀ (abs_nonneg x) hx 3,
    mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-|x| by linarith) (by positivity : 0 ≤ u^3)]

theorem average {a b c f g h M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : a+b+c = 1) (hf : |f| ≤ M) (hg : |g| ≤ M) (hh : |h| ≤ M) :
    |a*f+b*g+c*h| ≤ M := by
  rw [abs_le] at hf hg hh ⊢
  constructor <;> linarith only [congrArg (fun x => x*M) he,
    mul_le_mul_of_nonneg_left hf.1 ha,mul_le_mul_of_nonneg_left hg.1 hb,
    mul_le_mul_of_nonneg_left hh.1 hc,mul_le_mul_of_nonneg_left hf.2 ha,
    mul_le_mul_of_nonneg_left hg.2 hb,mul_le_mul_of_nonneg_left hh.2 hc]

def poly (u t : ℝ) :=
  2*t * quad (2*u) + (1-3*t)*quad (-2*u) + t*quad (-u)

theorem poly_error (hu : 0 < u) (hh : u ≤ 1/4) :
    |poly u (θ (1/2-u)) - 5/3*u^2| ≤ 2*u^3 := by
  have hp : 0 < 2-(1/2-u) := by linarith
  have hq : 0 < 9/2+3*u := by linarith
  have he : poly u (θ (1/2-u)) - 5/3*u^2 = (11/2-3*u)*u^3/(9/2+3*u) := by
    unfold poly θ quad
    rw [show 3*(2-(1/2-u)) = 9/2+3*u by ring]
    field_simp
    ring
  have hn : 0 < 11/2 - 3*u := by linarith
  rw [he,abs_of_pos (by positivity),div_le_iff₀ hq]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show 11/2-3*u ≤ 2*(9/2+3*u) by linarith) (by positivity : 0 ≤ u^3)]

theorem curve_error (hu : 0 < u) (hh : u ≤ 1/4) :
    |curve (1/2-u) (θ (1/2-u)) - poly u (θ (1/2-u))| ≤ 16*u^3 := by
  let t := θ (1/2-u)
  have ht : 0 < t := theta_pos (by linarith) (by linarith)
  have hl : t < 2/9 := theta_lt (by linarith) (by linarith)
  have ha := cubic hu hh (show |2*u| ≤ 2*u by rw [abs_of_pos (by positivity)])
  have hb := cubic hu hh (show |-2*u| ≤ 2*u by rw [neg_mul,abs_neg,abs_of_pos (by positivity)])
  have hc := cubic hu hh (show |-u| ≤ 2*u by rw [abs_neg,abs_of_pos hu]; linarith)
  have he := average (show 0 ≤ 2*t by positivity) (show 0 ≤ 1-3*t by linarith) ht.le
    (by ring) ha hb hc
  unfold curve poly
  rw [show 2*(1/2-u) = 1-2*u by ring,show 2*(1-(1/2-u)) = 1-(-2*u) by ring,
    show (3-(1-2*u))/2 = 1-(-u) by ring]
  unfold t at he
  convert he using 2
  ring

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.cubic, ``Boundary.average, ``Boundary.poly_error, ``Boundary.curve_error] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
