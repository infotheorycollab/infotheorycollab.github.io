import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.FixedRoot
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


def len (a b : ℝ) := √(a^2+b^2)

theorem len_sq (a b : ℝ) : (len a b)^2 = a^2+b^2 :=
  Real.sq_sqrt (by positivity)

theorem len_bound {a b r : ℝ} (hr : 0 ≤ r) (h : a^2 + b^2 ≤ r^2) : len a b ≤ r :=
  (Real.sqrt_le_iff.mpr ⟨hr,h⟩)

theorem len_pos (a b : ℝ) : 0 ≤ len a b := Real.sqrt_nonneg _

theorem len_add (a b c d : ℝ) :
    len (a+c) (b+d) ≤ len a b + len c d := by
  have hp := mul_nonneg (len_pos a b) (len_pos c d)
  have hs : (a*c+b*d)^2 ≤ (len a b * len c d)^2 := by
    rw [mul_pow,len_sq,len_sq]
    nlinarith only [sq_nonneg (a*d-b*c)]
  have h : a*c+b*d ≤ len a b * len c d := by
    by_contra! ha
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a*c+b*d + len a b*len c d by linarith)]
  apply len_bound (add_nonneg (len_pos _ _) (len_pos _ _))
  nlinarith only [h,len_sq a b,len_sq c d]

def Gram (f g h k : ℝ) : Prop :=
  f^2+h^2+|f*g+h*k| ≤ (0.95:ℝ)^2 ∧ g^2+k^2+|f*g+h*k| ≤ (0.95:ℝ)^2

theorem gram_bound {f g h k : ℝ} (hg : Gram f g h k) (y z : ℝ) :
    len (f*y+g*z) (h*y+k*z) ≤ 0.95 * len y z := by
  apply len_bound (mul_nonneg (by norm_num) (len_pos _ _))
  rw [mul_pow,len_sq]
  have hc : 2*(f*g+h*k)*(y*z) ≤ |f*g+h*k| * (y^2+z^2) := by
    have hm := le_abs_self ((f*g+h*k)*(y*z))
    rw [abs_mul] at hm
    have hz : 2 * |y*z| ≤ y^2+z^2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|y|-|z|),sq_abs y,sq_abs z]
    nlinarith only [hm,mul_le_mul_of_nonneg_left hz (abs_nonneg (f*g+h*k))]
  nlinarith only [hc,mul_le_mul_of_nonneg_right hg.1 (sq_nonneg y),
    mul_le_mul_of_nonneg_right hg.2 (sq_nonneg z)]

theorem forced_bound {f g h k r s u : ℝ} (hg : Gram f g h k)
    (he : r^2+s^2 ≤ 100) (hu : 0 ≤ u) (y z : ℝ) :
    len (f*y+g*z+r*u) (h*y+k*z+s*u) ≤ 0.95*len y z + 10*u := by
  apply (len_add _ _ _ _).trans
  refine add_le_add (gram_bound hg y z) (len_bound (by positivity) ?_)
  nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg u)]

open Lean in
run_cmd do
  for n in #[``len_sq, ``len_bound, ``len_pos, ``len_add, ``gram_bound, ``forced_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
