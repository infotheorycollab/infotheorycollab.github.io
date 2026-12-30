import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Interior
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Circle
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary

theorem arc {r t : ℝ} (hr : 0 ≤ r) (ht : |t| ≤ r) :
    ((1+6*t+9*r^2)/(1+r)^3)^4 * ((1-2*t+r^2)/(1+r)^2)^3 ≤ 1 := by
  let k := r/(1+r)
  let x := 2*(r+t)/(1+r)^2
  have hp : 0 < 1+r := by positivity
  have hn : 0 ≤ r+t := by linarith [(abs_le.mp ht).1]
  have h0 : 0 ≤ k := div_nonneg hr hp.le
  have h1 : k ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hx : 0 ≤ x := by unfold x; positivity
  have hw : x ≤ width k := by
    unfold x width k
    field_simp
    linarith [(abs_le.mp ht).2]
  convert algebraic_bound h0 h1 hx hw using 1
  unfold alg x k
  congr 2 <;> field_simp <;> ring

theorem arc_complex (z : ℂ) :
    (‖1+3*z‖^2/(1+‖z‖)^3)^4 * (‖1-z‖^2/(1+‖z‖)^2)^3 ≤ 1 := by
  have ha : ‖1+3*z‖^2 = 1+6*z.re+9*‖z‖^2 := by
    simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have hb : ‖1-z‖^2 = 1-2*z.re+‖z‖^2 := by
    simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  rw [ha,hb]
  exact arc (norm_nonneg _) (Complex.abs_re_le_norm z)

theorem interpolate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : b ≤ 1)
    (h : a^4*b^3 ≤ 1) {m s : ℕ} (ht : 3*m ≤ 2*s) :
    a^(2*m) * b^s ≤ 1 := by
  have he : (a^(2*m)*b^s)^2 = (a^4*b^3)^m * b^(2*s-3*m) := by
    rw [mul_pow,mul_pow,mul_assoc,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      ← pow_add,Nat.add_sub_of_le ht,show 2*m*2=4*m by omega,show s*2=2*s by omega]
  have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ hb h1 (n := 2*s-3*m))
    (show 0 ≤ (a^4*b^3)^m by positivity)
  rw [mul_one,← he] at h2
  nlinarith [pow_le_one₀ (show 0 ≤ a^4*b^3 by positivity) h (n := m)]

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.arc, ``Boundary.arc_complex, ``Boundary.interpolate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
