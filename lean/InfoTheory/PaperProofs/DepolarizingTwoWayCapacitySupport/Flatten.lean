import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Quadratic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology

def sym (m : ℕ) (t z : ℝ) := ((1+t*z)^m + (1+(-t)*z)^m)/2

theorem sym_bound {t z : ℝ} (ht : |t| ≤ 1) (hz : |z| ≤ 1) (m : ℕ) :
    0 ≤ sym m t z ∧ sym m t z ≤ exp (((m:ℝ)*t*z)^2/2) ∧
    sym m t z ≤ exp m := by
  have hv : |t*z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hz
  have h1 : 0 ≤ 1+t*z := by linarith [(abs_le.mp hv).1]
  have h2 : 0 ≤ 1+-t*z := by linarith [(abs_le.mp hv).2]
  have ha := pow_le_pow_left₀ h1
    (show 1+t*z ≤ exp (t*z) by linarith [Real.add_one_le_exp (t*z)]) m
  have hb := pow_le_pow_left₀ h2
    (show 1+-t*z ≤ exp (-t*z) by linarith [Real.add_one_le_exp (-t*z)]) m
  rw [← Real.exp_nat_mul,← mul_assoc] at ha
  rw [← Real.exp_nat_mul,show (m:ℝ)*(-t*z) = -(m*t*z) by ring] at hb
  unfold sym
  refine ⟨by positivity,?_,?_⟩
  · apply le_trans _ (Real.cosh_le_exp_half_sq _)
    rw [Real.cosh_eq]
    linarith
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (Nat.cast_nonneg (α := ℝ) m)
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 (Nat.cast_nonneg (α := ℝ) m)
  exact (show ((1+t*z)^m + (1+ -t*z)^m)/2 ≤ exp m from by
    linarith [ha.trans (Real.exp_le_exp.mpr (by linarith : (m:ℝ)*t*z ≤ m)),
      hb.trans (Real.exp_le_exp.mpr (by linarith : -((m:ℝ)*t*z) ≤ m))])

theorem sym_expansion (m : ℕ) (t q : ℝ) :
    Expansion (fun x => sym m t (x-q)) q 1 0 ((m:ℝ)*(m-1)*t^2/2) := by
  have ha := (Expansion.affine q 1 t).power one_ne_zero m
  have hb := (Expansion.affine q 1 (-t)).power one_ne_zero m
  have hc := (ha.plus hb).scale (1/2)
  unfold sym
  convert hc using 1 <;> first | (funext x; ring) | (simp <;> ring)

theorem penalty (q : ℝ) : Expansion (fun x => 1-(x-q)^2) q 1 0 (-1) :=
  ⟨fun _ => -1,continuousAt_const,rfl,fun x => by ring⟩

def flatBlock (f : ℝ → ℝ) (q t : ℝ) (a r m : ℕ) (x : ℝ) :=
  f x^a * (1-(x-q)^2)^r * sym m t (x-q)

theorem flat_expansion {f : ℝ → ℝ} {q s : ℝ} (hf : Expansion f q 1 0 (-s))
    (t : ℝ) (a r m : ℕ) :
    Expansion (flatBlock f q t a r m) q 1 0
      (-(a*s+r)+(m:ℝ)*(m-1)*t^2/2) := by
  have ha := hf.power one_ne_zero a
  have hb := (penalty q).power one_ne_zero r
  have hc := (ha.times hb).times (sym_expansion m t q)
  convert hc using 1 <;> first | rfl | (simp <;> ring)

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.sym_bound, ``PPT.sym_expansion, ``PPT.penalty, ``PPT.flat_expansion] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
