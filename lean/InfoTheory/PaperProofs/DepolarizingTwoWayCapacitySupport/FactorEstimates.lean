import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Packet
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Equilibrium
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
variable {x p c : ℝ}

theorem factor_four (x : ℝ) : factor 4 x = 2*x := by unfold factor;ring
theorem factor_zero (x : ℝ) : factor 0 x = 2*(1-x) := by unfold factor;ring

theorem factor_pos (hp : 0 < p) (hu : p < 1) (hc : c ∈ Set.Icc (0:ℝ) 2) :
    0 < factor c p := by
  unfold factor
  have hl := hc.1
  have hh : 0 < 4-c := by linarith [hc.2]
  have ht : 0 < 1-p := by linarith
  positivity

theorem factor_low (hp : 0 < p) (hu : p < 1) (hc : c ∈ Set.Icc (0:ℝ) 2) :
    log (2*(1-p)) - expense c ≤ log (factor c p) := by
  have ht : 0 < 1-p := sub_pos.mpr hu
  have hh : 0 < 4-c := by linarith [hc.2]
  rw [expense_eq (by linarith [hc.2]),← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  unfold factor
  rw [div_div_eq_mul_div]
  nlinarith [mul_nonneg hc.1 hp.le]

theorem factor_comparison (hp : 0 < p) (hu : p < 1) (hx : 0 < x) (hl : x ≤ p)
    (hc : c ∈ Set.Icc (0:ℝ) 2) :
    factor c x ≤ factor c p * exp ((p-x)/(1-p)) := by
  have he : factor c x * (1-p) ≤ factor c p * (1-x) := by
    unfold factor
    nlinarith only [mul_nonneg hc.1 (sub_nonneg.mpr hl)]
  have hs := sub_pos.mpr hu
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (factor_pos hp hu hc).le)
  rw [show (p-x)/(1-p)+1 = (1-x)/(1-p) by field_simp <;> ring,← mul_div_assoc]
  exact (le_div_iff₀ hs).mpr he

theorem positive_comparison (hp : 0 < p) (x : ℝ) :
    factor 4 x ≤ factor 4 p * exp ((x-p)/p) := by
  rw [factor_four,factor_four]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  exact le_of_eq (by field_simp <;> ring)

theorem power_comparison {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u ≤ v*exp t) (k : ℕ) : u^k ≤ v^k*exp (k*t) := by
  rw [Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ hu h k

theorem exponent_sign {m r : ℕ} (hp : 0 < p) (hu : p < 1) (hx : x ≤ p)
    (hm : p*((m:ℝ)+r) ≤ m) :
    m*((x-p)/p)+r*((p-x)/(1-p)) ≤ 0 := by
  have hs := sub_pos.mpr hu
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm)]

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.factor_four, ``Carleman.factor_zero, ``Carleman.factor_pos, ``Carleman.factor_low, ``Carleman.factor_comparison, ``Carleman.positive_comparison, ``Carleman.power_comparison, ``Carleman.exponent_sign] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
