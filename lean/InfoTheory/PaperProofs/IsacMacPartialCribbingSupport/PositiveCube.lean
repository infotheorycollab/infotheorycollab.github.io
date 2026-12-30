import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FirstDerivative
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Filter
open scoped Topology

def ramp (a m x : ℝ) := a * max (x-m) 0 ^ 3
def speed (a m x : ℝ) := 3*a * max (x-m) 0 ^ 2

theorem positive_power (a m x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => a * max (t-m) 0 ^ (n+2))
      (((n:ℝ)+2)*a * max (x-m) 0 ^ (n+1)) x := by
  have h₁ : HasDerivAt (fun t => a*(t-m)^(n+2)) (((n:ℝ)+2)*a*(x-m)^(n+1)) x := by
    apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).sub_const m).pow (n+2)).const_mul a)
    push_cast
    ring
  have h₂ := hasDerivAt_const x (0:ℝ)
  rcases lt_trichotomy x m with hx|hx|hx
  · rw [max_eq_right (sub_nonpos.mpr hx.le),zero_pow (by omega),mul_zero]
    apply h₂.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with t ht
    simp [max_eq_right (sub_nonpos.mpr ht.le)]
  · subst x
    rw [sub_self,max_self,zero_pow (by omega),mul_zero]
    rw [sub_self,zero_pow (by omega),mul_zero] at h₁
    apply glue h₂ h₁
    · intro t ht
      simp [max_eq_right (sub_nonpos.mpr ht)]
    intro t ht
    rw [max_eq_left (sub_nonneg.mpr ht)]
  rw [max_eq_left (sub_nonneg.mpr hx.le)]
  apply h₁.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with t ht
  rw [max_eq_left (sub_nonneg.mpr ht.le)]

theorem ramp_d (a m x : ℝ) : HasDerivAt (ramp a m) (speed a m x) x := by
  unfold ramp
  simpa [ramp,speed,show (1:ℝ)+2 = 3 by norm_num]  using positive_power a m x 1

theorem speed_d (a m x : ℝ) :
    HasDerivAt (speed a m) (6*a*max (x-m) 0) x := by
  have h := positive_power (3*a) m x 0
  unfold speed
  simpa [speed,show (2:ℝ)*(3*a) = 6*a by ring] using h

open Lean in
run_cmd do
  for n in #[``positive_power, ``ramp_d, ``speed_d] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
