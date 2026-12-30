import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Character
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



def rawPower (a x : ℝ) := (x^a-1)/(a*(a-1))

def power (a x : ℝ) :=
  if a = 0 then -log x else if a = 1 then x*log x else rawPower a x

variable {a x : ℝ}

theorem rawPower_one (a : ℝ) : rawPower a 1 = 0 := by simp [rawPower]

theorem rawPower_deriv (ha : a ≠ 0) (hx : 0 < x) :
    HasDerivAt (rawPower a) (x^(a-1)/(a-1)) x := by
  have e := ((Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inl hx.ne')).sub_const 1).div_const
    (a*(a-1))
  rw [mul_div_mul_left _ _ ha] at e
  exact e

theorem rawPower_second (ha : a ≠ 0) (hb : a ≠ 1) :
    HasDerivAt (deriv (rawPower a)) 1 1 := by
  have e := (Real.hasDerivAt_rpow_const (x := 1) (p := a-1) (Or.inl one_ne_zero)).div_const (a-1)
  rw [Real.one_rpow,mul_one,div_self (sub_ne_zero.mpr hb)] at e
  apply e.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0:ℝ)<1 from one_pos)] with x hx
  exact (rawPower_deriv ha hx).deriv

theorem rawPower_four (ha : a ≠ 0) (hb : a ≠ 1) (h : Subadd (rawPower a)) :
    Four (rawPower a) :=
  Binary.four_smooth (Subadd.binary h) (fun _ hx => (rawPower_deriv ha hx).differentiableAt)
    (rawPower_one a) (rawPower_second ha hb).differentiableAt

open Lean in
run_cmd do
  for n in #[``rawPower, ``power, ``rawPower_one, ``rawPower_deriv, ``rawPower_second, ``rawPower_four] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
