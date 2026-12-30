import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockKernel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]

open MeasureTheory intervalIntegral

theorem scalar_int {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    IntervalIntegrable (fun s => z / ((1-s)*x+s*y)) volume (0:ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hc : Continuous (fun s : ℝ => (1-s)*x+s*y) := by fun_prop
  exact continuousOn_const.div hc.continuousOn fun _ hs => (interpolate_pos hx hy hs).ne'

theorem scalar_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    (∫ s in (0:ℝ)..1, z / ((1-s)*x+s*y)) = z / logMean x y := by
  by_cases h : y = x
  · subst y
    simp_rw [show ∀ s : ℝ, (1-s)*x+s*x = x by intro s;ring]
    simp [logMean_self]
  have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => z * Real.log ((1-t)*x+t*y) / (y-x))
        (z / ((1-s)*x+s*y)) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hv := interpolate_pos hx hy hs
    have hi := hasDerivAt_id' s
    have hr := (((((hi.const_sub 1).mul_const x).add (hi.mul_const y)).log hv.ne').const_mul z).div_const (y-x)
    apply hr.congr_deriv
    simp only [Pi.add_apply]
    have hn := sub_ne_zero.mpr h
    field_simp
    <;> ring
  rw [integral_eq_sub_of_hasDerivAt hd (scalar_int hx hy z),logMean_symm,
    logMean,if_neg h,div_div_eq_mul_div]
  simp only [sub_self,zero_mul,one_mul,zero_add,sub_zero,add_zero]
  ring

end Block
open Lean in
run_cmd do
  for n in #[``Block.scalar_int, ``Block.scalar_log] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
