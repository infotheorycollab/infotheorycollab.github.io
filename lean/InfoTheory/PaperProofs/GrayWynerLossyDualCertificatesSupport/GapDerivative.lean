import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SignChange
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Topology
namespace Binary

def mix (p x : ℝ) := p + (1-2*p)*x

def gap (e p x : ℝ) := (1-e)*binEntropy x - binEntropy (mix p x) + binEntropy p

def slope (x : ℝ) := log (1-x) - log x

theorem mix_mem {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    mix p x ∈ Ioo (0:ℝ) 1 := by
  have ha : 0 < 1-2*p := by linarith [hp.2]
  unfold mix
  exact ⟨add_pos hp.1 (mul_pos ha hx.1),by nlinarith [mul_lt_mul_of_pos_left hx.2 ha,hp.1]⟩

theorem slope_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt slope (-1/(x*(1-x))) x := by
  have hx₀ := hx.1.ne'
  have hx₁ := (sub_pos.mpr hx.2).ne'
  have hi := hasDerivAt_id' x
  convert ((hi.const_sub 1).log hx₁).sub (hi.log hx₀) using 1
  · rfl
  field_simp
  ring

theorem mix_deriv (p x : ℝ) : HasDerivAt (mix p) (1-2*p) x := by
  unfold mix; simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (1-2*p)).const_add p)

theorem gap_deriv (e : ℝ) {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (gap e p) ((1-e)*slope x - slope (mix p x)*(1-2*p)) x := by
  have hm := mix_mem hp hx
  exact (((hasDerivAt_binEntropy hx.1.ne' hx.2.ne).const_mul (1-e)).sub
    ((hasDerivAt_binEntropy hm.1.ne' hm.2.ne).comp x (mix_deriv p x))).add_const _

theorem curvature (e : ℝ) {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv^[2] (gap e p) x = (1-2*p)^2/(mix p x*(1-mix p x)) - (1-e)/(x*(1-x)) := by
  have hd := ((slope_deriv hx).const_mul (1-e)).sub
    (((slope_deriv (mix_mem hp hx)).comp x (mix_deriv p x)).mul_const (1-2*p))
  have ha := hd.congr_of_eventuallyEq (f₁ := deriv (gap e p)) (by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (gap_deriv e hp hy).deriv)
  change deriv (deriv (gap e p)) x = _
  rw [ha.deriv]
  ring

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.mix_mem, ``Binary.slope_deriv, ``Binary.mix_deriv, ``Binary.gap_deriv, ``Binary.curvature] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
