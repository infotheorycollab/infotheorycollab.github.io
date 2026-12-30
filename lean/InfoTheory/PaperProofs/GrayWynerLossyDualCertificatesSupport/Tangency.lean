import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.GapDerivative
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Topology
namespace Binary

/-- Wyner–Ziv cost and tangent test in nats. Scaling both by log 2
does not affect the zero or the signs of the test. -/
def g (p x : ℝ) := binEntropy (mix p x) - binEntropy x
def dg (p x : ℝ) := slope (mix p x)*(1-2*p) - slope x
def tangent (p x : ℝ) := (p-x)*dg p x + g p x

variable {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1)
include hp hx

theorem g_deriv : HasDerivAt (g p) (dg p x) x := by
  have hm := mix_mem hp hx
  exact ((hasDerivAt_binEntropy hm.1.ne' hm.2.ne).comp x (mix_deriv p x)).sub
    (hasDerivAt_binEntropy hx.1.ne' hx.2.ne)

theorem dg_deriv : HasDerivAt (dg p)
    (p*(1-p)/(x*(1-x)*(mix p x*(1-mix p x)))) x := by
  have hm := mix_mem hp hx
  have h₁ := hm.1.ne'
  have h₂ := (sub_pos.mpr hm.2).ne'
  have h₃ := hx.1.ne'
  have h₄ := (sub_pos.mpr hx.2).ne'
  apply HasDerivAt.congr_deriv ((((slope_deriv hm).comp x (mix_deriv p x)).mul_const
    (1-2*p)).sub (slope_deriv hx))
  field_simp
  unfold mix
  ring

theorem tangent_deriv : HasDerivAt (tangent p)
    ((p-x)*(p*(1-p)/(x*(1-x)*(mix p x*(1-mix p x))))) x := by
  apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).const_sub p).mul
    (dg_deriv hp hx)).add (g_deriv hp hx))
  ring

omit hx in
theorem tangent_cont : ContinuousOn (tangent p) (Ioc 0 p) := by
  intro y hy
  exact (tangent_deriv hp ⟨hy.1,by linarith [hp.2,hy.2]⟩).continuousAt.continuousWithinAt

omit hx in
theorem increasing : StrictMonoOn (tangent p) (Ioo 0 p) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    ((tangent_cont hp).mono Ioo_subset_Ioc_self)
  intro y hy
  have ht := interior_subset hy
  have hu : y ∈ Ioo (0:ℝ) 1 := ⟨ht.1,by linarith [ht.2,hp.2]⟩
  have hm := mix_mem hp hu
  rw [(tangent_deriv hp hu).deriv]
  exact mul_pos (sub_pos.mpr ht.2) (div_pos (mul_pos hp.1 (by linarith [hp.2]))
    (mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) (mul_pos hm.1 (sub_pos.mpr hm.2))))

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.g_deriv, ``Binary.dg_deriv, ``Binary.tangent_deriv, ``Binary.tangent_cont, ``Binary.increasing] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
