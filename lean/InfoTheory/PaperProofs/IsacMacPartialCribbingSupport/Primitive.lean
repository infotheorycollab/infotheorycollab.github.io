import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Mesh
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

def primitive (x : ℝ) := F x x / (4*x^2)

theorem primitive_initial : primitive (1/2) = starRate := by
  rw [primitive,start]
  ring

theorem primitive_final : primitive 1 = 0 := by simp [primitive,upper_edge le_rfl]

theorem primitive_continuous : ContinuousOn primitive (Icc (1/2:ℝ) 1) := by
  have hh : primitive = fun x => branch x x / (4*x^2) :=
    funext fun x => by rw [primitive,ordered le_rfl]
  rw [hh]
  unfold branch
  have hp (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) 1) : 0 < x := by linarith [hx.1]
  fun_prop (disch := intros x hx; have := hp x hx; positivity)

theorem primitive_d {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt primitive (-kernel u u) u := by
  have hid := hasDerivAt_id' u
  have hsub := hid.const_sub (1:ℝ)
  have hm := hasDerivAt_binEntropy hu.1.ne' hu.2.ne
  have hn := Real.hasDerivAt_log hu.1.ne'
  have hpos := hu.1
  have hd := ((((hsub.mul hm).sub (hid.mul hn)).sub (hid.mul hsub)).div_const (log 2)).div
    ((hid.pow 2).const_mul 4) (by change 4*u^2 ≠ 0; positivity)
  have hh : primitive = fun x => branch x x / (4*x^2) :=
    funext fun x => by rw [primitive,ordered le_rfl]
  rw [hh]
  apply hd.congr_deriv
  simp only [kernel,binary,binEntropy,log_inv,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  <;> ring

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.primitive_initial, ``Xor.primitive_final, ``Xor.primitive_continuous, ``Xor.primitive_d] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
