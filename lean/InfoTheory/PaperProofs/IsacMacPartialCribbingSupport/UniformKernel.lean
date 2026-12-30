import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Primitive
import Mathlib.Topology.UniformSpace.HeineCantor
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

def box := Icc (1/2:ℝ) 1 ×ˢ Icc (1/2:ℝ) 1

theorem uniform_kernel :
    UniformContinuousOn (fun z : ℝ × ℝ => kernel z.1 z.2) box := by
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  apply hk.uniformContinuousOn_of_continuous
  have h (z : ℝ × ℝ) (hz : z ∈ box) : 0 < z.1 ∧ 0 < z.2 := by
    constructor <;> linarith [hz.1.1,hz.2.1]
  have h₁ : Continuous (fun z : ℝ × ℝ => binary z.1) := by unfold binary; fun_prop
  have h₂ : Continuous (fun z : ℝ × ℝ => binary z.2) := by unfold binary; fun_prop
  have h₃ : Continuous (fun z : ℝ × ℝ => 4*z.1^2*z.2) := by fun_prop
  have h₄ : Continuous (fun z : ℝ × ℝ => 4*z.2^2*z.1) := by fun_prop
  exact (h₁.continuousOn.div h₃.continuousOn (fun z hz => by
    obtain ⟨hp,hq⟩ := h z hz; positivity)).add
    (h₂.continuousOn.div h₄.continuousOn (fun z hz => by
      obtain ⟨hp,hq⟩ := h z hz; positivity))

theorem local_error {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, 1/2 ≤ x → x < y → y ≤ 1 → y-x < δ →
      |contribution x y - (primitive x-primitive y)| ≤ (y-x)*ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp uniform_kernel ε he
  refine ⟨δ,hδ,?_⟩
  intro x y hx hxy hy hg
  obtain ⟨c,hc,hm⟩ := exists_hasDerivAt_eq_slope primitive (fun x => -kernel x x) hxy
    (primitive_continuous.mono (Icc_subset_Icc hx hy))
    (fun x h => primitive_d ⟨by linarith [h.1],h.2.trans_le hy⟩)
  have hs : (x,y) ∈ box := ⟨⟨hx,hxy.le.trans hy⟩,⟨hx.trans hxy.le,hy⟩⟩
  have hc' : c ∈ Icc (1/2:ℝ) 1 := ⟨hx.trans hc.1.le,hc.2.le.trans hy⟩
  have ht := hu (x,y) hs (c,c) ⟨hc',hc'⟩ (by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [hc.1,hc.2])
  rw [Real.dist_eq] at ht
  have hp := sub_pos.mpr hxy
  rw [eq_div_iff hp.ne'] at hm
  rw [contribution,show (y-x)*kernel x y - (primitive x-primitive y) =
    (y-x)*(kernel x y-kernel c c) by linarith only [hm],abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ht.le hp.le

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.uniform_kernel, ``Xor.local_error] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
