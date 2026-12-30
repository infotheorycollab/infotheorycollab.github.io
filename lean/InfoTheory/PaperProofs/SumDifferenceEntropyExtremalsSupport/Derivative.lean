import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Envelope
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

def envelope (G : Type) [AddCommGroup G] (x : ℝ) :=
  if h : x ∈ Set.Ioc (0:ℝ) 1 then sSup (spectrum G ⟨x,h.1.le,h.2⟩) else 1

theorem right_derivative (D : Diffuse) {f : ℤ →+ G} (hf : Function.Injective f)
    (he : cmax G = cmax ℤ) (hc : 1053568631/1000000000 ≤ cmax ℤ) :
    Tendsto (fun x => (envelope G x - envelope G 0)/x) (𝓝[>] 0) (𝓝 (K ℤ)) := by
  have h₁ : Tendsto (fun x : ℝ => 1-x*K ℤ) (𝓝[>] 0) (𝓝 (1-0*K ℤ)) :=
    tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.mul_const (K ℤ)))
  simp only [zero_mul,sub_zero] at h₁
  have h₂ : Tendsto (fun x : ℝ => K ℤ / (1-x*K ℤ)) (𝓝[>] 0) (𝓝 (K ℤ / 1)) :=
    tendsto_const_nhds.div h₁ one_ne_zero
  rw [div_one] at h₂
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 87/1000))] with x hx hu
  change 0 < x at hx
  change x < 87/1000 at hu
  have hk : x < 1 := by linarith
  have h : x ∈ Set.Ioc (0:ℝ) 1 := ⟨hx,hk.le⟩
  have hp : 0 < 1-x*K ℤ :=
    sub_pos.mpr ((mul_le_of_le_one_right hx.le K_bounds.2.le).trans_lt hk)
  have hz : envelope G 0 = 1 := by simp [envelope]
  rw [hz,envelope,dif_pos h,(envelope_exact D hf he hc ⟨x,h.1.le,h.2⟩ hx hu.le).1]
  change K ℤ / (1-x*K ℤ) = (1/(1-x*K ℤ)-1)/x
  rw [eq_div_iff hx.ne',div_mul_eq_mul_div]
  apply mul_right_cancel₀ hp.ne'
  rw [div_mul_cancel₀ _ hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']
  ring

open Lean in
run_cmd do
  for n in #[``envelope, ``right_derivative] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
