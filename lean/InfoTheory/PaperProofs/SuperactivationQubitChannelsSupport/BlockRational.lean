import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockWeights
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockPositive
import Mathlib.Topology.Algebra.Polynomial
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Set Polynomial
namespace Block

theorem rational {d : ℕ} {p : ℝ[X]} (hd : 0 < d) (hp : p.natDegree ≤ d)
    (h1 : p.eval 1 = 0) {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1))
    (hint : 0 < ∫ s in (0:ℝ)..1, p.eval s ^ 2 * F s) :
    ∃ a c : Fin d → ℝ, (∀ i, 0 < a i) ∧
      0 < ∫ s in (0:ℝ)..1, weight a c s ^ 2 * F s := by
  let b (x : ℝ) (i : Fin d) := x*(i.val+1:ℝ)
  let g (x s : ℝ) := (p.eval s / denom (b x) s)^2 * F s
  have h0 : 0 < ∫ s in (0:ℝ)..1, g 0 s := by simpa [g,b,denom] using hint
  have hcont : ContinuousOn (Function.uncurry g) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    have hd' : Continuous (fun z : ℝ × ℝ => denom (b z.1) z.2) := by
      unfold denom b
      fun_prop
    have hn (z : ℝ × ℝ) (hz : z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
        denom (b z.1) z.2 ≠ 0 := by
      apply ne_of_gt
      apply Finset.prod_pos
      intro i _
      have := hz.1.1
      have h := sub_nonneg.mpr hz.2.2
      unfold b
      positivity
    exact (((p.continuous.comp continuous_snd).continuousOn.div hd'.continuousOn hn).pow 2).mul
      (hc.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  obtain ⟨x,hx,h⟩ := positive_step g hcont h0
  have hx' := hx.1
  have hb (i) : 0 < b x i := by unfold b; positivity
  have hi : Function.Injective (b x) := by
    intro i j he
    apply Fin.ext
    exact_mod_cast add_right_cancel (mul_left_cancel₀ hx'.ne' he)
  obtain ⟨c,hw⟩ := weights hd hp h1 hb hi
  refine ⟨fun i => 1+b x i,c,fun i => add_pos zero_lt_one (hb i),?_⟩
  refine lt_of_lt_of_eq h (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le zero_le_one]
  intro s hs
  dsimp only [g]
  rw [hw s hs.2]

end Block
open Lean in
run_cmd do
  for n in #[``Block.rational] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
