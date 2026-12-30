import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockRealize
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockCompare
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockReflect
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
variable {d : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J]

theorem gain {a c : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {W D : Op I} {V E : Op J} (hw : IsState W) (hv : IsState V)
    (hp : IsStrictlyPos W) (hq : IsStrictlyPos V)
    (hd : D.IsHermitian) (he : E.IsHermitian)
    {r : ℝ} (hr : 0 < r) (h : Active a c W D r) (k : Active a c V E r)
    (hi : 0 < ∫ s in (0:ℝ)..1, weight a c s ^ 2 * (fisher W D s - fisher V E s)) :
    ∃ t ∈ Ioc (0:ℝ) 1,
      bkmMetric (shift V d) (curve a c V E (t*r)) <
      bkmMetric (shift W d) (curve a c W D (t*r)) := by
  let F := fun s => fisher W D s - fisher V E s
  have hf : ContinuousOn F (Icc (0:ℝ) 1) := by
    have h₁ : ContinuousOn (fisher W D) (Icc (0:ℝ) 1) :=
      along continuousOn_const continuousOn_const continuousOn_id (fun _ _ => hp) (fun _ hs => hs)
    have h₂ : ContinuousOn (fisher V E) (Icc (0:ℝ) 1) :=
      along continuousOn_const continuousOn_const continuousOn_id (fun _ _ => hq) (fun _ hs => hs)
    exact h₁.sub h₂
  have hu : ∀ s ∈ Icc (0:ℝ) 1, F (1-s) = F s :=
    fun s hs => congrArg₂ (· - ·) (symmetric hp hd hs) (symmetric hq he hs)
  have ht := ((weight_cont ha c).pow 2).mul hf
  have hl := reflect (g := weight a c) hu
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one]))
  apply compare (realize ha hw h) (realize ha hv k)
  have hz := mul_pos (sq_pos_of_pos hr) (mul_pos zero_lt_two hi)
  change 0 < r^2 * (2 * ∫ s in (0:ℝ)..1, weight a c s ^ 2 * F s) at hz
  rw [← hl,← intervalIntegral.integral_const_mul] at hz
  refine lt_of_lt_of_eq hz (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le zero_le_one]
  intro s hs
  dsimp only [F]
  rw [baseline ha hw hp h hs,baseline ha hv hq k hs]
  ring

end Block
open Lean in
run_cmd do
  for n in #[``Block.gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
