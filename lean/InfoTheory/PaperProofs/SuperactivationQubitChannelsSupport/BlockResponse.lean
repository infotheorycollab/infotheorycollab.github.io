import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockContinuity
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockIntegral
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockResolvent
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockPositive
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

/-- The same scalar base term occurs for each channel. The residual vector
depends on the spectral parameter but is independent of perturbation size. -/
structure Response (I : Type) [Fintype I] [DecidableEq I] (base : ℝ → ℝ) where
  state : ℝ → Op I
  direction : Op I
  residual : ℝ → Op I
  full : ∀ t ∈ Icc (0:ℝ) 1, IsStrictlyPos (state t)
  curve : ContinuousOn state (Icc 0 1)
  regular : ContinuousOn residual (Icc 0 1)
  solve : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, ∃ Y,
    K (state t) s Y = direction + (t:ℂ) • residual s ∧
    (Yᴴ * residual s).trace = 0 ∧ (directionᴴ * Y).trace.re = base s

variable {base : ℝ → ℝ}

def Response.value (r : Response I base) (t s : ℝ) :=
  fisher (r.state t) (r.residual s) s

theorem along {α : Type} [TopologicalSpace α] {A : Set α}
    {W D : α → Op I} {u : α → ℝ}
    (hw : ContinuousOn W A) (hd : ContinuousOn D A) (hu : ContinuousOn u A)
    (hf : ∀ z ∈ A, IsStrictlyPos (W z)) (hs : MapsTo u A (Icc 0 1)) :
    ContinuousOn (fun z => fisher (W z) (D z) (u z)) A := by
  intro z hz
  have h := continuous_fisher (hf z hz) (hs hz) (D z)
  exact h.comp_continuousWithinAt (f := fun y => ((W y,u y),D y))
    (((hw z hz).prodMk (hu z hz)).prodMk (hd z hz))

theorem Response.cont (r : Response I base) :
    ContinuousOn (Function.uncurry r.value) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
  along (r.curve.comp continuous_fst.continuousOn (fun _ hz => hz.1))
    (r.regular.comp continuous_snd.continuousOn (fun _ hz => hz.2))
    continuous_snd.continuousOn (fun z hz => r.full z.1 hz.1) (fun _ hz => hz.2)

theorem Response.identity (r : Response I base) {t s : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    fisher (r.state t) r.direction s = base s + t^2 * r.value t s := by
  obtain ⟨Y,h,hz,hb⟩ := r.solve t ht s hs
  rw [remainder (r.full t ht) hs h hz,hb]
  <;> rfl

end Block
open Lean in
run_cmd do
  for n in #[``Block.along, ``Block.Response.cont, ``Block.Response.identity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
