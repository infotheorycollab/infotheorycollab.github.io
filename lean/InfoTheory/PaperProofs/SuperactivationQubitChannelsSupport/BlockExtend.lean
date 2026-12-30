import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockPrepare
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockGain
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

def Respects (M : FaithfulChannelMap I J)
    (N : FaithfulChannelMap (Slot d × I) (Slot d × J)) :=
  ∀ B : Op (Slot d), ∀ A : Op I, N.toFun (B ⊗ₖ A) = B ⊗ₖ M.toFun A

variable {M : FaithfulChannelMap I J}
variable {N : FaithfulChannelMap (Slot d × I) (Slot d × J)}

theorem map_curve (h : Respects M N)
    (a c : Fin d → ℝ) (W D : Op I) (t : ℝ) :
    N.toFun (curve a c W D t) = curve a c (M.toFun W) (M.toFun D) t := by
  rw [curve,N.map_add,N.map_smul,h _ _,h _ _,curve]

theorem map_active (h : Respects M N) {a c : Fin d → ℝ} {W D : Op I}
    {r : ℝ} (hu : Active a c W D r) : Active a c (M.toFun W) (M.toFun D) r := by
  intro t ht
  rw [← map_curve h]
  exact N.map_strictlyPos (hu t ht)

theorem map_state (M : FaithfulChannelMap I J) {W : Op I} (hw : IsState W) :
    IsState (M.toFun W) := ⟨M.map_posSemidef hw.1,(M.map_trace W).trans hw.2⟩

def metric (M : FaithfulChannelMap I J) (W D : Op I) (s : ℝ) :=
  fisher (M.toFun W) (M.toFun D) s

theorem metric_cont (M : FaithfulChannelMap I J) {W : Op I} (hw : IsStrictlyPos W)
    (D : Op I) : ContinuousOn (metric M W D) (Icc 0 1) :=
  along continuousOn_const continuousOn_const continuousOn_id
    (fun _ _ => M.map_strictlyPos hw) (fun _ h => h)

end Block
open Lean in
run_cmd do
  for n in #[``Block.map_curve, ``Block.map_active, ``Block.map_state, ``Block.metric_cont] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
