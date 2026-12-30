import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Damping
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockOrder
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieModel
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
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable [Nonempty I] [Nonempty J] [Nonempty L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

def MeasuredAt (N : Chan X B E) (ρ ω : Op (R × X)) :=
  Dominates (N.refEnv ω) (N.refEnv ρ - N.refEnv ω)
    (N.refOut ω) (N.refOut ρ - N.refOut ω)

def PearsonComplete (N : Chan X B E) :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] [Nonempty F],
    ∀ ρ ω : Op (F × X), IsState ρ → IsState ω → MeasuredAt N ρ ω

def SeparatelyMeasured (N : Chan Bit Bit E) :=
  ∀ ρ ω : Op (Bit × Bit), IsState ρ → IsState ω → ρ.PosDef → ω.PosDef →
    Tie.Separable ρ → Tie.Separable ω → trL ρ = trL ω → MeasuredAt N ρ ω

def Shadow (N : Chan X B E) :=
  ∃ Φ : Op B →ₗ[ℂ] Op E, (∀ G : Op B, G.IsHermitian → (Φ G).IsHermitian) ∧
    ∀ (F : Type) [Fintype F] [DecidableEq F] [Nonempty F]
      (G : Op (F × B)) (ρ : Op (F × X)), G.IsHermitian → IsState ρ →
      (extend Φ G).IsHermitian ∧
      (extend Φ G * N.refEnv ρ).trace = (G * N.refOut ρ).trace ∧
      ((extend Φ G)^2 * N.refEnv ρ).trace.re ≤ (G^2 * N.refOut ρ).trace.re

def CLN (N : Chan X B E) :=
  ∀ (F : Type) [Fintype F] [DecidableEq F] [Nonempty F]
    (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Op (F × X)),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, IsState (ρ i)) →
    holevoNat p (fun i => N.refOut (ρ i)) ≤ holevoNat p (fun i => N.refEnv (ρ i))

theorem restricted (N : Chan Bit Bit E) (h : PearsonComplete N) : SeparatelyMeasured N :=
  fun ρ ω hρ hω _ _ _ _ _ => h Bit ρ ω hρ hω

end Block
open Lean in
run_cmd do
  for n in #[``Block.MeasuredAt, ``Block.PearsonComplete, ``Block.SeparatelyMeasured, ``Block.Shadow, ``Block.CLN, ``Block.restricted] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
