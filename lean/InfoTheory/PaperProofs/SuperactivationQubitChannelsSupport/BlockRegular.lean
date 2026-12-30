import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockTensor
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockResponse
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

theorem weight_cont {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (c : Fin d → ℝ) :
    ContinuousOn (weight a c) (Icc 0 1) := by
  unfold weight
  apply continuousOn_finsetSum
  intro i _
  have hn : Continuous (fun s : ℝ => c i * (1-s)) := by fun_prop
  have hb : Continuous (fun s : ℝ => (1-s)*a i+s) := by fun_prop
  exact hn.continuousOn.div hb.continuousOn fun s hs => by
    simpa using (interpolate_pos (ha i) zero_lt_one hs).ne'

theorem edge_cont :
    Continuous (fun z : (ℝ × ℝ) × Op I => edge d z.1.1 z.1.2 ⊗ₖ z.2) := by
  apply continuous_matrix
  rintro ⟨i,x⟩ ⟨j,y⟩
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
    simp only [kronecker_apply,edge,of_apply] <;> fun_prop

theorem regular {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (c : Fin d → ℝ) (D : Op I) :
    ContinuousOn (residual a c D) (Icc 0 1) := by
  have h := weight_cont ha c
  have hr : ContinuousOn (fun s => weight a c (1-s)) (Icc 0 1) :=
    h.comp (f := fun s : ℝ => 1-s) (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
  let f := fun s => ((weight a c s,weight a c (1-s)),D)
  have hf : ContinuousOn f (Icc 0 1) := (h.prodMk hr).prodMk continuousOn_const
  unfold residual
  exact (edge_cont (d:=d) (I:=I)).comp_continuousOn (f := f) hf

end Block
open Lean in
run_cmd do
  for n in #[``Block.weight_cont, ``Block.edge_cont, ``Block.regular] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
