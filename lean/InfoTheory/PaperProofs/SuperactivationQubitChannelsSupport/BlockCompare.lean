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

open MeasureTheory intervalIntegral
variable {J : Type} [Fintype J] [DecidableEq J]
variable {base : ℝ → ℝ}

theorem fisher_int {W : Op I} (hw : IsStrictlyPos W) (D : Op I) :
    IntervalIntegrable (fisher W D) volume (0:ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact along continuousOn_const continuousOn_const continuousOn_id
    (fun _ _ => hw) (fun _ h => h)

theorem compare (a : Response I base) (b : Response J base)
    (h : 0 < ∫ s in (0:ℝ)..1, a.value 0 s - b.value 0 s) :
    ∃ t ∈ Ioc (0:ℝ) 1,
      bkmMetric b.direction (b.state t) < bkmMetric a.direction (a.state t) := by
  obtain ⟨t,ht,hp⟩ := positive_step (fun t s => a.value t s - b.value t s)
    (a.cont.sub b.cont) h
  have hu : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  refine ⟨t,ht,sub_pos.mp ?_⟩
  rw [← bkm (a.full t hu),← bkm (b.full t hu),
    ← integral_sub (fisher_int (a.full t hu) _) (fisher_int (b.full t hu) _)]
  have hv := mul_pos (sq_pos_of_pos ht.1) hp
  rw [← intervalIntegral.integral_const_mul] at hv
  refine lt_of_lt_of_eq hv (integral_congr ?_)
  rw [uIcc_of_le zero_le_one]
  intro s hs
  dsimp only
  rw [a.identity hu hs,b.identity hu hs]
  ring

end Block
open Lean in
run_cmd do
  for n in #[``Block.fisher_int, ``Block.compare] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
