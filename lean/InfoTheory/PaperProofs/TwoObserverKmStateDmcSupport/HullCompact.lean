import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureHull
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureStatistics
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Hull

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Frontier
open MultipleDescriptionsTransportCovariance.Structure
variable {G : Type} [Fintype G] [AddCommGroup G]

lemma cost_continuous (ν : ProbDist G) :
    Continuous (fun t : Table G => cost ν (law t)) := by
  unfold cost MultiReceiverWiretapXorEve.Shearer.H shannonEntropy
  apply continuous_finsetSum
  intro i _
  apply Continuous.comp entropy_cont
  simp only [ProbDist.map,ProbDist.prod,law]
  apply continuous_finsetSum
  intro j _
  split
  · exact continuous_const.mul ((continuous_apply j.2).comp continuous_subtype_val)
  exact continuous_const

def toPair : (Bool → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun f := (f true,f false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hull_compact (ν : ProbDist G) : IsCompact (hull ν) := by
  letI : CompactSpace (Table G) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  let f : Table G → Bool → ℝ :=
    fun t b => if b then cost ν (law t) else cost ν (law t) - shannonEntropy (law t)
  have hc : Continuous f := by
    have h : Continuous (fun t : Table G => shannonEntropy (law t)) := by
      exact continuous_finsetSum _ fun i _ =>
        entropy_cont.comp ((continuous_apply i).comp continuous_subtype_val)
    apply continuous_pi
    intro b
    cases b
    · exact (cost_continuous ν).sub h
    exact cost_continuous ν
  have e : toPair '' range f = range (vector ν) := by
    ext x
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨law t,rfl⟩
    rintro ⟨P,rfl⟩
    let t : Table G := ⟨P.pmf,P.nonneg,P.sum_one⟩
    exact ⟨f t,mem_range_self _,rfl⟩
  unfold hull
  rw [← e,← toPair.image_convexHull]
  exact (compact_hull hc).image (toPair.continuous_of_finiteDimensional)

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.cost_continuous, ``Frontier.hull_compact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
