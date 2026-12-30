import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureStatistics
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

variable (d : Dist X A B C) (P : ProbDist X)
abbrev Slice (X A B C : Type) [Fintype X] [Fintype A] [Fintype B] [Fintype C] :=
  Table (Symbols X A B C)

def zbStats (x₀ : X) (t : Slice X A B C) : Stats {x // x ≠ x₀} :=
  Sum.elim (fun x => ((law t).map src).pmf x.val) (costs d P t)

def fixed (P : ProbDist X) (A B C : Type) [Fintype A] [Fintype B] [Fintype C] :=
  {t : Slice X A B C | ∀ x, ((law t).map src).pmf x = P.pmf x}

def egStats (t : fixed P A B C) : Stats Empty := Sum.elim Empty.elim (costs d P t.val)

def ZB (x₀ : X) : Set Point := region (zbStats d P x₀) (fun x => P.pmf x.val)
def EGC : Set Point := region (egStats d P) Empty.elim

theorem zb_closed (x₀ : X) : IsClosed (ZB d P x₀) := by
  haveI : CompactSpace (Slice X A B C) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  apply closed_region
  apply continuous_pi
  rintro (x|i)
  · exact marginal_cont src x.val
  · exact (continuous_apply i).comp (costs_cont d P)

theorem eg_closed : IsClosed (EGC d P) := by
  haveI : CompactSpace (Slice X A B C) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  have hc : IsClosed (fixed P A B C) := by
    unfold fixed
    rw [setOf_forall]
    exact isClosed_iInter fun x => isClosed_eq (marginal_cont src x) continuous_const
  haveI : CompactSpace (fixed P A B C) := isCompact_iff_compactSpace.mp hc.isCompact
  apply closed_region
  apply continuous_pi
  rintro (x|i)
  · exact Empty.elim x
  · exact ((continuous_apply i).comp (costs_cont d P)).comp continuous_subtype_val

theorem closed_convex (x₀ : X) :
    Convex ℝ (ZB d P x₀) ∧ closure (convexHull ℝ (ZB d P x₀)) = ZB d P x₀ ∧
    Convex ℝ (EGC d P) ∧ closure (convexHull ℝ (EGC d P)) = EGC d P := by
  have hz : Convex ℝ (ZB d P x₀) := convex_region _ _
  have he : Convex ℝ (EGC d P) := convex_region _ _
  exact ⟨hz,by rw [hz.convexHull_eq,(zb_closed d P x₀).closure_eq],he,
    by rw [he.convexHull_eq,(eg_closed d P).closure_eq]⟩

open Lean in
run_cmd do
  for n in #[``zb_closed, ``eg_closed, ``closed_convex] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
