import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Promised
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ClassComparison
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenCapacity
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Hierarchy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertGadget CertGadget.Enum CertIso
namespace Render

open InfoTheory.PaperProofs.StrictLinearIipUndecidability CertRec Screening

/-- The published co-located region theorem, restricted to networks
with a nonlocal demand. -/
def ColocatedRegion : Prop :=
  ∀ g, admissible g → dagAsympCapacity (net g) = sSup (Dag.system (net g)).outerRates

theorem from_nets (hl : ColocatedRegion) (hh : Radial.HCG) :
    promised false := by
  have he (g : Graph) (ha : admissible g) : capacity g = value outer g := by
    rw [capacity,value,if_pos ha.1,if_pos ha.1]
    exact hl g ha
  obtain ⟨Y,N,hy,hn,h⟩ := Algorithm.onClass_of_cuts Screening.lower (hcg_upper hh) he
  refine ⟨Y,N,hy,hn,fun g hg p q k => ?_⟩
  have ht := h g hg p q k
  rw [capacity,if_pos hg.1] at ht
  exact ht

theorem beta_of_strict (hl : ColocatedRegion) (hs : REPred SIIP) : uniform :=
  from_promise false (from_nets hl (Radial.equivalent.2.mpr hs))

/-- Integer coefficients represent arbitrary rational inequalities by
positive scaling. The effective shift uses the total entropy coordinate. -/
theorem pippenger (hl : ColocatedRegion) (h : ComputablePred IIP) : uniform :=
  beta_of_strict hl (strict_re_of_weak_computable h)

end Render

open Lean in
run_cmd do
  for n in #[``Render.from_nets, ``Render.beta_of_strict, ``Render.pippenger] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
