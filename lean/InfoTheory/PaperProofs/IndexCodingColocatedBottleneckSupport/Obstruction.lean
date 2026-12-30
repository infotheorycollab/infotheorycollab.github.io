import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.HeightGap
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ThresholdReduction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render
namespace UpperCut

def Obstruction (P : Pair → Prop) :=
  (¬ ∃ r, REPred r ∧ recognizes P r) ∧
  (¬ ∃ r, ComputablePred r ∧ recognizes P r) ∧
  ¬ Gap P ∧ ¬ PolynomialOutput P ∧ ¬ BoundedHeight P ∧ ¬ BoundedDenom P

/-- Any computable finite-family map to promised graph/threshold pairs
with a positive answer exactly for nontrivial words yields all six obstructions. -/
theorem obstruct {W M : Type} [Primcodable W] [Primcodable M] {wp : W → Prop}
    {family : W → List M} {accept : M → Prop} {f : M → Pair} {P : Pair → Prop}
    (hr : REPred wp) (hu : ¬ ComputablePred wp)
    (hc : Computable family) (hf : Computable f)
    (he : ∀ w, ¬ wp w ↔ ∃ v ∈ family w, accept v)
    (ht : ∀ w, ∀ v ∈ family w, P (f v) ∧ (accept v ↔ equal (f v)))
    (hp : ∀ x, P x → (x.2:ℝ) ≤ rate x.1) : Obstruction P := by
  have hn : ¬ ∃ r, REPred r ∧ recognizes P r := by
    rintro ⟨r,hk,hs⟩
    apply Threshold.family_not_re (accept := fun v => r (f v)) hr hu hc _ (re_preimage hk hf)
    intro w
    rw [he]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    exact (ht w v hv).2.trans (hs _ (ht w v hv).1).symm
  have hg : ¬ Gap P := fun h => hn (gap_search hp h)
  exact ⟨hn,fun ⟨r,hk,hs⟩ => hn ⟨r,hk.to_re,hs⟩,hg,fun h => hg (polynomial_gap h),
    fun h => hg (height_gap h),fun h => hg (denom_gap h)⟩

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.obstruct] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
