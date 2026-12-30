import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Decoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
namespace Route
variable {n : ℕ} {h : Finset (Fin n) → ℝ}

/-- The two original decoders now have leakage at most ε, as they
precede the multiple-unicast chains. The source Z is itself available
to the encoder and upper receiver. -/
theorem two_sinks (hp : IsPolymatroid n h)
    (A T W P Z Q : Finset (Fin n)) {g g' G ε : ℝ}
    (ht : h T ≤ g') (hw : h W ≤ g) (hp' : h P ≤ G-g)
    (hu : G - ε ≤ extra h Q Z) (hl : g - ε ≤ extra h Z (A ∪ T))
    (hf : extra h W (Z ∪ A) = 0)
    (qu : extra h Q ((P ∪ W) ∪ Z) ≤ ε) (sl : extra h Z (W ∪ T) ≤ ε) :
    h (A ∪ T) - g' ≤ h A - g + 5*ε := by
  have h1 := extra_union_bound hp Q (P ∪ W) Z
  rw [extra_chain (X:=P) (Y:=W)] at h1
  have h2 := extra_le hp P (W ∪ Z)
  have h3 := (conditioning hp
    (show W ∪ T ⊆ W ∪ (A ∪ T) from union_subset_union (Subset.refl _) subset_union_right)
    Z).trans sl
  have h4 := extra_union_bound hp Z W (A ∪ T)
  have he := extraction_step hp A T W Z (a:=2*ε) (b:=2*ε) (c:=ε) (d:=0) ht hw
    (by linarith only [h1,h2,hp',hu,qu]) (by linarith only [hl,h3,h4]) sl hf.le
  linarith only [he]

end Route

open Lean in
run_cmd do
  for n in #[``Route.two_sinks] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
