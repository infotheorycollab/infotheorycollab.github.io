import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.System
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

/-- Conditional entropy notation for arbitrary groups of coordinates. -/
def extra (h : Finset (Fin n) → ℝ) (X Y : Finset (Fin n)) :=
  h (X ∪ Y) - h Y

lemma conditioning (hp : IsPolymatroid n h) {A B : Finset (Fin n)} (hab : A ⊆ B)
    (X : Finset (Fin n)) : extra h X B ≤ extra h X A := by
  have hs := hp.2.2 (X ∪ A) B
  rw [union_assoc,union_eq_right.mpr hab] at hs
  have hi := hp.2.1 A _ (show A ⊆ (X ∪ A) ∩ B from subset_inter subset_union_right hab)
  unfold extra
  linarith only [hs,hi]

lemma subadd (hp : IsPolymatroid n h) (X Y : Finset (Fin n)) :
    h (X ∪ Y) ≤ h X + h Y := by
  have hi := hp.2.1 _ _ (empty_subset (X ∩ Y))
  rw [hp.1] at hi
  linarith only [hi,hp.2.2 X Y]

lemma extra_chain (X Y Z : Finset (Fin n)) :
    extra h (X ∪ Y) Z = extra h X (Y ∪ Z) + extra h Y Z := by
  unfold extra
  rw [union_assoc]
  ring

lemma extra_union_bound (hp : IsPolymatroid n h) (X Y Z : Finset (Fin n)) :
    extra h X Z ≤ extra h X (Y ∪ Z) + extra h Y Z := by
  rw [← extra_chain]
  unfold extra
  have hu := hp.2.1 _ _ (show X ∪ Z ⊆ X ∪ Y ∪ Z from
    union_subset_union subset_union_left (Subset.refl _))
  linarith only [hu]

/-- Single-step extraction with separate upper-sink, lower-sink and
forwarding losses. Put T = (Vᵢ,W″), A = V_A, W = W and Z = Z_A
(or S_A in the contracted index-coding polymatroid). -/
theorem extraction_step (hp : IsPolymatroid n h) (A T W Z : Finset (Fin n))
    {g g' a b c d : ℝ} (ht : h T ≤ g') (hw : h W ≤ g)
    (hu : g - a ≤ extra h W Z) (hl : g - b ≤ extra h W (A ∪ T))
    (hz : extra h Z (W ∪ T) ≤ c) (hf : extra h W (Z ∪ A) ≤ d) :
    h (A ∪ T) - g' ≤ h A - g + a + b + c + d := by
  have ha := extra_union_bound hp A Z (W ∪ T)
  have hm := conditioning hp (show Z ∪ W ⊆ Z ∪ (W ∪ T) by
    exact union_subset_union (Subset.refl _) subset_union_left) A
  have hs := subadd hp Z A
  have hs' := subadd hp W T
  unfold extra at *
  simp only [union_assoc,union_left_comm,union_comm] at *
  linarith only [ht,hw,hu,hl,hz,hf,ha,hm,hs,hs']


open Lean in
run_cmd do
  for n in #[``extra, ``conditioning, ``subadd, ``extra_chain, ``extra_union_bound, ``extraction_step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
