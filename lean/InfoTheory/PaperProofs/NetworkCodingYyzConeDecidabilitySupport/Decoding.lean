import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Extraction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

lemma extra_nonneg (hp : IsPolymatroid n h) (X Y : Finset (Fin n)) :
    0 ≤ extra h X Y :=
  sub_nonneg.mpr (hp.2.1 _ _ subset_union_right)

lemma extra_le (hp : IsPolymatroid n h) (X Y : Finset (Fin n)) :
    extra h X Y ≤ h X := sub_le_iff_le_add.mpr (subadd hp X Y)

lemma extra_mono (hp : IsPolymatroid n h) {X Y : Finset (Fin n)} (hxy : X ⊆ Y)
    (Z : Finset (Fin n)) : extra h X Z ≤ extra h Y Z := by
  unfold extra
  have hh := hp.2.1 _ _ (show X ∪ Z ⊆ Y ∪ Z from union_subset_union hxy (Subset.refl _))
  linarith only [hh]

lemma extra_zero_superset (hp : IsPolymatroid n h) {A B X : Finset (Fin n)}
    (hab : A ⊆ B) (hd : extra h X A = 0) : extra h X B = 0 :=
  le_antisymm ((conditioning hp hab X).trans_eq hd) (extra_nonneg hp _ _)

lemma extra_zero_union (hp : IsPolymatroid n h) {X Y Z : Finset (Fin n)}
    (hx : extra h X Z = 0) (hy : extra h Y Z = 0) : extra h (X ∪ Y) Z = 0 := by
  rw [extra_chain,extra_zero_superset hp subset_union_right hx,hy,zero_add]

lemma extra_data (hp : IsPolymatroid n h) {X Y Z : Finset (Fin n)}
    (hy : extra h Y Z = 0) : extra h X Y ≥ extra h X Z := by
  have h1 := extra_union_bound hp X Y Z
  have h2 := conditioning hp (show Y ⊆ Y ∪ Z from subset_union_left) X
  linarith only [h1,h2,hy]

lemma extra_recovers (hp : IsPolymatroid n h) {X Y Z : Finset (Fin n)}
    (hd : extra h X (Y ∪ Z) = 0) : extra h X Z ≤ extra h Y Z := by
  simpa only [hd,zero_add] using extra_union_bound hp X Y Z

theorem two_sink_step (hp : IsPolymatroid n h)
    (A T W P Z S Q : Finset (Fin n)) {g g' G a b c : ℝ}
    (ht : h T ≤ g') (hw : h W ≤ g) (hp' : h P ≤ G-g)
    (hu : G - a ≤ extra h Q Z) (hl : g - b ≤ extra h S (A ∪ T))
    (hz : extra h Z S ≤ c) (hf : extra h W (Z ∪ A) = 0)
    (qu : extra h Q ((P ∪ W) ∪ Z) = 0) (sl : extra h S (W ∪ T) = 0) :
    h (A ∪ T) - g' ≤ h A - g + a + b + c := by
  have h1 := extra_recovers hp qu
  rw [extra_chain] at h1
  have h2 := extra_le hp P (W ∪ Z)
  have h3 := extra_zero_superset hp
    (show W ∪ T ⊆ W ∪ (A ∪ T) from union_subset_union (Subset.refl _) subset_union_right) sl
  have h4 := extra_recovers hp h3
  have h5 := extra_data (X:=Z) hp sl
  simpa using extraction_step hp A T W Z (a:=a) (b:=b) (c:=c) (d:=0) ht hw
    (by linarith only [h1,h2,hp',hu]) (hl.trans h4) (h5.trans hz) hf.le

open Lean in
run_cmd do
  for n in #[``extra_nonneg, ``extra_le, ``extra_mono, ``extra_zero_superset, ``extra_zero_union, ``extra_data, ``extra_recovers, ``two_sink_step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
