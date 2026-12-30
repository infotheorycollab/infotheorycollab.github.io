import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Confusion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}

def Recovers (h : Finset (Fin n) → ℝ) (A B : Finset (Fin n)) :=
  h (A ∪ B) = h A

theorem by_inclusion (ha : B ⊆ A) : Recovers h A B := by
  rw [Recovers,union_eq_left.mpr ha]

theorem enlarge (hp : IsPolymatroid n h) (hb : Recovers h A B) (ha : A ⊆ D) :
    Recovers h D B := by
  have hs := hp.2.2 (A ∪ B) D
  have hk : A ⊆ (A ∪ B) ∩ D := subset_inter subset_union_left ha
  have he : A ∪ B ∪ D = D ∪ B := by
    rw [union_right_comm,union_eq_right.mpr ha]
  unfold Recovers at hb
  rw [he,hb] at hs
  exact le_antisymm (by linarith only [hp.2.1 _ _ hk,hs]) (hp.2.1 _ _ subset_union_left)

theorem project (hp : IsPolymatroid n h) (hb : Recovers h A B) (hc : C ⊆ B) :
    Recovers h A C := by
  exact le_antisymm ((hp.2.1 _ _ (union_subset_union (Subset.refl _) hc)).trans_eq hb)
    (hp.2.1 _ _ subset_union_left)

theorem join (hp : IsPolymatroid n h) (hb : Recovers h A B) (hc : Recovers h A C) :
    Recovers h A (B ∪ C) := by
  rw [Recovers,← union_assoc]
  exact (enlarge hp hc subset_union_left).trans hb

theorem compose (hp : IsPolymatroid n h) (hb : Recovers h A B) (hc : Recovers h B C) :
    Recovers h A C :=
  project hp (B:=B ∪ C) (by rw [Recovers,← union_assoc]
                            exact (enlarge hp hc subset_union_right).trans hb) subset_union_right

theorem subadd (hp : IsPolymatroid n h) (A B : Finset (Fin n)) : h (A ∪ B) ≤ h A + h B := by
  have hn := hp.1.ge.trans (hp.2.1 _ _ (empty_subset (A ∩ B)))
  linarith only [hn,hp.2.2 A B]

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.Recovers, ``Chain.by_inclusion, ``Chain.enlarge, ``Chain.project, ``Chain.join, ``Chain.compose, ``Chain.subadd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
