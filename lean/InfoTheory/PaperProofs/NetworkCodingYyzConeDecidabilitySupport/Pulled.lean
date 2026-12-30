import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ExpandRows
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.System
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Expansion
variable {Z : Type} [DecidableEq Z] (w : Z → ℕ)

variable {m : ℕ} (u : Finset Z → ℝ) (f : Fin m → Finset (Atom w))
def pulled (A : Finset (Fin m)) := rank w u (A.biUnion f)

lemma pulled_poly (hu : Poly u) : IsPolymatroid m (pulled w u f) := by
  have h := CertLP.cover_poly (rank_poly w u hu) f
  exact ⟨h.empty_eq_zero,fun _ _ h' => h.mono h',h.submod⟩

lemma unit (hu : Poly u) (hw : ∀ z, 0 < w z) (hc : ∀ z, u {z} = w z)
    {i : Fin m} {x : Atom w} (he : f i = {x}) : pulled w u f {i} = 1 := by
  simpa [pulled,he] using atom_one w u hu hw hc x

lemma copy {A : Finset (Fin m)} {i : Fin m} (he : f i ⊆ A.biUnion f) :
    pulled w u f (insert i A) = pulled w u f A := by
  rw [pulled,pulled,biUnion_insert,union_eq_right.mpr he]

lemma recover (hu : Poly u) (hw : ∀ z, 0 < w z) (hc : ∀ z, u {z} ≤ w z)
    {A : Finset (Fin m)} {i : Fin m} {z : Z} {B : Finset Z}
    (ha : rows w B ⊆ A.biUnion f) (hi : f i ⊆ row w z)
    (hd : u (insert z B) = u B) :
    pulled w u f (insert i A) = pulled w u f A := by
  have hp := rank_poly w u hu
  have he : rank w u (row w z ∪ rows w B) = rank w u (rows w B) := by
    have he' : row w z ∪ rows w B = rows w (insert z B) := by rw [rows,rows,biUnion_insert]
    rw [he',exact_rows w u hu hw hc,exact_rows w u hu hw hc,hd]
  let T := A.biUnion f
  have hs := hp.submod (row w z ∪ rows w B) T
  have hm := hp.mono (show rows w B ⊆ (row w z ∪ rows w B) ∩ T from
    subset_inter subset_union_right ha)
  rw [union_assoc,union_eq_right.mpr ha,he] at hs
  rw [pulled,pulled,biUnion_insert]
  exact le_antisymm ((hp.mono (union_subset_union hi (Subset.refl T))).trans
    (by linarith only [hm,hs])) (hp.mono subset_union_right)

end Expansion

open Lean in
run_cmd do
  for n in #[``Expansion.pulled_poly, ``Expansion.unit, ``Expansion.copy, ``Expansion.recover] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
