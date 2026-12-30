import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SkimCover
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Metric
namespace System
variable {n : ℕ} (D : System n) {A : Set (Space n)} {F G : ℕ → Set (Space n)}

lemma twice_mesh (k : ℕ) : mesh (2*k+1) + mesh (2*k+1) = mesh k := by
  unfold mesh
  push_cast
  field_simp
  <;> ring

lemma half_lt (k : ℕ) : mesh (2*k+1) < mesh k := by
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast (show k+1 < 2*k+1+1 by omega)

theorem fits_sound {B C : Set (Space n)} {k m : ℕ}
    (ha : IsCompact A) (hn : A.Nonempty) (hf : B.Finite) (hB : B.Nonempty)
    (he : hausdorffDist A B < mesh m) (hl : 2*k+1 ≤ m)
    (hs : ∀ z ∈ C, ∃ x ∈ A ∩ D.admissible, dist x z ≤ mesh (2*k+1))
    (hd : (A ∩ D.admissible).Nonempty)
    (hc : D.fits B C m (mesh (2*k+1))) :
    C.Nonempty ∧ hausdorffDist (A ∩ D.admissible) C ≤ mesh k := by
  have hw (x) (hx : x ∈ A ∩ D.admissible) : ∃ z ∈ C, dist x z ≤ mesh k := by
    obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx.1 he
      (hausdorffEDist_ne_top_of_nonempty_of_bounded hn hB ha.isBounded hf.isBounded)
    obtain ⟨z,hz,hyz⟩ := hc y hy (D.skim_near hx.2 hxy.le)
    have hle : mesh m ≤ mesh (2*k+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hl 1)
    exact ⟨z,hz,(dist_triangle x y z).trans
      ((add_le_add (hxy.le.trans hle) hyz).trans_eq (twice_mesh k))⟩
  obtain ⟨x,hx⟩ := hd
  obtain ⟨z,hz,_⟩ := hw x hx
  refine ⟨⟨z,hz⟩,hausdorffDist_le_of_mem_dist (by unfold mesh;positivity) hw ?_⟩
  intro y hy
  obtain ⟨w,hw',he'⟩ := hs y hy
  exact ⟨w,hw',by rw [dist_comm];exact he'.trans (half_lt k).le⟩

end System

open Lean in
run_cmd do
  for n in #[``System.twice_mesh, ``System.half_lt, ``System.fits_sound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
