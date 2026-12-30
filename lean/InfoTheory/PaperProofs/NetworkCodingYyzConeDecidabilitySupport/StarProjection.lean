import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.StarLift
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialGrid
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Dag CertRec Screening Finset StrictLinearIipUndecidability
namespace Star
variable (n : ℕ)


open Metric

def project (y : Space (width (graph n))) : Space n := fun A => y (A.image (edgeAt n))

theorem left_inverse (x : Space n) : project n (liftPoint n x) = x := by
  ext A
  unfold project liftPoint
  congr 1
  ext i
  simp [mem_biUnion,edge_bundle]

def sectionAt (B : ℝ) := {x | x ∈ (system (N n)).yyz ∧ x univ ≤ B}

theorem onto_section (B : ℝ) :
    project n '' sectionAt n B = Radial.truncation n B := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hb⟩,rfl⟩
    have hp := ((system (N n)).yyz_subset_outer hy).1
    refine ⟨?_,((Known.almostEntropic_isPolymatroid hp).2.1 _ _ (subset_univ _)).trans hb⟩
    have hh := almost_biUnion hp (fun i => {edgeAt n i})
    simp only [biUnion_singleton] at hh
    exact hh
  intro hx
  exact ⟨liftPoint n x,⟨lift_mem n hx.1,by rw [liftPoint,all n _ (mem_univ _)];exact hx.2⟩,
    left_inverse n x⟩

lemma short (x y : Space (width (graph n))) :
    dist (project n x) (project n y) ≤ dist x y :=
  (dist_pi_le_iff dist_nonneg).mpr fun _ => dist_le_pi_dist _ _ _

theorem transfer {B δ : ℝ} (hb : 0 ≤ B) (hd : 0 < δ)
    {F : Set (Space (width (graph n)))} (hf : F.Finite) (hn : F.Nonempty)
    (he : hausdorffDist (sectionAt n B) F < δ) :
    hausdorffDist (Radial.truncation n B) (project n '' F) ≤ δ := by
  have hs : (sectionAt n B).Nonempty := ⟨0,(system (N n)).yyz_cone.zero,hb⟩
  have hc : IsCompact (sectionAt n B) :=
    (Radial.compact _ B).of_isClosed_subset
      ((system (N n)).yyz_cone.closed.inter (isClosed_le (continuous_apply univ) continuous_const))
      (fun _ hx => ⟨((system (N n)).yyz_subset_outer hx.1).1,hx.2⟩)
  have ht := hausdorffEDist_ne_top_of_nonempty_of_bounded hs hn hc.isBounded hf.isBounded
  rw [← onto_section]
  apply hausdorffDist_le_of_mem_dist hd.le
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,h⟩ := exists_dist_lt_of_hausdorffDist_lt hx he ht
    exact ⟨_,⟨_,hy,rfl⟩,(short n x y).trans h.le⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,h⟩ := exists_dist_lt_of_hausdorffDist_lt' hy he ht
  exact ⟨_,⟨_,hx,rfl⟩,by rw [dist_comm];exact (short n x y).trans h.le⟩

end Star

open Lean in
run_cmd do
  for n in #[``Star.left_inverse, ``Star.onto_section, ``Star.short, ``Star.transfer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
