import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialNet
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability Finset Metric
namespace Radial
variable {n : ℕ} {B : ℝ}

def grid (m p : ℕ) (F : Set (Space n)) :=
  {v | ∃ u ∈ F, ∃ j : ℕ, j ≤ p ∧ v = ((j:ℝ)/m) • u}

lemma grid_bound (hn : 0 < n) {F : Set (Space n)} (hc : IsCompact F) (hf : F.Nonempty)
    {m p : ℕ} (hm : 0 < m) (hp : B*(m:ℝ) = p)
    (he : hausdorffDist (slice n) F < 1/(m:ℝ)) :
    (grid m p F).Nonempty ∧
    hausdorffDist (truncation n B) (grid m p F) ≤ (B+1) * (1/(m:ℝ)) := by
  have h0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans_eq hp.symm) h0
  have hd := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (slice_nonempty hn) hf (isCompact_slice n).isBounded hc.isBounded
  obtain ⟨u,hu⟩ := hf
  refine ⟨⟨_,u,hu,0,Nat.zero_le _,rfl⟩,hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_⟩
  · intro x hx
    obtain ⟨v,hv,t,ht,rfl⟩ := factor hn hx
    obtain ⟨f,hf,hdf⟩ := exists_dist_lt_of_hausdorffDist_lt hv he hd
    obtain ⟨j,hj,hs,hj'⟩ := mesh hm ht
    rw [hp,Nat.floor_natCast] at hj
    exact ⟨_,⟨f,hf,j,hj,rfl⟩,scale_estimate hv hs hj' hdf.le⟩
  · rintro _ ⟨f,hf,j,hj,rfl⟩
    obtain ⟨v,hv,hdf⟩ := exists_dist_lt_of_hausdorffDist_lt' hf he hd
    have hs : (j:ℝ)/m ∈ Set.Icc 0 B :=
      ⟨by positivity,(div_le_iff₀ h0).mpr (by rw [hp];exact_mod_cast hj)⟩
    refine ⟨_,shrink hv hs,?_⟩
    rw [dist_comm]
    exact scale_estimate hv hs (by rw [sub_self,abs_zero];positivity) hdf.le

lemma compact (n : ℕ) (B : ℝ) : IsCompact (truncation n B) := by
  apply (isCompact_Icc (a:=(0:Space n)) (b:=fun _ => B)).of_isClosed_subset
  · exact (almost_cone n).closed.inter (isClosed_le (continuous_apply _) continuous_const)
  · intro u hu
    have hp := Known.almostEntropic_isPolymatroid hu.1
    exact ⟨Known.polymatroid_nonneg hp,fun A => (hp.2.1 A _ (subset_univ _)).trans hu.2⟩

end Radial

open Lean in
run_cmd do
  for n in #[``Radial.grid_bound, ``Radial.compact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
