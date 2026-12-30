import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Generation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability Finset Metric
namespace Radial
variable {n : ℕ} {B : ℝ}

def truncation (n : ℕ) (B : ℝ) := {u : Space n | InAlmostEntropicCone n u ∧ u univ ≤ B}

lemma factor (hn : 0 < n) {h : Space n} (hh : h ∈ truncation n B) :
    ∃ u ∈ slice n, ∃ t ∈ Set.Icc 0 B, h = t • u := by
  have hp := Known.almostEntropic_isPolymatroid hh.1
  rcases (Known.polymatroid_nonneg hp univ).eq_or_lt with ht|ht
  · obtain ⟨u,hu⟩ := slice_nonempty hn
    exact ⟨u,hu,0,⟨le_rfl,ht.trans_le hh.2⟩,by
      rw [zero_smul,polymatroid_zero_of_top_zero hp ht.symm]⟩
  exact ⟨_,⟨almostEntropic_smul hh.1 (inv_nonneg.mpr ht.le),inv_mul_cancel₀ ht.ne'⟩,
    h univ,⟨ht.le,hh.2⟩,(smul_inv_smul₀ ht.ne' h).symm⟩

lemma shrink {u : Space n} (hu : u ∈ slice n) {s : ℝ} (hs : s ∈ Set.Icc 0 B) :
    s • u ∈ truncation n B :=
  ⟨almostEntropic_smul hu.1 hs.1,by simpa [hu.2] using hs.2⟩

lemma radius_bound {u : Space n} (hu : u ∈ slice n) : ‖u‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro A
  rw [Real.norm_eq_abs,abs_of_nonneg (slice_coord_bounds hu A).1] <;>
    exact (slice_coord_bounds hu A).2

lemma scale_estimate {u f : Space n} (hu : u ∈ slice n) {s t δ : ℝ}
    (hs : s ∈ Set.Icc 0 B) (ht : |t-s| ≤ δ) (hf : dist u f ≤ δ) :
    dist (t • u) (s • f) ≤ (B+1)*δ := by
  have hδ : 0 ≤ δ := dist_nonneg.trans hf
  rw [dist_eq_norm,show t • u - s • f = (t-s) • u + s • (u-f) by
    rw [sub_smul,smul_sub];abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1]
  have h1 := mul_le_mul ht (radius_bound hu) (norm_nonneg _) hδ
  rw [dist_eq_norm] at hf
  have h2 := mul_le_mul hs.2 hf (norm_nonneg _) (hs.1.trans hs.2)
  linarith only [h1,h2]

lemma mesh {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.Icc 0 B) :
    ∃ j : ℕ, j ≤ ⌊B*m⌋₊ ∧ (j:ℝ)/m ∈ Set.Icc 0 B ∧ |t-(j:ℝ)/m| ≤ 1/m := by
  have hp : 0 < (m:ℝ) := by positivity
  let j := ⌊t*m⌋₊
  have he : (j:ℝ)/m ≤ t := (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg ht.1 hp.le))
  refine ⟨j,Nat.floor_mono (mul_le_mul_of_nonneg_right ht.2 hp.le),
    ⟨by positivity,he.trans ht.2⟩,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr he),sub_le_iff_le_add,← add_div,le_div_iff₀ hp,add_comm]
  exact (Nat.lt_floor_add_one _).le

end Radial

open Lean in
run_cmd do
  for n in #[``Radial.factor, ``Radial.shrink, ``Radial.radius_bound, ``Radial.scale_estimate, ``Radial.mesh] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
