import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Likely
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EncoderEnergy
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SingleFrame
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained coupled mix_energy)
open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero b] [NeZero L] [NeZero R] {ρ q : ℝ}

open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Quadratic (lagMesh tScale timeMesh meshes)
variable {s T δ : ℝ}


abbrev MaskIndex (p : Path) (T : ℝ) := Σ j, Word (sites p T j)
def samples (p : Path) (T : ℝ) (j : ℕ) := Translation.maskLaw (p.q j) (sites p T j)
abbrev typical (p : Path) (T : ℝ) : Filter (MaskIndex p T) := likely (samples p T)

theorem stop_limit (p : Path) (hT : 0 < T) (r : ℕ → ℕ) :
    Tendsto (fun a : MaskIndex p T => stop (p.q a.1) (r a.1) a.2 / lagMesh p a.1)
      (typical p T) (𝓝 0) := by
  apply likely_sq
  have hu := (variance_scale p hT).mul ((meshes p hT).2.2.1.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun j => Finset.sum_nonneg fun i _ =>
      mul_nonneg ((samples p T j).nonneg _) (sq_nonneg _)
  filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin,
    (physical_scales p).1.eventually (eventually_gt_atTop 0)] with j hj hr hw
  have he : w p j / lagMesh p j = tScale p j :=
    (scales_exact (sub_pos.mpr hj.2) hr).1
  simp only [samples,Translation.maskLaw_eq hj,div_pow,← mul_div_assoc,← Finset.sum_div]
  rw [← he,div_pow,div_mul_div_comm,mul_comm ((w p j)^2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hw.ne')]
  exact div_le_div_of_nonneg_right (stop_variance hj _ _) (sq_nonneg _)

theorem count_limit (p : Path) (hT : 0 < T) :
    Tendsto (fun a : MaskIndex p T => (count a.2:ℝ) / timeMesh p T a.1)
      (typical p T) (𝓝 T) := by
  have hi := likely_index (samples p T)
  have hh := meshes p hT
  have h := ((stop_limit p hT (sites p T)).mul (hh.2.2.2.2.1.comp hi)).add_const T
  rw [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [hi.eventually (hh.1.eventually (eventually_gt_atTop 0)),
    hi.eventually (hh.2.1.eventually (eventually_gt_atTop 0))] with a ha hb
  dsimp only [Function.comp_apply]
  rw [stop,dif_neg (not_lt.mpr (Translation.count_le a.2)),div_mul_div_cancel₀ hb.ne']
  have he : (sites p T a.1:ℝ)*p.q a.1 = timeMesh p T a.1*T :=
    (div_mul_cancel₀ _ hT.ne').symm
  rw [he]
  field_simp
  <;> ring

end

run_cmd do
  for result in #[``stop_limit, ``count_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
