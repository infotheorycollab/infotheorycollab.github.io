import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Location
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


theorem span_small (p : Path) (hT : 0 < T) :
    Tendsto (fun j => (span p j:ℝ)*p.q j/timeMesh p T j) atTop (𝓝 0) := by
  obtain ⟨_,hr,hp,hL⟩ := length_scales p zero_lt_one
  have hh := meshes p hT
  have h := (hL.mul (hr.pow 7)).div hh.2.2.2.1 one_ne_zero
  norm_num at h
  apply h.congr'
  filter_upwards [hp,p.survival,p.bias.eventually self_mem_nhdsWithin,
    hh.2.1.eventually (eventually_gt_atTop 0),
    (physical_scales p).2.eventually (eventually_gt_atTop 0)] with j hj hq hρ hl hm
  have he : lagMesh p j / M p j = tScale p j ^2 :=
    (scales_exact (sub_pos.mpr hq.2) hρ).2.1
  rw [← root_pow p hj,← pow_mul] at he
  have hu : root p j ^ 8 = lagMesh p j / M p j := he.symm
  rw [Pi.div_apply,sizeRatio, mul_comm (root p j),mul_assoc,← pow_succ',hu]
  field_simp

variable {x y : ℝ}

theorem gap_ratios (p : Path) (hT : 0 < T) (hs : 0 < s)
    (hx : x ∈ Set.Ico 0 T) (hy : 0 ≤ y) :
    Tendsto (fun a : MaskIndex p T => (gap p T x y a:ℝ) / tick p s a.1)
        (typical p T) (𝓝 (y/s)) ∧
    Tendsto (fun a : MaskIndex p T => (gap p T x y a:ℝ) / span p a.1)
        (typical p T) (𝓝 0) := by
  have hi := likely_index (samples p T)
  obtain ⟨ht,hr,hp,hL⟩ := length_scales p hs
  have h := gap_limit p hT hx hy
  have hh := (meshes p hT).2.1.eventually (eventually_gt_atTop 0)
  constructor
  · apply (h.div (ht.comp hi) hs.ne').congr'
    filter_upwards [hi.eventually p.survival,hi.eventually hh] with a ha hb
    dsimp only [Pi.div_apply,Function.comp_apply,sizeRatio]
    have hq := ha.1
    field_simp
  have hu := ((hr.comp hi).mul h).div (hL.comp hi) one_ne_zero
  rw [zero_mul,zero_div] at hu
  apply hu.congr'
  filter_upwards [hi.eventually p.survival,hi.eventually hh,hi.eventually hp] with a ha hb hc
  dsimp only [Pi.div_apply,Function.comp_apply,sizeRatio]
  have hq := ha.1
  field_simp

end

run_cmd do
  for result in #[``span_small, ``gap_ratios] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
