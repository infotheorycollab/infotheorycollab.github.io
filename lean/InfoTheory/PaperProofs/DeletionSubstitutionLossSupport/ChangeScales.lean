import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ChangeExcess
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GapScales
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


def jumpScale (p : Path) (j : ℕ) := lagMesh p j / M p j

theorem jump_scale (p : Path) :
    Tendsto (jumpScale p) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, 0 ≤ jumpScale p j ∧ jumpScale p j = p.ρ j ^ 2 * w p j := by
  have hh : ∀ᶠ j in atTop,
      jumpScale p j = tScale p j ^ 2 ∧ jumpScale p j = p.ρ j ^ 2 * w p j := by
    filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hj hr
    have h := scales_exact (sub_pos.mpr hj.2) hr
    exact ⟨h.2.1,h.2.2.1.symm⟩
  have hu := (meshes p zero_lt_one).2.2.1.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hu
  exact ⟨hu.congr' (hh.mono fun _ h => h.1.symm),
    hh.mono fun _ h => ⟨le_trans (sq_nonneg _) h.1.ge,h.2⟩⟩

theorem volume_limit (p : Path) (hT : 0 < T) (ht : (b:ℝ)*δ = T) :
    Tendsto (fun j => volumeCell (sites p T j) b * p.q j / M p j) atTop (𝓝 δ) := by
  have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hi := ((expected_length p hT).div_const b).add (survival_div p (physical_scales p).2)
  rw [add_zero,show T/(b:ℝ) = δ by rw [← ht,mul_div_cancel_left₀ _ hb.ne']] at hi
  apply hi.congr
  intro j
  unfold volumeCell
  ring

theorem scale_ratio (p : Path) (hT : 0 < T) (hs : 0 < s)
    {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto (fun j => a j * p.q j / M p j) atTop (𝓝 c)) :
    Tendsto (fun j => jumpScale p j * (a j / tick p s j)) atTop (𝓝 (c/s)) := by
  apply (ha.div (length_scales p hs).1 hs.ne').congr'
  filter_upwards [p.survival,(meshes p hT).2.1.eventually (eventually_gt_atTop 0)] with j hj hh
  have hq := hj.1
  rw [Pi.div_apply,sizeRatio,jumpScale]
  field_simp

theorem scaled_cap (p : Path) (hT : 0 < T) (hs : 0 < s) :
    Tendsto (fun j => jumpScale p j * ((span p j:ℝ)/tick p s j+1)) atTop (𝓝 0) := by
  have hh := meshes p hT
  have h := (span_small p hT).mul hh.2.2.2.1
  rw [zero_mul] at h
  have hL : Tendsto (fun j => (span p j:ℝ)*p.q j/M p j) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [hh.1.eventually (eventually_gt_atTop 0)] with j hj
    exact div_mul_div_cancel₀ hj.ne'
  have hu := (scale_ratio p hT hs hL).add (jump_scale p).1
  simp only [zero_div,add_zero] at hu
  simpa only [mul_add,mul_one] using hu

theorem scaled_edge (p : Path) (hT : 0 < T) (ht : (b:ℝ)*δ = T) :
    Tendsto (fun j => jumpScale p j * (volumeCell (sites p T j) b / span p j + 1))
      atTop (𝓝 0) := by
  obtain ⟨_,hr,hp,hL⟩ := length_scales p zero_lt_one
  have h := ((hr.mul (volume_limit p hT ht)).div hL one_ne_zero).add (jump_scale p).1
  rw [zero_mul,zero_div,add_zero] at h
  apply h.congr'
  filter_upwards [hp,p.survival,(meshes p hT).2.1.eventually (eventually_gt_atTop 0)]
    with j hj hq hh
  have hv := hq.1
  simp only [Pi.div_apply,sizeRatio,jumpScale,mul_add,mul_one]
  congr 1
  field_simp

theorem allowance_limit (p : Path) (hT : 0 < T) (hs : 0 < s) (ht : (b:ℝ)*δ = T)
    (P : Cell m) :
    Tendsto (fun j => jumpScale p j * allowance (sites p T j) b (tick p s j) s P)
      atTop (𝓝 (δ * rate s P)) := by
  have h := (scale_ratio p hT hs (volume_limit p hT ht)).mul_const (rate s P*s)
  rw [show δ/s * (rate s P*s) = δ * rate s P by field_simp] at h
  apply h.congr
  intro j
  unfold allowance
  ring

end

run_cmd do
  for result in #[``jump_scale, ``volume_limit, ``scale_ratio, ``scaled_cap, ``scaled_edge, ``allowance_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
