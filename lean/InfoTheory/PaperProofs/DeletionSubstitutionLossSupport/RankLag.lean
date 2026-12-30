import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankMeshes
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Quadratic (lagMesh meshes)
variable {b : ℕ} {T δ s : ℝ}
noncomputable section

theorem lag_over_block (p : Path) (hT : 0 < T) :
    Tendsto (fun j => lagMesh p j/M p j) atTop (𝓝 0) := by
  have h := (meshes p hT).2.2.1.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  apply h.congr'
  filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hq hr
  exact (scales_exact (ρ := p.ρ j) (sub_pos.mpr hq.2) hr).2.1.symm

theorem rankLag_limit (p : Path) (hT : 0 < T) (hb : 0 < b) (ht : (b:ℝ)*δ = T)
    (hd : 0 < δ) (hs : 0 < s) :
    Tendsto (fun j => (rankLag p T δ s b j:ℝ)/lagMesh p j) atTop (𝓝 s) := by
  have h := ((rankSites_limit p hT hb ht).const_mul s).div_const δ
  rw [mul_div_cancel_right₀ _ hd.ne'] at h
  have hm := (meshes p hT).2.1
  have hl := h.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hm)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h
  · filter_upwards [hm.eventually (eventually_gt_atTop 0)] with j hj
    rw [le_div_iff₀ hj,sub_mul,div_mul_cancel₀ _ hj.ne',sub_le_iff_le_add]
    exact (Nat.lt_floor_add_one _).le
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    (physical_scales p).2.eventually (eventually_gt_atTop 0)] with j hj hm'
  rw [div_le_iff₀ hj]
  exact Nat.floor_le (by positivity)

theorem rankLag_metric (p : Path) (T : ℝ) (b : ℕ) (hd : 0 < δ) (hs : 0 < s) :
    ∀ᶠ j in atTop,
      (4*δ/(w p j*s*rankSites p T b j))*(rankLag p T δ s b j:ℝ) ≤ 4*(p.ρ j)^2 := by
  filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin,
    (physical_scales p).1.eventually (eventually_gt_atTop 0),
    (physical_scales p).2.eventually (eventually_gt_atTop 0)] with j hq hr hw hm
  have hp : 0 < p.ρ j := hr
  have hl : 0 < lagMesh p j := by
    have := sub_pos.mpr hq.2
    unfold lagMesh runLength scale
    positivity
  have he : (p.ρ j)^2*w p j = lagMesh p j / M p j :=
    (scales_exact (sub_pos.mpr hq.2) hp).2.2.1
  have hR : 0 < (rankSites p T b j:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : (rankLag p T δ s b j:ℝ) ≤ s*((rankSites p T b j:ℝ)/M p j)/δ*lagMesh p j :=
    Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*δ/(w p j*s*rankSites p T b j))).trans_eq ?_
  rw [← (div_eq_iff hw.ne').mpr he.symm]
  field_simp

end

run_cmd do
  for result in #[``lag_over_block, ``rankLag_limit, ``rankLag_metric] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
