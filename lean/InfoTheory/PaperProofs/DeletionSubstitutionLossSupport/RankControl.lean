import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankLag
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Quadratic (lagMesh meshes)
variable {b : ℕ} {T δ s a : ℝ}

theorem rank_controls (p : Path) (hT : 0 < T) (hb : 0 < b) (ht : (b:ℝ)*δ = T)
    (hd : 0 < δ) (hs : 0 < s) (ha : 0 < a) :
    ∀ᶠ j in atTop,
    (rankLag p T δ s b j:ℝ) ≤ a*rankSites p T b j ∧
    ((rankSites p T b j:ℝ)+b+2)*(1-p.q j) ≤ ((√δ+a)*w p j)^2 ∧
    ((rankLag p T δ s b j:ℝ)+2)*(1-p.q j) ≤ (a*w p j)^2 := by
  let R := rankSites p T b
  let L := rankLag p T δ s b
  have hr : Tendsto (fun j => (R j:ℝ)/M p j) atTop (𝓝 δ) := rankSites_limit p hT hb ht
  have hl : Tendsto (fun j => (L j:ℝ)/M p j) atTop (𝓝 0) := by
    have hu := (rankLag_limit p hT hb ht hd hs).mul (lag_over_block p hT)
    rw [mul_zero] at hu
    apply hu.congr'
    filter_upwards [(meshes p hT).2.1.eventually (eventually_gt_atTop 0)] with j hj
    rw [← mul_div_assoc,div_mul_cancel₀ _ hj.ne']
  have hv := hr.add ((tendsto_const_nhds (x := (b:ℝ)+2)).div_atTop (physical_scales p).2)
  have hu := hl.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (physical_scales p).2)
  rw [add_zero] at hv hu
  have hh : δ < (√δ+a)^2 := by nlinarith [sq_sqrt hd.le,mul_pos (sqrt_pos.mpr hd) ha]
  filter_upwards [p.survival,(physical_scales p).2.eventually (eventually_gt_atTop 0),
    hv.eventually (gt_mem_nhds hh),hu.eventually (gt_mem_nhds (sq_pos_of_pos ha)),
    hl.eventually_lt (hr.const_mul a) (mul_pos ha hd)] with j hq hm h₁ h₂ h₃
  have hq' := sub_pos.mpr hq.2
  have hw : w p j ^ 2 = (1-p.q j)*M p j := sq_sqrt (mul_nonneg hq'.le hm.le)
  change (R j:ℝ)/M p j + ((b:ℝ)+2)/M p j < _ at h₁
  change (L j:ℝ)/M p j + 2/M p j < _ at h₂
  rw [← add_div,div_lt_iff₀ hm] at h₁ h₂
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hm] at h₃
  refine ⟨h₃.le,?_,?_⟩
  · rw [mul_pow,hw,add_assoc]
    exact (mul_le_mul_of_nonneg_right h₁.le hq'.le).trans_eq (by ring)
  rw [mul_pow,hw]
  exact (mul_le_mul_of_nonneg_right h₂.le hq'.le).trans_eq (by ring)


run_cmd do
  for result in #[``rank_controls] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
