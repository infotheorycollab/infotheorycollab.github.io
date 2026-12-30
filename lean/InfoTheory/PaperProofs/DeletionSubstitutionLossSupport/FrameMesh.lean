import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameLoss
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Typical
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
noncomputable section

def frameSize (p : Path) (η : ℝ) (j : ℕ) := max 1 ⌈η * w p j⌉₊
instance (p : Path) (η : ℝ) (j : ℕ) : NeZero (frameSize p η j) :=
  ⟨(show 0 < frameSize p η j from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)).ne'⟩

theorem frame_ratio (p : Path) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => (frameSize p η j:ℝ)/w p j) atTop (𝓝 η) := by
  have hw := (physical_scales p).1
  have hh := (tendsto_const_nhds (x := η)).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hw)
  rw [add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [hw.eventually (eventually_gt_atTop 0)] with j hj
    rw [le_div_iff₀ hj]
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  · filter_upwards [hw.eventually (eventually_gt_atTop 0)] with j hj
    have he : 0 < ⌈η*w p j⌉₊ := Nat.ceil_pos.mpr (by positivity)
    rw [div_le_iff₀ hj,add_mul,div_mul_cancel₀ _ hj.ne',frameSize,max_eq_right he]
    exact (Nat.ceil_lt_add_one (by positivity)).le

theorem crop_negligible (p : Path) {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ j in atTop, 2*(frameSize p η j:ℝ)*revealed (p.ρ j) ≤ ε := by
  have hp := p.bias.mono_right nhdsWithin_le_nhds
  have hs := (scales_tendsto (d := fun j => 1-p.q j) (ρ := p.ρ)
    (by
      filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hj h
      exact ⟨sub_pos.mpr hj.2,sub_lt_self _ hj.1,h⟩)
    hp p.regime).1
  have ht := ((frame_ratio p hη).const_mul 2).mul (hs.pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he),p.survival,p.bias.eventually self_mem_nhdsWithin,
    hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (physical_scales p).1.eventually (eventually_gt_atTop 0)] with j hj hq hr hu hw
  have hr' : 0 < p.ρ j := hr
  have hb : revealed (p.ρ j) ≤ p.ρ j ^ 2 := by
    have hh := (abs_le.mp (revealed_taylor hr'.le (by linarith))).2
    nlinarith [mul_le_mul_of_nonneg_left (show p.ρ j ^2 ≤ 1/16 by nlinarith) (sq_nonneg (p.ρ j))]
  refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) (le_trans ?_ hj.le)
  have h := scales_exact (sub_pos.mpr hq.2) hr'
  have heq : p.ρ j ^2 * w p j = scale (1-p.q j) (p.ρ j)^2 := h.2.2.1.trans h.2.1
  rw [← heq]
  exact le_of_eq (by field_simp)

end

run_cmd do
  for result in #[``frame_ratio, ``crop_negligible] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
