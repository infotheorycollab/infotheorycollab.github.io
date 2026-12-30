import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OddTests

/-! If a pressure deficit is nonnegative on both real segments of a shrinking disk and fits a cubic on the positive segment, its leading term cannot be odd. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular

variable {n : ℕ}

open Filter Gevrey
open scoped Topology

theorem reflected_samples {a b c C D : ℝ} {F : ℕ → ℂ → ℂ} {R : ℕ → ℝ}
    (ht : Tendsto R atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, DiskBound (F n) (R n) C ∧ 4*(R n)^5 ≤ R n/2 ∧
      (∀ x : ℝ, |x| ≤ R n → 0 ≤ (F n x).re) ∧
      ∀ x : ℝ, 0 < x → x ≤ 4*(R n)^5 →
        |(F n x).re - cubicEval 0 a b c x| ≤ D*(R n)^16) :
    OddTests a b c := by
  refine ⟨⟨max D (49*D + 25600*C),R,ht,?_⟩⟩
  filter_upwards [he] with n hn
  obtain ⟨h,hs,hp,hw⟩ := hn
  have hr := h.radius
  have hx : 0 < (R n)^5 := pow_pos hr _
  have hg : |(R n)^5| ≤ R n := by rw [abs_of_pos hx]; linarith
  have hb := cubic_lower h hs (hp _ (by rwa [abs_neg])) hw
  have hm := (abs_le.mp (hw _ hx (by linarith))).2
  refine ⟨hr,?_,?_⟩
  · linarith [hp _ hg,mul_le_mul_of_nonneg_right
      (le_max_left D (49*D+25600*C)) (pow_nonneg hr.le 16)]
  exact le_trans (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _))
    (pow_nonneg hr.le _)) hb

open Lean in
run_cmd do
  for nm in #[``reflected_samples] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
