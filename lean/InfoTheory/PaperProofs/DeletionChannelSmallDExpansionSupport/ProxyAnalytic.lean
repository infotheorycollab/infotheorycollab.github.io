import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialPotential

/-! The normalized finite pressure deficit has a uniformly bounded holomorphic continuation. The normalization cancels the linear growth of the two block entropies. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Spectral Gevrey

variable {W : ℂ → List Bool → ℂ} {τ c R : ℝ} {L : ℕ}

def proxy (W : ℂ → List Bool → ℂ) (L : ℕ) (z : ℂ) :=
  finitePressure L z - ((1-z)*(trialKL W (7*L) z - trialKL W (7*L+1) z +
    trialPotential W L z) - z*(log 2:ℝ))

def proxyBound := 4 + (2*((4*(2+π)+4*(2+π))+2) + log 2)

theorem ProxyWindow.proxy_disk (h : ProxyWindow W τ c R L) :
    DiskBound (proxy W L) R proxyBound := by
  have ha := h.kl_disk (show 7*L ≤ 7*L+1 by omega)
  have hb := h.kl_disk le_rfl
  have hv := h.potential_disk
  have hp := finite_holomorphic h.large
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨h.scale,by unfold proxyBound; positivity,?_,?_⟩
  · intro z hz
    have ht := hp.1 z (le_trans hz h.radius)
    exact ht.sub (((analyticAt_const.sub analyticAt_id).mul
      (((ha.analytic z hz).sub (hb.analytic z hz)).add (hv.analytic z hz))).sub
        (analyticAt_id.mul analyticAt_const))
  intro z hz
  have ht : ‖z‖ ≤ 1 := hz.trans h.tiny.le
  have hs : ‖1-z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  unfold proxy proxyBound
  refine (norm_sub_le _ _).trans (add_le_add (hp.2 z (hz.trans h.radius))
    ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_mul]
    exact mul_le_mul hs ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (ha.bound z hz) (hb.bound z hz)))
        (hv.bound z hz))) (norm_nonneg _) (by norm_num)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  exact mul_le_of_le_one_left hl.le ht

open Lean in
run_cmd do
  for nm in #[``ProxyWindow.proxy_disk] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
