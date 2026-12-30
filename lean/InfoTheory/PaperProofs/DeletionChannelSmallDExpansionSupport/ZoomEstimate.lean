import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ZoomScore
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MergeClose

/-! Combine thinning, merging and the first-order slope estimate for the normalized output at the final length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {B ε M N : ℝ} {k : ℕ} {z w : ℂ} {T : ℂ → ℂ}

def capRatio (B M : ℝ) := rawCap (scoreCap B M)
def zoomLoss (B M N : ℝ) :=
  (2*capRatio B M*(capRatio B M+1))*N + rawConstant (scoreCap B M) + (10/B + M*|center|)

theorem ZoomBudget.estimate (h : ZoomBudget B ε k z w) (hp : 0 < B) (he : 0 ≤ ε)
    (hu : ε ≤ 1/2) (hm : 0 ≤ M) (hn : 0 ≤ N) (ht : ‖T z‖ ≤ M*‖z‖)
    (hz : T 0 = 0) (hs : ‖dslope T 0 z - B‖ ≤ ε)
    (ha : ‖emptyRun T z‖ ≤ N*‖z‖) (hb : ‖emptyRun T z‖ ≤ 1/2)
    (hc : N*ε*capRatio B M ≤ 1/4) :
    ‖ratio T (k-1) z - (w+1)‖ ≤ zoomLoss B M N * ε := by
  have hk := h.length
  have hi : k-1 < k := by omega
  have hh := h.score hm ht
  have hx := h.small.trans hu
  have hK : 0 ≤ scoreCap B M := by unfold scoreCap; positivity
  have hR := rawConstant_nonneg hK
  have hC : 0 ≤ capRatio B M := add_nonneg hK hR
  have hv : k*‖emptyRun T z‖ ≤ N*ε := by
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (k:ℝ))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.small hn
  have hd : MergeControl T z k (capRatio B M) :=
    ⟨hC,fun _ hj => hh.cap hj hx,hb,(mul_le_mul_of_nonneg_right hv hC).trans hc⟩
  have hg := (hd.error hi).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hr := (hh.approx hi hx).trans (mul_le_mul_of_nonneg_left h.small hR)
  have hl := h.linear hp he hm ht hz hs
  have hw := (norm_sub_le_norm_sub_add_norm_sub (ratio T (k-1) z) (normRun T z (k-1))
    (1+T z*centered center (k-1))).trans (add_le_add hg hr)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1+T z*centered center (k-1)) _).trans
    ((add_le_add hw hl).trans_eq ?_)
  unfold zoomLoss
  ring

open Lean in
run_cmd do
  for nm in #[``ZoomBudget.estimate] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
