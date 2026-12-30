import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ZoomBudget
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ScoreScale

/-! On a shrinking disk the tilted score is uniformly bounded in the coefficient range, and at the last length it approaches the affine limit. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open scoped Topology

variable {B ε M : ℝ} {k : ℕ} {z w : ℂ} {T : ℂ → ℂ}

def scoreCap (B M : ℝ) := 1+M*(10/B)*(2+|center|)

theorem ZoomBudget.score (h : ZoomBudget B ε k z w)
    (hm : 0 ≤ M) (ht : ‖T z‖ ≤ M*‖z‖) : ScoreBound center (T z) k (scoreCap B M) := by
  have hl : 0 ≤ log k := zero_le_one.trans h.log_lb
  apply score_scale center h.log_lb
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (k:ℝ)*log k)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.cost hm

theorem ZoomBudget.linear (h : ZoomBudget B ε k z w) (_hp : 0 < B) (he : 0 ≤ ε)
    (hm : 0 ≤ M) (ht : ‖T z‖ ≤ M*‖z‖) (hz : T 0 = 0) (hs : ‖dslope T 0 z - B‖ ≤ ε) :
    ‖(1+T z*centered center (k-1))-(w+1)‖ ≤ (10/B + M*|center|)*ε := by
  have hL : 0 ≤ log k := zero_le_one.trans h.log_lb
  have hc : centered center (k-1) = k*log k-center*k := by
    have := h.length
    simp [centered,Nat.cast_sub (by omega : 1 ≤ k)]
  have hd : z * dslope T 0 z = T z := by simpa using sub_smul_dslope_of_zero hz z
  rw [hc,← h.exact_scale]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [show 1+T z*((k:ℂ)*(log k:ℝ) - (center:ℂ)*k) -
      ((B:ℂ)*z*(k*(log k:ℝ))+1) =
      (dslope T 0 z-B)*(z*((k:ℂ)*(log k:ℝ)))-T z*((center:ℂ)*k) by rw [← hd]; ring]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Complex.norm_natCast,Real.norm_eq_abs,abs_of_nonneg hL]
  refine (add_le_add (mul_le_mul hs h.cost (by positivity) he)
    (mul_le_mul_of_nonneg_right ht (by positivity))).trans ?_
  linarith [mul_le_mul_of_nonneg_left h.small (show 0 ≤ M*|center| by positivity)]

theorem slope_error (hd : HasDerivAt T (B:ℂ) 0) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 0, ‖dslope T 0 z - B‖ ≤ ε := by
  have ht := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto
  rw [dslope_same,hd.deriv] at ht
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ he)] with z hz
  exact le_of_lt (by simpa [Metric.mem_ball,dist_eq_norm] using hz)

open Lean in
run_cmd do
  for nm in #[``ZoomBudget.score,``ZoomBudget.linear,``slope_error] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
