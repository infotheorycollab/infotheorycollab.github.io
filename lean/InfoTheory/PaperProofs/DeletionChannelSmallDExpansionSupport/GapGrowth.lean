import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapSize

/-! The factorial capacity bound preserves the sharp root limit and reverses the eventual coefficient sign when the benchmark rate is subtracted. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {f g : ℕ → ℝ} {K u : ℝ}

theorem gap_growth (hg : ∀ n, 1 ≤ n → |g n| ≤ K^n * n.factorial) (hk : 0 < K)
    (hu : 0 < u) (h : Tendsto (normalizedRoot (fun n => |f n|)) atTop (𝓝 u))
    (hs : ∀ᶠ n in atTop, 0 < (-1:ℝ)^(n+1) * f n) :
    (∀ᶠ n in atTop, 0 < (-1:ℝ)^n * (g n-f n)) ∧
    Tendsto (normalizedRoot (fun n => |g n-f n|)) atTop (𝓝 u) := by
  have he := factorial_small hg hk hu h
  constructor
  · filter_upwards [he,hs] with n hn ht
    have hx : |f n| = (-1:ℝ)^(n+1)*f n := by
      conv => rhs; rw [← abs_of_pos ht]
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hy := neg_le_abs ((-1:ℝ)^n*g n)
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hy
    rw [pow_succ] at hx
    linarith [abs_nonneg (f n)]
  have hn (n) := abs_nonneg (f n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scale_root h hn (by norm_num : (0:ℝ)<1/2))
    (scale_root h hn (by norm_num : (0:ℝ)<2)) (compare_root ?_) (compare_root ?_)
  · filter_upwards [he] with n hb
    have hh := abs_sub (f n-g n) (-g n)
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_sub_comm] at hh
    exact ⟨by positivity,by linarith⟩
  filter_upwards [he] with n hb
  exact ⟨abs_nonneg _,by linarith [abs_sub (g n) (f n),hn n]⟩

open Lean in
run_cmd do
  for nm in #[``gap_growth] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
