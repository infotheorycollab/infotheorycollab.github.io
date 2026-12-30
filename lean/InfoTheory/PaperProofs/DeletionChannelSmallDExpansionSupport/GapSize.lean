import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GrowthScale

/-! A factorially bounded sequence is eventually smaller in absolute value than half a sequence with positive normalized root limit. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {f g : ℕ → ℝ} {a K u : ℝ}

theorem scale_root (h : Tendsto (normalizedRoot f) atTop (𝓝 u)) (hf : ∀ n, 0 ≤ f n)
    (ha : 0 < a) :
    Tendsto (normalizedRoot (fun n => a*f n)) atTop (𝓝 u) := by
  have hh := (root_const ha).mul h
  rw [one_mul] at hh
  refine hh.congr (fun n => ?_)
  rw [normalizedRoot,normalizedRoot,mul_rpow ha.le (hf n),mul_div_assoc]

theorem factorial_small (hg : ∀ n, 1 ≤ n → |g n| ≤ K^n * n.factorial) (hk : 0 < K)
    (hu : 0 < u) (h : Tendsto (normalizedRoot (fun n => |f n|)) atTop (𝓝 u)) :
    ∀ᶠ n in atTop, |g n| < 1/2 * |f n| := by
  have hL := scale_root h (fun _ => abs_nonneg _) (show (0:ℝ) < 1/2 by norm_num)
  have hr : Tendsto (fun n : ℕ => K / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hr.eventually_lt hL hu,eventually_gt_atTop (1:ℕ)] with n he hn
  have ht : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl := log_pos ht
  rw [normalizedRoot,show K/log n = (K*n)/((n:ℝ)*log n) by field_simp,
    div_lt_div_iff_of_pos_right (by positivity)] at he
  have hh := pow_lt_pow_left₀ he (by positivity) (by omega : n ≠ 0)
  rw [mul_pow,Real.rpow_inv_natCast_pow (by positivity) (by omega)] at hh
  exact lt_of_le_of_lt ((hg n hn.le).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast n.factorial_le_pow) (by positivity))) hh

theorem compare_root (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) :
    ∀ᶠ n in atTop, normalizedRoot f n ≤ normalizedRoot g n := by
  filter_upwards [h,eventually_gt_atTop (1:ℕ)] with n hn he
  have hu : (1:ℝ)<n := by exact_mod_cast he
  have := log_pos hu
  exact div_le_div_of_nonneg_right (rpow_le_rpow hn.1 hn.2 (by positivity)) (by positivity)

open Lean in
run_cmd do
  for nm in #[``scale_root,``factorial_small,``compare_root] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
