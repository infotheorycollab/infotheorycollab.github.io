import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GrowthScale

/-! An exponentially bounded term cannot cancel the tilted moments. Two-sided comparison gives the exact normalized root and eventual positivity. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {w f : ℕ → ℝ} {b c C K : ℝ}

theorem RegularWeight.absorption (h : RegularWeight w b) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ m : ℕ in atTop, K^m < weightedMoment w c m := by
  have hp : 0 < b/(exp 1*log 2) := div_pos h.pos (mul_pos (exp_pos _) (log_pos (by norm_num)))
  filter_upwards [eventually_gt_atTop (1:ℕ),(small_exp |K|).eventually_lt (h.weight_limit hc) hp]
    with m hm he
  have ht : (1:ℝ) < m := by exact_mod_cast hm
  have hn := log_pos ht
  rw [normalizedRoot,div_lt_div_iff_of_pos_right (by positivity)] at he
  have hg := h.weight_nonneg hc m
  have hh : K^m ≤ |K|^m := by rw [← abs_pow]; exact le_abs_self _
  refine hh.trans_lt ?_
  have hu := pow_lt_pow_left₀ he (abs_nonneg _) (by omega : m ≠ 0)
  rwa [rpow_inv_natCast_pow hg (by omega)] at hu

theorem RegularWeight.transfer (h : RegularWeight w b) (hc : 0 < c) (hC : 0 < C)
    (hs : ∀ᶠ m in atTop, weightedMoment w c m - K^m ≤ f m ∧
      f m ≤ weightedMoment w C m + K^m) :
    (∀ᶠ m in atTop, 0 < f m) ∧
    Tendsto (normalizedRoot f) atTop (𝓝 (b/(exp 1*log 2))) := by
  have ht : ∀ᶠ m in atTop, weightedMoment w (c/2) m < f m ∧
      f m < weightedMoment w (C+c/2) m := by
    filter_upwards [hs,h.absorption (half_pos hc) K] with m hm he
    simp only [weightedMoment,div_eq_mul_inv] at hm he ⊢
    constructor <;> linarith [hm.1,hm.2]
  have hp := h.weight_nonneg (half_pos hc)
  refine ⟨ht.mono (fun m hm => lt_of_le_of_lt (hp m) hm.1),?_⟩
  have hh (m : ℕ) (hm : 1 < m) (f g : ℕ → ℝ) (hf : 0 ≤ f m) (he : f m < g m) :
      normalizedRoot f m ≤ normalizedRoot g m := by
    have hn : (1:ℝ) < m := by exact_mod_cast hm
    have := log_pos hn
    exact div_le_div_of_nonneg_right (rpow_le_rpow hf he.le (by positivity)) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.weight_limit (half_pos hc))
    (h.weight_limit (add_pos hC (half_pos hc))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℕ),ht] with m hm he
    exact hh m hm _ _ (hp m) he.1
  filter_upwards [eventually_gt_atTop (1:ℕ),ht] with m hm he
  exact hh m hm _ _ ((hp m).trans he.1.le) he.2

open Lean in
run_cmd do
  for nm in #[``RegularWeight.absorption,``RegularWeight.transfer] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
