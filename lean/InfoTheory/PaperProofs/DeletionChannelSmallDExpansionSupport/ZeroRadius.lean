import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GrowthScale

/-! Positive normalized root growth forces the power series to diverge at every nonzero complex argument. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

theorem zero_radius {c : ℕ → ℝ} {u : ℝ} (hu : 0 < u)
    (h : Tendsto (normalizedRoot (fun m => |c m|)) atTop (𝓝 u))
    (z : ℂ) (hz : z ≠ 0) :
    ¬Summable (fun m : ℕ => (c (m+1):ℂ)*z^(m+1)) := by
  intro hs
  have hh : Summable (fun m : ℕ => (c m:ℂ)*z^m) := (summable_nat_add_iff 1).mp hs
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hL := h.pos_mul_atTop hu (ht.atTop_mul_atTop₀ (tendsto_log_atTop.comp ht))
  have hw : ∀ᶠ m in atTop, 1 ≤ (normalizedRoot (fun n => |c n|) m *
      ((m:ℝ)*log m)) * ‖z‖ :=
    (hL.atTop_mul_const (norm_pos_iff.mpr hz)).eventually (eventually_ge_atTop 1)
  obtain ⟨m,hm,hb,hx⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (hw.and (hh.tendsto_atTop_zero.norm.eventually (gt_mem_nhds
      (by simp : ‖(0:ℂ)‖ < (1:ℝ)))))).exists
  have hc : (1:ℝ) < m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hl := log_pos hc
  rw [normalizedRoot,div_mul_cancel₀ _ (by positivity)] at hb
  have hn := one_le_pow₀ hb (n:=m)
  rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg _),inv_mul_cancel₀ hp.ne',
    Real.rpow_one] at hn
  change ‖(c m:ℂ)*z^m‖ < 1 at hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow] at hx
  exact hx.not_ge hn

open Lean in
run_cmd do
  for nm in #[``zero_radius] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
