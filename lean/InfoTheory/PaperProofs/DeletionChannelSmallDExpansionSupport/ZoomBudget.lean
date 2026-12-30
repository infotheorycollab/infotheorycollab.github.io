import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RatioWindow

/-! At the inverse length-log-length scale the length times the radius vanishes uniformly, while the extra logarithmic factor stays bounded. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {B ε : ℝ} {k : ℕ} {z w : ℂ}

structure ZoomBudget (B ε : ℝ) (k : ℕ) (z w : ℂ) : Prop where
  length : 1 < k
  log_lb : 1 ≤ log k
  small : k*‖z‖ ≤ ε
  cost : ‖z‖*((k:ℝ)*log k) ≤ 10/B
  exact_scale : (B:ℂ)*z*((k:ℂ)*(log k:ℝ)) = w

theorem zoom_budget (hp : 0 < B) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ w : ℂ, ‖w‖ ≤ 10 →
      ZoomBudget B ε k ((radial B k:ℂ)*w) w := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((10/B)/ε))] with k hk hl hu w hw
  change 1 ≤ log (k:ℝ) at hl
  change (10/B)/ε ≤ log (k:ℝ) at hu
  have hL : 0 < log k := by linarith
  have hK : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : ‖(radial B k:ℂ)*w‖*((k:ℝ)*log k) ≤ 10/B := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radial_pos hp hk),radial]
    field_simp
    exact hw
  refine ⟨hk,hl,?_,hc,?_⟩
  · apply le_of_mul_le_mul_right _ hL
    linarith [(div_le_iff₀ he).mp hu]
  rw [radial]
  simp only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hne : ((log k:ℝ):ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
  have hB : (B:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have hkC : (k:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
  field_simp

theorem path_slope {t : ℝ → ℝ} {T : ℂ → ℂ} (hb : HasDerivAt t B 0)
    (ha : AnalyticAt ℂ T 0) (hm : ∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ)) :
    HasDerivAt T (B:ℂ) 0 := by
  have hd := ha.differentiableAt.hasDerivAt
  have hh : HasDerivAt T (deriv T 0) ((0:ℝ):ℂ) := by simpa using hd
  have he := hh.comp_ofReal.unique (hb.ofReal_comp.congr_of_eventuallyEq hm)
  rwa [he] at hd

theorem linear_bound {F : ℂ → ℂ} (hd : DifferentiableAt ℂ F 0) (hz : F 0 = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z : ℂ in 𝓝 0, ‖F z‖ ≤ M*‖z‖ := by
  refine ⟨‖dslope F 0 0‖+1,by positivity,?_⟩
  filter_upwards [(continuousAt_dslope_same.mpr hd).norm.eventually
    (gt_mem_nhds (lt_add_one ‖dslope F 0 0‖))] with z h
  have he : z * dslope F 0 z = F z := by simpa using sub_smul_dslope_of_zero hz z
  rw [← he,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) (norm_nonneg _)

open Lean in
run_cmd do
  for nm in #[``zoom_budget,``path_slope,``linear_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
