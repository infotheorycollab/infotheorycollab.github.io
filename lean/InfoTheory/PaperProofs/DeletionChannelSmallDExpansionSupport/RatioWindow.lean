import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RatioGerm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MovingZero

/-! The normalized length-indexed coefficients meet the common analytic and real-axis hypotheses of the moving-zero criterion. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter Set
open scoped Topology

variable {T : ℂ → ℂ} {t : ℝ → ℝ} {B : ℝ}

def RatioLimit (T : ℂ → ℂ) (B : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ ≤ 10 →
    ‖ratio T (k-1) ((radial B k:ℂ)*z) - (z+1)‖ ≤ ε

theorem on_zoom {P : ℂ → Prop} (hp : 0 < B) (h : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ ≤ 10 → P ((radial B k:ℂ)*z) := by
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [((radial_limit hp).norm.mul_const 10).eventually
    (gt_mem_nhds (by simpa using hr))] with k hk z hz
  apply hm
  rw [Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_real]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz (norm_nonneg _)) hk

theorem ratio_window (hp : 0 < B) (ha : AnalyticAt ℂ T 0) (hz : T 0 = 0)
    (hm : ∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ)) (h : RatioLimit T B) :
    ∀ᶠ k in atTop, RootWindow (fun z => ratio T (k-1) ((radial B k:ℂ)*z)) (1/8) := by
  have hr : ∀ᶠ z : ℂ in 𝓝 0, T (z.re:ℂ) = (t z.re:ℂ) :=
    (show Tendsto Complex.re (𝓝 0) (𝓝 0) by
      simpa using (Complex.continuous_re.tendsto 0)).eventually hm
  filter_upwards [on_zoom hp (ratio_germ ha hz),on_zoom hp hr,h _ (by norm_num : (0:ℝ)<1/8)]
    with k hk hu hv
  refine ⟨fun z hz' => ?_,by simp [ratio_zero hz],fun x hx => ?_,hv,le_rfl⟩
  · exact (hk z hz' _).comp (f:=fun z : ℂ => (radial B k:ℂ)*z) (analyticAt_const.mul analyticAt_id)
  have ht := hu x (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hx.1,hx.2])
  rw [← Complex.ofReal_mul,Complex.ofReal_re] at ht
  rw [← Complex.ofReal_mul,ratio,ht,← Complex.conj_eq_iff_im]
  rw [map_mul,output_axis,map_pow,map_ofNat]

open Lean in
run_cmd do
  for nm in #[``on_zoom,``ratio_window] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
