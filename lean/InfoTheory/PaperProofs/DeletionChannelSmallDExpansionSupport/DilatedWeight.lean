import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MovingZero

/-! The analytic prefactor stays close to its value at zero on each shrinking disk. The inverse scales have the growth required by the saddle estimate. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {G : ℂ → ℂ} {c b : ℝ} {s : ℕ → ℝ}

theorem scale_close (h : AnalyticAt ℂ G 0) (hh : G 0 = (c:ℂ)) (hc : 0 < c)
    (ht : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ k in atTop, NearScale (fun z : ℂ => G (s k*z)) c := by
  have he : ∀ᶠ z : ℂ in 𝓝 0, ‖G z-c‖ < c/8 :=
    (h.continuousAt.sub_const (c:ℂ)).norm.eventually
      (gt_mem_nhds (by rw [hh,sub_self,norm_zero]; positivity))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (h.eventually_analyticAt.and he)
  have hs : Tendsto (fun k => |s k| * 2) atTop (𝓝 0) := by simpa using ht.abs.mul_const 2
  filter_upwards [hs.eventually (gt_mem_nhds hr)] with k hk
  have ha (z : ℂ) (hz : z ∈ disk2) := hr' (show (s k:ℂ)*z ∈ Metric.ball (0:ℂ) r by
    rw [Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) hk)
  refine ⟨hc,?_,fun z hz => (ha z hz).2.le⟩
  intro z hz
  exact (ha z hz).1.comp (f := fun w : ℂ => s k*w) (analyticAt_const.mul analyticAt_id)

def cut (N : ℕ) (f : ℕ → ℝ) (k : ℕ) := if k < N then 0 else f k

theorem inverse_regular (hb : 0 < b) (h : Tendsto s atTop (𝓝 1)) (N : ℕ)
    (hn : 2 ≤ N) (hs : ∀ k ≥ N, 0 < s k) :
    RegularWeight (cut N (fun k => (radial b k * s k)⁻¹)) b := by
  refine ⟨hb,?_,?_⟩
  · intro k
    by_cases hk : k < N
    · simp [cut,hk]
    have ht := radial_pos hb (show 1 < k by omega)
    have hp := hs k (by omega)
    simp only [cut,ite_eq_right hk]
    positivity
  have ht := (tendsto_const_nhds (x:=b)).div h one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hl : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hp := log_pos hl
  have hu := hs k hk
  simp only [cut,ite_eq_right (not_lt.mpr hk),radial,Pi.div_apply]
  field_simp

open Lean in
run_cmd do
  for nm in #[``scale_close,``inverse_regular] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
