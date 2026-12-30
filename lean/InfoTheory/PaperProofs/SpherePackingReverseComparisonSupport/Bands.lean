import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Direction
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Pick

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Metric
open scoped RealInnerProductSpace

variable {m : ℕ} {t : ℝ}

theorem body_bounds (m : ℕ) (ht : 0 < t) (hu : t < 1) :
    Z (m+2)/2 - t ≤ body m t ∧ body m t ≤ Z (m+2)/2 - t * slice m t := by
  have hc := (slice_cont m).intervalIntegrable (μ:=volume) 0 t
  have he := intervalIntegral.integral_add_adjacent_intervals hc
    ((slice_cont m).intervalIntegrable t 1)
  rw [half_integral] at he
  rw [Z, show m+2-1=m+1 by omega]
  unfold body
  have h₁ : (∫ x in (0:ℝ)..t, slice m x) ≤ ∫ _ in (0:ℝ)..t, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on ht.le hc intervalIntegrable_const
    intro x hx
    have hp : √(1-x^2) ≤ 1 :=
      (sqrt_le_iff).mpr ⟨zero_le_one, by nlinarith [sq_nonneg x]⟩
    exact pow_le_one₀ (sqrt_nonneg _) hp
  have h₂ : (∫ _ in (0:ℝ)..t, slice m t) ≤ ∫ x in (0:ℝ)..t, slice m x := by
    apply intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hc
    intro x hx
    exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt
      (sub_le_sub_left (pow_le_pow_left₀ hx.1 hx.2 2) _)) m
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h₁
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h₂
  constructor <;> linarith

theorem body_lower (m : ℕ) (ht : 0 < t) (hu : t < 1) :
    slice (m+2) t / ((m:ℝ)+2) ≤ body m t := by
  unfold body
  rw [slice, ← weighted ht.le hu m]
  apply intervalIntegral.integral_mono_on hu.le
    ((continuous_id'.mul (slice_cont m)).intervalIntegrable _ _)
    ((slice_cont m).intervalIntegrable _ _)
  intro x hx
  exact mul_le_of_le_one_left (pow_nonneg (sqrt_nonneg _) _) hx.2

theorem choose_cap (ht : 0 < t) (hu : t < 1)
    (S : Finset (H (m+2))) (hs : ∀ p ∈ S, ‖p‖ = 1) :
    ∃ u : H (m+2), ‖u‖ = 1 ∧ ∃ T : Finset (H (m+2)), T ⊆ S ∧
      body m t / Z (m+2) * S.card ≤ (T.card:ℝ) ∧ ∀ p ∈ T, t < ⟪u,p⟫ := by
  have hw : 0 < volume.real (window (m+2)) := by rw [window_volume]; exact v_pos _
  have hv (p : H (m+2)) (hp : p ∈ S) :
      body m t / Z (m+2) * volume.real (window (m+2)) ≤ volume.real (above p t) := by
    rw [window_volume, ← above_volume p (hs _ hp) ht hu, div_mul_cancel₀ _ (v_pos _).ne']
  obtain ⟨x,hx,T,hT,hc,hall⟩ := pick_many S hw (window_finite _) (fun p => above p t)
    (fun p hp => ⟨above_measurable p t,above_subset p t,hv p hp⟩)
  refine ⟨polar x,polar_unit hx,T,hT,hc,?_⟩
  intro p hp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  rw [polar,real_inner_smul_left,real_inner_comm,lt_inv_mul_iff₀ hn,mul_comm]
  exact (hall p hp).2

theorem choose_equator (ht : 0 < t) (hu : t < 1)
    (S : Finset (H (m+2))) (hs : ∀ p ∈ S, ‖p‖ = 1) :
    ∃ u : H (m+2), ‖u‖ = 1 ∧ ∃ T : Finset (H (m+2)), T ⊆ S ∧
      (2*t*slice m t / Z (m+2)) * S.card ≤ (T.card:ℝ) ∧ ∀ p ∈ T, |⟪u,p⟫| ≤ t := by
  let W := window (m+2)
  let U := fun p : H (m+2) => W \ (above p t ∪ above (-p) t)
  have hw : 0 < volume.real W := by unfold W; rw [window_volume]; exact v_pos _
  have hm : MeasurableSet W := measurableSet_ball.diff (measurableSet_singleton _)
  have hv (p : H (m+2)) (hp : p ∈ S) :
      (2*t*slice m t/Z (m+2)) * volume.real W ≤ volume.real (U p) := by
    have hh := measureReal_union_le (μ:=volume) (above p t) (above (-p) t)
    have h₁ := (div_eq_iff (v_pos _).ne').mp (above_volume p (hs _ hp) ht hu)
    have h₂ := (div_eq_iff (v_pos _).ne').mp
      (above_volume (-p) (by rw [norm_neg,hs _ hp]) ht hu)
    unfold U
    rw [measureReal_sdiff (Set.union_subset (above_subset p t) (above_subset (-p) t))
      ((above_measurable p t).union (above_measurable (-p) t)) (window_finite _)]
    unfold W
    rw [window_volume]
    have hz : 0 < Z (m+2) := wallis_pos _
    have he : 2*t*slice m t/Z (m+2) ≤ 1 - 2*(body m t/Z (m+2)) := by
      field_simp
      linarith [(body_bounds m ht hu).2]
    linarith [mul_le_mul_of_nonneg_right he (v_pos (m+3)).le]
  obtain ⟨x,hx,T,hT,hc,hall⟩ := pick_many S hw (window_finite _) U
    (fun p hp => ⟨hm.diff ((above_measurable p t).union (above_measurable (-p) t)),
      Set.sdiff_subset,hv p hp⟩)
  refine ⟨polar x,polar_unit hx,T,hT,hc,?_⟩
  intro p hp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  have h₁ : ‖x‖ < 1 := by simpa using hx.1
  have h₂ : ⟪p,x⟫ ≤ t*‖x‖ := not_lt.mp fun h => (hall p hp).2 (Or.inl ⟨h₁,h⟩)
  have h₃ : ⟪-p,x⟫ ≤ t*‖x‖ := not_lt.mp fun h => (hall p hp).2 (Or.inr ⟨h₁,h⟩)
  rw [inner_neg_left] at h₃
  rw [polar,real_inner_smul_left, real_inner_comm,abs_mul,abs_of_pos (inv_pos.mpr hn),
    inv_mul_le_iff₀ hn,abs_le]
  constructor <;> linarith

open Lean in
run_cmd do
  for result in [``body_bounds, ``body_lower, ``choose_cap, ``choose_equator] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
