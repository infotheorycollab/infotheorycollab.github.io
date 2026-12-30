import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.CapChain
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Lune

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

theorem Z_limit :
    Tendsto (fun m : ℕ => Z (m+1) * √(((m:ℝ)+1)/(2*π))) atTop (𝓝 1) := by
  have hh : Tendsto (fun m : ℕ => √(1 + 1/(m:ℝ))) atTop (𝓝 1) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1).sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have h := (normalization (n:=m+1) (by omega)).1
    push_cast at h
    apply le_trans _ (mul_le_mul_of_nonneg_right h.le (sqrt_nonneg _))
    rw [← sqrt_mul (by positivity)]
    rw [show 2*π/((m:ℝ)+1)*((m+1)/(2*π)) = 1 by field_simp, sqrt_one]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have h := (normalization (n:=m+1) (by omega)).2
    push_cast at h
    rw [add_sub_cancel_right] at h
    apply (mul_le_mul_of_nonneg_right h.le (sqrt_nonneg _)).trans
    rw [← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    exact le_of_eq (by field_simp)

theorem volume_limit :
    Tendsto (fun m : ℕ => (v m/v (m+1))*√(2*π*((m:ℝ)+1))/(m+2)) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => 1/((m:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hh := Z_limit.mul ((tendsto_const_nhds (x := (1:ℝ))).sub h)
  rw [sub_zero, mul_one] at hh
  apply hh.congr'
  filter_upwards with m
  change Z (m+1) * √(((m:ℝ)+1)/(2*π)) * (1-1/(m+2)) = _
  rw [volume_normalization, show ((m:ℝ)+1)/(2*π) = 2*π*(m+1)/(2*π)^2 by field_simp,
    sqrt_div (by positivity), sqrt_sq (by positivity)]
  field_simp
  <;> ring

def lead (m : ℕ) (t : ℝ) :=
  (√(1-t^2))^(m+2) / (√(2*π*((m:ℝ)+1)) * t)

def slicedLune (m : ℕ) (t a : ℝ) :=
  v m / v (m+1) * (body m t - missing m t (1/(2*a)))

variable {t a : ℝ}

theorem normalized {U : ℕ → ℝ} {r : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : Tendsto (fun m => t * U m / moment m t) atTop (𝓝 r)) :
    Tendsto (fun m => (v m / v (m+1) * U m) / lead m t) atTop (𝓝 r) := by
  have hh := volume_limit.mul h
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards with m
  simp only [lead, moment]
  have hp : 0 < 1-t^2 := by nlinarith
  have hv := v_pos (m+1)
  field_simp

theorem cap_limit (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun m => cap (m+1) t / lead m t) atTop (𝓝 1) := by
  simpa only [cap, Nat.add_sub_cancel, body] using normalized (U:=fun m => body m t) ht ht'
    (moment_tendsto ht ht')

theorem lune_limit (ht : 0 < t) (ht' : t < 1) (ha : 0 < a) :
    Tendsto (fun m => slicedLune m t a / lead m t) atTop (𝓝 (1/(1+2*a*t))) := by
  have h := normalized (U:=fun m => body m t - missing m t (1/(2*a))) ht ht'
    (lune_tendsto ht ht' (by positivity : 0 < 1/(2*a)))
  rw [show 1/(2*a)/(t+1/(2*a)) = 1/(1+2*a*t) by field_simp; ring] at h
  exact h

theorem lune_ratio (ht : 0 < t) (ht' : t < 1) (ha : 0 < a) :
    Tendsto (fun m => slicedLune m t a / cap (m+1) t) atTop (𝓝 (1/(1+2*a*t))) := by
  have h := (lune_limit ht ht' ha).div (cap_limit ht ht') one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards with m
  have hp : 0 < 1-t^2 := by nlinarith
  exact div_div_div_cancel_right₀ (by unfold lead; positivity : lead m t ≠ 0) _ _

open Lean in
run_cmd do
  for result in [``Z_limit, ``volume_limit, ``normalized, ``cap_limit, ``lune_limit, ``lune_ratio] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
