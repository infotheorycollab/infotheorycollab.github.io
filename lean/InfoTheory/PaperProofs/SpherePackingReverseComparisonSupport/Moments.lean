import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.CapIntegral

/-! Elementary two-sided cap integral estimates from two consecutive weighted moments. -/
noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real intervalIntegral Filter Topology

def moment (m : ℕ) (t : ℝ) := (√(1-t^2))^(m+2)/((m:ℝ)+2)

variable {t : ℝ}

theorem moment_error (ht : 0 < t) (ht' : t < 1) (m : ℕ) :
    2*t^2 * (moment m t - t * ∫ x in t..1, slice m x) ≤
      (1-t^2) * moment m t - moment (m+2) t := by
  have hc (k : ℕ) : Continuous (fun x => x * slice k x) :=
    continuous_id'.mul (slice_cont k)
  have ha : Continuous (fun x => x * slice m x - t * slice m x) :=
    (hc m).sub (continuous_const.mul (slice_cont m))
  have hb : Continuous (fun x => (1-t^2) * (x * slice m x) - x * slice (m+2) x) :=
    (continuous_const.mul (hc m)).sub (hc (m+2))
  unfold moment
  rw [← weighted ht.le ht' m, ← weighted ht.le ht' (m+2), ← integral_const_mul,
    ← integral_sub (g:=fun x => t * slice m x) ((hc m).intervalIntegrable _ _)
      ((continuous_const.mul (slice_cont m)).intervalIntegrable _ _),
    ← integral_const_mul, ← integral_const_mul (1-t^2),
    ← integral_sub (f:=fun x => (1-t^2)*(x * slice m x)) ((continuous_const.mul (hc m)).intervalIntegrable _ _)
      ((hc (m+2)).intervalIntegrable _ _)]
  apply integral_mono_on ht'.le ((continuous_const.mul ha).intervalIntegrable _ _)
    (hb.intervalIntegrable _ _)
  intro x hx
  have hl := hx.1
  have hu := hx.2
  change 2*t^2 * (x * slice m x - t * slice m x) ≤
    (1-t^2) * (x * slice m x) - x * slice (m+2) x
  unfold slice
  rw [pow_add, sq_sqrt (by nlinarith : 0 ≤ 1-x^2)]
  have hp := mul_nonneg (mul_nonneg (sq_nonneg (x-t)) (by linarith : 0 ≤ x+2*t))
    (pow_nonneg (sqrt_nonneg (1-x^2)) m)
  linear_combination hp

theorem moment_pos (ht : 0 < t) (ht' : t < 1) (m : ℕ) : 0 < moment m t := by
  have hp : 0 < 1-t^2 := by nlinarith
  unfold moment
  positivity

theorem moment_ratio (ht : 0 < t) (ht' : t < 1) (m : ℕ) :
    1 - (1-t^2)/(t^2*((m:ℝ)+4)) ≤ t * (∫ x in t..1, slice m x) / moment m t ∧
    t * (∫ x in t..1, slice m x) / moment m t ≤ 1 := by
  have hp := moment_pos ht ht' m
  rw [le_div_iff₀ hp, div_le_one hp]
  constructor
  · have he : moment (m+2) t = moment m t * (1-t^2) * ((m:ℝ)+2)/(m+4) := by
      unfold moment
      push_cast
      rw [pow_add (√(1-t^2)) (m+2) 2, sq_sqrt (by nlinarith : 0 ≤ 1-t^2)]
      field_simp
      <;> ring
    have herr := moment_error ht ht' m
    rw [he] at herr
    field_simp at herr ⊢
    nlinarith only [herr]
  · have h := cap_weight ht ht' m
    rw [← div_div, le_div_iff₀ ht, mul_comm] at h
    exact h

theorem moment_tendsto (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun m : ℕ => t * (∫ x in t..1, slice m x) / moment m t) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => (1-t^2)/(t^2*((m:ℝ)+4))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun m => (moment_ratio ht ht' m).1) (fun m => (moment_ratio ht ht' m).2)

open Lean in
run_cmd do
  for result in [``moment_error, ``moment_pos, ``moment_ratio, ``moment_tendsto] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
