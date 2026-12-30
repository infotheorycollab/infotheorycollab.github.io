import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Geometry

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Metric intervalIntegral

def cone (n : ℕ) (t : ℝ) : Set (ℝ × E n) :=
  {p | p.1^2 + ‖p.2‖^2 < 1 ∧ t*√(p.1^2+‖p.2‖^2) < p.1}

def crossRadius (t x : ℝ) := min (x * (√(1-t^2)/t)) (√(1-x^2))

variable {t x : ℝ}

theorem cross_low (ht : 0 < t) (hu : t < 1) (hx : x ∈ Set.Icc 0 t) :
    crossRadius t x = x*(√(1-t^2)/t) := by
  have hp : 0 ≤ 1-t^2 := by nlinarith
  have hx' : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  apply min_eq_left
  rw [← sq_le_sq₀ (mul_nonneg hx.1 (by positivity)) (sqrt_nonneg _), mul_pow,
    div_pow, sq_sqrt hp, sq_sqrt hx']
  field_simp
  nlinarith [hx.1,hx.2]

theorem cross_high (ht : 0 < t) (hu : t < 1) (hx : x ∈ Set.Icc t 1) :
    crossRadius t x = √(1-x^2) := by
  have hp : 0 ≤ 1-t^2 := by nlinarith
  have hx' : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  apply min_eq_right
  rw [← sq_le_sq₀ (sqrt_nonneg _) (mul_nonneg (ht.le.trans hx.1) (by positivity)), mul_pow,
    div_pow, sq_sqrt hp, sq_sqrt hx']
  field_simp
  nlinarith [hx.1]

theorem cone_slice (n : ℕ) (ht : 0 < t) (hu : t < 1) (hx : 0 < x) :
    Prod.mk x ⁻¹' cone n t = ball (0:E n) (crossRadius t x) := by
  ext z
  change x^2+‖z‖^2<1 ∧ t*√(x^2+‖z‖^2) < x ↔ _
  have hp : 0 < 1-t^2 := by nlinarith
  rw [mem_ball, dist_zero_right, crossRadius, lt_min_iff, and_comm,
    lt_sqrt (norm_nonneg z), ← lt_div_iff₀' ht,
    sqrt_lt' (by positivity), ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
    mul_pow, div_pow, div_pow, sq_sqrt hp.le]
  apply and_congr
  · field_simp
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem cone_volume (n : ℕ) [NeZero n] (ht : 0 < t) (hu : t < 1) :
    volume.real (cone n t) =
      (t * slice n t / ((n:ℝ)+1) + body n t) * v n := by
  have hs : MeasurableSet (cone n t) := by unfold cone; measurability
  have hb : ∀ p ∈ cone n t, p.1 ∈ Set.Ioc 0 1 ∧ ‖p.2‖ ≤ 1 := by
    rintro p ⟨h₁,h₂⟩
    exact ⟨⟨lt_of_le_of_lt (by positivity) h₂, by nlinarith [sq_nonneg ‖p.2‖]⟩,
      by nlinarith [sq_nonneg p.1]⟩
  have hc : Continuous (fun x => crossRadius t x ^ n) := by unfold crossRadius; fun_prop
  have hf : ∀ x ∈ Set.Ioc (0:ℝ) 1, volume.real (Prod.mk x ⁻¹' cone n t) =
      crossRadius t x ^ n * v n := by
    intro x hx
    rw [cone_slice n ht hu hx.1]
    exact volume_ball n _ (show 0 ≤ crossRadius t x from le_min (mul_nonneg hx.1.le (by positivity)) (sqrt_nonneg _))
  rw [fubini_slice zero_le_one hs hb hf, intervalIntegral.integral_mul_const, ← integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1)]
  congr 1
  apply congrArg₂ (·+·)
  · have he : (∫ x in (0:ℝ)..t, crossRadius t x ^ n) =
        ∫ x in (0:ℝ)..t, x^n * (√(1-t^2)/t)^n := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht.le] at hx
      simp only [cross_low ht hu hx,mul_pow]
    rw [he,intervalIntegral.integral_mul_const,integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,
      div_pow, pow_succ t n, slice]
    field_simp
  · apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hu.le] at hx
    simp only [slice,cross_high ht hu hx]

open Lean in
run_cmd do
  for result in [``cross_low, ``cross_high, ``cone_slice, ``cone_volume] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
