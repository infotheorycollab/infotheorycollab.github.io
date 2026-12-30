import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorSpatialNorm

/-! Size estimates for the fractional spatial window and its norm error. -/

open scoped ENNReal
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_spatial_window_volume {d B : ℝ} (hB : 1 ≤ B) :
    let S := {x : ℝ | Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    volume.real S ≤ 5 * B := by
  intro S
  let H := (12 / 5 : ℝ) * Real.sqrt B
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hsub : S ⊆ Icc (-H) H := fun _ hx => abs_le.mp hx.2
  have hI : volume (Icc (-H) H) = ENNReal.ofReal (2 * H) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hvol : volume.real S ≤ 2 * H := by
    unfold Measure.real
    have hfin : volume (Icc (-H) H) ≠ ∞ := by rw [hI]; exact ENNReal.ofReal_lt_top.ne
    have h := ENNReal.toReal_mono hfin (measure_mono hsub)
    rwa [hI, ENNReal.toReal_ofReal (by positivity)] at h
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hs : Real.sqrt B ≤ B :=
    Real.sqrt_le_iff.mpr ⟨hB₀, by nlinarith only [hB, mul_nonneg (sub_nonneg.mpr hB) hB₀]⟩
  dsimp only [H] at hvol
  linarith only [hvol, hs, hB₀]

theorem fractional_spatial_error_sq {B d E M : ℝ} (hB : 1 ≤ B)
    (hE : 0 ≤ E) (hM : 0 ≤ M) (hEM : E ≤ M * B) :
    let S := {x : ℝ | Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    ((1 / 100 : ℝ) + E * Real.sqrt (volume.real S)) ^ 2 ≤ (1 + 10 * M ^ 2) * B ^ 3 := by
  intro S
  have hV : 0 ≤ volume.real S := ENNReal.toReal_nonneg
  have hV' : volume.real S ≤ 5 * B := fractional_spatial_window_volume (d := d) hB
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hs := mul_le_mul (pow_le_pow_left₀ hE hEM 2) hV' hV (sq_nonneg _)
  rw [← Real.sq_sqrt hV, ← mul_pow] at hs
  have h₁ : 1 ≤ B ^ 3 := one_le_pow₀ hB
  nlinarith only [hs, h₁, sq_nonneg ((1 / 100 : ℝ) - E * Real.sqrt (volume.real S))]

/-- The square-integral triangle inequality used to recover the norm of
either spatial factor from its centered approximation error. -/
theorem spatial_sq_norm_add {S : Set ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x => u x ^ 2) S) (hv : IntegrableOn (fun x => v x ^ 2) S)
    (hu_meas : AEStronglyMeasurable u (volume.restrict S))
    (hv_meas : AEStronglyMeasurable v (volume.restrict S)) :
    IntegrableOn (fun x => (u x + v x) ^ 2) S ∧
      Real.sqrt (∫ x in S, (u x + v x) ^ 2) ≤
        Real.sqrt (∫ x in S, u x ^ 2) + Real.sqrt (∫ x in S, v x ^ 2) := by
  have hmeas := hu_meas.add hv_meas
  constructor
  · refine ((hu.add hv).const_mul 2).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u x + v x))]
    dsimp only [Pi.add_apply]
    nlinarith only [sq_nonneg (u x - v x)]
  · let f (i : ℕ) := if i = 0 then u else v
    have hf (i : ℕ) : IntegrableOn (fun x => f i x ^ 2) S := by
      by_cases hi : i = 0 <;> simp [f, hi, hu, hv]
    have hfm (i : ℕ) : AEStronglyMeasurable (f i) (volume.restrict S) := by
      by_cases hi : i = 0 <;> simp [f, hi, hu_meas, hv_meas]
    have hcross (i j : ℕ) : IntegrableOn (fun x => f i x * f j x) S :=
      ((hf i).add (hf j)).mono' ((hfm i).mul (hfm j)) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        dsimp only [Pi.add_apply]
        nlinarith only [sq_nonneg (|f i x| - |f j x|), sq_abs (f i x), sq_abs (f j x)])
    have h := sqrt_integral_sum_sq_le (Finset.range 2) (fun i _ => hf i)
      (fun i _ j _ => hcross i j)
    simpa [Finset.sum_range_succ, f] using h

/-- Recover the weighted spatial norm after the energy bound has been closed. -/
theorem fractional_gaussian_norm_closing {B d M K : ℝ} {F R : ℝ → ℝ}
    (hB : 1 ≤ B) (hM : 0 ≤ M) (hK : 0 ≤ K) (hF : Integrable (fun x => F x ^ 2))
    (hFbound : (∫ x, F x ^ 2) ≤ K * B ^ 5) :
    let S := {x : ℝ | Real.sqrt (d * B) ≤ |x| ∧ |x| ≤ (12 / 5 : ℝ) * Real.sqrt B}
    let C := 2 * Real.sqrt K + Real.sqrt (1 + 10 * M ^ 2)
    AEStronglyMeasurable F (volume.restrict S) →
    AEStronglyMeasurable R (volume.restrict S) →
    IntegrableOn (fun x => R x ^ 2) S →
    Real.sqrt (∫ x in S, R x ^ 2) ≤ (1 / 20 : ℝ) * Real.sqrt (∫ x, F x ^ 2) +
      ((1 / 100 : ℝ) + M * B * Real.sqrt (volume.real S)) →
    IntegrableOn (fun x => (F x + R x) ^ 2) S ∧
      Real.sqrt (∫ x, F x ^ 2) ≤ C * B ^ (5 / 2 : ℝ) ∧
      Real.sqrt (∫ x in S, (F x + R x) ^ 2) ≤ C * B ^ (5 / 2 : ℝ) ∧
      (∫ x in S, (F x + R x) ^ 2) ≤ C ^ 2 * B ^ 5 := by
  intro S C hFm hRm hR hRnorm
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let A := (1 / 100 : ℝ) + M * B * Real.sqrt (volume.real S)
  let A₀ := 1 + 10 * M ^ 2
  let sB := B ^ (5 / 2 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hsB : 0 < sB := Real.rpow_pos_of_pos hB₀ _
  have hsBsq : sB ^ 2 = B ^ (5 : ℕ) := by
    dsimp only [sB]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB₀.le]
    norm_num
  have hFlocal : Real.sqrt (∫ x in S, F x ^ 2) ≤ Real.sqrt (∫ x, F x ^ 2) :=
    Real.sqrt_le_sqrt (setIntegral_le_integral hF (Eventually.of_forall fun _ => sq_nonneg _))
  have hF' : Real.sqrt (∫ x, F x ^ 2) ≤ Real.sqrt K * sB := by
    have hb := Real.sqrt_le_sqrt hFbound
    rwa [← hsBsq, Real.sqrt_mul hK, Real.sqrt_sq hsB.le] at hb
  have hB₃ : B ^ 3 ≤ B ^ 5 := by
    rw [show B ^ 5 = B ^ 3 * B ^ 2 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)
  have hA_sq : A ^ 2 ≤ A₀ * B ^ 3 :=
    fractional_spatial_error_sq hB (by positivity) hM le_rfl
  have hA_bound : A ≤ Real.sqrt A₀ * sB := by
    have h := Real.sqrt_le_sqrt (hA_sq.trans (mul_le_mul_of_nonneg_left hB₃ hA₀))
    rwa [Real.sqrt_sq hA, ← hsBsq, Real.sqrt_mul hA₀, Real.sqrt_sq hsB.le] at h
  have hnorm := spatial_sq_norm_add hF.integrableOn hR hFm hRm
  have hsum : Real.sqrt (∫ x in S, (F x + R x) ^ 2) ≤ C * sB := by
    have hD := hRnorm.trans (add_le_add
      (mul_le_mul_of_nonneg_left hF' (by norm_num)) hA_bound)
    have h := hnorm.2.trans (add_le_add (hFlocal.trans hF') hD)
    change _ ≤ (2 * Real.sqrt K + Real.sqrt A₀) * sB
    nlinarith only [h, mul_nonneg (Real.sqrt_nonneg K) hsB.le]
  refine ⟨hnorm.1, hF'.trans (mul_le_mul_of_nonneg_right ?_ hsB.le), hsum, ?_⟩
  · dsimp only [C]
    linarith only [Real.sqrt_nonneg K, Real.sqrt_nonneg A₀]
  · have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_pow, hsBsq] at h

run_cmd do
  for result in #[``fractional_spatial_window_volume, ``fractional_spatial_error_sq,
      ``spatial_sq_norm_add, ``fractional_gaussian_norm_closing] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
