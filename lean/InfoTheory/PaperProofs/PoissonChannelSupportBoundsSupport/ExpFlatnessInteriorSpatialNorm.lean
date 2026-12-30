import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessMain

/-!
# From uniform local approximation to the squared-integral norm
-/

open scoped ENNReal
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- On a finite spatial window the error in the square-integral norm is at
most the uniform pointwise error times the square root of the volume. -/
theorem spatial_norm_of_uniform_remainder {S : Set ℝ} (hS : MeasurableSet S)
    (hvol : volume S < ∞) {F P : ℝ → ℝ}
    (hF_meas : AEStronglyMeasurable F (volume.restrict S))
    (hP_meas : AEStronglyMeasurable P (volume.restrict S))
    (hP : IntegrableOn (fun x => P x ^ 2) S) {E : ℝ} (hE : 0 ≤ E)
    (herr : ∀ x ∈ S, |F x - P x| ≤ E) :
    IntegrableOn (fun x => F x ^ 2) S ∧
      Real.sqrt (∫ x in S, F x ^ 2) ≤ Real.sqrt (∫ x in S, P x ^ 2) +
        E * Real.sqrt (volume.real S) := by
  let R (x : ℝ) := F x - P x
  have hR_meas : AEStronglyMeasurable R (volume.restrict S) := hF_meas.sub hP_meas
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hvol⟩
  have hR_sq (x : ℝ) (hx : x ∈ S) : R x ^ 2 ≤ E ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (R x)) (herr x hx) 2
  have hR : IntegrableOn (fun x => R x ^ 2) S :=
    (integrable_const (E ^ 2)).mono' ((continuous_pow 2).comp_aestronglyMeasurable hR_meas)
      ((ae_restrict_mem hS).mono fun x hx => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (R x))] using hR_sq x hx)
  have hR_norm : Real.sqrt (∫ x in S, R x ^ 2) ≤ E * Real.sqrt (volume.real S) := by
    have hmul : (∫ x in S, (E ^ 2 : ℝ)) = E ^ 2 * volume.real S := by
      simp [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hb := integral_mono_ae hR (integrable_const (E ^ 2))
      ((ae_restrict_mem hS).mono fun x hx => hR_sq x hx)
    rw [hmul] at hb
    exact (Real.sqrt_le_sqrt hb).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq hE])
  let f (i : ℕ) (x : ℝ) := if i = 0 then P x else R x
  have hf (i : ℕ) : IntegrableOn (fun x => f i x ^ 2) S := by
    by_cases hi : i = 0
    · simpa only [f, if_pos hi] using hP
    · simpa only [f, if_neg hi] using hR
  have hf_meas (i : ℕ) : AEStronglyMeasurable (f i) (volume.restrict S) := by
    by_cases hi : i = 0
    · simpa only [f, if_pos hi] using hP_meas
    · simpa only [f, if_neg hi] using hR_meas
  have hcross (i j : ℕ) : IntegrableOn (fun x => f i x * f j x) S :=
    ((hf i).add (hf j)).mono' ((hf_meas i).mul (hf_meas j)) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply]
      nlinarith only [sq_nonneg (|f i x| - |f j x|), sq_abs (f i x), sq_abs (f j x)])
  have hF : ∀ x, F x = P x + R x := fun _ => by dsimp [R]; ring
  constructor
  · refine ((hP.add hR).const_mul 2).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hF_meas) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (F x)), hF x]
    dsimp only [Pi.add_apply]
    nlinarith only [sq_nonneg (P x - R x)]
  · have hnorm := sqrt_integral_sum_sq_le (Finset.range 2) (fun i _ => hf i)
      (fun i _ j _ => hcross i j)
    simp [Finset.sum_range_succ, f] at hnorm
    simp_rw [hF]
    exact hnorm.trans (add_le_add le_rfl hR_norm)

run_cmd do
  let result := ``spatial_norm_of_uniform_remainder
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
