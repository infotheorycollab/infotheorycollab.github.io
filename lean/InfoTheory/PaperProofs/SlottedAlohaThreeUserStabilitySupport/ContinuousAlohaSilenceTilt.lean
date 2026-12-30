import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaAssociation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Lean.Util.CollectAxioms

/-! Normalization and the weighted covariance identity for the actual
one-coordinate silence tilt of a queue law. -/

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ctSilence_range {m : ℕ} (p : Fin m → I) (j : Fin m) (q : AlohaCTState m) :
    ordinaryAlohaSilence p q j ∈ Icc (0 : ℝ) 1 := by
  unfold ordinaryAlohaSilence
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨sub_nonneg.mpr (p j).2.2, sub_le_self _ (p j).2.1⟩

private theorem ctSilence_anti {m : ℕ} (p : Fin m → I) (j : Fin m) :
    Antitone (fun q : AlohaCTState m => ordinaryAlohaSilence p q j) := by
  intro q r h
  by_cases hq : q j = 0
  · simpa only [ordinaryAlohaSilence, ite_eq_left hq] using (ctSilence_range p j r).2
  · have hr : r j ≠ 0 := fun hz => hq (Nat.eq_zero_of_le_zero (hz ▸ h j))
    simp [ordinaryAlohaSilence, hq, hr]

/-- Normalized Radon–Nikodym density of the stationary silence tilt. -/
def alohaCTSilenceTiltDensity {m : ℕ} (π : ProbabilityMeasure (AlohaCTState m))
    (p : Fin m → I) (j : Fin m) (q : AlohaCTState m) : ℝ≥0∞ :=
  ENNReal.ofReal (ordinaryAlohaSilence p q j /
    (∫ x, ordinaryAlohaSilence p x j ∂(π : Measure (AlohaCTState m))))

/-- A positive silence moment normalizes the tilt to a probability law. -/
theorem aloha_ct_silence_tilt_probability {m : ℕ} (π : ProbabilityMeasure (AlohaCTState m))
    (p : Fin m → I) (j : Fin m)
    (hZ : 0 < ∫ x, ordinaryAlohaSilence p x j ∂(π : Measure (AlohaCTState m))) :
    IsProbabilityMeasure ((π : Measure (AlohaCTState m)).withDensity (alohaCTSilenceTiltDensity π p j)) := by
  let μ := (π : Measure (AlohaCTState m))
  let Y := fun x : AlohaCTState m => ordinaryAlohaSilence p x j
  let Z := ∫ x, Y x ∂μ
  have hi : Integrable Y μ :=
    Integrable.of_bound AEStronglyMeasurable.of_discrete 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ctSilence_range p j x).1]
      exact (ctSilence_range p j x).2)
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x, ENNReal.ofReal (Y x / Z) ∂μ) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z)
    (Filter.Eventually.of_forall fun x => div_nonneg (ctSilence_range p j x).1 hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- Integrating under the normalized silence tilt gives the original
integral weighted by the user’s silence probability and divided by its mean. -/
theorem aloha_ct_silence_tilt_integral {m : ℕ} (π : ProbabilityMeasure (AlohaCTState m))
    (p : Fin m → I) (j : Fin m)
    (hZ : 0 < ∫ x, ordinaryAlohaSilence p x j ∂(π : Measure (AlohaCTState m)))
    (f : AlohaCTState m → ℝ) :
    (∫ q, f q ∂((π : Measure (AlohaCTState m)).withDensity (alohaCTSilenceTiltDensity π p j))) =
      (∫ q, ordinaryAlohaSilence p q j * f q ∂(π : Measure (AlohaCTState m))) /
        (∫ x, ordinaryAlohaSilence p x j ∂(π : Measure (AlohaCTState m))) := by
  unfold alohaCTSilenceTiltDensity
  rw [integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_div]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal
    (div_nonneg (ctSilence_range p j x).1 hZ.le), smul_eq_mul]
  ring

/-- Association of the normalized tilt gives the unnormalized weighted
silence inequality used for each pair of other coordinates. -/
theorem aloha_ct_silence_tilt_covariance {m : ℕ} (π ν : ProbabilityMeasure (AlohaCTState m))
    (p : Fin m → I) (j i k : Fin m)
    (hZ : 0 < ∫ x, ordinaryAlohaSilence p x j ∂(π : Measure (AlohaCTState m)))
    (hν : (ν : Measure (AlohaCTState m)) =
      (π : Measure (AlohaCTState m)).withDensity (alohaCTSilenceTiltDensity π p j))
    (hassoc : alohaCTAssociated ν) :
    let Y l := fun x : AlohaCTState m => ordinaryAlohaSilence p x l
    (∫ x, Y j x * Y i x ∂(π : Measure (AlohaCTState m))) *
      (∫ x, Y j x * Y k x ∂(π : Measure (AlohaCTState m))) ≤
      (∫ x, Y j x * (Y i x * Y k x) ∂(π : Measure (AlohaCTState m))) *
        (∫ x, Y j x ∂(π : Measure (AlohaCTState m))) := by
  intro Y
  let f := fun l (x : AlohaCTState m) => - Y l x
  have hf (l : Fin m) : IsCoordIncreasing (f l) :=
    fun x y h => neg_le_neg (ctSilence_anti p l (show x ≤ y from h))
  have hb (l : Fin m) : ∃ C, ∀ x, |f l x| ≤ C := by
    refine ⟨1, fun x => ?_⟩
    change |-ordinaryAlohaSilence p x l| ≤ 1
    rw [abs_neg, abs_of_nonneg (ctSilence_range p l x).1]
    exact (ctSilence_range p l x).2
  have h := hassoc (f i) (f k) (hf i) (hf k) (hb i) (hb k)
  rw [hν, aloha_ct_silence_tilt_integral π p j hZ (f i),
    aloha_ct_silence_tilt_integral π p j hZ (f k),
    aloha_ct_silence_tilt_integral π p j hZ (fun x => f i x * f k x)] at h
  let μ := (π : Measure (AlohaCTState m))
  let Z := ∫ x, Y j x ∂μ
  change ((∫ x, Y j x * f i x ∂μ) / Z) * ((∫ x, Y j x * f k x ∂μ) / Z) ≤
    (∫ x, Y j x * (f i x * f k x) ∂μ) / Z at h
  have hneg (l : Fin m) : (∫ x, Y j x * f l x ∂μ) = -(∫ x, Y j x * Y l x ∂μ) := by
    simp only [f, mul_neg, integral_neg]
  have hprod : (∫ x, Y j x * (f i x * f k x) ∂μ) = ∫ x, Y j x * (Y i x * Y k x) ∂μ := by
    simp only [f, neg_mul_neg]
  rw [hneg i, hneg k, hprod, div_mul_div_comm, neg_mul_neg, ← pow_two] at h
  have hmul := (div_le_div_iff₀ (pow_pos hZ 2) hZ).mp h
  exact le_of_mul_le_mul_right (by nlinarith only [hmul]) hZ

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_silence_tilt_probability, ``aloha_ct_silence_tilt_integral,
      ``aloha_ct_silence_tilt_covariance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
