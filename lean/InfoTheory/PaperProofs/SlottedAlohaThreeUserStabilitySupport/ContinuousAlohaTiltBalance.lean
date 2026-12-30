import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaSilenceTilt
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltedRates
import Lean.Util.CollectAxioms

/-! Stationary flux and the jump graph for the actual birth and death
rates after the one-coordinate silence time change. -/

open MeasureTheory unitInterval
open scoped BigOperators NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Increase one queue by one. -/
def alohaCTBirthPoint {m : ℕ} (i : Fin m) (q : AlohaCTState m) : AlohaCTState m :=
  fun j => q j + if j = i then 1 else 0

/-- Decrease one queue by one. The death rate is zero at an empty queue. -/
def alohaCTDeathPoint {m : ℕ} (i : Fin m) (q : AlohaCTState m) : AlohaCTState m :=
  fun j => q j - if j = i then 1 else 0

/-- The physical generator's combined birth and death intensity from one
queue state to another. -/
def alohaCTJumpRate {m : ℕ} (B D : Fin m → AlohaCTState m → ℝ) (q r : AlohaCTState m) : ℝ :=
  ∑ i, ((if alohaCTBirthPoint i q = r then B i q else 0) +
    (if alohaCTDeathPoint i q = r then D i q else 0))

/-- The departure rate of an ordinary queue in the physical model. -/
def alohaCTOrdinaryDeath {m : ℕ} (p₁ : I) (p : Fin m → I) (i : Fin m) (q : AlohaCTState m) : ℝ :=
  (1 - (p₁ : ℝ)) * ((1 - ordinaryAlohaSilence p q i) *
    ∏ k ∈ Finset.univ.erase i, ordinaryAlohaSilence p q k)

/-- Balance of incoming and outgoing probability flux at every queue
state for the specified birth and death generator. -/
def AlohaCTStationaryFlux {m : ℕ} (π : ProbabilityMeasure (AlohaCTState m))
    (B D : Fin m → AlohaCTState m → ℝ) : Prop :=
  ∀ q, (∑' x, (π : Measure (AlohaCTState m)).real {x} * alohaCTJumpRate B D x q) =
    (π : Measure (AlohaCTState m)).real {q} * ∑ i, (B i q + D i q)

/-- The normalized weighted law has the expected singleton masses. -/
theorem aloha_ct_silence_tilt_singleton {m : ℕ} (π ν : ProbabilityMeasure (AlohaCTState m))
    (p : Fin m → I) (j : Fin m)
    (hZ : 0 < ∫ q, ordinaryAlohaSilence p q j ∂(π : Measure (AlohaCTState m)))
    (hν : (ν : Measure (AlohaCTState m)) =
      (π : Measure (AlohaCTState m)).withDensity (alohaCTSilenceTiltDensity π p j))
    (q : AlohaCTState m) :
    (ν : Measure (AlohaCTState m)).real {q} =
      (π : Measure (AlohaCTState m)).real {q} * ordinaryAlohaSilence p q j /
        (∫ x, ordinaryAlohaSilence p x j ∂(π : Measure (AlohaCTState m))) := by
  let μ := (π : Measure (AlohaCTState m))
  let f := ({q} : Set (AlohaCTState m)).indicator fun _ => (1 : ℝ)
  calc
    _ = ∫ x, f x ∂(ν : Measure (AlohaCTState m)) :=
      (integral_indicator_one (measurableSet_singleton _)).symm
    _ = (∫ x, ordinaryAlohaSilence p x j * f x ∂μ) /
        (∫ x, ordinaryAlohaSilence p x j ∂μ) := by
      rw [hν, aloha_ct_silence_tilt_integral π p j hZ f]
    _ = _ := by
      congr 1
      rw [← integral_indicator_one (μ := μ) (measurableSet_singleton q), ← integral_mul_const]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x = q
      · subst x
        simp [f]
      · simp [f, Set.indicator, hx]

private theorem ct_scaled_jump_rate {m : ℕ} (B D : Fin m → AlohaCTState m → ℝ)
    (g : AlohaCTState m → ℝ) (q r : AlohaCTState m) :
    alohaCTJumpRate (fun i x => B i x / g x) (fun i x => D i x / g x) q r =
      alohaCTJumpRate B D q r / g q := by
  unfold alohaCTJumpRate
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hb : alohaCTBirthPoint i q = r <;>
    by_cases hd : alohaCTDeathPoint i q = r <;> simp [hb, hd, add_div]

/-- Scaling every outgoing rate by inverse silence preserves the positive
jump graph, provided the tilted coordinate has access probability below one. -/
theorem aloha_ct_tilted_jump_positive_iff {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1) (q r : AlohaCTState m) :
    0 < alohaCTJumpRate (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) q r ↔
    0 < alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) q r := by
  have hg : 0 < ordinaryAlohaSilence p q j := by
    unfold ordinaryAlohaSilence
    split_ifs
    · exact zero_lt_one
    · exact sub_pos.mpr hj
  change 0 < alohaCTJumpRate
    (fun i x => (rates i : ℝ) / ordinaryAlohaSilence p x j)
    (fun i x => alohaCTOrdinaryDeath p₁ p i x / ordinaryAlohaSilence p x j) q r ↔ _
  rw [ct_scaled_jump_rate, div_pos_iff_of_pos_right hg]

/-- The actual normalized silence tilt balances the time-changed
birth and death rates whenever the original queue law balances the
physical rates. -/
theorem aloha_ct_tilted_stationary_balance {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (π ν : ProbabilityMeasure (AlohaCTState m))
    (hZ : 0 < ∫ q, ordinaryAlohaSilence p q j ∂(π : Measure (AlohaCTState m)))
    (hν : (ν : Measure (AlohaCTState m)) =
      (π : Measure (AlohaCTState m)).withDensity (alohaCTSilenceTiltDensity π p j))
    (hstation : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)) :
    AlohaCTStationaryFlux ν (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) := by
  let g := fun q : AlohaCTState m => ordinaryAlohaSilence p q j
  let Z := ∫ q, g q ∂(π : Measure (AlohaCTState m))
  let B := fun i (_ : AlohaCTState m) => (rates i : ℝ)
  let D := alohaCTOrdinaryDeath p₁ p
  let w := fun q : AlohaCTState m => (π : Measure (AlohaCTState m)).real {q}
  have hg (q : AlohaCTState m) : 0 < g q := by
    unfold g ordinaryAlohaSilence
    split_ifs
    · exact zero_lt_one
    · exact sub_pos.mpr hj
  have hmass (q : AlohaCTState m) : (ν : Measure (AlohaCTState m)).real {q} = w q * g q / Z :=
    aloha_ct_silence_tilt_singleton π ν p j hZ hν q
  intro q
  change (∑' x, (ν : Measure (AlohaCTState m)).real {x} *
    alohaCTJumpRate (fun i x => B i x / g x) (fun i x => D i x / g x) x q) =
    (ν : Measure (AlohaCTState m)).real {q} * ∑ i, (B i q / g q + D i q / g q)
  simp_rw [hmass, ct_scaled_jump_rate, ← add_div, ← Finset.sum_div, aloha_ct_tilted_stationary_flux (hg _)]
  rw [tsum_div_const, hstation]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_silence_tilt_singleton, ``aloha_ct_tilted_jump_positive_iff,
      ``aloha_ct_tilted_stationary_balance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
