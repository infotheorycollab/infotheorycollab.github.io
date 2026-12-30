import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaStationaryTilt
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltBalance
import Lean.Util.CollectAxioms

/-! Application of the cited countable stationary Harris criterion to
the two physical time-changed queue generators. -/

open MeasureTheory Filter unitInterval
open scoped Topology BigOperators NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The positive stationary atoms are exactly the states reachable from
empty, and every such state communicates with empty. -/
def AlohaCTReachableStationaryClass {m : ℕ} (π : ProbabilityMeasure (AlohaCTState m))
    (B D : Fin m → AlohaCTState m → ℝ) : Prop :=
  let Reach := Relation.ReflTransGen (fun q r => 0 < alohaCTJumpRate B D q r)
  (∀ q, 0 < (π : Measure (AlohaCTState m)).real {q} ↔ Reach 0 q) ∧
    (∀ q, Reach 0 q → Reach q 0)

/-- The countable Harris theorem for a bounded-rate attractive birth and
death generator and the stationary convergence of its irreducible
positive recurrent class. Anantharam (1991), Lemma 4, supplies the
correlation theorem for comparable jumps. -/
def AlohaCTCountableStationaryHarrisInput : Prop :=
  ∀ {m : ℕ} (B D : Fin m → AlohaCTState m → ℝ) (π : ProbabilityMeasure (AlohaCTState m)),
    (∀ i q, 0 ≤ B i q ∧ 0 ≤ D i q) →
    (∀ i q, q i = 0 → D i q = 0) →
    (∀ i, Monotone (B i)) →
    (∀ i q r, q ≤ r → q i = r i → D i r ≤ D i q) →
    (∃ R : ℝ, ∀ q, (∑ i, (B i q + D i q)) ≤ R) →
    AlohaCTStationaryFlux π B D →
    AlohaCTReachableStationaryClass π B D →
    alohaCTAssociated π

private theorem ct_silence_pos {m : ℕ} (p : Fin m → I) (j : Fin m)
    (hj : (p j : ℝ) < 1) (q : AlohaCTState m) :
    0 < ordinaryAlohaSilence p q j := by
  unfold ordinaryAlohaSilence
  split_ifs
  · exact zero_lt_one
  · exact sub_pos.mpr hj

private theorem ct_tilted_class {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hclass : AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ))
      (alohaCTOrdinaryDeath p₁ p)) :
    AlohaCTReachableStationaryClass (alohaCTNormalizedSilenceTilt π p j hj)
      (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) := by
  let ν := alohaCTNormalizedSilenceTilt π p j hj
  have hz := aloha_ct_mean_silence_pos π p j hj
  have hmass (q : AlohaCTState m) :
      0 < (ν : Measure (AlohaCTState m)).real {q} ↔ 0 < (π : Measure (AlohaCTState m)).real {q} := by
    rw [aloha_ct_silence_tilt_singleton π ν p j hz rfl q, div_pos_iff_of_pos_right hz,
      mul_pos_iff_of_pos_right (ct_silence_pos p j hj q)]
  let J := fun q r => 0 < alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) q r
  let J' := fun q r => 0 < alohaCTJumpRate (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) q r
  have hjump (q r : AlohaCTState m) : J' q r ↔ J q r :=
    aloha_ct_tilted_jump_positive_iff rates p₁ p j hj q r
  have hreach (q r : AlohaCTState m) :
      Relation.ReflTransGen J' q r ↔ Relation.ReflTransGen J q r := by
    exact ⟨fun h => Relation.ReflTransGen.mono (fun x y => (hjump x y).mp) q r h,
      fun h => Relation.ReflTransGen.mono (fun x y => (hjump x y).mpr) q r h⟩
  change (∀ q, 0 < (ν : Measure (AlohaCTState m)).real {q} ↔ Relation.ReflTransGen J' 0 q) ∧
    (∀ q, Relation.ReflTransGen J' 0 q → Relation.ReflTransGen J' q 0)
  exact ⟨fun q => (hmass q).trans ((hclass.1 q).trans (hreach 0 q).symm),
    fun q h => (hreach q 0).mpr (hclass.2 q ((hreach 0 q).mp h))⟩

/-- The cited stationary Harris criterion applies to the physical
single-coordinate time change, including any unit access probabilities
at coordinates other than the tilted coordinate. -/
theorem aloha_ct_tilted_association_of_countable_harris
    (hHarris : AlohaCTCountableStationaryHarrisInput) {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p))
    (hclass : AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ))
      (alohaCTOrdinaryDeath p₁ p)) :
    alohaCTAssociated (alohaCTNormalizedSilenceTilt π p j hj) := by
  let ν := alohaCTNormalizedSilenceTilt π p j hj
  let B := alohaCTTiltedBirth rates p j
  let D := alohaCTTiltedDeath p₁ p j
  have hBD (i : Fin m) (q : AlohaCTState m) : 0 ≤ B i q ∧ 0 ≤ D i q := by
    have hs (l : Fin m) : 0 ≤ ordinaryAlohaSilence p q l ∧ ordinaryAlohaSilence p q l ≤ 1 := by
      unfold ordinaryAlohaSilence
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨sub_nonneg.mpr (p l).2.2, sub_le_self _ (p l).2.1⟩
    exact ⟨div_nonneg (rates i).2 (ct_silence_pos p j hj q).le,
      div_nonneg (mul_nonneg (sub_nonneg.mpr p₁.2.2)
        (mul_nonneg (sub_nonneg.mpr (hs i).2)
          (Finset.prod_nonneg fun l _ => (hs l).1))) (ct_silence_pos p j hj q).le⟩
  have hempty (i : Fin m) (q : AlohaCTState m) (hq : q i = 0) : D i q = 0 := by
    simp [D, alohaCTTiltedDeath, ordinaryAlohaSilence, hq]
  have hB (i : Fin m) : Monotone (B i) := (aloha_ct_tilted_birth_monotone rates p j i hj).1
  have hD (i : Fin m) (q r : AlohaCTState m) (h : q ≤ r) (hi : q i = r i) : D i r ≤ D i q :=
    aloha_ct_tilted_death_antitone p₁ p j i hj h hi
  have hbound : ∃ R : ℝ, ∀ q, (∑ i, (B i q + D i q)) ≤ R := by
    refine ⟨∑ i, ((rates i : ℝ) / (1 - (p j : ℝ)) + 1 / (1 - (p j : ℝ))), fun q => ?_⟩
    exact Finset.sum_le_sum fun i _ => add_le_add
      ((aloha_ct_tilted_birth_monotone rates p j i hj).2 q) (aloha_ct_tilted_death_bound p₁ p j i hj q)
  have hstation : AlohaCTStationaryFlux ν B D :=
    aloha_ct_tilted_stationary_balance rates p₁ p j hj π ν (aloha_ct_mean_silence_pos π p j hj) rfl hflux
  exact hHarris B D ν hBD hempty hB hD hbound hstation (ct_tilted_class rates p₁ p j hj π hclass)

/-- The physical fixed-access inclusion for three queues follows from
stationary generator balance and a stationary contention-epoch embedding.
The two tilted coordinates may be chosen to leave a unit-access coordinate
un-tilted. -/
theorem aloha_ct_three_fixed_rate_of_stationary_flux
    (hHarris : AlohaCTCountableStationaryHarrisInput)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (rates : Fin 3 → ℝ≥0) (p : Fin 3 → I)
    (Q A : Ω → Fin 3 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ 0 p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ l, Integrable (fun ω => (A ω l : ℝ)) μ)
    (hmean : ∀ l, (∫ ω, (A ω l : ℝ) ∂μ) = (rates l : ℝ))
    (π : ProbabilityMeasure (AlohaCTState 3))
    (hπ : (π : Measure (AlohaCTState 3)) = μ.map Q)
    (hstable : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p))
    (hclass : AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p))
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hip : (p i : ℝ) < 1) (hjp : (p j : ℝ) < 1) :
    (fun l => (rates l : ℝ)) ∈ hatLambda (fun l => (p l : ℝ)) ∧
      (fun l => (rates l : ℝ)) ∈ regionM 3 := by
  exact aloha_ct_three_fixed_rate_of_normalized_tilts μ rates p Q A hQ hA hstat hint hmean
    π hπ hstable ((hclass.1 0).mpr Relation.ReflTransGen.refl)
    i j k hij hik hjk hip hjp
    (aloha_ct_tilted_association_of_countable_harris hHarris rates 0 p i hip π hflux hclass)
    (aloha_ct_tilted_association_of_countable_harris hHarris rates 0 p j hjp π hflux hclass)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_tilted_association_of_countable_harris, ``aloha_ct_three_fixed_rate_of_stationary_flux] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
