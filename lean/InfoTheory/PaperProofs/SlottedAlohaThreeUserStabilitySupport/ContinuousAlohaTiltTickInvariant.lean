import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaFiniteTiltHarris
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Lean.Util.CollectAxioms

/-! Exact stationary invariance for the uniformized tilted queue chain. -/

open MeasureTheory Filter Finset unitInterval
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- One actual tick in the finite gate uniformization. -/
def alohaCTFiniteTiltTickLaw {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (j : Fin m) (hj : (p j : ℝ) < 1) (q : AlohaCTState m) : PMF (AlohaCTState m) :=
  (alohaCTTiltMarkLaw rates p₁ p j hj).map (alohaCTTiltMarkUpdate rates p₁ p j hj q)

private theorem ct_tilt_tick_mass {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (j : Fin m) (hj : (p j : ℝ) < 1) (q r : AlohaCTState m) :
    (alohaCTFiniteTiltTickLaw rates p₁ p j hj q r).toReal =
      harrisMarkStep (fun z => (alohaCTTiltMarkLaw rates p₁ p j hj z).toReal)
        (alohaCTTiltMarkUpdate rates p₁ p j hj) (fun x => if x = r then 1 else 0) q := by
  classical
  let D := alohaCTTiltMarkLaw rates p₁ p j hj
  let U := alohaCTTiltMarkUpdate rates p₁ p j hj q
  let F := ({r} : Set (AlohaCTState m)).indicator (fun _ => (1 : ℝ))
  have hF : Measurable F := Measurable.of_discrete
  have hU : Measurable U := Measurable.of_discrete
  change ((D.map U) r).toReal = _
  calc
    _ = (D.map U).toMeasure.real {r} := by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r)]
    _ = ∫ x, F x ∂(D.map U).toMeasure := (integral_indicator_one (measurableSet_singleton r)).symm
    _ = ∫ z, F (U z) ∂D.toMeasure := by
      have hMap : D.toMeasure.map U = (D.map U).toMeasure := PMF.toMeasure_map U D hU
      rw [← hMap, integral_map_of_stronglyMeasurable hU hF.stronglyMeasurable]
    _ = _ := by
      rw [PMF.integral_eq_sum]
      simp only [F, U, D, Set.indicator, Set.mem_singleton_iff, smul_eq_mul, harrisMarkStep]

private theorem ct_singleton_series {X : Type*} [DecidableEq X] (x : X) (c : ℝ) :
    Summable (fun y => if x = y then c else 0) ∧ (∑' y, if x = y then c else 0) = c := by
  have he (y : X) (h : y ≠ x) : (if x = y then c else 0) = 0 := by simp [h.symm]
  exact ⟨summable_of_ne_finset_zero (s := {x}) (fun y h => he y (by simpa using h)),
    (tsum_eq_single x he).trans (by simp)⟩

private theorem ct_jump_rate_sum {m : ℕ} (B D : Fin m → AlohaCTState m → ℝ) (q : AlohaCTState m) :
    Summable (alohaCTJumpRate B D q) ∧
      (∑' r, alohaCTJumpRate B D q r) = ∑ i, (B i q + D i q) := by
  classical
  let S := Finset.univ.image (fun i => alohaCTBirthPoint i q) ∪
    Finset.univ.image (fun i => alohaCTDeathPoint i q)
  have hs : Summable (alohaCTJumpRate B D q) := by
    apply summable_of_ne_finset_zero (s := S)
    intro r hr
    unfold alohaCTJumpRate
    apply Finset.sum_eq_zero
    intro i _
    have hb : alohaCTBirthPoint i q ≠ r := by
      intro he
      apply hr
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
    have hd : alohaCTDeathPoint i q ≠ r := by
      intro he
      apply hr
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
    simp [hb, hd]
  refine ⟨hs, ?_⟩
  unfold alohaCTJumpRate
  rw [Summable.tsum_finsetSum (fun i _ =>
    (ct_singleton_series (alohaCTBirthPoint i q) (B i q)).1.add
      (ct_singleton_series (alohaCTDeathPoint i q) (D i q)).1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Summable.tsum_add (ct_singleton_series (alohaCTBirthPoint i q) (B i q)).1
    (ct_singleton_series (alohaCTDeathPoint i q) (D i q)).1,
    (ct_singleton_series (alohaCTBirthPoint i q) (B i q)).2,
    (ct_singleton_series (alohaCTDeathPoint i q) (D i q)).2]

private theorem ct_tilt_jump_diagonal_zero {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (q : AlohaCTState m) :
    alohaCTJumpRate (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) q q = 0 := by
  unfold alohaCTJumpRate
  apply Finset.sum_eq_zero
  intro i _
  have hb : alohaCTBirthPoint i q ≠ q := by
    intro h
    have he := congrFun h i
    simp [alohaCTBirthPoint] at he
  rw [ite_eq_right hb, zero_add]
  by_cases hi : q i = 0
  · simp [alohaCTTiltedDeath, ordinaryAlohaSilence, hi]
  · have hd : alohaCTDeathPoint i q ≠ q := by
      intro h
      have he := congrFun h i
      simp only [alohaCTDeathPoint, ite_true] at he
      omega
    rw [ite_eq_right hd]

private theorem ct_tilt_clock_pos {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I) (j : Fin m) :
    0 < alohaCTTiltGateClockRate rates p j := by
  let : Nonempty (Fin m) := ⟨j⟩
  unfold alohaCTTiltGateClockRate alohaCTTiltGateCap
  have hδ : 0 ≤ 1 - (p j : ℝ) := sub_nonneg.mpr (p j).2.2
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by positivity) hδ))

/-- The full tick probabilities are the off-diagonal generator rates
divided by the clock intensity, with the remaining probability retained
at the current state. -/
theorem aloha_ct_tilt_tick_mass_formula {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1) (q y : AlohaCTState m) :
    (alohaCTFiniteTiltTickLaw rates p₁ p j hj q y).toReal =
      alohaCTJumpRate (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) q y /
        alohaCTTiltGateClockRate rates p j +
        if q = y then
          1 - (∑ i, (alohaCTTiltedBirth rates p j i q + alohaCTTiltedDeath p₁ p j i q)) /
            alohaCTTiltGateClockRate rates p j
        else 0 := by
  classical
  let K := alohaCTFiniteTiltTickLaw rates p₁ p j hj q
  let J := alohaCTJumpRate (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) q
  let R := alohaCTTiltGateClockRate rates p j
  let A := ∑ i, (alohaCTTiltedBirth rates p j i q + alohaCTTiltedDeath p₁ p j i q)
  have hR := ct_tilt_clock_pos rates p j
  have hoff (r : AlohaCTState m) (hr : q ≠ r) : R * (K r).toReal = J r := by
    unfold K R J
    rw [ct_tilt_tick_mass]
    exact aloha_ct_tilt_gate_exact_jump_rate rates p₁ p j hj q r hr
  have hdiag : J q = 0 := ct_tilt_jump_diagonal_zero rates p₁ p j q
  have hAll (r : AlohaCTState m) : R * (K r).toReal = J r + if q = r then R * (K q).toReal else 0 := by
    by_cases hr : q = r
    · subst r
      simp [hdiag]
    · rw [ite_eq_right hr, add_zero, hoff r hr]
  obtain ⟨hsJ, hsumJ⟩ := ct_jump_rate_sum (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) q
  change Summable J at hsJ
  change (∑' r, J r) = A at hsumJ
  obtain ⟨hsD, hsumD⟩ := ct_singleton_series q (R * (K q).toReal)
  have hsumK : (∑' r, (K r).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq K.apply_ne_top, K.tsum_coe, ENNReal.toReal_one]
  have hdiagK : (K q).toReal = 1 - A / R := by
    have hh : R = A + R * (K q).toReal := by
      calc
        R = ∑' r, R * (K r).toReal := by rw [tsum_mul_left, hsumK, mul_one]
        _ = ∑' r, (J r + if q = r then R * (K q).toReal else 0) := tsum_congr hAll
        _ = _ := by rw [Summable.tsum_add hsJ hsD, hsumD, hsumJ]
    apply mul_right_cancel₀ hR.ne'
    rw [sub_mul, one_mul, div_mul_cancel₀ A hR.ne']
    linarith only [hh]
  change (K y).toReal = J y / R + if q = y then 1 - A / R else 0
  by_cases hy : q = y
  · subst y
    simp [hdiag, hdiagK]
  · rw [ite_eq_right hy, add_zero, eq_div_iff hR.ne', mul_comm, hoff y hy]

/-- Positive generator edges are supported by the exact tilted tick law. -/
theorem aloha_ct_tilt_jump_supported {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1) {q y : AlohaCTState m}
    (h : 0 < alohaCTJumpRate (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) q y) :
    y ∈ (alohaCTFiniteTiltTickLaw rates p₁ p j hj q).support := by
  have hqy : q ≠ y := by
    intro he
    subst y
    exact h.ne' (ct_tilt_jump_diagonal_zero rates p₁ p j q)
  have hp : 0 < (alohaCTFiniteTiltTickLaw rates p₁ p j hj q y).toReal := by
    rw [aloha_ct_tilt_tick_mass_formula rates p₁ p j hj q y, ite_eq_right hqy, add_zero]
    exact div_pos h (ct_tilt_clock_pos rates p j)
  change alohaCTFiniteTiltTickLaw rates p₁ p j hj q y ≠ 0
  exact (ENNReal.toReal_pos_iff.mp hp).1.ne'

/-- Balanced tilted generator flux makes the corresponding probability
law invariant under the actual finite gate tick. -/
theorem aloha_ct_finite_tilt_tick_invariant {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (ν : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux ν (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j)) :
    let P := (ν : Measure (AlohaCTState m)).toPMF
    P.bind (alohaCTFiniteTiltTickLaw rates p₁ p j hj) = P := by
  classical
  intro P
  let K := alohaCTFiniteTiltTickLaw rates p₁ p j hj
  let J := alohaCTJumpRate (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j)
  let R := alohaCTTiltGateClockRate rates p j
  let A := fun q => ∑ i, (alohaCTTiltedBirth rates p j i q + alohaCTTiltedDeath p₁ p j i q)
  let w := fun x => (P x).toReal
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((P.bind K).apply_ne_top y) (P.apply_ne_top y)).mp
  let e := fun x => if y = x then w y * (1 - A y / R) else 0
  obtain ⟨hsE, hsumE⟩ := ct_singleton_series y (w y * (1 - A y / R))
  change Summable e at hsE
  change (∑' x, e x) = w y * (1 - A y / R) at hsumE
  have hsW : Summable (fun x => w x * (K x y).toReal) := by
    have hfin : (∑' x, (P x) * K x y) ≠ ∞ := by
      rw [← PMF.bind_apply]
      exact (P.bind K).apply_ne_top y
    simpa only [w, ENNReal.toReal_mul] using ENNReal.summable_toReal hfin
  have hpoint (x : AlohaCTState m) : w x * (K x y).toReal = w x * J x y / R + e x := by
    change w x * (alohaCTFiniteTiltTickLaw rates p₁ p j hj x y).toReal = _
    rw [aloha_ct_tilt_tick_mass_formula]
    by_cases hxy : x = y
    · subst x
      simp only [ite_true, e]
      change w y * (J y y / R + (1 - A y / R)) = _
      ring
    · simp only [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), add_zero, e]
      change w x * (J x y / R) = w x * J x y / R
      exact (mul_div_assoc _ _ _).symm
  have hsJ : Summable (fun x => w x * J x y / R) := by
    refine (hsW.sub hsE).congr fun x => ?_
    change w x * (K x y).toReal - e x = _
    rw [hpoint, add_sub_cancel_right]
  have hFluxSum : (∑' x, w x * J x y) = w y * A y := hflux y
  change ((P.bind K) y).toReal = w y
  calc
    _ = ∑' x, w x * (K x y).toReal := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (P.apply_ne_top x)
        ((K x).apply_ne_top y))]
      simp only [w, ENNReal.toReal_mul]
    _ = ∑' x, (w x * J x y / R + e x) := tsum_congr hpoint
    _ = w y := by
      rw [Summable.tsum_add hsJ hsE, tsum_div_const, hFluxSum, hsumE]
      ring

/-- The silence-normalized law is invariant for the tilted tick,
given physical stationary generator balance. -/
theorem aloha_ct_normalized_tilt_tick_invariant {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)) :
    let ν := (alohaCTNormalizedSilenceTilt π p j hj : Measure (AlohaCTState m)).toPMF
    ν.bind (alohaCTFiniteTiltTickLaw rates p₁ p j hj) = ν := by
  exact aloha_ct_finite_tilt_tick_invariant rates p₁ p j hj (alohaCTNormalizedSilenceTilt π p j hj)
    (aloha_ct_tilted_stationary_balance rates p₁ p j hj π (alohaCTNormalizedSilenceTilt π p j hj)
      (aloha_ct_mean_silence_pos π p j hj) rfl hflux)

/-- Every state charged by the normalized tilt has a positive-weight
finite mark word that moves it to empty. -/
theorem aloha_ct_tilt_positive_drain_words {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hclass : AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p))
    (x : AlohaCTState m)
    (hx : 0 < (alohaCTNormalizedSilenceTilt π p j hj : Measure (AlohaCTState m)).real {x}) :
    ∃ word : List (AlohaCTTiltGateMark m),
      (∀ z ∈ word, 0 < (alohaCTTiltMarkLaw rates p₁ p j hj z).toReal) ∧
      word.foldl (alohaCTTiltMarkUpdate rates p₁ p j hj) x = 0 := by
  let ν := alohaCTNormalizedSilenceTilt π p j hj
  have hZ := aloha_ct_mean_silence_pos π p j hj
  have hσ : 0 < ordinaryAlohaSilence p x j := by
    unfold ordinaryAlohaSilence
    split_ifs
    · exact zero_lt_one
    · exact sub_pos.mpr hj
  change 0 < (ν : Measure (AlohaCTState m)).real {x} at hx
  rw [aloha_ct_silence_tilt_singleton π ν p j hZ rfl x, div_pos_iff_of_pos_right hZ,
    mul_pos_iff_of_pos_right hσ] at hx
  let D := alohaCTTiltMarkLaw rates p₁ p j hj
  let U := alohaCTTiltMarkUpdate rates p₁ p j hj
  let Edge := fun q r => 0 < alohaCTJumpRate (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) q r
  have hword {q r : AlohaCTState m} (hpath : Relation.ReflTransGen Edge q r) :
      ∃ word : List (AlohaCTTiltGateMark m), (∀ z ∈ word, 0 < (D z).toReal) ∧
        word.foldl U q = r := by
    induction hpath with
    | refl => exact ⟨[], by simp, rfl⟩
    | @tail s t hpath hstep ih =>
      obtain ⟨word, hpos, hend⟩ := ih
      have hrate := (aloha_ct_tilted_jump_positive_iff rates p₁ p j hj s t).mpr hstep
      have hs : t ∈ (D.map (U s)).support := aloha_ct_tilt_jump_supported rates p₁ p j hj hrate
      rw [PMF.mem_support_map_iff] at hs
      obtain ⟨z, hz, hzt⟩ := hs
      refine ⟨word ++ [z], ?_, ?_⟩
      · intro z' hz'
        rcases List.mem_append.mp hz' with hw | hw
        · exact hpos z' hw
        · have hEq : z' = z := List.mem_singleton.mp hw
          subst z'
          exact ENNReal.toReal_pos hz (D.apply_ne_top z)
      · rw [List.foldl_append, hend]
        exact hzt
  exact hword (hclass.2 x ((hclass.1 x).mp hx))

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_tilt_tick_mass_formula, ``aloha_ct_tilt_jump_supported,
      ``aloha_ct_finite_tilt_tick_invariant, ``aloha_ct_normalized_tilt_tick_invariant,
      ``aloha_ct_tilt_positive_drain_words] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
