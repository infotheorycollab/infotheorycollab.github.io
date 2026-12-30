import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaGateClock
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltHarrisApplication
import Lean.Util.CollectAxioms

/-! A finite-mark uniformization of the physical time-changed generator. -/

open MeasureTheory Filter Finset unitInterval
open scoped Topology BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

abbrev AlohaCTTiltClockType (m : ℕ) := Bool × Fin m
abbrev AlohaCTTiltGateMark (m : ℕ) := AlohaCTTiltClockType m × ((Fin m → Bool) → Bool)

private def ct_occupancy_representative {m : ℕ} (b : Fin m → Bool) : AlohaCTState m :=
  fun i => if b i then 1 else 0

private theorem ct_representative_silence {m : ℕ} (p : Fin m → I) (q : AlohaCTState m) (i : Fin m) :
    ordinaryAlohaSilence p (ct_occupancy_representative (alohaQueueBusy q)) i =
      ordinaryAlohaSilence p q i := by
  by_cases hi : q i = 0 <;> simp [ct_occupancy_representative, alohaQueueBusy, ordinaryAlohaSilence, hi,
    Nat.pos_iff_ne_zero]

/-- A strict upper bound for each individual birth or death rate of the
time-changed chain. -/
def alohaCTTiltGateCap {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I) (j : Fin m) : ℝ :=
  1 + ((∑ i, (rates i : ℝ)) + 1) / (1 - (p j : ℝ))

private theorem ct_tilt_gate_cap_pos {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I) (j : Fin m) :
    0 < alohaCTTiltGateCap rates p j := by
  unfold alohaCTTiltGateCap
  exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by positivity) (sub_nonneg.mpr (p j).2.2))

/-- A true clock type is an arrival, and a false clock type is a departure. -/
def alohaCTTiltGateRate {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (j : Fin m) (l : AlohaCTTiltClockType m) (q : AlohaCTState m) : ℝ :=
  if l.1 then alohaCTTiltedBirth rates p j l.2 q else alohaCTTiltedDeath p₁ p j l.2 q

private theorem ct_tilt_gate_rate_range {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (l : AlohaCTTiltClockType m) (q : AlohaCTState m) :
    0 ≤ alohaCTTiltGateRate rates p₁ p j l q ∧
      alohaCTTiltGateRate rates p₁ p j l q ≤ alohaCTTiltGateCap rates p j := by
  have hδ : 0 < 1 - (p j : ℝ) := sub_pos.mpr hj
  have hs (i : Fin m) : 0 ≤ ordinaryAlohaSilence p q i ∧ ordinaryAlohaSilence p q i ≤ 1 := by
    unfold ordinaryAlohaSilence
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨sub_nonneg.mpr (p i).2.2, sub_le_self _ (p i).2.1⟩
  unfold alohaCTTiltGateRate
  split_ifs
  · refine ⟨div_nonneg (rates l.2).2 (hs j).1, ?_⟩
    refine ((aloha_ct_tilted_birth_monotone rates p j l.2 hj).2 q).trans ?_
    unfold alohaCTTiltGateCap
    exact (div_le_div_of_nonneg_right
      ((Finset.single_le_sum (fun i _ => (rates i).2) (Finset.mem_univ l.2)).trans (le_add_of_nonneg_right zero_le_one))
      hδ.le).trans (le_add_of_nonneg_left zero_le_one)
  · refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr p₁.2.2)
      (mul_nonneg (sub_nonneg.mpr (hs l.2).2) (Finset.prod_nonneg fun k _ => (hs k).1))) (hs j).1, ?_⟩
    refine (aloha_ct_tilted_death_bound p₁ p j l.2 hj q).trans ?_
    unfold alohaCTTiltGateCap
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => (rates i).2))
      hδ.le).trans (le_add_of_nonneg_left zero_le_one)

/-- The acceptance threshold for a clock type on a finite occupancy vector. -/
def alohaCTTiltGateThreshold {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (l : AlohaCTTiltClockType m) (b : Fin m → Bool) : I :=
  ⟨alohaCTTiltGateRate rates p₁ p j l (ct_occupancy_representative b) / alohaCTTiltGateCap rates p j,
    ⟨div_nonneg (ct_tilt_gate_rate_range rates p₁ p j hj l _).1 (ct_tilt_gate_cap_pos rates p j).le,
      (div_le_one (ct_tilt_gate_cap_pos rates p j)).mpr (ct_tilt_gate_rate_range rates p₁ p j hj l _).2⟩⟩

private theorem ct_tilt_gate_threshold_eq {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1) (l : AlohaCTTiltClockType m) (q : AlohaCTState m) :
    (alohaCTTiltGateThreshold rates p₁ p j hj l (alohaQueueBusy q) : ℝ) =
      alohaCTTiltGateRate rates p₁ p j l q / alohaCTTiltGateCap rates p j := by
  simp only [alohaCTTiltGateThreshold, alohaCTTiltGateRate, alohaCTTiltedBirth, alohaCTTiltedDeath,
    ct_representative_silence]

/-- Candidate physical jump of the selected clock type. -/
def alohaCTTiltGateMove {m : ℕ} (l : AlohaCTTiltClockType m) (q : AlohaCTState m) : AlohaCTState m :=
  if l.1 then alohaCTBirthPoint l.2 q else alohaCTDeathPoint l.2 q

/-- The finite gate law of one uniformized mark. -/
def alohaCTTiltMarkLaw {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (j : Fin m) (hj : (p j : ℝ) < 1) : PMF (AlohaCTTiltGateMark m) := by
  letI : Nonempty (Fin m) := ⟨j⟩
  exact alohaCTGateClockLaw (alohaCTTiltGateThreshold rates p₁ p j hj)

/-- The gated physical jump corresponding to one uniformized mark. -/
def alohaCTTiltMarkUpdate {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (j : Fin m) (hj : (p j : ℝ) < 1)
    (q : AlohaCTState m) (z : AlohaCTTiltGateMark m) : AlohaCTState m := by
  letI : Nonempty (Fin m) := ⟨j⟩
  exact alohaCTGateClockUpdate (alohaCTTiltGateThreshold rates p₁ p j hj) alohaQueueBusy alohaCTTiltGateMove q z

private theorem ct_birth_le_of_local_lt {m : ℕ} {q r : AlohaCTState m} {i : Fin m}
    (h : q ≤ r) (hi : q i < r i) : alohaCTBirthPoint i q ≤ r := by
  intro l
  by_cases hl : l = i
  · subst l
    simpa [alohaCTBirthPoint] using Nat.succ_le_of_lt hi
  · simpa [alohaCTBirthPoint, hl] using h l

private theorem ct_le_death_of_local_lt {m : ℕ} {q r : AlohaCTState m} {i : Fin m}
    (h : q ≤ r) (hi : q i < r i) : q ≤ alohaCTDeathPoint i r := by
  intro l
  by_cases hl : l = i
  · subst l
    simpa [alohaCTDeathPoint] using Nat.le_sub_one_of_lt hi
  · simpa [alohaCTDeathPoint, hl] using h l

/-- A common gate mark preserves the coordinatewise queue order. -/
theorem aloha_ct_tilt_gate_update_mono {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1) (z : AlohaCTTiltGateMark m) :
    Monotone (fun q => alohaCTTiltMarkUpdate rates p₁ p j hj q z) := by
  classical
  letI : Nonempty (Fin m) := ⟨j⟩
  let T := alohaCTTiltGateThreshold rates p₁ p j hj
  let R := alohaCTTiltGateRate rates p₁ p j
  let D := alohaCTGateClockLaw T
  intro q r hqr
  change alohaCTTiltMarkUpdate rates p₁ p j hj q z ≤ alohaCTTiltMarkUpdate rates p₁ p j hj r z
  by_cases hz : z ∈ D.support
  · obtain ⟨u, hu⟩ := aloha_ct_gate_clock_support_realized T hz
    have hg (x : AlohaCTState m) :
        z.2 (alohaQueueBusy x) = true ↔ (u : ℝ) ≤ R z.1 x / alohaCTTiltGateCap rates p j := by
      calc
        _ ↔ u ≤ T z.1 (alohaQueueBusy x) := by
          rw [← hu]
          unfold alohaCTGateProfile
          split_ifs with hx <;> simp [hx]
        _ ↔ _ := by
          change (u : ℝ) ≤ (T z.1 (alohaQueueBusy x) : ℝ) ↔ _
          rw [ct_tilt_gate_threshold_eq]
    have hupt (x : AlohaCTState m) :
        alohaCTTiltMarkUpdate rates p₁ p j hj x z =
          if z.2 (alohaQueueBusy x) = true then alohaCTTiltGateMove z.1 x else x := by
      change (if z ∈ D.support ∧ z.2 (alohaQueueBusy x) = true then alohaCTTiltGateMove z.1 x else x) = _
      simp only [hz, true_and]
    have hmove : alohaCTTiltGateMove z.1 q ≤ alohaCTTiltGateMove z.1 r := by
      intro i
      unfold alohaCTTiltGateMove
      split_ifs
      · exact Nat.add_le_add_right (hqr i) _
      · exact Nat.sub_le_sub_right (hqr i) _
    have hc := (ct_tilt_gate_cap_pos rates p j).le
    by_cases hq : z.2 (alohaQueueBusy q) = true <;> by_cases hr : z.2 (alohaQueueBusy r) = true
    · simpa only [hupt, ite_eq_left hq, ite_eq_left hr] using hmove
    · rw [hupt q, hupt r, ite_eq_left hq, ite_eq_right hr]
      by_cases hb : z.1.1 = true
      · have h := (aloha_ct_tilted_birth_monotone rates p j z.1.2 hj).1 hqr
        have hR : R z.1 q ≤ R z.1 r := by simpa [R, alohaCTTiltGateRate, hb] using h
        exact False.elim (hr ((hg r).mpr (((hg q).mp hq).trans (div_le_div_of_nonneg_right hR hc))))
      · change (if z.1.1 then alohaCTBirthPoint z.1.2 q else alohaCTDeathPoint z.1.2 q) ≤ r
        rw [ite_eq_right hb]
        exact fun i => (Nat.sub_le _ _).trans (hqr i)
    · rw [hupt q, hupt r, ite_eq_right hq, ite_eq_left hr]
      by_cases hb : z.1.1 = true
      · change q ≤ (if z.1.1 then alohaCTBirthPoint z.1.2 r else alohaCTDeathPoint z.1.2 r)
        rw [ite_eq_left hb]
        exact fun i => (hqr i).trans (Nat.le_add_right _ _)
      · by_cases he : q z.1.2 = r z.1.2
        · have h := aloha_ct_tilted_death_antitone p₁ p j z.1.2 hj hqr he
          have hR : R z.1 r ≤ R z.1 q := by simpa [R, alohaCTTiltGateRate, hb] using h
          exact False.elim (hq ((hg q).mpr (((hg r).mp hr).trans (div_le_div_of_nonneg_right hR hc))))
        · change q ≤ (if z.1.1 then alohaCTBirthPoint z.1.2 r else alohaCTDeathPoint z.1.2 r)
          rw [ite_eq_right hb]
          exact ct_le_death_of_local_lt hqr (lt_of_le_of_ne (hqr z.1.2) he)
    · simpa only [hupt, ite_eq_right hq, ite_eq_right hr] using hqr
  · have hupt (x : AlohaCTState m) : alohaCTTiltMarkUpdate rates p₁ p j hj x z = x := by
      change (if z ∈ D.support ∧ z.2 (alohaQueueBusy x) = true then alohaCTTiltGateMove z.1 x else x) = x
      simp [hz]
    simpa only [hupt] using hqr

private theorem ct_tilt_gate_move_comparable {m : ℕ} (l : AlohaCTTiltClockType m) (q : AlohaCTState m) :
    q ≤ alohaCTTiltGateMove l q ∨ alohaCTTiltGateMove l q ≤ q := by
  unfold alohaCTTiltGateMove
  split_ifs
  · exact Or.inl fun i => Nat.le_add_right _ _
  · exact Or.inr fun i => Nat.sub_le _ _

/-- The clock intensity used for the finite gate uniformization. -/
def alohaCTTiltGateClockRate {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I) (j : Fin m) : ℝ :=
  (Fintype.card (AlohaCTTiltClockType m) : ℝ) * alohaCTTiltGateCap rates p j

/-- Off the diagonal, the finite gate uniformization realizes the actual
time-changed physical jump rates. -/
theorem aloha_ct_tilt_gate_exact_jump_rate {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1) (q r : AlohaCTState m) (hqr : q ≠ r) :
    alohaCTTiltGateClockRate rates p j *
      harrisMarkStep (fun z => (alohaCTTiltMarkLaw rates p₁ p j hj z).toReal)
        (alohaCTTiltMarkUpdate rates p₁ p j hj) (fun x => if x = r then 1 else 0) q =
      alohaCTJumpRate (alohaCTTiltedBirth rates p j) (alohaCTTiltedDeath p₁ p j) q r := by
  classical
  letI : Nonempty (Fin m) := ⟨j⟩
  let M := alohaCTTiltGateCap rates p j
  let c : ℝ := Fintype.card (AlohaCTTiltClockType m)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hM : M ≠ 0 := (ct_tilt_gate_cap_pos rates p j).ne'
  unfold alohaCTTiltMarkLaw alohaCTTiltMarkUpdate
  rw [aloha_ct_gate_clock_expectation]
  simp only [hqr, ite_false, mul_zero, add_zero, ct_tilt_gate_threshold_eq]
  change (c * M) * (∑ l : AlohaCTTiltClockType m, c⁻¹ *
    ((alohaCTTiltGateRate rates p₁ p j l q / M) * (if alohaCTTiltGateMove l q = r then 1 else 0))) = _
  calc
    _ = ∑ l : AlohaCTTiltClockType m,
        (alohaCTTiltGateRate rates p₁ p j l q) * (if alohaCTTiltGateMove l q = r then 1 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      field_simp [hc, hM] <;> ring
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      unfold alohaCTJumpRate
      apply Finset.sum_congr rfl
      intro i _
      simp only [alohaCTTiltGateRate, alohaCTTiltGateMove, Bool.false_eq_true, ite_false, ite_true]
      split_ifs <;> simp_all [add_comm]

/-- The expectation at a given elapsed time in the finite-mark tilted
uniformization starting at a prescribed queue state. -/
def alohaCTFiniteTiltExpectation {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (t : ℝ≥0) (q : AlohaCTState m) (f : AlohaCTState m → ℝ) : ℝ :=
  ∑' n, harrisPoissonWeight (alohaCTTiltGateClockRate rates p j * (t : ℝ)) n *
    (harrisMarkStep (fun z => (alohaCTTiltMarkLaw rates p₁ p j hj z).toReal)
      (alohaCTTiltMarkUpdate rates p₁ p j hj))^[n] f q

/-- The finite comparable-jump Harris proof applies directly at every
time to the exact tilted uniformization. -/
theorem aloha_ct_finite_tilt_transient_covariance {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (t : ℝ≥0) (q : AlohaCTState m) (f g : AlohaCTState m → ℝ)
    (hf : Monotone f) (hg : Monotone g) {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hfC : ∀ x, |f x| ≤ C) (hgD : ∀ x, |g x| ≤ D) :
    alohaCTFiniteTiltExpectation rates p₁ p j hj t q f *
      alohaCTFiniteTiltExpectation rates p₁ p j hj t q g ≤
        alohaCTFiniteTiltExpectation rates p₁ p j hj t q (fun x => f x * g x) := by
  letI : Nonempty (Fin m) := ⟨j⟩
  let P := alohaCTTiltMarkLaw rates p₁ p j hj
  have hsum : ∑ z, (P z).toReal = 1 := by
    have h := P.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun z _ => P.apply_ne_top z), h, ENNReal.toReal_one]
  have hcomp (x : AlohaCTState m) (z : AlohaCTTiltGateMark m) :
      x ≤ alohaCTTiltMarkUpdate rates p₁ p j hj x z ∨
        alohaCTTiltMarkUpdate rates p₁ p j hj x z ≤ x :=
    aloha_ct_gate_clock_comparable (alohaCTTiltGateThreshold rates p₁ p j hj)
      alohaQueueBusy alohaCTTiltGateMove ct_tilt_gate_move_comparable x z
  have ht : 0 ≤ alohaCTTiltGateClockRate rates p j * (t : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ct_tilt_gate_cap_pos rates p j).le) t.2
  exact harris_poisson_mark_covariance (fun z => (P z).toReal)
    (alohaCTTiltMarkUpdate rates p₁ p j hj) (fun _ => ENNReal.toReal_nonneg) hsum
    (aloha_ct_tilt_gate_update_mono rates p₁ p j hj) hcomp _ ht f g hf hg hC hD hfC hgD q

/-- Association of the normalized stationary tilt follows from the
convergence of bounded expectations of its actual finite-mark law. -/
theorem aloha_ct_normalized_tilt_associated_of_gate_limit {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hlim : ∀ f : AlohaCTState m → ℝ, (∃ C, ∀ x, |f x| ≤ C) →
      Tendsto (fun t => alohaCTFiniteTiltExpectation rates p₁ p j hj t 0 f) atTop
        (𝓝 (∫ x, f x ∂(alohaCTNormalizedSilenceTilt π p j hj : Measure (AlohaCTState m))))) :
    alohaCTAssociated (alohaCTNormalizedSilenceTilt π p j hj) := by
  rintro f g hf hg ⟨C, hC⟩ ⟨D, hD⟩
  have hC₀ : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  have hD₀ : 0 ≤ D := (abs_nonneg (g 0)).trans (hD 0)
  have hfg (x : AlohaCTState m) : |f x * g x| ≤ C * D := by
    rw [abs_mul]
    exact mul_le_mul (hC x) (hD x) (abs_nonneg _) hC₀
  refine le_of_tendsto_of_tendsto ((hlim f ⟨C, hC⟩).mul (hlim g ⟨D, hD⟩))
    (hlim (fun x => f x * g x) ⟨C * D, hfg⟩) ?_
  exact Eventually.of_forall fun t =>
    aloha_ct_finite_tilt_transient_covariance rates p₁ p j hj t 0 f g
      (fun _ _ h => hf _ _ h) (fun _ _ h => hg _ _ h) hC₀ hD₀ hC hD

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_tilt_gate_update_mono, ``aloha_ct_tilt_gate_exact_jump_rate,
      ``aloha_ct_finite_tilt_transient_covariance, ``aloha_ct_normalized_tilt_associated_of_gate_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
