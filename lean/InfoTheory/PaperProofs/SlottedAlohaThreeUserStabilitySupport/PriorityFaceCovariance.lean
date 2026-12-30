import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceIdleDrift
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuadrantBridge

/-! Strict positive occupancy covariance in every invariant priority system. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def priorityRho3 (π : PMF PriorityFaceQueues) : ℝ :=
  π.toMeasure.real alohaQuadrant01 + π.toMeasure.real alohaQuadrant11

def priorityBusy2 : PriorityFaceQueues → ℝ :=
  {q : PriorityFaceQueues | 0 < q.1}.indicator 1

def priorityBusy3 : PriorityFaceQueues → ℝ :=
  {q : PriorityFaceQueues | 0 < q.2}.indicator 1

theorem priority_idleMass_eq (π : PMF PriorityFaceQueues) :
    priorityIdleMass π = 1 - priorityRho3 π := by
  have he : {q : PriorityFaceQueues | q.2 = 0} = {(0, 0)} ∪ alohaQuadrant10 := by
    ext ⟨n,k⟩
    simp [alohaQuadrant10]
    omega
  have hd : Disjoint ({(0, 0)} : Set PriorityFaceQueues) alohaQuadrant10 := by
    simp [alohaQuadrant10]
  unfold priorityIdleMass priorityRho3
  rw [he, measureReal_union hd .of_discrete]
  linarith only [aloha_quadrants_total π]

private theorem arrival_has_zero (A : PMF ℕ)
    (hI : Integrable (fun n : ℕ => (n : ℝ)) A.toMeasure) (hmean : priorityArrivalMean A < 1) :
    0 < A.toMeasure {0} := by
  by_contra! h
  have hz : A.toMeasure {0} = 0 := bot_unique h
  have hne : ∀ᵐ n ∂A.toMeasure, n ≠ 0 := by
    have hs : {n : ℕ | ¬n ≠ 0} = {0} := by ext n; simp
    rw [ae_iff, hs, hz]
  have hge : ∀ᵐ n : ℕ ∂A.toMeasure, (1 : ℝ) ≤ (n : ℝ) := by
    filter_upwards [hne] with n hn
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hu := integral_mono_ae (integrable_const (1 : ℝ)) hI hge
  exact hmean.not_ge (by simpa [priorityArrivalMean] using hu)

private theorem clear_and_contend_pos (P : PriorityFaceAccess) :
    0 < priorityAccessMeasure P {(true, true)} := by
  have hbit (p : unitInterval) (hp : 0 < (p : ℝ)) :
      0 < priorityBitMeasure p {true} := by
    unfold priorityBitMeasure
    rw [bernoulliMeasure_apply p .of_discrete]
    change 0 < (unitInterval.toNNReal p : ℝ≥0∞)
    exact ENNReal.coe_pos.mpr (show 0 < unitInterval.toNNReal p from hp)
  unfold priorityAccessMeasure
  rw [← singleton_prod_singleton, Measure.prod_prod]
  exact ENNReal.mul_pos_iff.mpr ⟨hbit _ P.clear_pos, hbit _ P.contend_pos⟩

private theorem priority_idle_atom_pos (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (hA2 : 0 < A2.toMeasure {0}) (hA3 : 0 < A3.toMeasure {0})
    (h01 : 0 < π.toMeasure.real alohaQuadrant01) :
    0 < π.toMeasure ({(0, 0)} : Set PriorityFaceQueues) := by
  let μ := prioritySlotMeasure P π A2 A3
  have hstep (k : ℕ) (hk : 0 < π.toMeasure ({(0, k + 1)} : Set PriorityFaceQueues)) :
      0 < π.toMeasure ({(0, k)} : Set PriorityFaceQueues) := by
    let z : PriorityFaceSample := ((0, k + 1), ((true, true), (0, 0)))
    have hz : 0 < μ {z} := by
      change 0 < (π.toMeasure.prod ((priorityAccessMeasure P).prod
        (A2.toMeasure.prod A3.toMeasure))) {((0, k + 1), ((true, true), (0, 0)))}
      rw [← @singleton_prod_singleton PriorityFaceQueues (PriorityFaceBits × PriorityFaceQueues)
          (0, k + 1) ((true, true), (0, 0)), Measure.prod_prod,
        ← @singleton_prod_singleton PriorityFaceBits PriorityFaceQueues (true, true) (0, 0),
        Measure.prod_prod, ← @singleton_prod_singleton ℕ ℕ 0 0, Measure.prod_prod]
      exact ENNReal.mul_pos_iff.mpr ⟨hk, ENNReal.mul_pos_iff.mpr
        ⟨clear_and_contend_pos P, ENNReal.mul_pos_iff.mpr ⟨hA2, hA3⟩⟩⟩
    have hnext : priorityNextQueues z = (0, k) := by
      simp [z, priorityNextQueues, priorityPostService, priorityDeparture2, priorityDeparture3]
    have hsub : ({z} : Set PriorityFaceSample) ⊆ priorityNextQueues ⁻¹' {(0, k)} := by
      intro x hx
      simpa [mem_singleton_iff.mp hx] using hnext
    have hmap : μ.map priorityNextQueues = π.toMeasure := hinv
    rw [← hmap, Measure.map_apply .of_discrete .of_discrete]
    exact hz.trans_le (measure_mono hsub)
  have hnonempty : ∃ q ∈ alohaQuadrant01, q ∈ π.support := by
    by_contra! hn
    have hd : Disjoint π.support alohaQuadrant01 := by
      exact Set.disjoint_left.mpr (fun q hq hq01 => hn q hq01 hq)
    have hz := (π.toMeasure_apply_eq_zero_iff .of_discrete).2 hd
    simp [measureReal_def, hz] at h01
  obtain ⟨⟨n,k⟩, hq, hs⟩ := hnonempty
  have hn : n = 0 := hq.1
  subst n
  have hpos : 0 < π.toMeasure ({(0, k)} : Set PriorityFaceQueues) := by
    rw [π.toMeasure_apply_singleton _ .of_discrete]
    exact pos_iff_ne_zero.mpr ((π.mem_support_iff _).mp hs)
  clear hq hs
  induction k with
  | zero => exact hpos
  | succ k ih =>
    exact ih (hstep k hpos)

theorem priority_occupancy_covariance (π : PMF PriorityFaceQueues) :
    ProbabilityTheory.covariance priorityBusy2 priorityBusy3 π.toMeasure =
      π.toMeasure.real alohaQuadrant11 -
        (π.toMeasure.real alohaQuadrant10 + π.toMeasure.real alohaQuadrant11) * priorityRho3 π := by
  let E2 := {q : PriorityFaceQueues | 0 < q.1}
  let E3 := {q : PriorityFaceQueues | 0 < q.2}
  have hI2 : MemLp priorityBusy2 2 π.toMeasure :=
    MemLp.indicator (MeasurableSet.of_discrete : MeasurableSet E2).nullMeasurableSet (memLp_const 1)
  have hI3 : MemLp priorityBusy3 2 π.toMeasure :=
    MemLp.indicator (MeasurableSet.of_discrete : MeasurableSet E3).nullMeasurableSet (memLp_const 1)
  have h2 : E2 = alohaQuadrant10 ∪ alohaQuadrant11 := by
    ext ⟨n,k⟩
    simp [E2, alohaQuadrant10, alohaQuadrant11]
    omega
  have h3 : E3 = alohaQuadrant01 ∪ alohaQuadrant11 := by
    ext ⟨n,k⟩
    simp [E3, alohaQuadrant01, alohaQuadrant11]
    omega
  have hd2 : Disjoint alohaQuadrant10 alohaQuadrant11 :=
    Set.disjoint_left.mpr fun q hq hq' => (Nat.ne_of_gt hq'.2) hq.2
  have hd3 : Disjoint alohaQuadrant01 alohaQuadrant11 :=
    Set.disjoint_left.mpr fun q hq hq' => (Nat.ne_of_gt hq'.1) hq.1
  have hI : priorityBusy2 * priorityBusy3 = alohaQuadrant11.indicator 1 := by
    funext q
    by_cases hq : 0 < q.1 <;> by_cases hq' : 0 < q.2 <;>
      simp [priorityBusy2, priorityBusy3, alohaQuadrant11, hq, hq']
  rw [ProbabilityTheory.covariance_eq_sub hI2 hI3]
  change (∫ q, (priorityBusy2 * priorityBusy3) q ∂π.toMeasure) -
      (∫ q, E2.indicator (1 : PriorityFaceQueues → ℝ) q ∂π.toMeasure) *
      (∫ q, E3.indicator (1 : PriorityFaceQueues → ℝ) q ∂π.toMeasure) = _
  rw [hI, integral_indicator_one .of_discrete, integral_indicator_one .of_discrete,
    integral_indicator_one .of_discrete, h2, h3, measureReal_union hd2 .of_discrete,
    measureReal_union hd3 .of_discrete]
  rfl

/-- At probability-one access for queue 2, the occupancy covariance obeys
the positive quantitative bound in the priority-face theorem. -/
theorem priority_face_positive_covariance (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3) :
    0 < priorityRho3 π ∧ priorityRho3 π < 1 ∧
    0 < priorityRho3 π * (1 - priorityRho3 π) *
      (priorityArrivalMean A2 * (P.contend : ℝ) / ((P.clear : ℝ) * (1 - (P.contend : ℝ)))) ∧
    priorityRho3 π * (1 - priorityRho3 π) *
      (priorityArrivalMean A2 * (P.contend : ℝ) / ((P.clear : ℝ) * (1 - (P.contend : ℝ)))) ≤
      ProbabilityTheory.covariance priorityBusy2 priorityBusy3 π.toMeasure := by
  obtain ⟨hb2, hb3⟩ := priority_stationary_quadrant_rates P π A2 A3 hinv h2 h3
  let c := (P.clear : ℝ)
  let p := (P.contend : ℝ)
  let a := priorityArrivalMean A2 / c
  let u := π.toMeasure.real alohaQuadrant10
  let v := π.toMeasure.real alohaQuadrant11
  let r := priorityRho3 π
  have hc : 0 < c := P.clear_pos
  have hc1 : c ≤ 1 := P.clear.property.2
  have hp : 0 < p := P.contend_pos
  have hb : 0 < 1 - p := sub_pos.mpr P.contend_lt
  have hq01 : 0 < π.toMeasure.real alohaQuadrant01 := by
    have hm : 0 < (c * p) * π.toMeasure.real alohaQuadrant01 := hb3 ▸ hmean3
    exact pos_of_mul_pos_right hm (mul_nonneg hc.le hp.le)
  have hv : 0 ≤ v := measureReal_nonneg
  have hu : 0 ≤ u := measureReal_nonneg
  have hs : u + v < 1 := by
    have h := aloha_quadrants_total π
    have h00 : 0 ≤ π.toMeasure.real ({(0, 0)} : Set PriorityFaceQueues) := measureReal_nonneg
    dsimp only [u,v]
    linarith
  have ha2 : a = u + (1 - p) * v := by
    apply (div_eq_iff hc.ne').mpr
    change priorityArrivalMean A2 = (u + (1 - p) * v) * c
    rw [hb2]
    dsimp [u,v,c,p]
    ring
  have hA2 : priorityArrivalMean A2 < 1 := by
    have ha : a < 1 := by
      rw [ha2]
      nlinarith only [hs, mul_nonneg hp.le hv]
    exact lt_of_lt_of_le ((div_lt_iff₀ hc).mp (by simpa [a] using ha)) (by simpa using hc1)
  have hA3 : priorityArrivalMean A3 < 1 := by
    rw [hb3]
    calc
      _ ≤ (c * p) * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (mul_nonneg hc.le hp.le)
      _ ≤ p := by simpa using mul_le_mul_of_nonneg_right hc1 hp.le
      _ < 1 := P.contend_lt
  have h00 := priority_idle_atom_pos P π A2 A3 hinv (arrival_has_zero A2 h2 hA2)
    (arrival_has_zero A3 h3 hA3) hq01
  have h00' : 0 < π.toMeasure.real ({(0, 0)} : Set PriorityFaceQueues) :=
    ENNReal.toReal_pos h00.ne' (measure_ne_top _ _)
  have hr : 0 < r := add_pos_of_pos_of_nonneg hq01 hv
  have hr' : r < 1 := by
    have h := aloha_quadrants_total π
    dsimp [r, priorityRho3]
    linarith
  have hi : u ≤ (1 - r) * a := by
    have h := priority_idle_quadrant_bound P π A2 A3 hinv h2
    rw [priority_idleMass_eq] at h
    have h' : u ≤ ((1 - r) * priorityArrivalMean A2) / c :=
      (le_div_iff₀ hc).mpr (by simpa [u, r, c, mul_comm] using h)
    simpa [a, mul_div_assoc] using h'
  have hbusy : r * a / (1 - p) ≤ v := by
    apply (div_le_iff₀ hb).mpr
    nlinarith only [hi, ha2]
  have hcoef : r * (1 - r) *
      (priorityArrivalMean A2 * p / (c * (1 - p))) =
      (1 - r) * (r * a / (1 - p)) - r * ((1 - r) * a) := by
    dsimp only [a]
    field_simp [hc.ne', hb.ne']
    ring
  refine ⟨hr, hr', mul_pos (mul_pos hr (sub_pos.mpr hr'))
    (div_pos (mul_pos hmean2 hp) (mul_pos hc hb)), ?_⟩
  change r * (1 - r) * (priorityArrivalMean A2 * p / (c * (1 - p))) ≤ _
  rw [hcoef, priority_occupancy_covariance]
  change (1 - r) * (r * a / (1 - p)) - r * ((1 - r) * a) ≤ v - (u + v) * r
  calc
    _ ≤ (1 - r) * v - r * u :=
      sub_le_sub (mul_le_mul_of_nonneg_left hbusy (sub_nonneg.mpr hr'.le))
        (mul_le_mul_of_nonneg_left hi hr.le)
    _ = _ := by ring

/-- Invariance with strictly positive arrivals requires that queue 2's
arrival mean be strictly below its service probability against a busy
queue 3. In particular the fast standalone queue is subcritical. -/
theorem priority_face_slow_threshold (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3) :
    priorityArrivalMean A2 < (P.clear : ℝ) * (1 - (P.contend : ℝ)) := by
  obtain ⟨hbal, hthird⟩ := priority_stationary_quadrant_rates P π A2 A3 hinv h2 h3
  obtain ⟨hr, _, _, _⟩ := priority_face_positive_covariance P π A2 A3 hinv h2 h3 hmean2 hmean3
  have hi := priority_idle_quadrant_bound P π A2 A3 hinv h2
  rw [priority_idleMass_eq] at hi
  have hcoef : 0 < (P.clear : ℝ) * (1 - (P.contend : ℝ)) :=
    mul_pos P.clear_pos (sub_pos.mpr P.contend_lt)
  have h01 : 0 < π.toMeasure.real alohaQuadrant01 :=
    pos_of_mul_pos_right (hthird ▸ hmean3) (mul_nonneg P.clear_pos.le P.contend_pos.le)
  have hgap : π.toMeasure.real alohaQuadrant11 < priorityRho3 π := by
    unfold priorityRho3
    linarith only [h01]
  apply lt_of_mul_lt_mul_right ?_ hr.le
  calc
    priorityArrivalMean A2 * priorityRho3 π ≤
        ((P.clear : ℝ) * (1 - (P.contend : ℝ))) * π.toMeasure.real alohaQuadrant11 := by
      nlinarith only [hbal, hi]
    _ < _ := by
      simpa [mul_comm] using mul_lt_mul_of_pos_left hgap hcoef

open Lean Elab Command in
run_cmd do
  for n in [``priorityRho3, ``priorityBusy2, ``priorityBusy3, ``priority_idleMass_eq,
      ``priority_occupancy_covariance, ``priority_face_positive_covariance, ``priority_face_slow_threshold] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
