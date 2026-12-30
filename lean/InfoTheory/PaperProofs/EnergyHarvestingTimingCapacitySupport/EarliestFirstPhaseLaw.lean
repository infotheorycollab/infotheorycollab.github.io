import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.EarliestFirstPhaseSchedule
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The law of the attempt schedule obtained from a uniform phase. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

attribute [local instance] Measure.Subtype.measureSpace

private instance : IsProbabilityMeasure (volume : Measure (Set.Ico (0 : ℝ) 1)) := by
  constructor
  rw [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

/-- The pushforward of the uniform probability measure on `[0, 1)`. -/
def phaseScheduleLaw {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop) :
    ProbabilityMeasure (Continuation 0) :=
  ⟨volume.map (phaseSchedule F hF), inferInstance⟩

/-- Visit probabilities of the phase law are the interval-membership probabilities. -/
theorem phaseScheduleLaw_visit {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (j : ℕ) (hj : 1 ≤ j) :
    (phaseScheduleLaw F hF : Measure (Continuation 0)) (Continuation.visits j) =
      volume {u : Set.Ico (0 : ℝ) 1 | phaseInSched F u j} := by
  change (volume.map (phaseSchedule F hF)) (Continuation.visits j) = _
  rw [Measure.map_apply (measurable_phaseSchedule F hF) (Continuation.measurableSet_visits j)]
  congr 1
  ext u
  change (∃ k, (phaseSchedule F hF u).s k = j) ↔ phaseInSched F u j
  rw [← phaseSchedule_visits_iff F hF u j]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => rw [(phaseSchedule F hF u).start_eq] at hk; omega
    | succ k => exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, hk⟩

/-- A half-open interval of width at most one has the same length as its
projection to the phases modulo integral translations. -/
theorem phaseVolume_interval (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hwidth : b ≤ a + 1) :
    volume {u : Set.Ico (0 : ℝ) 1 | ∃ m : ℕ, a ≤ (u : ℝ) + (m : ℝ) ∧ (u : ℝ) + (m : ℝ) < b} =
      ENNReal.ofReal (b - a) := by
  let k := Nat.floor a
  let a₀ := a - (k : ℝ)
  let b₀ := b - (k : ℝ)
  have hak : (k : ℝ) ≤ a := Nat.floor_le ha
  have ha1 : a < (k : ℝ) + 1 := Nat.lt_floor_add_one a
  have ha₀ : 0 ≤ a₀ := sub_nonneg.mpr hak
  have ha₁ : a₀ < 1 := sub_lt_iff_lt_add.mpr (by linarith)
  have hb₂ : b < (k : ℝ) + 2 := by linarith
  have hab₀ : a₀ ≤ b₀ := sub_le_sub_right hab _
  have hwidth₀ : b₀ - 1 ≤ a₀ := by dsimp [a₀, b₀]; linarith
  let A := Set.Ico a₀ (min 1 b₀)
  let B := Set.Ico 0 (b₀ - 1)
  let E := {u : Set.Ico (0 : ℝ) 1 | ∃ m : ℕ, a ≤ (u : ℝ) + (m : ℝ) ∧ (u : ℝ) + (m : ℝ) < b}
  have himage : Subtype.val '' E = A ∪ B := by
    ext x
    constructor
    · rintro ⟨u, ⟨m, hlo, hhi⟩, rfl⟩
      have hu0 := u.property.1
      have hu1 := u.property.2
      have hm₀ : k ≤ m := by
        by_contra! hm
        have hm' : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hm
        linarith
      have hm₁ : m ≤ k + 1 := by
        by_contra! hm
        have hm' : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rcases eq_or_lt_of_le hm₀ with rfl | hlt
      · exact Or.inl ⟨sub_le_iff_le_add.mpr hlo, lt_min hu1 (lt_sub_iff_add_lt.mpr hhi)⟩
      · have heq : m = k + 1 := by omega
        rw [heq, Nat.cast_add, Nat.cast_one] at hhi
        exact Or.inr ⟨hu0, by dsimp [b₀]; linarith⟩
    · rintro (hx | hx)
      · have hx0 := ha₀.trans hx.1
        have hx1 := hx.2.trans_le (min_le_left _ _)
        exact ⟨⟨x, hx0, hx1⟩, ⟨k, sub_le_iff_le_add.mp hx.1,
          lt_sub_iff_add_lt.mp (hx.2.trans_le (min_le_right _ _))⟩, rfl⟩
      · have hx1 := (hx.2.trans_le hwidth₀).trans ha₁
        exact ⟨⟨x, hx.1, hx1⟩, ⟨k + 1, by
          push_cast
          linarith [hx.1], by
          have hx' := hx.2
          change x < b₀ - 1 at hx'
          dsimp [b₀] at hx'
          push_cast
          linarith⟩, rfl⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr
    (fun x hxA hxB => (not_lt_of_ge (hwidth₀.trans hxA.1)) hxB.2)
  change volume E = _
  rw [← volume_image_subtype_coe measurableSet_Ico, himage, measure_union hdisj measurableSet_Ico]
  simp only [A, B, Real.volume_Ico, sub_zero]
  rcases le_or_gt b₀ 1 with hb | hb
  · rw [min_eq_right hb, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hb), add_zero]
    congr 1
    dsimp [a₀, b₀]
    ring
  · rw [min_eq_left hb.le, ← ENNReal.ofReal_add (sub_nonneg.mpr ha₁.le) (sub_nonneg.mpr hb.le)]
    congr 1
    dsimp [a₀, b₀]
    ring

/-- The phase rule has exactly the desired visit probabilities. -/
theorem phaseScheduleLaw_visit_mass {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (j : ℕ) (hj : 1 ≤ j) :
    ((phaseScheduleLaw F hF : Measure (Continuation 0)) (Continuation.visits j)).toReal = F.rho j := by
  rw [phaseScheduleLaw_visit F hF j hj]
  have heq : bCum F j = bCum F (j - 1) + F.rho j := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rfl
  have hnonneg : 0 ≤ bCum F (j - 1) := bCum_mono F (Nat.zero_le _)
  have hle : bCum F (j - 1) ≤ bCum F j := bCum_mono F (by omega)
  have hwidth : bCum F j ≤ bCum F (j - 1) + 1 := by linarith [F.rho_le_one j]
  simp_rw [phaseInSched, hj, true_and]
  rw [phaseVolume_interval _ _ hnonneg hle hwidth, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), heq]
  ring

/-- The flow of the phase law has exactly the original visit masses. -/
theorem phaseScheduleLaw_flow_rho {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (j : ℕ) : (Continuation.flowOfMeasure q (phaseScheduleLaw F hF : Measure (Continuation 0))).rho j = F.rho j := by
  by_cases hj : 1 ≤ j
  · exact phaseScheduleLaw_visit_mass F hF j hj
  · obtain rfl : j = 0 := by omega
    rw [DAGFlow.rho_zero, F.rho_zero]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``phaseScheduleLaw_visit, ``phaseVolume_interval, ``phaseScheduleLaw_visit_mass,
      ``phaseScheduleLaw_flow_rho] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
