import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.EarliestFirst
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleLawFlow

/-! The uniform-phase formula as a measurable infinite attempt schedule. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem phaseSlot_exists {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (u : Set.Ico (0 : ℝ) 1) (n : ℕ) : ∃ j, (u : ℝ) + (n : ℝ) < bCum F j := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp ((tendsto_atTop.mp hF) ((u : ℝ) + (n : ℝ) + 1))
  exact ⟨j, by linarith [hj j le_rfl]⟩

private def phaseSlot {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (u : Set.Ico (0 : ℝ) 1) (n : ℕ) : ℕ :=
  Nat.find (phaseSlot_exists F hF u n)

private theorem phaseSlot_pos {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (u : Set.Ico (0 : ℝ) 1) (n : ℕ) : 0 < phaseSlot F hF u n := by
  have h := Nat.find_spec (phaseSlot_exists F hF u n)
  change (u : ℝ) + (n : ℝ) < bCum F (phaseSlot F hF u n) at h
  by_contra! hle
  rw [Nat.eq_zero_of_le_zero hle, bCum] at h
  exact (not_lt_of_ge (add_nonneg u.property.1 (Nat.cast_nonneg n))) h

private theorem phaseSlot_eq_iff {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (u : Set.Ico (0 : ℝ) 1) (n j : ℕ) : phaseSlot F hF u n = j ↔
      1 ≤ j ∧ bCum F (j - 1) ≤ (u : ℝ) + (n : ℝ) ∧ (u : ℝ) + (n : ℝ) < bCum F j := by
  let P := phaseSlot_exists F hF u n
  constructor
  · rintro rfl
    have hj := phaseSlot_pos F hF u n
    have hl : ¬ ((u : ℝ) + (n : ℝ) < bCum F (phaseSlot F hF u n - 1)) :=
      Nat.find_min P (Nat.sub_lt hj zero_lt_one)
    exact ⟨hj, le_of_not_gt hl, Nat.find_spec P⟩
  · rintro ⟨hj, hl, hr⟩
    refine le_antisymm (Nat.find_min' P hr) ?_
    by_contra! h
    have hle := bCum_mono F (show phaseSlot F hF u n ≤ j - 1 by omega)
    exact (not_lt_of_ge (hle.trans hl)) (Nat.find_spec P)

private theorem phaseSlot_strictMono {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (u : Set.Ico (0 : ℝ) 1) : StrictMono (phaseSlot F hF u) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let j := phaseSlot F hF u n
  let k := phaseSlot F hF u (n + 1)
  obtain ⟨hj, hlo, _⟩ := (phaseSlot_eq_iff F hF u n j).mp rfl
  have hhi := ((phaseSlot_eq_iff F hF u (n + 1) k).mp rfl).2.2
  have hrec : bCum F j = bCum F (j - 1) + F.rho j := by
    have hj0 : j ≠ 0 := Nat.ne_of_gt hj
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [hm]
    rfl
  by_contra! h
  have hle := bCum_mono F h
  push_cast at hhi
  linarith [F.rho_le_one j]

/-- The phase schedule records one visit for each translated phase point. -/
def phaseSchedule {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (u : Set.Ico (0 : ℝ) 1) : Continuation 0 where
  s := fun n => match n with
    | 0 => 0
    | n + 1 => phaseSlot F hF u n
  start_eq := rfl
  strictMono := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => exact phaseSlot_pos F hF u 0
    | succ n => exact phaseSlot_strictMono F hF u (Nat.lt_succ_self n)

/-- The translated phase point at rank `n` lies in the interval of its
attempt slot. -/
theorem phaseSchedule_slot_location {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (u : Set.Ico (0 : ℝ) 1) (n : ℕ) :
    let j := (phaseSchedule F hF u).s (n + 1)
    bCum F (j - 1) ≤ (u : ℝ) + (n : ℝ) ∧ (u : ℝ) + (n : ℝ) < bCum F j :=
  ((phaseSlot_eq_iff F hF u n (phaseSlot F hF u n)).mp rfl).2

theorem phaseSchedule_visits_iff {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (u : Set.Ico (0 : ℝ) 1) (j : ℕ) :
    (∃ n, (phaseSchedule F hF u).s (n + 1) = j) ↔ phaseInSched F u j := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hj, hlo, hhi⟩ := (phaseSlot_eq_iff F hF u n j).mp hn
    exact ⟨hj, n, hlo, hhi⟩
  · rintro ⟨hj, n, hlo, hhi⟩
    exact ⟨n, (phaseSlot_eq_iff F hF u n j).mpr ⟨hj, hlo, hhi⟩⟩

private theorem measurable_phaseSlot {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (n : ℕ) : Measurable (fun u => phaseSlot F hF u n) := by
  refine measurable_to_countable' (fun j => ?_)
  have h : (fun u => phaseSlot F hF u n) ⁻¹' {j} =
      {u : Set.Ico (0 : ℝ) 1 | 1 ≤ j ∧ bCum F (j - 1) ≤ (u : ℝ) + (n : ℝ) ∧
        (u : ℝ) + (n : ℝ) < bCum F j} := by
    ext u
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq] using phaseSlot_eq_iff F hF u n j
  rw [h]
  by_cases hj : 1 ≤ j
  · simp only [hj, true_and]
    exact (measurableSet_le measurable_const (measurable_subtype_coe.add measurable_const)).inter
      (measurableSet_lt (measurable_subtype_coe.add measurable_const) measurable_const)
  · simp [hj]

theorem measurable_phaseSchedule {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop) :
    Measurable (phaseSchedule F hF) := by
  change Measurable[_, MeasurableSpace.comap Continuation.s _] (phaseSchedule F hF)
  rw [measurable_comap_iff, measurable_pi_iff]
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_phaseSlot F hF n

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``phaseSchedule_slot_location, ``phaseSchedule_visits_iff, ``measurable_phaseSchedule] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
