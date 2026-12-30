import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionMac

/-! Exact two-slot TDMA value and consequences of the open beating interval. -/

open MeasureTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private def firstHalfCells (j : Fin 2) : ℝ := if j.val = 0 then 1 else 0
private def secondHalfCells (j : Fin 2) : ℝ := if j.val = 1 then 1 else 0

/-- The first half-slot, represented by the two-cell partition of the unit circle. -/
noncomputable def twoSlotTdmaFirst : ActivityProfile :=
  stepActivityProfile (by norm_num) firstHalfCells (fun j => by
    unfold firstHalfCells
    split_ifs <;> norm_num)

/-- The complementary half-slot on the unit circle. -/
noncomputable def twoSlotTdmaSecond : ActivityProfile :=
  stepActivityProfile (by norm_num) secondHalfCells (fun j => by
    unfold secondHalfCells
    split_ifs <;> norm_num)

private theorem twoSlotTdma_overlap {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    activityOverlap twoSlotTdmaFirst twoSlotTdmaSecond δ = |δ| := by
  have hlo := (abs_le.mp hδ).1
  have hhi := (abs_le.mp hδ).2
  unfold activityOverlap twoSlotTdmaFirst twoSlotTdmaSecond stepActivityProfile
  dsimp only
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · have haff := stepIdx_integral_affine (by norm_num : 0 < 2)
      (fun j k => firstHalfCells j * secondHalfCells k) 0
      (θ := 2 * δ) (by linarith) (by linarith)
    have hshift : δ = (((0 : ℤ) : ℝ) + 2 * δ) / ((2 : ℕ) : ℝ) := by push_cast; ring
    conv_lhs => rw [hshift]
    rw [haff, abs_of_nonneg hδ0]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [firstHalfCells, secondHalfCells]
    ring
  · have haff := stepIdx_integral_affine (by norm_num : 0 < 2)
      (fun j k => firstHalfCells j * secondHalfCells k) (-1)
      (θ := 2 * δ + 1) (by linarith) (by linarith)
    have hshift : δ = (((-1 : ℤ) : ℝ) + (2 * δ + 1)) / ((2 : ℕ) : ℝ) := by push_cast; ring
    conv_lhs => rw [hshift]
    rw [haff, abs_of_neg hδ0]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [firstHalfCells, secondHalfCells]
    ring

private theorem overlap_le_first_mean (a b : ActivityProfile) (δ : ℝ) :
    activityOverlap a b δ ≤ a.mean := by
  have hi {f : ℝ → ℝ} (hm : Measurable f) (h : ∀ t, f t ∈ Icc (0 : ℝ) 1) :
      IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 1
        (ae_of_all _ fun t => by simpa only [Real.norm_of_nonneg (h t).1] using (h t).2))
  have ha := hi a.measurable a.mem_Icc
  have hmeas := a.measurable.mul (b.measurable.comp (measurable_id.add_const δ))
  have hab := hi hmeas (fun t => ⟨mul_nonneg (a.mem_Icc t).1 (b.mem_Icc (t + δ)).1,
    (mul_le_of_le_one_right (a.mem_Icc t).1 (b.mem_Icc (t + δ)).2).trans (a.mem_Icc t).2⟩)
  exact intervalIntegral.integral_mono_on (by norm_num) hab ha fun t _ =>
    mul_le_of_le_one_right (a.mem_Icc t).1 (b.mem_Icc (t + δ)).2

/-- The exact symmetric two-slot TDMA profile value at any nonnegative delay width. -/
theorem twoSlotTdma_value {α : ℝ} (hα : 0 ≤ α) :
    bandOverlapV α twoSlotTdmaFirst twoSlotTdmaSecond = max 0 (1 / 2 - α) := by
  have hA : twoSlotTdmaFirst.mean = 1 / 2 := by
    unfold twoSlotTdmaFirst
    rw [stepActivityProfile_mean, Fin.sum_univ_two]
    norm_num [firstHalfCells]
  have hB : twoSlotTdmaSecond.mean = 1 / 2 := by
    unfold twoSlotTdmaSecond
    rw [stepActivityProfile_mean, Fin.sum_univ_two]
    norm_num [secondHalfCells]
  have hbdd : BddAbove {r : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧
      r = activityOverlap twoSlotTdmaFirst twoSlotTdmaSecond δ} := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨δ, _, rfl⟩
    exact (overlap_le_first_mean _ _ δ).trans (le_of_eq hA)
  let β := min α (1 / 2)
  have hβ0 : 0 ≤ β := le_min hα (by norm_num)
  have hβ : |β| ≤ α := by rw [abs_of_nonneg hβ0]; exact min_le_left _ _
  have hβhalf : |β| ≤ 1 / 2 := by rw [abs_of_nonneg hβ0]; exact min_le_right _ _
  have hval : activityOverlap twoSlotTdmaFirst twoSlotTdmaSecond β = β :=
    (twoSlotTdma_overlap hβhalf).trans (abs_of_nonneg hβ0)
  have hβmem : β ∈ {r : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧
      r = activityOverlap twoSlotTdmaFirst twoSlotTdmaSecond δ} := ⟨β, hβ, hval.symm⟩
  have hsup : sSup {r : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧
      r = activityOverlap twoSlotTdmaFirst twoSlotTdmaSecond δ} = β := by
    apply le_antisymm (csSup_le ⟨β, hβmem⟩ ?_) (le_csSup hbdd hβmem)
    rintro _ ⟨δ, hδ, rfl⟩
    rcases le_total α (1 / 2) with h | h
    · rw [show β = α from min_eq_left h, twoSlotTdma_overlap (hδ.trans h)]
      exact hδ
    · rw [show β = 1 / 2 from min_eq_right h, ← hA]
      exact overlap_le_first_mean _ _ δ
  unfold bandOverlapV
  rw [hA, hB, min_self, hsup]
  dsimp only [β]
  rcases le_total α (1 / 2) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_self]

/-- The combined constant-profile and TDMA lower bound in Proposition 1(1). -/
theorem cStar_ge_max_tdma {α : ℝ} (hα : 0 ≤ α) :
    max (1 / 4) (1 / 2 - α) ≤ cStar α := by
  refine max_le (cStar_ge_quarter hα) ?_
  have htdma : bandOverlapV α twoSlotTdmaFirst twoSlotTdmaSecond ≤ cStar α :=
    le_csSup (cStar_bddAbove α hα) ⟨twoSlotTdmaFirst, twoSlotTdmaSecond, rfl⟩
  rw [twoSlotTdma_value hα] at htdma
  exact (le_max_right _ _).trans htdma

/-- Any interval on which two-slot TDMA remains optimal ends at or before the
    open left endpoint supplied by the 200-cell witness. -/
theorem proposition1_part4_threshold {τ : ℝ}
    (hopt : ∀ α ∈ Ioo (0 : ℝ) τ, cStar α = bandOverlapV α twoSlotTdmaFirst twoSlotTdmaSecond) :
    τ ≤ 8250103 / 10 ^ 8 ∧ τ < 82502 / 10 ^ 6 := by
  have hτ : τ ≤ 8250103 / 10 ^ 8 := by
    by_contra! hlarge
    let β : ℝ := (8250103 / 10 ^ 8 + min τ (17 / 200)) / 2
    have hmin : (8250103 / 10 ^ 8 : ℝ) < min τ (17 / 200) := lt_min hlarge (by norm_num)
    have hβlo : (8250103 / 10 ^ 8 : ℝ) < β := by dsimp [β]; linarith
    have hβ0 : (0 : ℝ) < β := lt_trans (by norm_num) hβlo
    have hβmin : β < min τ (17 / 200) := by dsimp [β]; linarith
    have hβhi := hβmin.le.trans (min_le_right τ (17 / 200))
    have hbeat := proposition1_part4_tdma_beaten.2.2.2.2.1 β
      (Or.inr (Or.inr (Or.inr ⟨hβlo, hβhi⟩)))
    have heq := hopt β ⟨hβ0, hβmin.trans_le (min_le_left _ _)⟩
    rw [twoSlotTdma_value hβ0.le, max_eq_right (by linarith)] at heq
    exact (ne_of_gt hbeat) heq
  exact ⟨hτ, hτ.trans_lt (by norm_num)⟩

open Lean in
run_cmd do
  for decl in [``twoSlotTdma_value, ``cStar_ge_max_tdma, ``proposition1_part4_threshold] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
