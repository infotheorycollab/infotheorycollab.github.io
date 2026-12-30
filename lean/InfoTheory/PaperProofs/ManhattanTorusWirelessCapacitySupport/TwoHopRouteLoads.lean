import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopUniformRoutes
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopSymmetrization

/-! Uniform route loads, expressed as the three direction-class means. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable def uniformTorusDemand {m : ℕ} (η : ℝ) (δ : ZMod m × ZMod m) : ℝ :=
  if δ = 0 then 0 else η / ((m : ℝ) ^ 2 - 1)

/-- For a quantity that vanishes at zero displacement, this is the mean over
the other torus displacements. -/
noncomputable def offsetMean {m : ℕ} [NeZero m] (f : ZMod m × ZMod m → ℕ) : ℝ :=
  (∑ δ, (f δ : ℝ)) / ((m : ℝ) ^ 2 - 1)

private theorem uniformTorusDemand_nonneg {m : ℕ} (hm : 5 ≤ m) {η : ℝ} (hη : 0 ≤ η) :
    ∀ δ : ZMod m × ZMod m, 0 ≤ uniformTorusDemand η δ := by
  intro δ
  have hmr : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hdenom : 0 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
  by_cases hd : δ = 0
  · simp [uniformTorusDemand, hd]
  · simp [uniformTorusDemand, hd, div_nonneg hη hdenom]

private theorem sum_count_eq_filter {D : Type*} [DecidableEq D] (route : List D) (B : Finset D) :
    (∑ d ∈ B, route.count d) = (route.filter (fun d => d ∈ B)).length := by
  induction route with
  | nil => simp
  | cons d route ih =>
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib]
    rw [ih]
    by_cases hd : d ∈ B
    · have heq : (∑ e ∈ B, if d = e then 1 else 0) = (1 : ℕ) := by simp [eq_comm, hd]
      simp [List.filter_cons, hd, heq, add_comm]
    · have heq : (∑ e ∈ B, if d = e then 1 else 0) = (0 : ℕ) := by simp [eq_comm, hd]
      simp [List.filter_cons, hd, heq]

private theorem route_length_classes (route : List (Fin 12)) :
    (route.filter fun d => d.val < 4).length +
      (route.filter fun d => 4 ≤ d.val ∧ d.val < 8).length +
      (route.filter fun d => 8 ≤ d.val).length = route.length := by
  induction route with
  | nil => rfl
  | cons d route ih =>
    simp only [Bool.decide_and] at ih ⊢
    by_cases h₁ : d.val < 4
    · have h₂ : ¬ (4 ≤ d.val ∧ d.val < 8) := by omega
      have h₃ : ¬ 8 ≤ d.val := by omega
      simp [List.filter_cons, h₁, h₂, h₃]
      omega
    · by_cases h₂ : d.val < 8
      · have h₃ : ¬ 8 ≤ d.val := by omega
        simp [List.filter_cons, h₁, h₂, h₃, Nat.le_of_not_lt h₁]
        omega
      · simp [List.filter_cons, h₁, h₂, Nat.le_of_not_lt h₂]
        omega

private theorem route_class_counts {m : ℕ} (many : Bool) (δ : ZMod m × ZMod m) (d : Fin 12) :
    (∑ e ∈ twoHopOrbitClass d, (uniformTwoHopRoute many δ).count e) =
      if d.val < 4 then uniformParityCost δ
      else if d.val < 8 then uniformWrappedLength δ / 2 - uniformRouteDiagonals many δ
      else uniformRouteDiagonals many δ := by
  rw [sum_count_eq_filter]
  obtain ⟨hdiag, hshort, htotal⟩ := uniformTwoHopRoute_counts many δ
  have hclass (e : Fin 12) : e ∈ twoHopOrbitClass d ↔
      if d.val < 4 then e.val < 4 else if d.val < 8 then 4 ≤ e.val ∧ e.val < 8 else 8 ≤ e.val := by
    simp only [twoHopOrbitClass, Finset.mem_filter, Finset.mem_univ, true_and]
    have he := e.isLt
    have hd := d.isLt
    split
    · omega
    · split <;> omega
  simp_rw [hclass]
  split <;> rename_i hd
  · simpa [hd] using hshort
  · split <;> rename_i he
    · have hsum := route_length_classes (uniformTwoHopRoute many δ)
      simp [hd, he] at *
      omega
    · simpa [hd, he] using hdiag

noncomputable def uniformRotatedLoad {m : ℕ} [NeZero m] (η : ℝ) (many : Bool) : Fin 12 → ℝ :=
  twoHopRotationAverage (directionWalkLoad (uniformTorusDemand (m := m) η) (uniformTwoHopRoute many))

theorem uniformRotatedLoad_realized {m : ℕ} [NeZero m] (hm : 5 ≤ m) {η : ℝ} (hη : 0 ≤ η)
    (many : Bool) :
    RealizesDirectionLoad (twoHopStep m) (uniformTorusDemand η) (uniformRotatedLoad (m := m) η many) := by
  refine twoHopRotationAverage_load ?_
    (directionWalkLoad_realized (twoHopStep m) (twoHopStep_injective m hm)
      (uniformTorusDemand η) (uniformTorusDemand_nonneg hm hη) (uniformTwoHopRoute many)
      (uniformTwoHopRoute_endpoint many))
  intro δ
  have hz : torusQuarterTurn m δ = 0 ↔ δ = 0 := by
    exact ⟨fun h => (torusQuarterTurn m).injective (h.trans (map_zero _).symm), by
      intro h
      simp [h]⟩
  simp [uniformTorusDemand, hz]

theorem uniformRotatedLoad_eq_class_mean {m : ℕ} [NeZero m] (η : ℝ) (many : Bool) (d : Fin 12) :
    uniformRotatedLoad (m := m) η many d =
      η / 4 * offsetMean (m := m) (fun δ =>
        if d.val < 4 then uniformParityCost δ
        else if d.val < 8 then uniformWrappedLength δ / 2 - uniformRouteDiagonals many δ
        else uniformRouteDiagonals many δ) := by
  unfold uniformRotatedLoad
  rw [twoHopRotationAverage_eq_class_sum]
  simp only [directionWalkLoad]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Nat.cast_sum, route_class_counts]
  have hzero :
      (if d.val < 4 then uniformParityCost (0 : ZMod m × ZMod m)
        else if d.val < 8 then uniformWrappedLength (0 : ZMod m × ZMod m) / 2 -
          uniformRouteDiagonals many (0 : ZMod m × ZMod m)
        else uniformRouteDiagonals many (0 : ZMod m × ZMod m)) = 0 := by
    cases many <;> simp [uniformParityCost, uniformWrappedLength, wrappedAxisLength,
      uniformRouteDiagonals, uniformReducedLengths, twoHopReducedLengths]
  have hterm (δ : ZMod m × ZMod m) :
      uniformTorusDemand η δ *
        (if d.val < 4 then uniformParityCost δ
        else if d.val < 8 then uniformWrappedLength δ / 2 - uniformRouteDiagonals many δ
        else uniformRouteDiagonals many δ : ℕ) =
      η / ((m : ℝ) ^ 2 - 1) *
        (if d.val < 4 then uniformParityCost δ
        else if d.val < 8 then uniformWrappedLength δ / 2 - uniformRouteDiagonals many δ
        else uniformRouteDiagonals many δ : ℕ) := by
    by_cases hd : δ = 0
    · simp [hd, hzero, uniformTorusDemand]
    · simp [hd, uniformTorusDemand]
  simp_rw [hterm]
  rw [← Finset.mul_sum, offsetMean]
  ring

open Lean Elab Command in
run_cmd do
  for name in [``uniformRotatedLoad_realized, ``uniformRotatedLoad_eq_class_mean] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
