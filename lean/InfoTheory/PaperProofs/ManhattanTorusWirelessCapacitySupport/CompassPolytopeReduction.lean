import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassOrbitAchievable
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassDischarging

/-! The manuscript's compass inequalities and the composition with its
two exact patch certificates and rational vertex enumeration. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

private def compassTotal (r : Fin 4 → ℝ) : ℝ := r 0 + r 1 + r 2 + r 3

private def compassMax (r : Fin 4 → ℝ) : ℝ := max (max (r 0) (r 1)) (max (r 2) (r 3))

private def compassMin (r : Fin 4 → ℝ) : ℝ := min (min (r 0) (r 1)) (min (r 2) (r 3))

private def compassAxisMax (a b : ℝ) (r : Fin 4 → ℝ) : ℝ :=
  max (a * r 0 + b * r 1) (b * r 0 + a * r 1) +
    max (a * r 2 + b * r 3) (b * r 2 + a * r 3)

/-- The four limiting compass polytopes as printed in the manuscript. -/
def printedCompassPolytope (M : ℕ) : Set (Fin 4 → ℝ) :=
  {r | (∀ d, 0 ≤ r d) ∧ match M with
    | 1 => compassAxisMax 3 1 r ≤ 1
    | 2 => compassAxisMax 2 1 r ≤ 1
    | 3 => compassTotal r + compassMax r ≤ 1 ∧
        compassAxisMax 5 3 r ≤ 3 ∧
        3 * compassTotal r - 2 * compassMin r ≤ 2
    | 4 => compassTotal r + compassMax r ≤ 1
    | _ => False}

private def flipXRate (r : Fin 4 → ℝ) : Fin 4 → ℝ := ![r 1, r 0, r 2, r 3]

private def flipYRate (r : Fin 4 → ℝ) : Fin 4 → ℝ := ![r 0, r 1, r 3, r 2]

private def swapAxesRate (r : Fin 4 → ℝ) : Fin 4 → ℝ := ![r 2, r 3, r 0, r 1]

private theorem flipXRate_mem (m M : ℕ) [NeZero m] {r : Fin 4 → ℝ}
    (hr : r ∈ manhattanCompassRegion m M) : flipXRate r ∈ manhattanCompassRegion m M := by
  have h := (manhattan_compassRegion_reflections_swap m M hr).1
  have he : flipXRate r = fun d => r ((Equiv.swap 0 1).symm d) := by
    funext d
    fin_cases d <;> simp [flipXRate, Equiv.swap, Equiv.swapCore]
  exact he ▸ h

private theorem flipYRate_mem (m M : ℕ) [NeZero m] {r : Fin 4 → ℝ}
    (hr : r ∈ manhattanCompassRegion m M) : flipYRate r ∈ manhattanCompassRegion m M := by
  have h := (manhattan_compassRegion_reflections_swap m M hr).2.1
  have he : flipYRate r = fun d => r ((Equiv.swap 2 3).symm d) := by
    funext d
    fin_cases d <;> simp [flipYRate, Equiv.swap, Equiv.swapCore]
  exact he ▸ h

private theorem swapAxesRate_mem (m M : ℕ) [NeZero m] {r : Fin 4 → ℝ}
    (hr : r ∈ manhattanCompassRegion m M) : swapAxesRate r ∈ manhattanCompassRegion m M := by
  have h := (manhattan_compassRegion_reflections_swap m M hr).2.2
  have he : swapAxesRate r = fun d => r (((Equiv.swap 0 2).trans (Equiv.swap 1 3)).symm d) := by
    funext d
    fin_cases d <;> simp [swapAxesRate, Equiv.swap, Equiv.swapCore]
  exact he ▸ h

private theorem manhattanCompassRegion_nonneg (m M : ℕ) [NeZero m] {r : Fin 4 → ℝ}
    (hr : r ∈ manhattanCompassRegion m M) : ∀ d, 0 ≤ r d := by
  show r ∈ Set.Ici (0 : Fin 4 → ℝ)
  apply convexHull_min _ (convex_Ici _) hr
  rintro _ ⟨c, ⟨A, rfl⟩, rfl⟩ d
  change 0 ≤ compassService (manhattanStep m) (collisionLinkService (manhattanStep m) M A) d
  unfold compassService
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun _ _ => by unfold collisionLinkService; split <;> norm_num

private theorem compassAxisMax_le_of_facet (m M : ℕ) [NeZero m] (a b bound : ℝ)
    (h : ∀ r ∈ manhattanCompassRegion m M, a * r 0 + b * r 1 + a * r 2 + b * r 3 ≤ bound)
    (r : Fin 4 → ℝ) (hr : r ∈ manhattanCompassRegion m M) :
    compassAxisMax a b r ≤ bound := by
  have h₀ := h r hr
  have h₁ := h (flipXRate r) (flipXRate_mem m M hr)
  have h₂ := h (flipYRate r) (flipYRate_mem m M hr)
  have h₃ := h (flipYRate (flipXRate r)) (flipYRate_mem m M (flipXRate_mem m M hr))
  simp [flipXRate, flipYRate] at h₁ h₂ h₃
  unfold compassAxisMax
  rcases le_total (a * r 0 + b * r 1) (b * r 0 + a * r 1) with hx | hx
  · rw [max_eq_right hx]
    rcases le_total (a * r 2 + b * r 3) (b * r 2 + a * r 3) with hy | hy
    · rw [max_eq_right hy]
      linarith only [h₃]
    · rw [max_eq_left hy]
      linarith only [h₁]
  · rw [max_eq_left hx]
    rcases le_total (a * r 2 + b * r 3) (b * r 2 + a * r 3) with hy | hy
    · rw [max_eq_right hy]
      linarith only [h₂]
    · rw [max_eq_left hy]
      linarith only [h₀]

private theorem compassTotal_add_max_le_one (m M : ℕ) [NeZero m] (hm : 3 ≤ m)
    (r : Fin 4 → ℝ) (hr : r ∈ manhattanCompassRegion m M) :
    compassTotal r + compassMax r ≤ 1 := by
  have h₀ := compass_facet_east hm M hr
  have h₁ := compass_facet_east hm M (flipXRate_mem m M hr)
  have h₂ := compass_facet_east hm M (swapAxesRate_mem m M hr)
  have h₃ := compass_facet_east hm M (swapAxesRate_mem m M (flipYRate_mem m M hr))
  simp [flipXRate, flipYRate, swapAxesRate] at h₁ h₂ h₃
  have h (d : Fin 4) : r d ≤ 1 - compassTotal r := by
    fin_cases d
    · change r 0 ≤ 1 - compassTotal r
      unfold compassTotal
      linarith only [h₀]
    · change r 1 ≤ 1 - compassTotal r
      unfold compassTotal
      linarith only [h₁]
    · change r 2 ≤ 1 - compassTotal r
      unfold compassTotal
      linarith only [h₂]
    · change r 3 ≤ 1 - compassTotal r
      unfold compassTotal
      linarith only [h₃]
  have hmax : compassMax r ≤ 1 - compassTotal r :=
    max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  linarith only [hmax]

private theorem compassTotal_sub_min_le_two (m : ℕ) [NeZero m]
    (h : ∀ r ∈ manhattanCompassRegion m 3, 3 * r 0 + 3 * r 1 + 3 * r 2 + r 3 ≤ 2)
    (r : Fin 4 → ℝ) (hr : r ∈ manhattanCompassRegion m 3) :
    3 * compassTotal r - 2 * compassMin r ≤ 2 := by
  have h₀ := h r hr
  have h₁ := h (flipYRate r) (flipYRate_mem m 3 hr)
  have h₂ := h (swapAxesRate r) (swapAxesRate_mem m 3 hr)
  have h₃ := h (swapAxesRate (flipXRate r)) (swapAxesRate_mem m 3 (flipXRate_mem m 3 hr))
  simp [flipXRate, flipYRate, swapAxesRate] at h₁ h₂ h₃
  have hcoord (d : Fin 4) : (3 * compassTotal r - 2) / 2 ≤ r d := by
    fin_cases d
    · change (3 * compassTotal r - 2) / 2 ≤ r 0
      unfold compassTotal
      linarith only [h₃]
    · change (3 * compassTotal r - 2) / 2 ≤ r 1
      unfold compassTotal
      linarith only [h₂]
    · change (3 * compassTotal r - 2) / 2 ≤ r 2
      unfold compassTotal
      linarith only [h₁]
    · change (3 * compassTotal r - 2) / 2 ≤ r 3
      unfold compassTotal
      linarith only [h₀]
  have hmin : (3 * compassTotal r - 2) / 2 ≤ compassMin r :=
    le_min (le_min (hcoord 0) (hcoord 1)) (le_min (hcoord 2) (hcoord 3))
  linarith only [hmin]

/-- The outer inclusion follows from the two serialized facet representatives
together with the analytically verified C2, C3(a), C3(b), and C4 facets. -/
theorem manhattanCompassRegion_subset_printedPolytope (m M : ℕ) [NeZero m] (hm : 3 ≤ m)
    (hM : M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4)
    (hC1 : M = 1 → ∀ r ∈ manhattanCompassRegion m M, 3 * r 0 + r 1 + 3 * r 2 + r 3 ≤ 1)
    (hC3c : M = 3 → ∀ r ∈ manhattanCompassRegion m M, 3 * r 0 + 3 * r 1 + 3 * r 2 + r 3 ≤ 2) :
    manhattanCompassRegion m M ⊆ printedCompassPolytope M := by
  intro r hr
  refine ⟨manhattanCompassRegion_nonneg m M hr, ?_⟩
  rcases hM with rfl | rfl | rfl | rfl
  · exact compassAxisMax_le_of_facet m 1 3 1 1 (by simpa using hC1 rfl) r hr
  · exact compassAxisMax_le_of_facet m 2 2 1 1 (fun s hs => by simpa using compass_facet_C2 hm hs) r hr
  · exact ⟨compassTotal_add_max_le_one m 3 hm r hr,
      compassAxisMax_le_of_facet m 3 5 3 3 (fun _ hs => compass_facet_C3b hm hs) r hr,
      compassTotal_sub_min_le_two m (hC3c rfl) r hr⟩
  · exact compassTotal_add_max_le_one m 4 hm r hr

/-- The finite-m sandwich and divisibility equality. The three premises
are the two patch certificates and the rational vertex-enumeration
inclusion used by the manuscript. -/
theorem manhattanCompass_polytope_sandwich (m M : ℕ) [NeZero m] (hm : 3 ≤ m)
    (hM : M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4)
    (hC1 : M = 1 → ∀ r ∈ manhattanCompassRegion m M, 3 * r 0 + r 1 + 3 * r 2 + r 3 ≤ 1)
    (hC3c : M = 3 → ∀ r ∈ manhattanCompassRegion m M, 3 * r 0 + 3 * r 1 + 3 * r 2 + r 3 ≤ 2)
    (hvertices : printedCompassPolytope M ⊆ printedCompassInnerRegion M) :
    (fun r : Fin 4 → ℝ => compassSeamFactor m • r) '' printedCompassPolytope M ⊆
      manhattanCompassRegion m M ∧
    manhattanCompassRegion m M ⊆ printedCompassPolytope M ∧
    (printedCompassPeriod M ∣ m → manhattanCompassRegion m M = printedCompassPolytope M) := by
  have hout := manhattanCompassRegion_subset_printedPolytope m M hm hM hC1 hC3c
  exact ⟨(Set.image_mono hvertices).trans (printedCompassInnerRegion_seam_subset m M hm),
    hout, fun hd => Set.Subset.antisymm hout
      (hvertices.trans (printedCompassInnerRegion_subset_of_dvd m M hm hd))⟩

open Lean Elab Command in
run_cmd do
  for n in [``manhattanCompassRegion_subset_printedPolytope, ``manhattanCompass_polytope_sandwich] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
