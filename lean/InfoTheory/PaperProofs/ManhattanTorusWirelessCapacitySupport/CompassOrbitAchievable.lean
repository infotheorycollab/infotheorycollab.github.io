import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSymmetry
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassPeriodicRepresentatives
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassPeriodDivisibility
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassDownwardClosure

/-! Achievability of the compass vertices after coordinate symmetries and
time sharing, including the exact period-divisibility cases. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

/-- The time-sharing region of compass link rates on the square torus. -/
def manhattanCompassRegion (m M : ℕ) [NeZero m] : Set (Fin 4 → ℝ) :=
  convexHull ℝ (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)

/-- The eight direction permutations of the square, represented by first
reflecting either coordinate, then optionally exchanging the axes. -/
def compassOrientation (x y swap : Bool) : Fin 4 ≃ Fin 4 :=
  (if x then Equiv.swap 0 1 else Equiv.refl _).trans
    ((if y then Equiv.swap 2 3 else Equiv.refl _).trans
      (if swap then (Equiv.swap 0 2).trans (Equiv.swap 1 3) else Equiv.refl _))

private def compassSpatialOrientation (m : ℕ) (x y swap : Bool) :
    (ZMod m × ZMod m) ≃+ (ZMod m × ZMod m) :=
  (if x then compassReflectX m else AddEquiv.refl _).trans
    ((if y then compassReflectY m else AddEquiv.refl _).trans
      (if swap then compassSwapAxes m else AddEquiv.refl _))

private theorem compassSpatialOrientation_step (m : ℕ) (x y swap : Bool) (d : Fin 4) :
    compassSpatialOrientation m x y swap (manhattanStep m d) =
      manhattanStep m (compassOrientation x y swap d) := by
  cases x <;> cases y <;> cases swap <;> fin_cases d <;>
    simp [compassSpatialOrientation, compassOrientation, compassReflectX, compassReflectY,
      compassSwapAxes, manhattanStep, Equiv.swap, Equiv.swapCore]

/-- Any orientation of an achievable compass vector is achievable. -/
theorem manhattanCompassRegion_orientation_mem (m M : ℕ) [NeZero m]
    (x y swap : Bool) {r : Fin 4 → ℝ} (h : r ∈ manhattanCompassRegion m M) :
    (fun d => r ((compassOrientation x y swap).symm d)) ∈ manhattanCompassRegion m M :=
  compassRegion_perm_mem _ _ _ _ (compassSpatialOrientation_step m x y swap) h

/-- All compass orbit representatives listed in the paper, including their
orientations under the square's eight symmetries. -/
def printedCompassOrbitPoints (M : ℕ) : Set (Fin 4 → ℝ) :=
  {r | ∃ t ∈ printedCompassRepresentatives M, ∃ x y swap : Bool,
    r = fun d => t ((compassOrientation x y swap).symm d)}

/-- The coordinatewise nonnegative downward hull of the oriented printed
rates, closed under time sharing. -/
def printedCompassInnerRegion (M : ℕ) : Set (Fin 4 → ℝ) :=
  {r | (∀ d, 0 ≤ r d) ∧ ∃ t ∈ convexHull ℝ (printedCompassOrbitPoints M), r ≤ t}

private theorem printedCompassOrbitPoints_mem_of_dvd (m M : ℕ) [NeZero m] (hm : 3 ≤ m)
    (hperiod : printedCompassPeriod M ∣ m) :
    printedCompassOrbitPoints M ⊆ manhattanCompassRegion m M := by
  rintro r ⟨t, ht, x, y, swap, rfl⟩
  obtain ⟨p, q, hp, hq, A, hpd, hqd, hA, rfl⟩ := printedCompassRepresentatives_periodic M t ht
  exact manhattanCompassRegion_orientation_mem m M x y swap
    (periodicCompassRate_mem_of_dvd m p q M hm (hpd.trans hperiod) (hqd.trans hperiod) A hA)

/-- All points below the convex hull of the exact oriented periodic rates
are achieved without seam loss when the common period divides m. -/
theorem printedCompassInnerRegion_subset_of_dvd (m M : ℕ) [NeZero m] (hm : 3 ≤ m)
    (hperiod : printedCompassPeriod M ∣ m) :
    printedCompassInnerRegion M ⊆ manhattanCompassRegion m M := by
  rintro r ⟨hr, t, ht, hrt⟩
  exact manhattan_compassRegion_downwardClosed hm M
    (convexHull_min (printedCompassOrbitPoints_mem_of_dvd m M hm hperiod) (convex_convexHull ℝ _) ht)
    hr hrt

/-- The nonnegative downward hull of the exact oriented periodic rates
achieves the one-cell seam inner bound for every side m ≥ 3. -/
theorem printedCompassInnerRegion_seam_subset (m M : ℕ) [NeZero m] (hm : 3 ≤ m) :
    (fun r : Fin 4 → ℝ => compassSeamFactor m • r) '' printedCompassInnerRegion M ⊆
      manhattanCompassRegion m M := by
  have hscale : 0 ≤ compassSeamFactor m := by unfold compassSeamFactor; positivity
  have hpoint : printedCompassOrbitPoints M ⊆
      (fun r : Fin 4 → ℝ => compassSeamFactor m • r) ⁻¹' manhattanCompassRegion m M := by
    rintro r ⟨t, ht, x, y, swap, rfl⟩
    exact manhattanCompassRegion_orientation_mem m M x y swap
      (printedCompassRepresentatives_seam_mem m M hm ht)
  rintro _ ⟨r, ⟨hr, t, ht, hrt⟩, rfl⟩
  have hscaled := convexHull_min hpoint ((convex_convexHull ℝ _).smul_preimage (compassSeamFactor m)) ht
  refine manhattan_compassRegion_downwardClosed hm M hscaled (fun d => ?_) (fun d => ?_)
  · exact mul_nonneg hscale (hr d)
  · exact mul_le_mul_of_nonneg_left (hrt d) hscale

open Lean Elab Command in
run_cmd do
  for n in [``manhattanCompassRegion_orientation_mem, ``printedCompassInnerRegion_subset_of_dvd,
      ``printedCompassInnerRegion_seam_subset] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
