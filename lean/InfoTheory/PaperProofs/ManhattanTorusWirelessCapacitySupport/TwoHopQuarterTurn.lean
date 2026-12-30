import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopGeometry

/-! The three direction orbits of quarter-turn averaging on the two-hop torus. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

def torusQuarterTurn (m : ℕ) : (ZMod m × ZMod m) ≃+ (ZMod m × ZMod m) where
  toFun u := (-u.2, u.1)
  invFun u := (u.2, -u.1)
  left_inv := by intro u; apply Prod.ext <;> simp
  right_inv := by intro u; apply Prod.ext <;> simp
  map_add' := by intro u v; apply Prod.ext <;> simp [add_comm]

private def quarterTurnIndex : Fin 12 → Fin 12 :=
  ![2, 3, 1, 0, 6, 7, 5, 4, 10, 8, 11, 9]

def twoHopQuarterTurn : Fin 12 ≃ Fin 12 where
  toFun := quarterTurnIndex
  invFun := ![3, 2, 0, 1, 7, 6, 4, 5, 9, 11, 8, 10]
  left_inv := by decide
  right_inv := by decide

theorem torusQuarterTurn_step (m : ℕ) (d : Fin 12) :
    torusQuarterTurn m (twoHopStep m d) = twoHopStep m (twoHopQuarterTurn d) := by
  fin_cases d <;> apply Prod.ext <;>
    simp [torusQuarterTurn, twoHopStep, twoHopOffset, twoHopQuarterTurn, quarterTurnIndex]

theorem torusQuarterTurn_step_inv (m : ℕ) (d : Fin 12) :
    (torusQuarterTurn m).symm (twoHopStep m d) = twoHopStep m (twoHopQuarterTurn.symm d) := by
  apply (torusQuarterTurn m).injective
  simp [torusQuarterTurn_step]

/-- The four rotations of a direction, in order of application. -/
def twoHopOrbit (d : Fin 12) : Fin 4 → Fin 12 :=
  ![d, twoHopQuarterTurn d, twoHopQuarterTurn (twoHopQuarterTurn d),
    twoHopQuarterTurn (twoHopQuarterTurn (twoHopQuarterTurn d))]

theorem twoHopOrbit_injective (d : Fin 12) : Function.Injective (twoHopOrbit d) := by
  have h : ∀ d : Fin 12, ∀ i j : Fin 4, twoHopOrbit d i = twoHopOrbit d j → i = j := by decide
  exact h d

def twoHopOrbitClass (d : Fin 12) : Finset (Fin 12) :=
  Finset.univ.filter (fun e => e.val / 4 = d.val / 4)

theorem twoHopOrbit_image (d : Fin 12) :
    Finset.univ.image (twoHopOrbit d) = twoHopOrbitClass d := by
  have h : ∀ d : Fin 12, Finset.univ.image (twoHopOrbit d) = twoHopOrbitClass d := by decide
  exact h d

noncomputable def twoHopRotationAverage (r : Fin 12 → ℝ) : Fin 12 → ℝ := fun d =>
  (∑ i : Fin 4, r (twoHopOrbit d i)) / 4

theorem twoHopRotationAverage_eq_class_sum (r : Fin 12 → ℝ) (d : Fin 12) :
    twoHopRotationAverage r d = (∑ e ∈ twoHopOrbitClass d, r e) / 4 := by
  classical
  rw [← twoHopOrbit_image, twoHopRotationAverage,
    Finset.sum_image (twoHopOrbit_injective d).injOn]

theorem twoHopRotationAverage_same_class (r : Fin 12 → ℝ) {d e : Fin 12}
    (h : d.val / 4 = e.val / 4) :
    twoHopRotationAverage r d = twoHopRotationAverage r e := by
  rw [twoHopRotationAverage_eq_class_sum, twoHopRotationAverage_eq_class_sum, twoHopOrbitClass,
    twoHopOrbitClass, h]

open Lean Elab Command in
run_cmd do
  for name in [``torusQuarterTurn_step, ``torusQuarterTurn_step_inv, ``twoHopOrbit_injective,
      ``twoHopOrbit_image, ``twoHopRotationAverage_eq_class_sum, ``twoHopRotationAverage_same_class] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
