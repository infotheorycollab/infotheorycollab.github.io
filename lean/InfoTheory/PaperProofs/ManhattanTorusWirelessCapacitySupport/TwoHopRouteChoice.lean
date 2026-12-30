import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopGeometry

/-! Shortest distance-two routes with a prescribed diagonal count. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

def twoHopSign (p : Bool) : ℤ := if p then 1 else -1

private def axisDirection (horizontal positive long : Bool) : Fin 12 :=
  if horizontal then
    if positive then (if long then 4 else 0) else (if long then 5 else 1)
  else
    if positive then (if long then 6 else 2) else (if long then 7 else 3)

private def diagonalDirection (xpos ypos : Bool) : Fin 12 :=
  if xpos then (if ypos then 8 else 9) else (if ypos then 10 else 11)

private theorem axisDirection_offset (h p l : Bool) :
    twoHopOffset (axisDirection h p l) =
      if h then (twoHopSign p * (if l then 2 else 1), 0)
      else (0, twoHopSign p * (if l then 2 else 1)) := by
  cases h <;> cases p <;> cases l <;> decide

private theorem diagonalDirection_offset (xpos ypos : Bool) :
    twoHopOffset (diagonalDirection xpos ypos) = (twoHopSign xpos, twoHopSign ypos) := by
  cases xpos <;> cases ypos <;> decide

/-- An even-distance route first takes the diagonal hops, then the horizontal
and vertical axial hops. -/
def twoHopEvenRoute (xpos ypos : Bool) (x y diag : ℕ) : List (Fin 12) :=
  List.replicate diag (diagonalDirection xpos ypos) ++
    List.replicate ((x - diag) / 2) (axisDirection true xpos true) ++
    List.replicate ((y - diag) / 2) (axisDirection false ypos true)

private theorem twoHopEvenRoute_offset (xpos ypos : Bool) (x y diag : ℕ)
    (hx : diag ≤ x) (hy : diag ≤ y) (hpx : x % 2 = diag % 2) (hpy : y % 2 = diag % 2) :
    ((twoHopEvenRoute xpos ypos x y diag).map twoHopOffset).sum =
      (twoHopSign xpos * x, twoHopSign ypos * y) := by
  have hx' : (diag : ℤ) + (2 : ℤ) * (((x - diag) / 2 : ℕ) : ℤ) = (x : ℤ) := by omega
  have hy' : (diag : ℤ) + (2 : ℤ) * (((y - diag) / 2 : ℕ) : ℤ) = (y : ℤ) := by omega
  simp only [twoHopEvenRoute, List.map_append, List.map_replicate, List.sum_append,
    List.sum_replicate, axisDirection_offset, diagonalDirection_offset]
  apply Prod.ext
  · change (diag : ℤ) * twoHopSign xpos +
      (((x - diag) / 2 : ℕ) : ℤ) * (twoHopSign xpos * 2) +
      (((y - diag) / 2 : ℕ) : ℤ) * 0 = twoHopSign xpos * x
    linear_combination twoHopSign xpos * hx'
  · change (diag : ℤ) * twoHopSign ypos +
      (((x - diag) / 2 : ℕ) : ℤ) * 0 +
      (((y - diag) / 2 : ℕ) : ℤ) * (twoHopSign ypos * 2) = twoHopSign ypos * y
    linear_combination twoHopSign ypos * hy'

private theorem twoHopOffset_sum_cast (m : ℕ) (route : List (Fin 12)) :
    (route.map (twoHopStep m)).sum =
      ((((route.map twoHopOffset).sum).1 : ZMod m), (((route.map twoHopOffset).sum).2 : ZMod m)) := by
  induction route with
  | nil => simp; rfl
  | cons d r ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    apply Prod.ext <;> simp [twoHopStep]

theorem twoHopEvenRoute_endpoint (m : ℕ) (xpos ypos : Bool) (x y diag : ℕ)
    (hx : diag ≤ x) (hy : diag ≤ y) (hpx : x % 2 = diag % 2) (hpy : y % 2 = diag % 2) :
    ((twoHopEvenRoute xpos ypos x y diag).map (twoHopStep m)).sum =
      (((twoHopSign xpos * x : ℤ) : ZMod m), ((twoHopSign ypos * y : ℤ) : ZMod m)) := by
  rw [twoHopOffset_sum_cast, twoHopEvenRoute_offset xpos ypos x y diag hx hy hpx hpy]

theorem twoHopEvenRoute_length (xpos ypos : Bool) (x y diag : ℕ)
    (hx : diag ≤ x) (hy : diag ≤ y) (hpx : x % 2 = diag % 2) (hpy : y % 2 = diag % 2) :
    (twoHopEvenRoute xpos ypos x y diag).length = (x + y) / 2 := by
  simp only [twoHopEvenRoute, List.length_append, List.length_replicate]
  omega

theorem twoHopEvenRoute_direction_counts (xpos ypos : Bool) (x y diag : ℕ) :
    let route := twoHopEvenRoute xpos ypos x y diag
    (route.filter fun d => 8 ≤ d.val).length = diag ∧
      (route.filter fun d => d.val < 4).length = 0 := by
  cases xpos <;> cases ypos <;>
    simp [twoHopEvenRoute, diagonalDirection, axisDirection, List.filter_append]

/-- The first and last feasible diagonal counts in an even-distance
shortest route are the horizontal parity and the shorter coordinate. -/
theorem twoHopDiagonal_endpoints (x y : ℕ) (heven : (x + y) % 2 = 0) :
    (x % 2 ≤ x ∧ x % 2 ≤ y ∧ y % 2 = x % 2 % 2) ∧
      (min x y ≤ x ∧ min x y ≤ y ∧ x % 2 = min x y % 2 ∧ y % 2 = min x y % 2) := by
  by_cases h : x ≤ y
  · rw [min_eq_left h]; omega
  · rw [min_eq_right (by omega)]; omega

open Lean Elab Command in
run_cmd do
  for name in [``twoHopEvenRoute_endpoint, ``twoHopEvenRoute_length,
      ``twoHopEvenRoute_direction_counts, ``twoHopDiagonal_endpoints] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
