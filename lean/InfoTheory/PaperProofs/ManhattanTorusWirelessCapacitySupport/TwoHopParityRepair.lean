import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopRouteChoice

/-! The one-hop correction that makes both residual coordinate parities match. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

private def repairDirection (horizontal xpos ypos : Bool) : Fin 12 :=
  if horizontal then (if xpos then 0 else 1) else (if ypos then 2 else 3)

private theorem repairDirection_offset (h xp yp : Bool) :
    twoHopOffset (repairDirection h xp yp) =
      if h then (twoHopSign xp, 0) else (0, twoHopSign yp) := by
  cases h <;> cases xp <;> cases yp <;> decide

/-- Remove one unit in the odd coordinate when the total distance is odd. -/
def twoHopReducedLengths (x y : ℕ) : ℕ × ℕ :=
  if (x + y) % 2 = 0 then (x, y) else
    if x % 2 = 1 then (x - 1, y) else (x, y - 1)

theorem twoHopReducedLengths_spec (x y : ℕ) :
    let reduced := twoHopReducedLengths x y
    reduced.1 ≤ x ∧ reduced.2 ≤ y ∧
    reduced.1 + reduced.2 = x + y - (x + y) % 2 ∧
    reduced.1 % 2 = reduced.2 % 2 ∧
    min x y ≤ min reduced.1 reduced.2 + 1 := by
  simp only [twoHopReducedLengths]
  split
  · omega
  · split <;> omega

/-- A prescribed diagonal count after at most one short correction hop. -/
def twoHopRoute (xp yp : Bool) (x y k : ℕ) : List (Fin 12) :=
  let r := twoHopReducedLengths x y
  let long := twoHopEvenRoute xp yp r.1 r.2 k
  if (x + y) % 2 = 0 then long
  else repairDirection (x % 2 == 1) xp yp :: long

theorem twoHopRoute_counts (xp yp : Bool) (x y k : ℕ) :
    ((twoHopRoute xp yp x y k).filter fun d => 8 ≤ d.val).length = k ∧
      ((twoHopRoute xp yp x y k).filter fun d => d.val < 4).length = (x + y) % 2 := by
  simp only [twoHopRoute]
  split <;> rename_i hp
  · simpa only [hp] using twoHopEvenRoute_direction_counts xp yp
      (twoHopReducedLengths x y).1 (twoHopReducedLengths x y).2 k
  · have ho : (x + y) % 2 = 1 := by omega
    have ⟨hd, hs⟩ := twoHopEvenRoute_direction_counts xp yp
      (twoHopReducedLengths x y).1 (twoHopReducedLengths x y).2 k
    have hh (b : Bool) : (repairDirection b xp yp).val < 4 ∧
        ¬ 8 ≤ (repairDirection b xp yp).val := by cases b <;> cases xp <;> cases yp <;> decide
    have h := hh (x % 2 == 1)
    simp [List.filter_cons, hd, hs, ho, h.1, h.2]

theorem twoHopRoute_length (xp yp : Bool) (x y k : ℕ)
    (hk : k ≤ min (twoHopReducedLengths x y).1 (twoHopReducedLengths x y).2)
    (hp : (twoHopReducedLengths x y).1 % 2 = k % 2) :
    (twoHopRoute xp yp x y k).length = (x + y) / 2 + (x + y) % 2 := by
  have ⟨_, _, hsum, hpar, _⟩ := twoHopReducedLengths_spec x y
  have hlength := twoHopEvenRoute_length xp yp _ _ k (le_min_iff.mp hk).1
    (le_min_iff.mp hk).2 hp (hpar.symm.trans hp)
  simp only [twoHopRoute]
  split <;> rename_i h
  · rw [hlength, hsum]
    omega
  · rw [List.length_cons, hlength, hsum]
    omega

theorem twoHopRoute_endpoint (m : ℕ) (xp yp : Bool) (x y k : ℕ)
    (hk : k ≤ min (twoHopReducedLengths x y).1 (twoHopReducedLengths x y).2)
    (hp : (twoHopReducedLengths x y).1 % 2 = k % 2) :
    ((twoHopRoute xp yp x y k).map (twoHopStep m)).sum =
      (((twoHopSign xp * x : ℤ) : ZMod m), ((twoHopSign yp * y : ℤ) : ZMod m)) := by
  have ⟨_, _, _, hpar, _⟩ := twoHopReducedLengths_spec x y
  have hend := twoHopEvenRoute_endpoint m xp yp _ _ k (le_min_iff.mp hk).1
    (le_min_iff.mp hk).2 hp (hpar.symm.trans hp)
  simp only [twoHopRoute]
  split <;> rename_i h
  · rw [hend]
    simp [twoHopReducedLengths, h]
  · rw [List.map_cons, List.sum_cons, hend]
    by_cases hx : x % 2 = 1
    · have hxpos : 1 ≤ x := by omega
      have hd : (x % 2 == 1) = true := by simp [hx]
      simp only [hd, twoHopReducedLengths, h, hx, ite_eq_left, ite_eq_right]
      apply Prod.ext
      · change ((twoHopOffset (repairDirection true xp yp)).1 : ZMod m) +
          ((twoHopSign xp * ((x - 1 : ℕ) : ℤ) : ℤ) : ZMod m) = _
        rw [repairDirection_offset]
        simp [Nat.cast_sub hxpos]
        ring
      · simp [twoHopStep, repairDirection_offset]
    · have hypos : 1 ≤ y := by omega
      have hd : (x % 2 == 1) = false := by simp [hx]
      simp only [hd, twoHopReducedLengths, h, hx, ite_eq_left, ite_eq_right]
      apply Prod.ext
      · simp [twoHopStep, repairDirection_offset]
      · change ((twoHopOffset (repairDirection false xp yp)).2 : ZMod m) +
          ((twoHopSign yp * ((y - 1 : ℕ) : ℤ) : ℤ) : ZMod m) = _
        rw [repairDirection_offset]
        simp [Nat.cast_sub hypos]
        ring

open Lean Elab Command in
run_cmd do
  for name in [``twoHopReducedLengths_spec, ``twoHopRoute_counts, ``twoHopRoute_length,
      ``twoHopRoute_endpoint] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
