import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopParityRepair
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TorusDistanceCounts

/-! Uniform torus routes at the two extremal diagonal counts. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

private def wrappedPositive {m : ℕ} (x : ZMod m) : Bool := decide (x.val ≤ m - x.val)

private theorem wrappedAxisLength_displacement {m : ℕ} [NeZero m] (x : ZMod m) :
    ((twoHopSign (wrappedPositive x) * (wrappedAxisLength x : ℤ) : ℤ) : ZMod m) = x := by
  have hx := x.val_lt
  by_cases h : x.val ≤ m - x.val
  · simp [wrappedPositive, twoHopSign, wrappedAxisLength, min_eq_left h, h, ZMod.natCast_zmod_val]
  · have hn : m - x.val ≤ x.val := by omega
    simp [wrappedPositive, twoHopSign, wrappedAxisLength, min_eq_right hn, h,
      Nat.cast_sub hx.le, ZMod.natCast_self, ZMod.natCast_zmod_val]

def uniformReducedLengths {m : ℕ} (δ : ZMod m × ZMod m) : ℕ × ℕ :=
  twoHopReducedLengths (wrappedAxisLength δ.1) (wrappedAxisLength δ.2)

def uniformRouteDiagonals {m : ℕ} (many : Bool) (δ : ZMod m × ZMod m) : ℕ :=
  let r := uniformReducedLengths δ
  if many then min r.1 r.2 else r.1 % 2

private theorem uniformRouteDiagonals_legal {m : ℕ} (many : Bool) (δ : ZMod m × ZMod m) :
    let r := uniformReducedLengths δ
    uniformRouteDiagonals many δ ≤ min r.1 r.2 ∧ r.1 % 2 = uniformRouteDiagonals many δ % 2 := by
  let r := uniformReducedLengths δ
  have hr : r.1 % 2 = r.2 % 2 :=
    (twoHopReducedLengths_spec (wrappedAxisLength δ.1) (wrappedAxisLength δ.2)).2.2.2.1
  change (if many then min r.1 r.2 else r.1 % 2) ≤ min r.1 r.2 ∧
    r.1 % 2 = (if many then min r.1 r.2 else r.1 % 2) % 2
  cases many
  · simp only [Bool.false_eq_true, ite_false]
    exact ⟨le_min (by omega) (by omega), by omega⟩
  · simp only [ite_true, le_refl, true_and]
    by_cases hle : r.1 ≤ r.2
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega), hr]

def uniformTwoHopRoute {m : ℕ} (many : Bool) (δ : ZMod m × ZMod m) : List (Fin 12) :=
  twoHopRoute (wrappedPositive δ.1) (wrappedPositive δ.2)
    (wrappedAxisLength δ.1) (wrappedAxisLength δ.2) (uniformRouteDiagonals many δ)

theorem uniformTwoHopRoute_endpoint {m : ℕ} [NeZero m] (many : Bool) (δ : ZMod m × ZMod m) :
    ((uniformTwoHopRoute many δ).map (twoHopStep m)).sum = δ := by
  obtain ⟨hk, hp⟩ := uniformRouteDiagonals_legal many δ
  rw [uniformTwoHopRoute, twoHopRoute_endpoint m _ _ _ _ _ hk hp]
  exact Prod.ext (wrappedAxisLength_displacement δ.1) (wrappedAxisLength_displacement δ.2)

def uniformWrappedLength {m : ℕ} (δ : ZMod m × ZMod m) : ℕ :=
  wrappedAxisLength δ.1 + wrappedAxisLength δ.2

def uniformParityCost {m : ℕ} (δ : ZMod m × ZMod m) : ℕ := uniformWrappedLength δ % 2

theorem uniformTwoHopRoute_counts {m : ℕ} (many : Bool) (δ : ZMod m × ZMod m) :
    let route := uniformTwoHopRoute many δ
    (route.filter fun d => 8 ≤ d.val).length = uniformRouteDiagonals many δ ∧
      (route.filter fun d => d.val < 4).length = uniformParityCost δ ∧
      route.length = uniformWrappedLength δ / 2 + uniformParityCost δ := by
  obtain ⟨hk, hp⟩ := uniformRouteDiagonals_legal many δ
  exact ⟨(twoHopRoute_counts _ _ _ _ _).1, (twoHopRoute_counts _ _ _ _ _).2,
    twoHopRoute_length _ _ _ _ _ hk hp⟩

theorem uniformRouteDiagonals_min_le_one {m : ℕ} (δ : ZMod m × ZMod m) :
    uniformRouteDiagonals false δ ≤ 1 := by
  simp only [uniformRouteDiagonals, Bool.false_eq_true, ite_false]
  omega

theorem uniformRouteDiagonals_max_ge_min_minus_one {m : ℕ} (δ : ZMod m × ZMod m) :
    min (wrappedAxisLength δ.1) (wrappedAxisLength δ.2) ≤ uniformRouteDiagonals true δ + 1 := by
  exact (twoHopReducedLengths_spec (wrappedAxisLength δ.1) (wrappedAxisLength δ.2)).2.2.2.2

theorem uniformRouteDiagonals_le_long {m : ℕ} (many : Bool) (δ : ZMod m × ZMod m) :
    uniformRouteDiagonals many δ ≤ uniformWrappedLength δ / 2 := by
  have hc := (uniformRouteDiagonals_legal many δ).1
  have hsum := (twoHopReducedLengths_spec (wrappedAxisLength δ.1) (wrappedAxisLength δ.2)).2.2.1
  unfold uniformWrappedLength
  change (uniformReducedLengths δ).1 + (uniformReducedLengths δ).2 =
    wrappedAxisLength δ.1 + wrappedAxisLength δ.2 -
      (wrappedAxisLength δ.1 + wrappedAxisLength δ.2) % 2 at hsum
  have hx := hc.trans (min_le_left _ _)
  have hy := hc.trans (min_le_right _ _)
  omega

theorem uniformTwoHopRoute_zero {m : ℕ} [NeZero m] (many : Bool) :
    uniformTwoHopRoute many (0 : ZMod m × ZMod m) = [] := by
  cases many <;>
    simp [uniformTwoHopRoute, uniformRouteDiagonals, uniformReducedLengths,
      wrappedAxisLength, twoHopRoute, twoHopReducedLengths, twoHopEvenRoute]

open Lean Elab Command in
run_cmd do
  for name in [``uniformTwoHopRoute_endpoint, ``uniformTwoHopRoute_counts,
      ``uniformRouteDiagonals_min_le_one, ``uniformRouteDiagonals_max_ge_min_minus_one,
      ``uniformRouteDiagonals_le_long, ``uniformTwoHopRoute_zero] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
