import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSeamAverage

/-! Exact finite checks of the fifteen periodic representatives in the
manuscript's compass table. The phase cell may have period one or two;
interference still counts the corresponding physical directions. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

private def periodicCompassCount (p q : ℕ) [NeZero p] [NeZero q]
    (A : CompassSlot (ZMod p × ZMod q) (Fin 4)) (d : Fin 4) : ℕ :=
  (Finset.univ.filter fun u => A u = some d).card

private theorem periodicCompassRate_eq_count (p q : ℕ) [NeZero p] [NeZero q]
    (A : CompassSlot (ZMod p × ZMod q) (Fin 4)) (d : Fin 4) :
    periodicCompassRate p q A d = (periodicCompassCount p q A d : ℝ) / (p * q : ℕ) := by
  unfold periodicCompassRate periodicCompassCount
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one]

private def c1Single (v : ZMod 3 × ZMod 1) : Option (Fin 4) :=
  if v.1 = 0 then some 0 else none

private theorem c1Single_valid : ValidPeriodicCompassSlot 3 1 1 c1Single := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c1Single_count (d : Fin 4) :
    periodicCompassCount 3 1 c1Single d = (![1, 0, 0, 0] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c1Opposite (v : ZMod 4 × ZMod 1) : Option (Fin 4) :=
  if v.1 = 0 then some 1 else if v.1 = 1 then some 0 else none

private theorem c1Opposite_valid : ValidPeriodicCompassSlot 4 1 1 c1Opposite := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c1Opposite_count (d : Fin 4) :
    periodicCompassCount 4 1 c1Opposite d = (![1, 1, 0, 0] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c2Single (v : ZMod 2 × ZMod 1) : Option (Fin 4) :=
  if v.1 = 0 then some 0 else none

private theorem c2Single_valid : ValidPeriodicCompassSlot 2 1 2 c2Single := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c2Single_count (d : Fin 4) :
    periodicCompassCount 2 1 c2Single d = (![1, 0, 0, 0] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c2Opposite (v : ZMod 3 × ZMod 1) : Option (Fin 4) :=
  if v.1 = 0 then some 0 else if v.1 = 2 then some 1 else none

private theorem c2Opposite_valid : ValidPeriodicCompassSlot 3 1 2 c2Opposite := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c2Opposite_count (d : Fin 4) :
    periodicCompassCount 3 1 c2Opposite d = (![1, 1, 0, 0] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c3Adjacent (v : ZMod 5 × ZMod 5) : Option (Fin 4) :=
  let s := v.2 - 2 * v.1
  if s = 2 ∨ s = 3 then some 0 else if s = 4 then some 2 else none

private theorem c3Adjacent_valid : ValidPeriodicCompassSlot 5 5 3 c3Adjacent := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c3Adjacent_count (d : Fin 4) :
    periodicCompassCount 5 5 c3Adjacent d = (![10, 0, 5, 0] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c3HorizontalHeavy (v : ZMod 6 × ZMod 6) : Option (Fin 4) :=
  let s := 2 * v.1 - v.2
  if s = 4 ∨ s = 5 then some 0 else if s = 3 then some 1 else if s = 2 then some 2 else none

private theorem c3HorizontalHeavy_valid : ValidPeriodicCompassSlot 6 6 3 c3HorizontalHeavy := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c3HorizontalHeavy_count (d : Fin 4) :
    periodicCompassCount 6 6 c3HorizontalHeavy d = (![12, 6, 6, 0] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c3VerticalBalanced (v : ZMod 6 × ZMod 6) : Option (Fin 4) :=
  let s := 3 * v.1 + v.2
  if s = 3 ∨ s = 4 then some 0 else if s = 5 then some 2 else if s = 2 then some 3 else none

private theorem c3VerticalBalanced_valid : ValidPeriodicCompassSlot 6 6 3 c3VerticalBalanced := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c3VerticalBalanced_count (d : Fin 4) :
    periodicCompassCount 6 6 c3VerticalBalanced d = (![12, 0, 6, 6] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c3Block (v : ZMod 4 × ZMod 4) : Option (Fin 4) :=
  if v ∈ [(3, 0), (3, 1), (1, 2), (1, 3)] then some 0
  else if v ∈ [(1, 0), (1, 1), (3, 2), (3, 3)] then some 1
  else if v ∈ [(0, 3), (2, 1)] then some 2
  else if v ∈ [(0, 2), (2, 0)] then some 3
  else none

private theorem c3Block_valid : ValidPeriodicCompassSlot 4 4 3 c3Block := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c3Block_count (d : Fin 4) :
    periodicCompassCount 4 4 c3Block d = (![4, 4, 2, 2] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c4Adjacent (v : ZMod 3 × ZMod 3) : Option (Fin 4) :=
  let s := v.1 + 2 * v.2
  if s = 2 then some 0 else if s = 1 then some 2 else none

private theorem c4Adjacent_valid : ValidPeriodicCompassSlot 3 3 4 c4Adjacent := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c4Adjacent_count (d : Fin 4) :
    periodicCompassCount 3 3 c4Adjacent d = (![3, 0, 3, 0] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c4Three (v : ZMod 4 × ZMod 4) : Option (Fin 4) :=
  let s := v.1 + 2 * v.2
  if s = 3 then some 0 else if s = 1 then some 1 else if s = 2 then some 2 else none

private theorem c4Three_valid : ValidPeriodicCompassSlot 4 4 4 c4Three := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c4Three_count (d : Fin 4) :
    periodicCompassCount 4 4 c4Three d = (![4, 4, 4, 0] : Fin 4 → ℕ) d := by
  decide +kernel +revert

private def c4Four (v : ZMod 5 × ZMod 5) : Option (Fin 4) :=
  let s := v.1 + 2 * v.2
  if s = 4 then some 0 else if s = 1 then some 1 else if s = 3 then some 2 else if s = 2 then some 3 else none

private theorem c4Four_valid : ValidPeriodicCompassSlot 5 5 4 c4Four := by
  unfold ValidPeriodicCompassSlot
  decide +kernel

private theorem c4Four_count (d : Fin 4) :
    periodicCompassCount 5 5 c4Four d = (![5, 5, 5, 5] : Fin 4 → ℕ) d := by
  decide +kernel +revert

/-- The complete four-neighbor stars of the period-five pattern give every
compass direction the same rate, 1/5. -/
theorem printedC4_full_stars_periodic :
    ∃ A : CompassSlot (ZMod 5 × ZMod 5) (Fin 4),
      ValidPeriodicCompassSlot 5 5 4 A ∧ periodicCompassRate 5 5 A = fun _ => (1 / 5 : ℝ) := by
  refine ⟨c4Four, c4Four_valid, ?_⟩
  funext d
  rw [periodicCompassRate_eq_count, c4Four_count]
  fin_cases d <;> norm_num

/-- The table lists two, two, six, and five representatives for C1
through C4 respectively. -/
def printedCompassRepresentatives : ℕ → List (Fin 4 → ℝ)
  | 1 => [![1 / 3, 0, 0, 0], ![1 / 4, 1 / 4, 0, 0]]
  | 2 => [![1 / 2, 0, 0, 0], ![1 / 3, 1 / 3, 0, 0]]
  | 3 => [![1 / 2, 0, 0, 0], ![1 / 3, 1 / 3, 0, 0], ![2 / 5, 0, 1 / 5, 0], ![1 / 3, 1 / 6, 1 / 6, 0], ![1 / 3, 0, 1 / 6, 1 / 6], ![1 / 4, 1 / 4, 1 / 8, 1 / 8]]
  | 4 => [![1 / 2, 0, 0, 0], ![1 / 3, 1 / 3, 0, 0], ![1 / 3, 0, 1 / 3, 0], ![1 / 4, 1 / 4, 1 / 4, 0], ![1 / 5, 1 / 5, 1 / 5, 1 / 5]]
  | _ => []

/-- Common period for all of a model's printed orbit representatives. -/
def printedCompassPeriod : ℕ → ℕ
  | 1 => 12
  | 2 => 6
  | _ => 60

private theorem periodicSlotValid_mono {p q M N : ℕ} {A : CompassSlot (ZMod p × ZMod q) (Fin 4)}
    (hA : ValidPeriodicCompassSlot p q M A) (h : M ≤ N) :
    ValidPeriodicCompassSlot p q N A := by
  intro u d hu
  exact ⟨(hA u d hu).1, (hA u d hu).2.trans h⟩

/-- Every listed rate is obtained by its exact periodic pattern, with the
actual directional reception multiplicities checked on the phase cell. -/
theorem printedCompassRepresentatives_periodic (M : ℕ) (r : Fin 4 → ℝ)
    (hr : r ∈ printedCompassRepresentatives M) :
    ∃ (p q : ℕ) (hp : NeZero p) (hq : NeZero q) (A : CompassSlot (ZMod p × ZMod q) (Fin 4)),
      p ∣ printedCompassPeriod M ∧ q ∣ printedCompassPeriod M ∧
      ValidPeriodicCompassSlot p q M A ∧ @periodicCompassRate p q hp hq A = r := by
  by_cases h1 : M = 1
  · subst M
    simp only [printedCompassRepresentatives, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨3, 1, inferInstance, inferInstance, c1Single, by decide, by decide, c1Single_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c1Single_count]
      fin_cases d <;> norm_num
    · refine ⟨4, 1, inferInstance, inferInstance, c1Opposite, by decide, by decide, c1Opposite_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c1Opposite_count]
      fin_cases d <;> norm_num
  by_cases h2 : M = 2
  · subst M
    simp only [printedCompassRepresentatives, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨2, 1, inferInstance, inferInstance, c2Single, by decide, by decide, c2Single_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c2Single_count]
      fin_cases d <;> norm_num
    · refine ⟨3, 1, inferInstance, inferInstance, c2Opposite, by decide, by decide, c2Opposite_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c2Opposite_count]
      fin_cases d <;> norm_num
  by_cases h3 : M = 3
  · subst M
    simp only [printedCompassRepresentatives, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, 1, inferInstance, inferInstance, c2Single, by decide, by decide, periodicSlotValid_mono c2Single_valid (by decide), ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c2Single_count]
      fin_cases d <;> norm_num
    · refine ⟨3, 1, inferInstance, inferInstance, c2Opposite, by decide, by decide, periodicSlotValid_mono c2Opposite_valid (by decide), ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c2Opposite_count]
      fin_cases d <;> norm_num
    · refine ⟨5, 5, inferInstance, inferInstance, c3Adjacent, by decide, by decide, c3Adjacent_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c3Adjacent_count]
      fin_cases d <;> norm_num
    · refine ⟨6, 6, inferInstance, inferInstance, c3HorizontalHeavy, by decide, by decide, c3HorizontalHeavy_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c3HorizontalHeavy_count]
      fin_cases d <;> norm_num
    · refine ⟨6, 6, inferInstance, inferInstance, c3VerticalBalanced, by decide, by decide, c3VerticalBalanced_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c3VerticalBalanced_count]
      fin_cases d <;> norm_num
    · refine ⟨4, 4, inferInstance, inferInstance, c3Block, by decide, by decide, c3Block_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c3Block_count]
      fin_cases d <;> norm_num
  by_cases h4 : M = 4
  · subst M
    simp only [printedCompassRepresentatives, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, 1, inferInstance, inferInstance, c2Single, by decide, by decide, periodicSlotValid_mono c2Single_valid (by decide), ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c2Single_count]
      fin_cases d <;> norm_num
    · refine ⟨3, 1, inferInstance, inferInstance, c2Opposite, by decide, by decide, periodicSlotValid_mono c2Opposite_valid (by decide), ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c2Opposite_count]
      fin_cases d <;> norm_num
    · refine ⟨3, 3, inferInstance, inferInstance, c4Adjacent, by decide, by decide, c4Adjacent_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c4Adjacent_count]
      fin_cases d <;> norm_num
    · refine ⟨4, 4, inferInstance, inferInstance, c4Three, by decide, by decide, c4Three_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c4Three_count]
      fin_cases d <;> norm_num
    · refine ⟨5, 5, inferInstance, inferInstance, c4Four, by decide, by decide, c4Four_valid, ?_⟩
      funext d
      rw [periodicCompassRate_eq_count, c4Four_count]
      fin_cases d <;> norm_num
  cases M with
  | zero => simp [printedCompassRepresentatives] at hr
  | succ n =>
    have h : 4 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have he : 4 + k + 1 = k + 5 := by omega
    rw [he] at hr
    change r ∈ ([] : List (Fin 4 → ℝ)) at hr
    simp at hr

/-- Every listed periodic rate attains the exact one-cell seam factor for
all square torus sides m ≥ 3. -/
theorem printedCompassRepresentatives_seam_mem (m M : ℕ) [NeZero m] (hm : 3 ≤ m)
    {r : Fin 4 → ℝ} (hr : r ∈ printedCompassRepresentatives M) :
    compassSeamFactor m • r ∈
      convexHull ℝ (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M) := by
  obtain ⟨p, q, hp, hq, A, _, _, hA, rfl⟩ := printedCompassRepresentatives_periodic M r hr
  exact periodicCompassRate_seam_mem m p q M hm A hA

open Lean Elab Command in
run_cmd do
  for n in [``printedC4_full_stars_periodic, ``printedCompassRepresentatives_periodic, ``printedCompassRepresentatives_seam_mem] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
