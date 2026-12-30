import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSeamAverage

/-! One-hop discharging for the analytical compass facets. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

/-- The charge initially assigned to a vertex's scheduled transmission. -/
def compassReward (w : Fin 4 → ℝ) (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (v : ZMod m × ZMod m) : ℝ :=
  (A v).elim 0 w

private theorem compassDot_active_eq_reward (hm : 3 ≤ m) (M : ℕ) (w : Fin 4 → ℝ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (hA : ActiveCollisionSlot (manhattanStep m) M A) :
    compassDot w (compassService (manhattanStep m) (collisionLinkService (manhattanStep m) M A)) =
      (∑ v, compassReward w A v) / (Fintype.card (ZMod m × ZMod m) : ℝ) := by
  simp only [compassDot, compassService, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [activeCollisionLinkService m hm M A hA]
  cases hv : A v <;> simp [hv, compassReward, mul_ite]

private theorem compassWeightedHalfSpace_convex (w : Fin 4 → ℝ) (b : ℝ) :
    Convex ℝ {r | compassDot w r ≤ b} := by
  apply convex_halfSpace_le
  constructor
  · intro x y
    simp only [compassDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro a x
    simp only [compassDot, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- A uniform pointwise charge bound on active slots gives the facet on the
whole compass region, since East and North transfers cancel on the torus. -/
theorem compass_facet_of_localCharge (hm : 3 ≤ m) (M : ℕ) (w : Fin 4 → ℝ) (b : ℝ)
    (h : ∀ A, ActiveCollisionSlot (manhattanStep m) M A →
      ∃ E N : (ZMod m × ZMod m) → ℝ, ∀ v,
        compassReward w A v + E (v - manhattanStep m 0) - E v +
          N (v - manhattanStep m 2) - N v ≤ b)
    {r : Fin 4 → ℝ} (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)) :
    compassDot w r ≤ b := by
  classical
  apply convexHull_min _ (compassWeightedHalfSpace_convex w b) hr
  rintro _ ⟨c, hc, rfl⟩
  rw [collisionScheduleServices_eq_active] at hc
  obtain ⟨A, hA, rfl⟩ := hc
  obtain ⟨E, N, hbound⟩ := h A hA
  change compassDot w (compassService (manhattanStep m) (collisionLinkService (manhattanStep m) M A)) ≤ b
  rw [compassDot_active_eq_reward hm M w A hA]
  have hcard : 0 < (Fintype.card (ZMod m × ZMod m) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (ZMod m × ZMod m) from ⟨0⟩))
  apply (div_le_iff₀ hcard).mpr
  have hsE : (∑ v, E (v - manhattanStep m 0)) = ∑ v, E v :=
    Fintype.sum_equiv (Equiv.subRight _) _ _ (fun _ => rfl)
  have hsN : (∑ v, N (v - manhattanStep m 2)) = ∑ v, N v :=
    Fintype.sum_equiv (Equiv.subRight _) _ _ (fun _ => rfl)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hbound v)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hsE, hsN, add_sub_cancel_right, add_sub_cancel_right,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  simpa only [mul_comm b] using hsum

private def eastTransfer (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (v : ZMod m × ZMod m) : ℝ :=
  if A v = some 0 then 1 else 0

/-- The representative C4 facet, also the C3(a) facet. -/
theorem compass_facet_east (hm : 3 ≤ m) (M : ℕ) {r : Fin 4 → ℝ}
    (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)) :
    2 * r 0 + r 1 + r 2 + r 3 ≤ 1 := by
  let w : Fin 4 → ℝ := fun d => if d = 0 then 2 else 1
  have h : compassDot w r ≤ 1 := by
    apply compass_facet_of_localCharge hm M w 1 _ hr
    intro A hA
    refine ⟨eastTransfer A, fun _ => 0, fun v => ?_⟩
    cases hv : A v with
    | none =>
      simp only [compassReward, hv, Option.elim_none, eastTransfer, reduceCtorEq,
        ite_false, zero_add, sub_zero, add_zero]
      split <;> norm_num
    | some d =>
      have hin : A (v - manhattanStep m 0) ≠ some 0 := by
        intro hs
        have hnone := (hA _ _ hs).1
        rw [sub_add_cancel, hv] at hnone
        cases hnone
      by_cases hd : d = 0 <;> norm_num [compassReward, hv, eastTransfer, hin, w, hd]
  simpa [compassDot, w, Fin.sum_univ_four, add_assoc] using h

private def txMass (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (v : ZMod m × ZMod m) : ℝ :=
  if (A v).isSome then 1 else 0

private theorem heardTransmitters_card_eq_directions (hm : 3 ≤ m)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    (heardTransmitters (manhattanStep m) A v).card =
      (Finset.univ.filter fun d => (A (v - manhattanStep m d)).isSome).card := by
  classical
  let toNeighbor : Fin 4 ↪ (ZMod m × ZMod m) :=
    ⟨fun d => v - manhattanStep m d, fun d e h => manhattanStep_injective m hm (sub_right_inj.mp h)⟩
  have he : heardTransmitters (manhattanStep m) A v =
      (Finset.univ.filter fun d => (A (v - manhattanStep m d)).isSome).map toNeighbor := by
    ext u
    simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hu, d, hd⟩
      have hs : v - manhattanStep m d = u := (eq_sub_of_add_eq hd.symm).symm
      exact ⟨d, by rwa [hs], hs⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨hd, d, (sub_add_cancel v (manhattanStep m d)).symm⟩
  rw [he, Finset.card_map]

private theorem txMass_sum_incoming (hm : 3 ≤ m)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    (∑ d, txMass A (v - manhattanStep m d)) =
      ((heardTransmitters (manhattanStep m) A v).card : ℝ) := by
  rw [heardTransmitters_card_eq_directions hm, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter, txMass]

private def eligibleReceiver (M : ℕ) (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (v : ZMod m × ZMod m) : Prop :=
  A v = none ∧ (heardTransmitters (manhattanStep m) A v).card ≤ M

private def forwardTransfer (M : ℕ) (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (d : Fin 4) (v : ZMod m × ZMod m) : ℝ := by
  classical
  exact if A v = some d then 2 else
    if eligibleReceiver M A v ∧ A (v + manhattanStep m d) = none then 1 else 0

private theorem forwardTransfer_into_transmitter (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (hA : ActiveCollisionSlot (manhattanStep m) M A)
    (d j : Fin 4) (v : ZMod m × ZMod m) (hv : A v = some j) :
    forwardTransfer M A d (v - manhattanStep m d) = 0 := by
  have hn : A (v - manhattanStep m d) ≠ some d := by
    intro hs
    have hl := (hA _ _ hs).1
    rw [sub_add_cancel, hv] at hl
    cases hl
  simp [forwardTransfer, sub_add_cancel, hn, hv]

private theorem compass_two_axes_localCharge (hm : 3 ≤ m) (M : ℕ) (hM : 2 ≤ M)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (hA : ActiveCollisionSlot (manhattanStep m) M A)
    (v : ZMod m × ZMod m) :
    compassReward (fun d => if d = 0 ∨ d = 2 then (M : ℝ) + 2 else M) A v +
      forwardTransfer M A 0 (v - manhattanStep m 0) - forwardTransfer M A 0 v +
      forwardTransfer M A 2 (v - manhattanStep m 2) - forwardTransfer M A 2 v ≤ (M : ℝ) := by
  classical
  cases hv : A v with
  | some j =>
    simp only [compassReward, hv, Option.elim_some, forwardTransfer_into_transmitter M A hA _ j v hv]
    fin_cases j <;> simp [forwardTransfer, hv, eligibleReceiver] <;> linarith
  | none =>
    simp only [compassReward, hv, Option.elim_none, zero_add]
    by_cases hR : eligibleReceiver M A v
    · have hin (d : Fin 4) : forwardTransfer M A d (v - manhattanStep m d) ≤
          1 + txMass A (v - manhattanStep m d) := by
        unfold forwardTransfer txMass
        split
        · rename_i hs
          norm_num [hs]
        · split <;> split <;> norm_num
      have hout (d : Fin 4) : forwardTransfer M A d v = 1 - txMass A (v + manhattanStep m d) := by
        unfold forwardTransfer txMass
        rw [hv]
        simp only [reduceCtorEq, if_false, hR, true_and]
        cases A (v + manhattanStep m d) <;> norm_num
      have hhear := txMass_sum_incoming hm A v
      have hcard : ((heardTransmitters (manhattanStep m) A v).card : ℝ) ≤ M :=
        Nat.cast_le.mpr hR.2
      have hEW : v - manhattanStep m 1 = v + manhattanStep m 0 := by
        have hs : manhattanStep m 1 = -manhattanStep m 0 := by
          apply Prod.ext <;> simp [manhattanStep]
        rw [hs, sub_neg_eq_add]
      have hNS : v - manhattanStep m 3 = v + manhattanStep m 2 := by
        have hs : manhattanStep m 3 = -manhattanStep m 2 := by
          apply Prod.ext <;> simp [manhattanStep]
        rw [hs, sub_neg_eq_add]
      rw [Fin.sum_univ_four, hEW, hNS] at hhear
      rw [hout, hout]
      linarith only [hin 0, hin 2, hhear, hcard]
    · have hin (d : Fin 4) : forwardTransfer M A d (v - manhattanStep m d) ≤ 1 := by
        have hs : A (v - manhattanStep m d) ≠ some d := by
          intro h
          obtain ⟨hl, hd⟩ := hA _ _ h
          rw [sub_add_cancel] at hl hd
          exact hR ⟨hl, hd⟩
        unfold forwardTransfer
        rw [if_neg hs]
        split <;> norm_num
      have hout (d : Fin 4) : forwardTransfer M A d v = 0 := by
        simp [forwardTransfer, hR, hv]
      have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
      rw [hout, hout]
      linarith only [hin 0, hin 2, hMr]

/-- The representative analytical two-axis facet for any M ≥ 2. The M=2
instance is twice the printed C2 inequality, and M=3 is C3(b). -/
theorem compass_facet_east_north (hm : 3 ≤ m) (M : ℕ) (hM : 2 ≤ M) {r : Fin 4 → ℝ}
    (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)) :
    ((M : ℝ) + 2) * r 0 + M * r 1 + ((M : ℝ) + 2) * r 2 + M * r 3 ≤ M := by
  let w : Fin 4 → ℝ := fun d => if d = 0 ∨ d = 2 then (M : ℝ) + 2 else M
  have h : compassDot w r ≤ M :=
    compass_facet_of_localCharge hm M w M
      (fun A hA => ⟨forwardTransfer M A 0, forwardTransfer M A 2,
        compass_two_axes_localCharge hm M hM A hA⟩) hr
  simpa [compassDot, Fin.sum_univ_four, w, add_assoc] using h

/-- The C2 analytical facet in the normalization of the manuscript. -/
theorem compass_facet_C2 (hm : 3 ≤ m) {r : Fin 4 → ℝ}
    (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) 2)) :
    2 * r 0 + r 1 + 2 * r 2 + r 3 ≤ 1 := by
  have h := compass_facet_east_north hm 2 (by decide) hr
  norm_num at h
  linarith

/-- The C3(b) analytical facet in the normalization of the manuscript. -/
theorem compass_facet_C3b (hm : 3 ≤ m) {r : Fin 4 → ℝ}
    (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) 3)) :
    5 * r 0 + 3 * r 1 + 5 * r 2 + 3 * r 3 ≤ 3 := by
  have h := compass_facet_east_north hm 3 (by decide) hr
  norm_num at h
  exact h

open Lean Elab Command in
run_cmd do
  for n in [``compass_facet_of_localCharge, ``compass_facet_east,
      ``compass_facet_east_north, ``compass_facet_C2, ``compass_facet_C3b] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
