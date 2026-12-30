import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSeamAverage

/-! Silencing transmitters gives downward closure of the compass region. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

private def removeCompassDirection (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (d : Fin 4) :
    CompassSlot (ZMod m × ZMod m) (Fin 4) :=
  fun u => if A u = some d then none else A u

private theorem removeCompassDirection_some
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (d j : Fin 4) (v : ZMod m × ZMod m) :
    removeCompassDirection A d v = some j ↔ A v = some j ∧ j ≠ d := by
  cases h : A v with
  | none => simp [removeCompassDirection, h]
  | some k =>
    by_cases hk : k = d <;> simp [removeCompassDirection, h, hk] <;> aesop

private theorem removeCompassDirection_active (M : ℕ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (hA : ActiveCollisionSlot (manhattanStep m) M A) (d : Fin 4) :
    ActiveCollisionSlot (manhattanStep m) M (removeCompassDirection A d) := by
  classical
  intro v j hv
  have hsrc := (removeCompassDirection_some A d j v).mp hv
  obtain ⟨ht, hcard⟩ := hA v j hsrc.1
  refine ⟨by simp [removeCompassDirection, ht], ?_⟩
  apply le_trans (Finset.card_mono ?_) hcard
  intro u hu
  simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hu.1
  have ha := (removeCompassDirection_some A d j u).mp hj
  exact ⟨by simp [ha.1], hu.2⟩

private def clearCompassDirection (d : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun r j := if j = d then 0 else r j
  map_add' r s := by
    funext j
    by_cases hj : j = d <;> simp [hj]
  map_smul' a r := by
    funext j
    by_cases hj : j = d <;> simp [hj]

private theorem clearCompassDirection_mem (hm : 3 ≤ m) (M : ℕ) (d : Fin 4)
    {r : Fin 4 → ℝ} (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)) :
    clearCompassDirection d r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M) := by
  classical
  let S := compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M
  have hs : S ⊆ clearCompassDirection d ⁻¹' convexHull ℝ S := by
    rintro _ ⟨c, hc, rfl⟩
    rw [collisionScheduleServices_eq_active] at hc
    obtain ⟨A, hA, rfl⟩ := hc
    let B := removeCompassDirection A d
    have hB := removeCompassDirection_active M A hA d
    apply subset_convexHull ℝ S
    refine ⟨collisionLinkService (manhattanStep m) M B, ⟨B, rfl⟩, ?_⟩
    funext j
    change compassService (manhattanStep m) (collisionLinkService (manhattanStep m) M B) j =
      if j = d then 0 else compassService (manhattanStep m) (collisionLinkService (manhattanStep m) M A) j
    by_cases hj : j = d
    · subst j
      simp only [ite_true, compassService, activeCollisionLinkService m hm M B hB,
        B, removeCompassDirection_some, ne_eq, not_true_eq_false, and_false, ite_false,
        Finset.sum_const_zero, zero_div]
    · simp [compassService, activeCollisionLinkService m hm M B hB,
        activeCollisionLinkService m hm M A hA, B, removeCompassDirection_some, hj]
  exact convexHull_min hs ((convex_convexHull ℝ S).linear_preimage (clearCompassDirection d)) hr

private theorem changeCompassDirection_mem (hm : 3 ≤ m) (M : ℕ) (d : Fin 4)
    {r : Fin 4 → ℝ} (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M))
    {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r d) :
    Function.update r d x ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M) := by
  let S := compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M
  by_cases hz : r d = 0
  · have hx0 : x = 0 := le_antisymm (hxr.trans_eq hz) hx
    have he : Function.update r d x = r := by simp [hx0, ← hz]
    rwa [he]
  have hrd : 0 < r d := lt_of_le_of_ne (hx.trans hxr) (Ne.symm hz)
  let a := x / r d
  have ha : 0 ≤ a := div_nonneg hx hrd.le
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one hrd).mpr hxr)
  have hcomb := (convex_convexHull ℝ S) hr (clearCompassDirection_mem hm M d hr)
    ha hb (add_sub_cancel a (1 : ℝ))
  have he : a • r + (1 - a) • (clearCompassDirection d r) = Function.update r d x := by
    funext j
    change a * r j + (1 - a) * (if j = d then 0 else r j) = Function.update r d x j
    by_cases hj : j = d
    · subst j
      simp [a, div_mul_cancel₀ _ hz]
    · rw [if_neg hj, Function.update_of_ne hj]
      ring
  exact he ▸ hcomb

/-- Every coordinatewise-smaller nonnegative compass rate is achievable by
silencing transmitters and time sharing. -/
theorem manhattan_compassRegion_downwardClosed (hm : 3 ≤ m) (M : ℕ)
    {r k : Fin 4 → ℝ} (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M))
    (hk : ∀ d, 0 ≤ k d) (hkr : k ≤ r) :
    k ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M) := by
  classical
  let R := convexHull ℝ
    (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)
  let updateSet (s : Finset (Fin 4)) : Fin 4 → ℝ := fun d => if d ∈ s then k d else r d
  have hupdate (s : Finset (Fin 4)) : updateSet s ∈ R := by
    induction s using Finset.induction_on with
    | empty => simpa [updateSet] using hr
    | @insert d s hd ih =>
      have hrd : k d ≤ updateSet s d := by simpa [updateSet, hd] using hkr d
      have he : Function.update (updateSet s) d (k d) = updateSet (insert d s) := by
        funext j
        by_cases hj : j = d
        · simp [hj, updateSet]
        · simp [Function.update_of_ne hj, updateSet, hj]
      rw [← he]
      exact changeCompassDirection_mem hm M d ih (hk d) hrd
  simpa [updateSet] using hupdate Finset.univ

open Lean Elab Command in
run_cmd do
  let n := ``manhattan_compassRegion_downwardClosed
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
