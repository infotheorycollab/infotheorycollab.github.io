import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TranslationSchedules

/-! Compass permutations induced by the square's reflections and axis swap. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {V D : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- Pull back the location and relabel each chosen direction. -/
def transportCompassSlot (g : V ≃+ V) (e : D ≃ D) (A : CompassSlot V D) :
    CompassSlot V D :=
  fun v => (A (g.symm v)).map e

omit [Fintype V] [DecidableEq V] in
theorem transportCompassSlot_at (g : V ≃+ V) (e : D ≃ D) (A : CompassSlot V D) (v : V) :
    transportCompassSlot g e A (g v) = (A v).map e := by
  simp [transportCompassSlot]

private theorem heardTransmitters_transport (step : D → V) (g : V ≃+ V) (e : D ≃ D)
    (hs : ∀ d, g (step d) = step (e d)) (A : CompassSlot V D) (v : V) :
    (heardTransmitters step A v).map g.toEquiv.toEmbedding =
      heardTransmitters step (transportCompassSlot g e A) (g v) := by
  classical
  ext w
  obtain ⟨u, rfl⟩ := g.surjective w
  simp only [Finset.mem_map_equiv,
    heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and,
    transportCompassSlot_at, Option.isSome_map]
  change ((A (g.symm (g u))).isSome ∧ ∃ d, v = g.symm (g u) + step d) ↔
    ((A u).isSome ∧ ∃ d, g v = g u + step d)
  rw [g.symm_apply_apply]
  constructor
  · rintro ⟨hu, d, hd⟩
    exact ⟨hu, e d, by rw [hd, g.map_add, hs]⟩
  · rintro ⟨hu, d, hd⟩
    refine ⟨hu, e.symm d, g.injective ?_⟩
    rw [g.map_add, hs, e.apply_symm_apply]
    exact hd

/-- Relabeling locations and directions preserves the service on each corresponding link. -/
theorem collisionLinkService_transport (step : D → V) (M : ℕ)
    (g : V ≃+ V) (e : D ≃ D) (hs : ∀ d, g (step d) = step (e d))
    (A : CompassSlot V D) (u v : V) :
    collisionLinkService step M (transportCompassSlot g e A) (g u, g v) =
      collisionLinkService step M A (u, v) := by
  classical
  have hcard : (heardTransmitters step (transportCompassSlot g e A) (g v)).card =
      (heardTransmitters step A v).card := by
    rw [← heardTransmitters_transport step g e hs A v, Finset.card_map]
  have hsome (d : D) : (A u).map e = some d ↔ A u = some (e.symm d) := by
    cases A u with
    | none => simp
    | some j => simp [Equiv.eq_symm_apply]
  have hiff : collisionLinkSucceeds step M (transportCompassSlot g e A) (g u, g v) ↔
      collisionLinkSucceeds step M A (u, v) := by
    unfold collisionLinkSucceeds
    simp only [transportCompassSlot_at, hcard, Option.map_eq_none_iff]
    constructor
    · rintro ⟨⟨d, hd, hv⟩, hl, hc⟩
      refine ⟨⟨e.symm d, (hsome d).mp hd, g.injective ?_⟩, hl, hc⟩
      rw [g.map_add, hs, e.apply_symm_apply]
      exact hv
    · rintro ⟨⟨d, hd, hv⟩, hl, hc⟩
      refine ⟨⟨e d, ?_, ?_⟩, hl, hc⟩
      · simp [hd]
      · rw [hv, g.map_add, hs]
  simp only [collisionLinkService, hiff]

/-- An additive spatial symmetry and its direction permutation preserve
the time-shared compass rate region. -/
theorem compassRegion_perm_mem (step : D → V) (M : ℕ)
    (g : V ≃+ V) (e : D ≃ D) (hs : ∀ d, g (step d) = step (e d))
    {r : D → ℝ} (hr : r ∈ convexHull ℝ (compassService step '' collisionScheduleServices step M)) :
    (fun d => r (e.symm d)) ∈ convexHull ℝ (compassService step '' collisionScheduleServices step M) := by
  let P : (D → ℝ) →ₗ[ℝ] (D → ℝ) :=
    { toFun := fun x d => x (e.symm d)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S := compassService step '' collisionScheduleServices step M
  have hS : S ⊆ P ⁻¹' convexHull ℝ S := by
    rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩
    apply subset_convexHull ℝ S
    refine ⟨collisionLinkService step M (transportCompassSlot g e A), ⟨_, rfl⟩, ?_⟩
    funext d
    unfold compassService
    congr 1
    refine Fintype.sum_equiv g.toEquiv.symm _ _ ?_
    intro v
    change collisionLinkService step M (transportCompassSlot g e A)
      (v, v + step d) = collisionLinkService step M A (g.symm v, g.symm v + step (e.symm d))
    have he : g (g.symm v + step (e.symm d)) = v + step d := by
      rw [g.map_add, hs, e.apply_symm_apply, g.apply_symm_apply]
    simpa only [g.apply_symm_apply, he] using
      collisionLinkService_transport step M g e hs A (g.symm v) (g.symm v + step (e.symm d))
  exact convexHull_min hS ((convex_convexHull ℝ S).linear_preimage P) hr

/-- Reflect the first coordinate of the torus. -/
def compassReflectX (m : ℕ) : (ZMod m × ZMod m) ≃+ (ZMod m × ZMod m) where
  toFun v := (-v.1, v.2)
  invFun v := (-v.1, v.2)
  left_inv := by intro v; simp
  right_inv := by intro v; simp
  map_add' := by intro u v; simp [add_comm]

/-- Reflect the second coordinate of the torus. -/
def compassReflectY (m : ℕ) : (ZMod m × ZMod m) ≃+ (ZMod m × ZMod m) where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  left_inv := by intro v; simp
  right_inv := by intro v; simp
  map_add' := by intro u v; simp [add_comm]

/-- Exchange the coordinates of the torus. -/
def compassSwapAxes (m : ℕ) : (ZMod m × ZMod m) ≃+ (ZMod m × ZMod m) where
  toFun v := (v.2, v.1)
  invFun v := (v.2, v.1)
  left_inv := by intro v; simp
  right_inv := by intro v; simp
  map_add' := by intros; rfl

private theorem compassReflectX_step (m : ℕ) (d : Fin 4) :
    compassReflectX m (manhattanStep m d) = manhattanStep m (Equiv.swap 0 1 d) := by
  fin_cases d <;> simp [compassReflectX, manhattanStep, Equiv.swap, Equiv.swapCore]

private theorem compassReflectY_step (m : ℕ) (d : Fin 4) :
    compassReflectY m (manhattanStep m d) = manhattanStep m (Equiv.swap 2 3 d) := by
  fin_cases d <;> simp [compassReflectY, manhattanStep, Equiv.swap, Equiv.swapCore]

private theorem compassSwapAxes_step (m : ℕ) (d : Fin 4) :
    compassSwapAxes m (manhattanStep m d) =
      manhattanStep m (((Equiv.swap 0 2).trans (Equiv.swap 1 3)) d) := by
  fin_cases d <;> simp [compassSwapAxes, manhattanStep, Equiv.swap, Equiv.swapCore]

/-- The generating coordinate permutations of the square preserve its
Manhattan compass region. -/
theorem manhattan_compassRegion_reflections_swap (m : ℕ) [NeZero m] (M : ℕ) {r : Fin 4 → ℝ}
    (hr : r ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)) :
    let R := convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) M)
    (fun d => r ((Equiv.swap 0 1).symm d)) ∈ R ∧
      (fun d => r ((Equiv.swap 2 3).symm d)) ∈ R ∧
      (fun d => r (((Equiv.swap 0 2).trans (Equiv.swap 1 3)).symm d)) ∈ R :=
  ⟨compassRegion_perm_mem _ _ _ _ (compassReflectX_step m) hr,
   compassRegion_perm_mem _ _ _ _ (compassReflectY_step m) hr,
   compassRegion_perm_mem _ _ _ _ (compassSwapAxes_step m) hr⟩

open Lean Elab Command in
run_cmd do
  for n in [``transportCompassSlot_at, ``collisionLinkService_transport, ``compassRegion_perm_mem, ``manhattan_compassRegion_reflections_swap] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
