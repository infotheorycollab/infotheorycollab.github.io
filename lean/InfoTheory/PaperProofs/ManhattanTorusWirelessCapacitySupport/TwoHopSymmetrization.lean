import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassRouting
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSymmetry
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopQuarterTurn

/-! Flow and schedule symmetrization for the three two-hop direction classes. -/

open scoped BigOperators
namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (MultiCommodityFlow)

theorem realizesDirectionLoad_transport
    {V D : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (step : D → V) (g : V ≃+ V) (e : D ≃ D)
    (hstep : ∀ d, g (step d) = step (e d)) {rate : V → ℝ}
    (hrate : ∀ δ, rate (g δ) = rate δ) {load : D → ℝ}
    (h : RealizesDirectionLoad step rate load) :
    RealizesDirectionLoad step rate (fun d => load (e d)) := by
  obtain ⟨c, hc, ⟨F⟩⟩ := h
  let mapLink : V × V → V × V := fun l => (g l.1, g l.2)
  have hlinks (l : V × V) : mapLink l ∈ directionLinks step ↔ l ∈ directionLinks step := by
    rw [mem_directionLinks, mem_directionLinks]
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨e.symm d, g.injective ?_⟩
      simpa [mapLink, map_add, hstep] using hd
    · rintro ⟨d, hd⟩
      exact ⟨e d, by simp [mapLink, hd, map_add, hstep]⟩
  have hsum (f : V → ℝ) : (∑ v, f (g v)) = ∑ v, f v :=
    Fintype.sum_equiv g _ _ (fun _ => rfl)
  refine ⟨fun l => c (mapLink l), ?_, ⟨{
    flow := fun s t l => F.flow (g s) (g t) (mapLink l)
    flow_nonneg := fun s t l => F.flow_nonneg _ _ _
    flow_support := fun s t l hl => F.flow_support _ _ _ (fun hm => hl ((hlinks l).mp hm))
    conservation := ?_
    cap_bound := ?_ }⟩⟩
  · intro v d
    change c (g v, g (v + step d)) ≤ load (e d)
    rw [map_add, hstep]
    exact hc (g v) (e d)
  · intro s t v
    change (∑ u, F.flow (g s) (g t) (g v, g u)) -
      (∑ u, F.flow (g s) (g t) (g u, g v)) =
        (if v = s then rate (t - s) else 0) - (if v = t then rate (t - s) else 0)
    rw [hsum (fun u => F.flow (g s) (g t) (g v, u)),
      hsum (fun u => F.flow (g s) (g t) (u, g v)), F.conservation]
    simp [← map_sub, hrate, g.injective.eq_iff]
  · intro l hl
    change (∑ s, ∑ t, F.flow (g s) (g t) (mapLink l)) ≤ c (mapLink l)
    have ht (s : V) : (∑ t : V, F.flow (g s) (g t) (mapLink l)) =
        ∑ t : V, F.flow (g s) t (mapLink l) := hsum (fun t => F.flow (g s) t (mapLink l))
    simp_rw [ht]
    rw [hsum (fun s => ∑ t, F.flow s t (mapLink l))]
    exact F.cap_bound _ ((hlinks l).mpr hl)

private theorem orbit_average_mem {S : Set (Fin 12 → ℝ)} (hS : Convex ℝ S)
    (hstep : ∀ r ∈ S, (fun d => r (twoHopQuarterTurn d)) ∈ S) {r : Fin 12 → ℝ}
    (hr : r ∈ S) : twoHopRotationAverage r ∈ S := by
  have h₁ := hstep _ hr
  have h₂ := hstep _ h₁
  have h₃ := hstep _ h₂
  have hrot (i : Fin 4) : (fun d => r (twoHopOrbit d i)) ∈ S := by
    fin_cases i
    · exact hr
    · exact h₁
    · exact h₂
    · exact h₃
  have hsum := hS.sum_mem (t := Finset.univ)
    (w := fun _ : Fin 4 => (4 : ℝ)⁻¹) (z := fun i d => r (twoHopOrbit d i))
    (by norm_num) (by norm_num) (fun i _ => hrot i)
  convert hsum using 1
  ext d
  simp only [twoHopRotationAverage, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem twoHopRotationAverage_load {m : ℕ} [NeZero m] {rate : ZMod m × ZMod m → ℝ}
    (hrate : ∀ δ, rate (torusQuarterTurn m δ) = rate δ)
    {load : Fin 12 → ℝ} (hl : RealizesDirectionLoad (twoHopStep m) rate load) :
    RealizesDirectionLoad (twoHopStep m) rate (twoHopRotationAverage load) := by
  exact orbit_average_mem (realizesDirectionLoad_convex (twoHopStep m) rate)
    (fun _ h => realizesDirectionLoad_transport _ _ _ (torusQuarterTurn_step m) hrate h) hl

theorem twoHopRotationAverage_service {m : ℕ} [NeZero m]
    {r : Fin 12 → ℝ} (hr : r ∈ compassServiceRegion (twoHopStep m)
      (collisionScheduleServices (twoHopStep m) 8)) :
    twoHopRotationAverage r ∈ compassServiceRegion (twoHopStep m)
      (collisionScheduleServices (twoHopStep m) 8) := by
  rw [compassServiceRegion_eq_convexHull] at hr ⊢
  exact orbit_average_mem (convex_convexHull ℝ _)
    (fun _ h => compassRegion_perm_mem _ _ (torusQuarterTurn m).symm twoHopQuarterTurn.symm
      (torusQuarterTurn_step_inv m) h) hr

/-- Realizing a load no larger than an achievable service vector gives an actual
flow with capacity in the collision schedule hull. -/
theorem twoHop_flow_of_direction_load {m : ℕ} [NeZero m]
    {rate : ZMod m × ZMod m → ℝ} {load service : Fin 12 → ℝ}
    (hl : RealizesDirectionLoad (twoHopStep m) rate load) (hle : ∀ d, load d ≤ service d)
    (hs : service ∈ compassServiceRegion (twoHopStep m) (collisionScheduleServices (twoHopStep m) 8)) :
    ∃ c ∈ convexHull ℝ (collisionScheduleServices (twoHopStep m) 8),
      Nonempty (MultiCommodityFlow (directionLinks (twoHopStep m)) c (fun s t => rate (t - s))) := by
  obtain ⟨c, hcap, ⟨F⟩⟩ := hl
  obtain ⟨cs, hcs, rfl⟩ := hs
  refine ⟨averageLinkService cs, averageLinkService_mem_convexHull _
    (collisionScheduleServices_translate _ _) hcs, ⟨{
      flow := F.flow
      flow_nonneg := F.flow_nonneg
      flow_support := F.flow_support
      conservation := F.conservation
      cap_bound := ?_ }⟩⟩
  intro l hlink
  obtain ⟨d, hd⟩ := (mem_directionLinks _ _).mp hlink
  obtain ⟨u, v⟩ := l
  change v = u + twoHopStep m d at hd
  subst v
  rw [averageLinkService_at_direction]
  exact (F.cap_bound _ hlink).trans ((hcap u d).trans (hle d))

open Lean Elab Command in
run_cmd do
  for name in [``realizesDirectionLoad_transport, ``twoHopRotationAverage_load, ``twoHopRotationAverage_service, ``twoHop_flow_of_direction_load] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
