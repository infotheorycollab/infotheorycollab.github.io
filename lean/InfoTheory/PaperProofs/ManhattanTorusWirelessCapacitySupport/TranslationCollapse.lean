import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.RingAllToAll
import Mathlib.Analysis.Convex.Hull
import Lean.Util.CollectAxioms

/-! Translation averaging of finite multicommodity flows and schedule
services, including the collapse of link constraints to compass rates. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (MultiCommodityFlow)

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- The translate of a directed link. -/
def translateLink (a : V) (l : V × V) : V × V := (l.1 + a, l.2 + a)

private theorem sum_add_right (a : V) (f : V → ℝ) :
    (∑ x, f (x + a)) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

private theorem sum_add_left (a : V) (f : V → ℝ) :
    (∑ x, f (a + x)) = ∑ x, f x := by
  simpa only [add_comm a] using sum_add_right a f

private theorem card_real_pos : 0 < (Fintype.card V : ℝ) := by
  exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty V from ⟨0⟩))

private theorem sum_average {I : Type*} [Fintype I] (f : I → V → ℝ) :
    (∑ i, (∑ a, f i a) / (Fintype.card V : ℝ)) =
      (∑ a, ∑ i, f i a) / (Fintype.card V : ℝ) := by
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Uniform time sharing among all translates of a service vector. -/
noncomputable def averageLinkService (c : V × V → ℝ) (l : V × V) : ℝ :=
  (∑ a, c (translateLink a l)) / (Fintype.card V : ℝ)

private noncomputable def translatedServiceMap (a : V) : (V × V → ℝ) →ₗ[ℝ] (V × V → ℝ) where
  toFun c l := c (translateLink a l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The schedule region is closed under translation averaging if the set
of single-slot service vectors is closed under translation. -/
theorem averageLinkService_mem_convexHull (S : Set (V × V → ℝ))
    (hS : ∀ a c, c ∈ S → (fun l => c (translateLink a l)) ∈ S)
    {c : V × V → ℝ} (hc : c ∈ convexHull ℝ S) :
    averageLinkService c ∈ convexHull ℝ S := by
  have htranslate (a : V) : translatedServiceMap a c ∈ convexHull ℝ S := by
    have h := (translatedServiceMap a).image_convexHull S
    have hm : translatedServiceMap a c ∈ translatedServiceMap a '' convexHull ℝ S := ⟨c, hc, rfl⟩
    rw [h] at hm
    apply convexHull_mono _ hm
    rintro _ ⟨z, hz, rfl⟩
    exact hS a z hz
  have hw : (∑ _ : V, (Fintype.card V : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (card_real_pos (V := V)).ne']
  have hsum := (convex_convexHull ℝ S).sum_mem
    (w := fun _ : V => (Fintype.card V : ℝ)⁻¹) (z := fun a => translatedServiceMap a c)
    (t := Finset.univ) (fun _ _ => inv_nonneg.mpr card_real_pos.le) hw (fun a _ => htranslate a)
  have he : (∑ a : V, (Fintype.card V : ℝ)⁻¹ • translatedServiceMap a c) =
      averageLinkService c := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      averageLinkService, div_eq_inv_mul] <;> rfl
  exact he ▸ hsum

/-- The average service on links of each compass direction. -/
noncomputable def compassService {D : Type*} (step : D → V) (c : V × V → ℝ) (d : D) : ℝ :=
  (∑ v, c (v, v + step d)) / (Fintype.card V : ℝ)

theorem averageLinkService_at_direction {D : Type*} (step : D → V)
    (c : V × V → ℝ) (v : V) (d : D) :
    averageLinkService c (v, v + step d) = compassService step c d := by
  unfold averageLinkService compassService
  congr 1
  simpa only [translateLink, add_right_comm v (step d)] using
    sum_add_left v (fun u => c (u, u + step d))

variable [DecidableEq V]

private noncomputable def averagedFlowEntry {L : Finset (V × V)} {c : V × V → ℝ}
    {demand : V → V → ℝ} (F : MultiCommodityFlow L c demand)
    (s t : V) (l : V × V) : ℝ :=
  (∑ a, F.flow (s + a) (t + a) (translateLink a l)) / (Fintype.card V : ℝ)

/-- Uniformly averaging the translations of a feasible flow retains
conservation for each commodity and respects the averaged link capacities. -/
noncomputable def averageFeasibleFlow {L : Finset (V × V)} {c : V × V → ℝ}
    {demand : V → ℝ} (hL : ∀ a l, l ∈ L → translateLink a l ∈ L)
    (F : MultiCommodityFlow L c (fun s t => demand (t - s))) :
    MultiCommodityFlow L (averageLinkService c) (fun s t => demand (t - s)) where
  flow := averagedFlowEntry F
  flow_nonneg s t l :=
    div_nonneg (Finset.sum_nonneg fun a _ => F.flow_nonneg (s + a) (t + a) (translateLink a l))
      card_real_pos.le
  flow_support s t l hl := by
    have hnot (a : V) : translateLink a l ∉ L := by
      intro h
      have hback := hL (-a) (translateLink a l) h
      exact hl (by simpa [translateLink, add_assoc] using hback)
    simp [averagedFlowEntry, fun a => F.flow_support (s + a) (t + a) (translateLink a l) (hnot a)]
  conservation s t v := by
    have hout (a : V) :
        (∑ u, F.flow (s + a) (t + a) (v + a, u + a)) =
          ∑ u, F.flow (s + a) (t + a) (v + a, u) :=
      sum_add_right a (fun u => F.flow (s + a) (t + a) (v + a, u))
    have hin (a : V) :
        (∑ u, F.flow (s + a) (t + a) (u + a, v + a)) =
          ∑ u, F.flow (s + a) (t + a) (u, v + a) :=
      sum_add_right a (fun u => F.flow (s + a) (t + a) (u, v + a))
    have hpoint (a : V) :
        (∑ u, F.flow (s + a) (t + a) (v + a, u)) -
          (∑ u, F.flow (s + a) (t + a) (u, v + a)) =
          (if v = s then demand (t - s) else 0) - (if v = t then demand (t - s) else 0) := by
      have ht : (t + a) - (s + a) = t - s := by abel
      simpa only [ht, add_right_cancel_iff] using F.conservation (s + a) (t + a) (v + a)
    simp_rw [averagedFlowEntry, sum_average, translateLink, hout, hin]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [hpoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [(card_real_pos (V := V)).ne']
  cap_bound l hl := by
    simp_rw [averagedFlowEntry, sum_average, averageLinkService]
    apply div_le_div_of_nonneg_right _ card_real_pos.le
    apply Finset.sum_le_sum
    intro a _
    have ht (s : V) :
        (∑ t, F.flow (s + a) (t + a) (translateLink a l)) =
          ∑ t, F.flow (s + a) t (translateLink a l) :=
      sum_add_right a (fun t => F.flow (s + a) t (translateLink a l))
    simp_rw [ht]
    rw [sum_add_right a (fun s => ∑ t, F.flow s t (translateLink a l))]
    exact F.cap_bound (translateLink a l) (hL a l hl)

/-- The averaged flow depends only on the relative position of the
commodity and the link. -/
theorem averageFeasibleFlow_translation {L : Finset (V × V)} {c : V × V → ℝ}
    {demand : V → ℝ} (hL : ∀ a l, l ∈ L → translateLink a l ∈ L)
    (F : MultiCommodityFlow L c (fun s t => demand (t - s)))
    (b s t : V) (l : V × V) :
    (averageFeasibleFlow hL F).flow (s + b) (t + b) (translateLink b l) =
      (averageFeasibleFlow hL F).flow s t l := by
  change averagedFlowEntry F (s+b) (t+b) (translateLink b l) = averagedFlowEntry F s t l
  simpa only [averagedFlowEntry, translateLink, add_assoc] using
    congrArg (fun x : ℝ => x / (Fintype.card V : ℝ))
      (sum_add_left b (fun a => F.flow (s+a) (t+a) (translateLink a l)))

/-- The compass image of the finite-network time-sharing schedule region. -/
noncomputable def compassServiceRegion {D : Type*} (step : D → V)
    (S : Set (V × V → ℝ)) : Set (D → ℝ) :=
  compassService step '' convexHull ℝ S

private noncomputable def compassServiceMap {D : Type*} (step : D → V) :
    (V × V → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun := compassService step
  map_add' c c' := by
    funext d
    simp only [compassService, Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' r c := by
    funext d
    simp only [compassService, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc, RingHom.id_apply]

/-- Time sharing commutes with projecting onto the compass rates. -/
theorem compassServiceRegion_eq_convexHull {D : Type*} (step : D → V)
    (S : Set (V × V → ℝ)) :
    compassServiceRegion step S = convexHull ℝ (compassService step '' S) :=
  (compassServiceMap step).image_convexHull S

/-- A feasible translation-invariant demand can be routed against a service
vector from the schedule hull iff it can be routed against constant service
in each compass direction, with the compass vector in the compass region. -/
theorem compass_flow_feasible_iff {D : Type*} (step : D → V)
    (L : Finset (V × V)) (S : Set (V × V → ℝ)) (demand : V → ℝ)
    (hL : ∀ a l, l ∈ L → translateLink a l ∈ L)
    (hdirs : ∀ l ∈ L, ∃ d, l.2 = l.1 + step d)
    (hS : ∀ a c, c ∈ S → (fun l => c (translateLink a l)) ∈ S) :
    (∃ c ∈ convexHull ℝ S, Nonempty (MultiCommodityFlow L c (fun s t => demand (t - s)))) ↔
      ∃ r ∈ compassServiceRegion step S, ∃ c : V × V → ℝ,
        (∀ v d, c (v, v + step d) = r d) ∧
        Nonempty (MultiCommodityFlow L c (fun s t => demand (t - s))) := by
  constructor
  · rintro ⟨c, hc, ⟨F⟩⟩
    exact ⟨compassService step c, ⟨c, hc, rfl⟩, averageLinkService c,
      averageLinkService_at_direction step c, ⟨averageFeasibleFlow hL F⟩⟩
  · rintro ⟨r, ⟨c₀, hc₀, rfl⟩, c, hc, ⟨F⟩⟩
    refine ⟨averageLinkService c₀, averageLinkService_mem_convexHull S hS hc₀, ⟨{
      flow := F.flow
      flow_nonneg := F.flow_nonneg
      flow_support := F.flow_support
      conservation := F.conservation
      cap_bound := ?_ }⟩⟩
    intro l hl
    obtain ⟨d, hd⟩ := hdirs l hl
    have hav : averageLinkService c₀ l = c l := by
      obtain ⟨u, v⟩ := l
      dsimp only at hd
      subst v
      exact (averageLinkService_at_direction step c₀ u d).trans (hc u d).symm
    rw [hav]
    exact F.cap_bound l hl

/-- The directed links generated by fixed compass steps. -/
def directionLinks {D : Type*} [Fintype D] (step : D → V) : Finset (V × V) :=
  Finset.univ.biUnion fun v => Finset.univ.image fun d => (v, v + step d)

theorem mem_directionLinks {D : Type*} [Fintype D] (step : D → V) (l : V × V) :
    l ∈ directionLinks step ↔ ∃ d, l.2 = l.1 + step d := by
  constructor
  · intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    exact Finset.mem_biUnion.mpr ⟨l.1, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨d, Finset.mem_univ _, Prod.ext rfl hd.symm⟩⟩

theorem translateLink_mem_directionLinks {D : Type*} [Fintype D] (step : D → V)
    (a : V) (l : V × V) (hl : l ∈ directionLinks step) :
    translateLink a l ∈ directionLinks step := by
  obtain ⟨d, hd⟩ := (mem_directionLinks step l).mp hl
  refine (mem_directionLinks step _).mpr ⟨d, ?_⟩
  change l.2 + a = (l.1 + a) + step d
  rw [hd, add_right_comm]

/-- The four steps on the Manhattan torus in east, west, north, south order. -/
def manhattanStep (m : ℕ) (d : Fin 4) : ZMod m × ZMod m :=
  match d.val with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | _ => (0, -1)

/-- The symmetry collapse for the actual directed links of the Manhattan
torus. Schedule service vectors must be closed under translations. -/
theorem manhattan_compass_flow_feasible_iff (m : ℕ) [NeZero m]
    (S : Set (((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ))
    (demand : ZMod m × ZMod m → ℝ)
    (hS : ∀ a c, c ∈ S → (fun l => c (translateLink a l)) ∈ S) :
    let step := manhattanStep m
    let L := directionLinks step
    (∃ c ∈ convexHull ℝ S, Nonempty (MultiCommodityFlow L c (fun s t => demand (t - s)))) ↔
      ∃ r ∈ convexHull ℝ (compassService step '' S),
        ∃ c : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ,
          (∀ v d, c (v, v + step d) = r d) ∧
          Nonempty (MultiCommodityFlow L c (fun s t => demand (t - s))) := by
  dsimp only
  rw [← compassServiceRegion_eq_convexHull]
  exact compass_flow_feasible_iff (manhattanStep m) (directionLinks (manhattanStep m)) S demand
    (translateLink_mem_directionLinks (manhattanStep m))
    (fun l hl => (mem_directionLinks (manhattanStep m) l).mp hl) hS

open Lean Elab Command in
run_cmd do
  for n in [``averageLinkService_mem_convexHull, ``averageLinkService_at_direction,
      ``averageFeasibleFlow, ``averageFeasibleFlow_translation, ``compass_flow_feasible_iff,
      ``compassServiceRegion_eq_convexHull, ``manhattan_compass_flow_feasible_iff] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
