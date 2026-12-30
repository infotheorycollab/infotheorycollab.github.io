import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingNoLSIScheduling
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingUniformCapacity
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassPeriodicRepresentatives
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassPeriodDivisibility

/-! One-hop uniform traffic under static scheduling and independent bond fading. -/

open scoped BigOperators
open InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
  (MultiCommodityFlow quasimetric_necessity)

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

/-- Feasibility in the one-hop simple-path model with state-independent scheduling. -/
def FadingNoLsiUniformFeasible (m : ℕ) [NeZero m] (p rate : ℝ) : Prop :=
  SimplePathFeasible (fadingOneHopLinks m) (noLsiServiceRegion m p) (twoHopUniformDemand m rate)

/-- Largest feasible nonnegative uniform injection rate per vertex without LSI. -/
def fadingNoLsiUniformCapacity (m : ℕ) [NeZero m] (p : ℝ) : ℝ :=
  sSup {rate | 0 ≤ rate ∧ FadingNoLsiUniformFeasible m p rate}

private theorem noLsiUniformFeasible_flow_iff (hm : 3 ≤ m) {p rate : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hrate : 0 ≤ rate) :
    FadingNoLsiUniformFeasible m p rate ↔ ∃ c ∈ noLsiServiceRegion m p,
      Nonempty (MultiCommodityFlow (fadingOneHopLinks m) c (twoHopUniformDemand m rate)) := by
  classical
  let R := noLsiServiceRegion m p
  have hR : IsCompact R := (Set.finite_range (noLsiLinkService (m := m) p)).isCompact_convexHull ℝ
  have hne : R.Nonempty :=
    ⟨_, subset_convexHull ℝ _ ⟨fun _ => none, rfl⟩⟩
  have hd (s t : FadingTorusVertex m) : 0 ≤ twoHopUniformDemand m rate s t := by
    rw [fadingUniformDemand_eq_offset]
    exact fadingUniformOffset_nonneg hm hrate _
  exact simplePathFeasible_iff_multicommodityFlow _ R _ hd fadingOneHopLinks_connected
    (convex_convexHull ℝ _) hR hne (fun c hc l _ => noLsiServiceRegion_nonneg hp₀ hp₁ hc l)

/-- The effective MPR envelope bounds the transport of every feasible
uniform one-hop traffic demand. -/
theorem fadingNoLsiUniformFeasible_transport_le (hm : 3 ≤ m) {p rate : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hrate : 0 ≤ rate)
    (hfit : FadingNoLsiUniformFeasible m p rate) :
    rate * twoHopMeanDistance m ≤ fadingNoLsiEnvelope p := by
  classical
  let V := FadingTorusVertex m
  let D := twoHopTransportMetric m
  let N := (Fintype.card V : ℝ)
  obtain ⟨c, hc, ⟨F⟩⟩ := (noLsiUniformFeasible_flow_iff hm hp₀ hp₁ hrate).1 hfit
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hwork := quasimetric_necessity F D
  change quasimetricWork (twoHopUniformDemand m rate) D ≤ _ at hwork
  rw [fadingUniformWork] at hwork
  have hsum : N * (rate * twoHopMeanDistance m) ≤ N * fadingNoLsiEnvelope p := calc
    _ ≤ ∑ l ∈ fadingOneHopLinks m, D.dist l.1 l.2 * c l := hwork
    _ ≤ ∑ l ∈ fadingOneHopLinks m, c l := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨d, hd⟩ := (mem_directionLinks _ _).mp hl
      have hcost : D.dist l.1 l.2 ≤ 1 := by
        rw [hd]
        exact compassWrapCost_le_step m (fun _ => 1) (fun _ => zero_le_one) l.1 d
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hcost (noLsiServiceRegion_nonneg hp₀ hp₁ hc l)
    _ ≤ ∑ l : V × V, c l := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun l _ _ => noLsiServiceRegion_nonneg hp₀ hp₁ hc l)
    _ = noLsiAggregate m c := by
      change (∑ l : V × V, c l) = ∑ v : V, ∑ u : V, c (u, v)
      calc
        _ = ∑ u : V, ∑ v : V, c (u, v) := Fintype.sum_prod_type' (fun u v => c (u, v))
        _ = _ := Finset.sum_comm
    _ ≤ _ := noLsi_aggregate_le_envelope m hp₀ hp₁ hc
  exact le_of_mul_le_mul_left hsum hN

/-- A service lower bound on every compass link supports uniform traffic
at four times that bound after normalizing by the mean route length. -/
theorem fadingNoLsiUniformFeasible_of_uniform_links (hm : 3 ≤ m) {p rate a : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hrate : 0 ≤ rate)
    {z : FadingTorusVertex m × FadingTorusVertex m → ℝ}
    (hz : z ∈ noLsiServiceRegion m p)
    (hs : ∀ (u : FadingTorusVertex m) (d : Fin 4), a ≤ z (u, u + manhattanStep m d))
    (hload : rate * twoHopMeanDistance m ≤ 4 * a) :
    FadingNoLsiUniformFeasible m p rate := by
  obtain ⟨q, hq, ⟨F⟩⟩ := fadingBalanced_shortestLoad hm rate hrate
  apply (noLsiUniformFeasible_flow_iff hm hp₀ hp₁ hrate).2
  rw [fadingUniformDemand_eq_offset]
  refine ⟨z, hz, ⟨{
    flow := F.flow
    flow_nonneg := F.flow_nonneg
    flow_support := F.flow_support
    conservation := F.conservation
    cap_bound := ?_ }⟩⟩
  intro l hl
  obtain ⟨d, hd⟩ := (mem_directionLinks _ _).mp hl
  obtain ⟨u, v⟩ := l
  change v = u + manhattanStep m d at hd
  subst v
  have hquarter : rate * twoHopMeanDistance m / 4 ≤ a :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by simpa only [mul_comm a] using hload)
  exact (F.cap_bound _ hl).trans ((hq u d).trans (hquarter.trans (hs u d)))

private theorem noLsi_of_constant_C4 (hm : 3 ≤ m) {p rate a : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hrate : 0 ≤ rate)
    (hC : (fun _ => a) ∈ convexHull ℝ
      (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) 4))
    (hload : rate * twoHopMeanDistance m ≤ 4 * noLsiNeighborSuccess p 4 * a) :
    FadingNoLsiUniformFeasible m p rate := by
  rw [← compassServiceRegion_eq_convexHull] at hC
  obtain ⟨c, hc, ha⟩ := hC
  have hca := averageLinkService_mem_convexHull _ (collisionScheduleServices_translate _ _) hc
  obtain ⟨z, hz, hzge⟩ := noLsiServiceRegion_dominates_C4 hp₀ hp₁ hca
  refine fadingNoLsiUniformFeasible_of_uniform_links hm hp₀ hp₁ hrate hz
    (a := noLsiNeighborSuccess p 4 * a) (fun u d => ?_) ?_
  · have hs := hzge (u, u + manhattanStep m d)
    rw [averageLinkService_at_direction, ha] at hs
    exact hs
  · exact hload.trans_eq (mul_assoc _ _ _)

/-- The periodic C4 star tile gives the stated reduction factor on every
finite square torus by leaving one row and one column idle. -/
theorem fadingNoLsiUniformFeasible_of_seam (hm : 3 ≤ m) {p rate : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hrate : 0 ≤ rate)
    (hload : rate * twoHopMeanDistance m ≤ compassSeamFactor m * ((4/5 : ℝ) * p * (1-p)^3)) :
    FadingNoLsiUniformFeasible m p rate := by
  obtain ⟨A, hA, hr⟩ := printedC4_full_stars_periodic
  have hseam := periodicCompassRate_seam_mem m 5 5 4 hm A hA
  rw [hr] at hseam
  apply noLsi_of_constant_C4 hm hp₀ hp₁ hrate (a := compassSeamFactor m / 5)
  · have hscale : compassSeamFactor m • (fun _ : Fin 4 => (1/5 : ℝ)) =
        fun _ => compassSeamFactor m / 5 := by
      funext d
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hscale] at hseam
  · convert hload using 1
    simp only [noLsiNeighborSuccess, show (4 : ℕ) - 1 = 3 by decide]
    ring

/-- If the torus side is divisible by five, the periodic star tile lifts
without a seam. -/
theorem fadingNoLsiUniformFeasible_of_period_five (hm : 3 ≤ m) (hm₅ : 5 ∣ m) {p rate : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hrate : 0 ≤ rate)
    (hload : rate * twoHopMeanDistance m ≤ (4/5 : ℝ) * p * (1-p)^3) :
    FadingNoLsiUniformFeasible m p rate := by
  obtain ⟨A, hA, hr⟩ := printedC4_full_stars_periodic
  have hperiod := periodicCompassRate_mem_of_dvd m 5 5 4 hm hm₅ hm₅ A hA
  rw [hr] at hperiod
  apply noLsi_of_constant_C4 hm hp₀ hp₁ hrate hperiod
  convert hload using 1
  simp only [noLsiNeighborSuccess, show (4 : ℕ) - 1 = 3 by decide]
  ring

/-- A feasible normalized transport level transfers to the capacity supremum. -/
theorem fadingNoLsiUniformCapacity_bounds_of_feasible (hm : 3 ≤ m) {p B : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hB : 0 ≤ B)
    (hfit : ∀ rate : ℝ, 0 ≤ rate → rate * twoHopMeanDistance m ≤ B →
      FadingNoLsiUniformFeasible m p rate) :
    B ≤ fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ∧
      fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ≤ fadingNoLsiEnvelope p := by
  let F := {rate | 0 ≤ rate ∧ FadingNoLsiUniformFeasible m p rate}
  have hD := fadingMeanDistance_pos hm
  let r := B / twoHopMeanDistance m
  have hr₀ : 0 ≤ r := div_nonneg hB hD.le
  have hrB : r * twoHopMeanDistance m = B := div_mul_cancel₀ _ hD.ne'
  have hf : r ∈ F := ⟨hr₀, hfit r hr₀ hrB.le⟩
  have hupper : ∀ x ∈ F, x ≤ fadingNoLsiEnvelope p / twoHopMeanDistance m := by
    intro x hx
    exact (le_div_iff₀ hD).2 (fadingNoLsiUniformFeasible_transport_le hm hp₀ hp₁ hx.1 hx.2)
  have hbdd : BddAbove F := ⟨_, hupper⟩
  constructor
  · rw [← hrB]
    exact mul_le_mul_of_nonneg_right (le_csSup hbdd hf) hD.le
  · exact (le_div_iff₀ hD).1 (csSup_le ⟨r, hf⟩ hupper)

/-- Uniform finite-torus lower bound and the static-scheduling converse. -/
theorem fadingNoLsiUniformCapacity_transport_bounds (hm : 3 ≤ m) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    compassSeamFactor m * ((4/5 : ℝ) * p * (1-p)^3) ≤
      fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ∧
    fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ≤ fadingNoLsiEnvelope p := by
  apply fadingNoLsiUniformCapacity_bounds_of_feasible hm hp₀ hp₁
  · unfold compassSeamFactor
    positivity
  · intro rate hr hload
    exact fadingNoLsiUniformFeasible_of_seam hm hp₀ hp₁ hr hload

/-- For small p and a torus side divisible by five the no-LSI uniform
transport is exactly four fifths of the four-neighbor link success. -/
theorem fadingNoLsiUniformCapacity_transport_eq_small (hm : 3 ≤ m) (hm₅ : 5 ∣ m) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp : p ≤ 1/16) :
    fadingNoLsiUniformCapacity m p * twoHopMeanDistance m = (4/5 : ℝ) * p * (1-p)^3 := by
  have hp₁ : p ≤ 1 := by linarith
  have hB : 0 ≤ (4/5 : ℝ) * p * (1-p)^3 := by positivity
  obtain ⟨hl, hu⟩ := fadingNoLsiUniformCapacity_bounds_of_feasible hm hp₀ hp₁ hB
    (fun _ hr hload => fadingNoLsiUniformFeasible_of_period_five hm hm₅ hp₀ hp₁ hr hload)
  rw [fadingNoLsiEnvelope_small hp₀ hp] at hu
  exact le_antisymm hu hl

open Lean Elab Command in
run_cmd do
  for n in [``fadingNoLsiUniformFeasible_transport_le, ``fadingNoLsiUniformFeasible_of_uniform_links,
      ``fadingNoLsiUniformCapacity_bounds_of_feasible, ``fadingNoLsiUniformFeasible_of_seam,
      ``fadingNoLsiUniformFeasible_of_period_five, ``fadingNoLsiUniformCapacity_transport_bounds,
      ``fadingNoLsiUniformCapacity_transport_eq_small] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
