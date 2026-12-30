import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopUniformMeans
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopStripeService
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopRateAlgebra
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopConverse

/-! The constructive uniform throughput bound with one-hop parity repair. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open TorusComputeRackCollectiveCapacity (MultiCommodityFlow)

variable {m : ℕ} [NeZero m]

private noncomputable def matchedUniformLoad (m : ℕ) [NeZero m] (η : ℝ) : Fin 12 → ℝ := fun d =>
  if d.val < 4 then η / 4 * offsetMean (m := m) uniformParityCost
  else η / 8 * offsetMean (m := m) (fun δ => uniformWrappedLength δ / 2)

private theorem matchedUniformLoad_realized (hm : 60 ≤ m) {η : ℝ} (hη : 0 ≤ η) :
    RealizesDirectionLoad (twoHopStep m) (uniformTorusDemand η) (matchedUniformLoad m η) := by
  have hm₅ : 5 ≤ m := by omega
  let H := offsetMean (m := m) (fun δ => uniformWrappedLength δ / 2)
  let Dmin := offsetMean (m := m) (uniformRouteDiagonals false)
  let Dmax := offsetMean (m := m) (uniformRouteDiagonals true)
  have hL := meanWrappedLength_range hm₅
  have hQ := meanParityCost_range hm₅
  have hH : 2 * H + offsetMean (m := m) uniformParityCost = meanWrappedLength m :=
    meanLongHops_identity hm₅
  have hmr : (60 : ℝ) ≤ m := by exact_mod_cast hm
  have hD := twoHop_diagonal_share_between (m : ℝ) H Dmin Dmax (1/2) hmr
    (by linarith) (by linarith) (meanDiagonal_min_le_one hm₅)
    (meanDiagonal_max_lower hm₅) (by norm_num) (by norm_num)
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := twoHop_diagonal_mixture hD.1.le hD.2.le
  have h₀ := uniformRotatedLoad_realized hm₅ hη false
  have h₁ := uniformRotatedLoad_realized hm₅ hη true
  have hconv := realizesDirectionLoad_convex (twoHopStep m) (uniformTorusDemand η)
  have hmix := hconv h₀ h₁ (sub_nonneg.mpr hθ₁) hθ₀ (show 1 - θ + θ = 1 by ring)
  have heq : matchedUniformLoad m η =
      (1 - θ) • uniformRotatedLoad (m := m) η false + θ • uniformRotatedLoad (m := m) η true := by
    funext d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, matchedUniformLoad,
      uniformRotatedLoad_eq_class_mean]
    by_cases hd₀ : d.val < 4
    · simp only [hd₀, ite_true]
      ring
    · by_cases hd₁ : d.val < 8
      · simp only [hd₀, hd₁, ite_true, ite_false, offsetMean_sub (uniformRouteDiagonals_le_long _)]
        change η / 8 * H = (1 - θ) * (η / 4 * (H - Dmin)) + θ * (η / 4 * (H - Dmax))
        linear_combination (η / 4) * hθ
      · simp only [hd₀, hd₁, ite_false]
        change η / 8 * H = (1 - θ) * (η / 4 * Dmin) + θ * (η / 4 * Dmax)
        linear_combination -(η / 4) * hθ
  rw [heq]
  exact hmix

private theorem stripe_service_lower (hm : 5 ≤ m) :
    ((m / 5 : ℕ) : ℝ) / (2 * m) ≥ (8 / 5 - 32 / (5 * (m : ℝ))) / 16 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : (m : ℝ) ≤ 5 * ((m / 5 : ℕ) : ℝ) + 4 := by exact_mod_cast (by omega : m ≤ 5 * (m / 5) + 4)
  have he : (8 / 5 - 32 / (5 * (m : ℝ))) / 16 = ((m : ℝ) - 4) / (10 * m) := by
    field_simp [hm'.ne'] <;> ring
  rw [he]
  apply (div_le_div_iff₀ (by positivity : 0 < 10 * (m : ℝ)) (by positivity : 0 < 2 * (m : ℝ))).mpr
  nlinarith [mul_nonneg hm'.le (sub_nonneg.mpr hq)]

private theorem parity_service_lower (hm : 60 ≤ m) :
    ((m / 5 : ℕ) : ℝ) / (4 * m) ≥ 1 / 40 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  apply (le_div_iff₀ (by positivity : 0 < 4 * (m : ℝ))).mpr
  have hq : (m : ℝ) ≤ 10 * ((m / 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 10 * (m / 5))
  linarith

private theorem twoHopUniform_large (hm : 60 ≤ m) :
    ∃ η : ℝ, 0 ≤ η ∧ 8 / (5 * meanWrappedLength m) - 144 / (m : ℝ) ^ 2 ≤ η ∧
      ∃ c ∈ convexHull ℝ (collisionScheduleServices (twoHopStep m) 8),
        Nonempty (MultiCommodityFlow (directionLinks (twoHopStep m)) c
          (fun s t => uniformTorusDemand η (t - s))) := by
  have hm₅ : 5 ≤ m := by omega
  have hmr : (50 : ℝ) ≤ m := by exact_mod_cast (by omega : 50 ≤ m)
  let L := meanWrappedLength m
  let q := offsetMean (m := m) uniformParityCost
  let ε := 40 / (m : ℝ)
  let T := (8 / 5 : ℝ) - 32 / (5 * (m : ℝ))
  let η := (1 - ε) * T / L
  have ⟨hε, hε₁, hη, hshort, hlong, hηlower⟩ :=
    twoHop_rate_after_repair m L q hmr (meanWrappedLength_range hm₅).1 (meanParityCost_range hm₅)
  refine ⟨η, hη, hηlower, ?_⟩
  let R := compassServiceRegion (twoHopStep m) (collisionScheduleServices (twoHopStep m) 8)
  have hconv : Convex ℝ R := by rw [show R = _ from compassServiceRegion_eq_convexHull _ _]; exact convex_convexHull _ _
  have hs : (1 - ε) • balancedLongService m + ε • parityRepairService m ∈ R :=
    hconv (balancedLongService_mem hm₅) (parityRepairService_mem hm₅)
      (sub_nonneg.mpr hε₁) hε (by ring)
  refine twoHop_flow_of_direction_load (matchedUniformLoad_realized hm hη) ?_ hs
  intro d
  have hcount : 2 * offsetMean (m := m) (fun δ => uniformWrappedLength δ / 2) = L - q := by
    linarith [meanLongHops_identity hm₅]
  simp only [matchedUniformLoad, balancedLongService, parityRepairService,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split <;> rename_i hd
  · simp only [hd, ite_eq_left, mul_zero, zero_add]
    calc
      η / 4 * q = (η * q) / 4 := by ring
      _ ≤ (ε / 10) / 4 := div_le_div_of_nonneg_right hshort (by norm_num)
      _ = ε * (1 / 40) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (parity_service_lower hm) hε
  · simp only [hd, ite_eq_right, mul_zero, add_zero]
    calc
      η / 8 * offsetMean (m := m) (fun δ => uniformWrappedLength δ / 2) =
        η * (L - q) / 16 := by linear_combination (η / 16) * hcount
      _ ≤ ((1 - ε) * T) / 16 := div_le_div_of_nonneg_right hlong (by norm_num)
      _ = (1 - ε) * (T / 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (stripe_service_lower hm₅) (sub_nonneg.mpr hε₁)

theorem twoHop_uniform_lower {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    ∃ η : ℝ, 0 ≤ η ∧ 8 / (5 * meanWrappedLength m) - 200 / (m : ℝ) ^ 2 ≤ η ∧
      ∃ c ∈ convexHull ℝ (collisionScheduleServices (twoHopStep m) 8),
        Nonempty (MultiCommodityFlow (directionLinks (twoHopStep m)) c
          (fun s t => uniformTorusDemand η (t - s))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hlarge : 60 ≤ m
  · obtain ⟨η, hη, hl, hc⟩ := twoHopUniform_large hlarge
    exact ⟨η, hη, (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg (m : ℝ))) _).trans hl, hc⟩
  · have hm' : (m : ℝ) < 60 := by exact_mod_cast Nat.lt_of_not_ge hlarge
    have hL := (meanWrappedLength_range hm).1
    have hLpos : 0 < meanWrappedLength m := by linarith
    have hb : 8 / (5 * meanWrappedLength m) ≤ 200 / (m : ℝ) ^ 2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg hmpos.le (sub_nonneg.mpr hm'.le),
        mul_nonneg hmpos.le (sub_nonneg.mpr hL)]
    refine ⟨0, le_rfl, sub_nonpos.mpr hb, ?_⟩
    refine twoHop_flow_of_direction_load (uniformRotatedLoad_realized hm (by norm_num) false) ?_
      (balancedLongService_mem hm)
    intro d
    rw [uniformRotatedLoad_eq_class_mean]
    simp [balancedLongService]
    split_ifs <;> positivity

theorem twoHop_mean_eq (m : ℕ) [NeZero m] :
    meanWrappedLength m = twoHopMeanDistance m := by
  unfold meanWrappedLength offsetMean twoHopMeanDistance
  simp [twoHopTransportMetric_dist, uniformWrappedLength, wrappedAxisLength]

theorem twoHop_uniform_feasible_lower {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    ∃ η : ℝ, 0 ≤ η ∧ 8 / (5 * twoHopMeanDistance m) - 200 / (m : ℝ) ^ 2 ≤ η ∧
      TwoHopUniformFeasible m η := by
  have hrate (η : ℝ) (s t : TwoHopSite m) :
      uniformTorusDemand η (t - s) = twoHopUniformDemand m η s t := by
    simp [uniformTorusDemand, twoHopUniformDemand, sub_eq_zero, eq_comm]
  obtain ⟨η, hη, hlow, c, hc, ⟨F⟩⟩ := twoHop_uniform_lower (m := m) hm
  rw [twoHop_mean_eq] at hlow
  exact ⟨η, hη, hlow, c, hc, ⟨by simpa only [hrate] using F⟩⟩

theorem twoHop_uniform_capacity_lower {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    8 / (5 * twoHopMeanDistance m) - 200 / (m : ℝ) ^ 2 ≤ twoHopUniformCapacity m := by
  obtain ⟨η, hη, hlow, hfeas⟩ := twoHop_uniform_feasible_lower (m := m) hm
  exact hlow.trans (le_csSup (twoHopUniform_bddAbove hm) ⟨hη, hfeas⟩)

open Lean Elab Command in
run_cmd do
  for n in [``twoHop_uniform_lower, ``twoHop_mean_eq, ``twoHop_uniform_feasible_lower,
      ``twoHop_uniform_capacity_lower] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
