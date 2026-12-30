import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingRatioComparison
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusDegreeMoments
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusLeafLower
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingUniformCapacity
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingNoLSIUniformCapacity
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassSymmetry

/-! The exact small-fading comparison needed for nonmonotonicity of the LSI gain. -/

open Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

private theorem fadingGain_sixteenth_ge {g b : ℝ → ℝ} (hb₀ : 0 < b (1 / 16))
    (hb : b (1 / 16) ≤ fadingNoLsiEnvelope (1 / 16))
    (hg : fadingLeafSquareBound (1 / 16) ≤ g (1 / 16)) :
    fadingLeafSquareBound (1 / 16) / fadingNoLsiEnvelope (1 / 16) ≤ g (1 / 16) / b (1 / 16) := by
  have h₀ : 0 ≤ fadingLeafSquareBound (1 / 16) := by
    norm_num [fadingLeafSquareBound, fadingLeafProbability]
  exact (div_le_div_of_nonneg_left h₀ hb₀ hb).trans (div_le_div_of_nonneg_right hg hb₀.le)

/-- A no-LSI lower coefficient `a` bounds the gain near zero by a continuous
function tending to `2/a`. A larger value at `1/16` precludes antitonicity. -/
theorem fadingGain_not_antitone_of_coefficient (g b : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (hlimit : 2 / a < (2567357 : ℝ) / 1000000)
    (hupper : ∀ᶠ p in 𝓝[>] (0 : ℝ), g p ≤ 2 * p)
    (hlower : ∀ᶠ p in 𝓝[>] (0 : ℝ), a * p * (1-p)^3 ≤ b p)
    (hbenchmark : (2567357 : ℝ) / 1000000 < g (1 / 16) / b (1 / 16)) :
    ¬ AntitoneOn (fun p => g p / b p) (Ioo 0 1) := by
  let r := fun p : ℝ => 2 / (a * (1 - p)^3)
  have hd : ContinuousAt (fun p : ℝ => a * (1 - p)^3) (0 : ℝ) := by fun_prop
  have hden : (fun p : ℝ => a * (1 - p)^3) 0 ≠ 0 := by simpa using ha.ne'
  have hc : ContinuousAt r 0 :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ => (2 : ℝ)) 0).div hd hden
  have ht : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 (2 / a)) := by
    simpa [r] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Ioo 0 (1 / 16) ∧ g p / b p < (2567357 : ℝ) / 1000000 := by
    filter_upwards [hupper, hlower, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num),
      (tendsto_order.1 ht).2 _ hlimit] with p hp hb hi hR
    have hp₀ : 0 < p := hi.1
    have hp₁ : p < 1 := hi.2.trans (by norm_num)
    have hq : 0 < a * p * (1-p)^3 := by positivity
    have hr : g p / b p ≤ r p := calc
      _ ≤ (2 * p) / b p := div_le_div_of_nonneg_right hp (hq.trans_le hb).le
      _ ≤ (2 * p) / (a * p * (1-p)^3) := div_le_div_of_nonneg_left (by positivity) hq hb
      _ = r p := by dsimp [r]; field_simp [ha.ne', hp₀.ne', (sub_pos.mpr hp₁).ne']
    exact ⟨hi, hr.trans_lt hR⟩
  obtain ⟨p, hp, hlt⟩ := he.exists
  intro hmono
  exact hbenchmark.not_ge ((hmono ⟨hp.1, hp.2.trans (by norm_num)⟩ (by norm_num) hp.2.le).trans hlt.le)

section Torus

variable {m : ℕ} [NeZero m]

/-- An isolated vertex cannot be a scheduled endpoint. Its expected density
alone bounds normalized LSI capacity by `2p`, including the size-five torus. -/
theorem fadingLSI_transport_le_two_p (hm : 5 ≤ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m ≤ 2 * p := by
  classical
  let G := fadingTorusGraph (by omega : 2 ≤ m)
  let μ : FadingTorusState m → ℝ := fadingBondMass p
  let N := (Fintype.card (FadingTorusVertex m) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hx (f : FadingTorusState m → ℝ) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ fadingExpectation μ f :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (fadingBondMass_nonneg hp₀ hp₁ ω) (hf ω)
  have h := fadingExpectation_collision_defect G μ (fadingBondMass_nonneg hp₀ hp₁) (fadingBondMass_sum p)
  have hisol : fadingExpectation μ (fun ω => ((isolatedVertices (G ω)).card : ℝ)) = N * (1-p)^4 :=
    (fadingTorus_degree_moments hm p).1
  rw [hisol] at h
  have hE : fadingExpectedMatching (by omega : 2 ≤ m) p ≤ (N - N * (1-p)^4) / 2 := by
    have hl := hx (fun ω => (↑(∑ v, ((adjacentLeaves (G ω) v).card - 1) : ℕ) : ℝ)) (fun _ => Nat.cast_nonneg _)
    have hP := hx (fun ω => ((shapeComponents (G ω) (SimpleGraph.pathGraph 5)).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    have hC := hx (fun ω => ((shapeComponents (G ω) (SimpleGraph.cycleGraph 6)).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    change fadingExpectation μ (fun ω => (collisionMatchingNumber (G ω) : ℝ)) ≤ _
    linarith only [h, hl, hP, hC]
  have hp : 1 - (1-p)^4 ≤ 4 * p := by
    nlinarith only [mul_nonneg (sq_nonneg p) (by positivity : 0 ≤ (p-2)^2 + 2)]
  rw [fadingLSIUniformCapacity_eq_expected (by omega : 3 ≤ m) _ hp₀ hp₁]
  apply (div_le_iff₀ hN).2
  exact hE.trans (by nlinarith only [mul_le_mul_of_nonneg_left hp hN.le])

private def dominationQuarterTurn : Fin 4 ≃ Fin 4 where
  toFun := ![2, 3, 1, 0]
  invFun := ![3, 2, 0, 1]
  left_inv := by decide
  right_inv := by decide

private theorem dominationQuarterTurn_step (m : ℕ) (d : Fin 4) :
    torusQuarterTurn m (manhattanStep m d) = manhattanStep m (dominationQuarterTurn d) := by
  fin_cases d <;> simp [torusQuarterTurn, manhattanStep, dominationQuarterTurn]

private def dominationOrbit (d : Fin 4) : Fin 4 → Fin 4 :=
  ![d, dominationQuarterTurn d, dominationQuarterTurn (dominationQuarterTurn d),
    dominationQuarterTurn (dominationQuarterTurn (dominationQuarterTurn d))]

private theorem dominationOrbit_sum (w : Fin 4 → ℝ) (d : Fin 4) :
    (∑ i, w (dominationOrbit d i)) = ∑ i, w i := by
  have hi : ∀ d, Function.Bijective (dominationOrbit d) := by decide
  exact Fintype.sum_equiv (Equiv.ofBijective _ (hi d)) _ _ (fun _ => rfl)

private theorem dominationHeard_card_le (A : CompassSlot (FadingTorusVertex m) (Fin 4))
    (v : FadingTorusVertex m) : (heardTransmitters (manhattanStep m) A v).card ≤ 4 := by
  classical
  have hsub : heardTransmitters (manhattanStep m) A v ⊆
      Finset.univ.image (fun d : Fin 4 => v - manhattanStep m d) := by
    intro u hu
    simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨_, d, hd⟩ := hu
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, (eq_sub_of_add_eq hd.symm).symm⟩
  exact (Finset.card_mono hsub).trans (Finset.card_image_le.trans (by simp))

/-- A dominating receiver set gives a C4 service vector with the same link
rate in every direction after translation and quarter-turn averaging. -/
theorem fadingDomination_uniform_C4 (hm : 3 ≤ m) (R : Finset (FadingTorusVertex m))
    (hR : ∀ u ∉ R, ∃ d : Fin 4, u + manhattanStep m d ∈ R) :
    ∃ c ∈ convexHull ℝ (collisionScheduleServices (manhattanStep m) 4), ∀ v d,
      c (v, v + manhattanStep m d) = (1 - (R.card : ℝ) / (m : ℝ)^2) / 4 := by
  classical
  let A : CompassSlot (FadingTorusVertex m) (Fin 4) := fun u =>
    if h : u ∈ R then none else some ((hR u h).choose)
  have hA (u : FadingTorusVertex m) (d : Fin 4) (hd : A u = some d) : u + manhattanStep m d ∈ R := by
    by_cases hu : u ∈ R
    · simp [A, hu] at hd
    · have he : (hR u hu).choose = d := by simpa [A, hu] using hd
      simpa only [he] using (hR u hu).choose_spec
  let c := collisionLinkService (manhattanStep m) 4 A
  have hs (u : FadingTorusVertex m) (d : Fin 4) : c (u, u + manhattanStep m d) =
      if A u = some d then 1 else 0 := by
    have hiff : collisionLinkSucceeds (manhattanStep m) 4 A (u, u + manhattanStep m d) ↔ A u = some d := by
      constructor
      · rintro ⟨⟨e, he, he'⟩, _, _⟩
        have de : d = e := manhattanStep_injective m hm (add_left_cancel he')
        rwa [de]
      · intro hd
        exact ⟨⟨d, hd, rfl⟩, by simp [A, hA u d hd], dominationHeard_card_le _ _⟩
    simp only [c, collisionLinkService, hiff]
  have hsource (u : FadingTorusVertex m) :
      (∑ d : Fin 4, c (u, u + manhattanStep m d)) = if u ∈ R then 0 else 1 := by
    by_cases hu : u ∈ R
    · simp [hs, A, hu]
    · simp [hs, A, hu, Finset.sum_ite_eq, Finset.sum_ite_eq']
  let w := compassService (manhattanStep m) c
  let N := (Fintype.card (FadingTorusVertex m) : ℝ)
  have hN : N = (m : ℝ)^2 := by simp [N, FadingTorusVertex, Fintype.card_prod, ZMod.card, pow_two]
  have hN₀ : N ≠ 0 := (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card (FadingTorusVertex m))).ne'
  have hw : (∑ d, w d) = 1 - (R.card : ℝ) / (m : ℝ)^2 := by
    unfold w compassService
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [hsource]
    have hsum (u : FadingTorusVertex m) : (if u ∈ R then (0 : ℝ) else 1) =
        1 - (if u ∈ R then 1 else 0) := by by_cases hu : u ∈ R <;> simp [hu]
    simp_rw [hsum]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change (N - (R.card : ℝ)) / N = _
    rw [sub_div, div_self hN₀, hN]
  let S := convexHull ℝ (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) 4)
  have hmem : w ∈ S := subset_convexHull ℝ _ ⟨c, ⟨A, rfl⟩, rfl⟩
  have hturn (r : Fin 4 → ℝ) (hr : r ∈ S) : (fun d => r (dominationQuarterTurn d)) ∈ S := by
    have hstep (d : Fin 4) : (torusQuarterTurn m).symm (manhattanStep m d) =
        manhattanStep m (dominationQuarterTurn.symm d) := by
      apply (torusQuarterTurn m).injective
      simp [dominationQuarterTurn_step]
    simpa using compassRegion_perm_mem (manhattanStep m) 4 (torusQuarterTurn m).symm
      dominationQuarterTurn.symm hstep hr
  have horbit (i : Fin 4) : (fun d => w (dominationOrbit d i)) ∈ S := by
    fin_cases i
    · exact hmem
    · exact hturn _ hmem
    · exact hturn _ (hturn _ hmem)
    · exact hturn _ (hturn _ (hturn _ hmem))
  have haverage := (convex_convexHull ℝ
    (compassService (manhattanStep m) '' collisionScheduleServices (manhattanStep m) 4)).sum_mem
      (t := Finset.univ) (w := fun _ : Fin 4 => (4 : ℝ)⁻¹) (z := fun i d => w (dominationOrbit d i))
      (by norm_num) (by norm_num) (fun i _ => horbit i)
  have heq : (∑ i : Fin 4, (4 : ℝ)⁻¹ • fun d => w (dominationOrbit d i)) =
      fun _ => (1 - (R.card : ℝ) / (m : ℝ)^2) / 4 := by
    funext d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, dominationOrbit_sum, hw]
    ring
  rw [heq, ← compassServiceRegion_eq_convexHull] at haverage
  obtain ⟨z, hz, hzdir⟩ := haverage
  refine ⟨averageLinkService z, averageLinkService_mem_convexHull _
    (collisionScheduleServices_translate _ _) hz, fun v d => ?_⟩
  rw [averageLinkService_at_direction, hzdir]

/-- A dominating receiver set supports the scalar lower coefficient in the
actual state-independent uniform capacity. -/
theorem fadingDomination_noLsi_transport_lower (hm : 3 ≤ m) (R : Finset (FadingTorusVertex m))
    (hR : ∀ u ∉ R, ∃ d : Fin 4, u + manhattanStep m d ∈ R) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (1 - (R.card : ℝ) / (m : ℝ)^2) * p * (1-p)^3 ≤
      fadingNoLsiUniformCapacity m p * twoHopMeanDistance m := by
  let a := 1 - (R.card : ℝ) / (m : ℝ)^2
  let q := noLsiNeighborSuccess p 4
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have ha : 0 ≤ a := by
    have hcard : R.card ≤ m ^ 2 := by
      simpa [FadingTorusVertex, Fintype.card_prod, ZMod.card, pow_two] using
        R.card_le_univ
    have hcast : (R.card : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast hcard
    exact sub_nonneg.mpr ((div_le_iff₀ (sq_pos_of_pos hm₀)).2 (by simpa using hcast))
  have hq : q = p * (1-p)^3 := rfl
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hs := fadingNoLsiUniformCapacity_bounds_of_feasible hm hp₀ hp₁ (mul_nonneg ha hq₀)
      (B := a * q)
  have hfeas : ∀ rate : ℝ, 0 ≤ rate → rate * twoHopMeanDistance m ≤ a * q →
      FadingNoLsiUniformFeasible m p rate := by
    intro rate hr hload
    obtain ⟨c, hc, hdir⟩ := fadingDomination_uniform_C4 hm R hR
    obtain ⟨z, hz, hzge⟩ := noLsiServiceRegion_dominates_C4 hp₀ hp₁ hc
    apply fadingNoLsiUniformFeasible_of_uniform_links hm hp₀ hp₁ hr hz (a := q * (a / 4))
    · intro u d
      have h := hzge (u, u + manhattanStep m d)
      rw [hdir] at h
      exact h
    · exact hload.trans_eq (by ring)
  have hh := (hs hfeas).1
  simpa only [a, hq, mul_assoc] using hh

private theorem fadingNormalizedCapacityGain_at_sixteenth_ge (hm : 5 ≤ m) :
    fadingLeafSquareBound (1 / 16) / fadingNoLsiEnvelope (1 / 16) ≤
      (fadingLSIUniformCapacity (by omega : 2 ≤ m) (1 / 16) * twoHopMeanDistance m) /
        (fadingNoLsiUniformCapacity m (1 / 16) * twoHopMeanDistance m) := by
  have hm₃ : 3 ≤ m := by omega
  let g := fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m
  let b := fun p => fadingNoLsiUniformCapacity m p * twoHopMeanDistance m
  have hpositive : 0 < compassSeamFactor m := by
    unfold compassSeamFactor
    have h1 : 0 < m - 1 := by omega
    have h2 : 0 < m - 2 := by omega
    exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos h2 h1)) (by positivity)
  obtain ⟨hblo, hbhi⟩ := fadingNoLsiUniformCapacity_transport_bounds hm₃
    (p := 1 / 16) (by norm_num) (by norm_num)
  have hb₀ : 0 < b (1 / 16) :=
    (mul_pos hpositive (by norm_num : 0 < (4 / 5 : ℝ) * (1 / 16) * (1 - 1 / 16)^3)).trans_le hblo
  have hleaf : fadingLeafSquareBound (1 / 16) ≤ g (1 / 16) := by
    change fadingLeafSquareBound (1 / 16) ≤
      fadingLSIUniformCapacity (by omega : 2 ≤ m) (1 / 16) * twoHopMeanDistance m
    rw [fadingLSIUniformCapacity_eq_expected hm₃ _ (by norm_num) (by norm_num)]
    exact fadingTorusLeafSquare_expected_lower hm (by norm_num) (by norm_num)
  exact fadingGain_sixteenth_ge (g := g) (b := b) hb₀ hbhi hleaf

/-- The actual finite-torus gain at one sixteenth exceeds the lower-policy
value divided by the no-LSI envelope, as in the printed comparison. -/
theorem fadingCapacityGain_at_sixteenth_ge (hm : 5 ≤ m) :
    fadingLeafSquareBound (1 / 16) / fadingNoLsiEnvelope (1 / 16) ≤
      fadingLSIUniformCapacity (by omega : 2 ≤ m) (1 / 16) / fadingNoLsiUniformCapacity m (1 / 16) := by
  have hL := (fadingMeanDistance_pos (show 3 ≤ m by omega)).ne'
  simpa only [mul_div_mul_right _ _ hL] using fadingNormalizedCapacityGain_at_sixteenth_ge hm

theorem fadingCapacityGain_at_sixteenth (hm : 5 ≤ m) :
    (2567357 : ℝ) / 1000000 <
      fadingLSIUniformCapacity (by omega : 2 ≤ m) (1 / 16) / fadingNoLsiUniformCapacity m (1 / 16) :=
  fadingRatio_at_sixteenth.trans_le (fadingCapacityGain_at_sixteenth_ge hm)

/-- The actual finite-torus gain is not decreasing for period five, or for
a torus of size at least 34 with the cited dominating-set bound. -/
theorem fadingCapacityGain_not_antitone (hm : 5 ≤ m)
    (hsize : 5 ∣ m ∨ (34 ≤ m ∧ ∃ R : Finset (FadingTorusVertex m),
      R.card ≤ (m + 2)^2/5-4 ∧ ∀ u ∉ R, ∃ d : Fin 4, u + manhattanStep m d ∈ R)) :
    ¬ AntitoneOn (fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p /
      fadingNoLsiUniformCapacity m p) (Ioo 0 1) := by
  let g := fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m
  let b := fun p => fadingNoLsiUniformCapacity m p * twoHopMeanDistance m
  have hm₃ : 3 ≤ m := by omega
  have hL := (fadingMeanDistance_pos hm₃).ne'
  have heq : (fun p => g p / b p) =
      fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p / fadingNoLsiUniformCapacity m p := by
    funext p
    exact mul_div_mul_right _ _ hL
  rw [← heq]
  have hbenchmark : (2567357 : ℝ) / 1000000 < g (1 / 16) / b (1 / 16) :=
    fadingRatio_at_sixteenth.trans_le (fadingNormalizedCapacityGain_at_sixteenth_ge hm)
  have hupper : ∀ᶠ p in 𝓝[>] (0 : ℝ), g p ≤ 2 * p := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    exact fadingLSI_transport_le_two_p hm hp.1.le hp.2.le
  rcases hsize with hperiod | ⟨hlarge, R, hcard, hR⟩
  · apply fadingGain_not_antitone_of_coefficient g b (a := 4 / 5) (by norm_num) (by norm_num)
      hupper _ hbenchmark
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with p hp
    exact (fadingNoLsiUniformCapacity_transport_eq_small hm₃ hperiod hp.1.le hp.2.le).ge
  · obtain ⟨ha, hlim⟩ := fadingDomination_ratio_lt hlarge hcard
    apply fadingGain_not_antitone_of_coefficient g b ha hlim hupper _ hbenchmark
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    exact fadingDomination_noLsi_transport_lower hm₃ R hR hp.1.le hp.2.le

end Torus

open Lean Elab Command in
run_cmd do
  for n in [``fadingGain_not_antitone_of_coefficient,
      ``fadingLSI_transport_le_two_p, ``fadingDomination_uniform_C4,
      ``fadingDomination_noLsi_transport_lower, ``fadingCapacityGain_at_sixteenth_ge,
      ``fadingCapacityGain_at_sixteenth,
      ``fadingCapacityGain_not_antitone] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
