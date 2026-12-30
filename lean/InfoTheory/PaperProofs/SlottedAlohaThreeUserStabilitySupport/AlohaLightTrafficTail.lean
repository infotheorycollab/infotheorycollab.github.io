import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaLightTrafficDrift
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryMomentWiring

/-! The exponential light-traffic tail for the actual two-queue slot law. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private abbrev LightNoise := (Bool × Bool × Bool) × (ℕ × ℕ)

def alohaLightServiceFloor (P : Params3) : ℝ :=
  min P.r2 (min P.r3 (P.s2 + P.s3))

private theorem service_floor_pos (P : Params3) : 0 < alohaLightServiceFloor P :=
  lt_min P.r2_pos (lt_min P.r3_pos (add_pos P.s2_pos P.s3_pos))

private theorem service_floor_le_one (P : Params3) : alohaLightServiceFloor P ≤ 1 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans P.s2_add_s3_lt_one.le)

private def lightTotal (q : ℕ × ℕ) : ℕ := q.1 + q.2

private def lightDeparture (q : ℕ × ℕ) (b : Bool × Bool × Bool) : ℕ :=
  (if alohaDepartureFromBits q b = 1 then 1 else 0) +
    (if alohaDepartureFromBits q b = 2 then 1 else 0)

private theorem lightDeparture_le_one (q : ℕ × ℕ) (b : Bool × Bool × Bool) :
    lightDeparture q b ≤ 1 := by
  unfold lightDeparture
  by_cases h : alohaDepartureFromBits q b = 1
  · simp [h]
  · simp [h]
    split_ifs <;> omega

private theorem lightDeparture_empty (q : ℕ × ℕ) (b : Bool × Bool × Bool)
    (h : lightTotal q = 0) : lightDeparture q b = 0 := by
  have h1 : q.1 = 0 := by unfold lightTotal at h; omega
  have h2 : q.2 = 0 := by unfold lightTotal at h; omega
  simp [lightDeparture, alohaDepartureFromBits, h1, h2]

private theorem lightDeparture_le_total (q : ℕ × ℕ) (b : Bool × Bool × Bool) :
    lightDeparture q b ≤ lightTotal q := by
  by_cases hq : lightTotal q = 0
  · rw [lightDeparture_empty q b hq, hq]
  · exact (lightDeparture_le_one q b).trans (Nat.one_le_iff_ne_zero.mpr hq)

private theorem light_total_update (q : ℕ × ℕ) (u : LightNoise) :
    lightTotal (alohaNextQueues ((q, u.1), u.2)) =
      lightTotal q - lightDeparture q u.1 + u.2.1 + u.2.2 := by
  have h := aloha_next_queues_real ((q, u.1), u.2)
  have he : (lightDeparture q u.1 : ℝ) =
      alohaDepartureIndicator 1 (q, u.1) + alohaDepartureIndicator 2 (q, u.1) := by
    simp [lightDeparture, alohaDepartureIndicator]
  apply Nat.cast_injective (R := ℝ)
  have hld : lightDeparture q u.1 ≤ q.1 + q.2 := lightDeparture_le_total q u.1
  simp only [lightTotal, Nat.cast_add, Nat.cast_sub hld]
  rw [he, h.1, h.2]
  ring

private theorem light_indicator_mean (P : Params3) (q : ℕ × ℕ) (d : Fin 3) :
    (∫ b, alohaDepartureIndicator d (q, b) ∂(alohaAccessBitsLaw P).toMeasure) =
      (alohaDepartureLaw P q d).toReal := by
  let f := alohaDepartureFromBits q
  have hm : Measurable f := .of_discrete
  have he : (fun b => alohaDepartureIndicator d (q, b)) =
      (f ⁻¹' {d}).indicator 1 := by
    funext b
    simp [Set.indicator, f, alohaDepartureIndicator]
  rw [he, integral_indicator_one ((measurableSet_singleton _).preimage hm), measureReal_def,
    ← Measure.map_apply hm (measurableSet_singleton _), PMF.toMeasure_map _ _ hm,
    aloha_access_bits_departure_map, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem light_departure_mean (P : Params3) (q : ℕ × ℕ) :
    (∫ b, (lightDeparture q b : ℝ) ∂(alohaAccessBitsLaw P).toMeasure) =
      alohaDepartureProb2 P q + alohaDepartureProb3 P q := by
  have hI (d : Fin 3) : Integrable (fun b => alohaDepartureIndicator d (q, b))
      (alohaAccessBitsLaw P).toMeasure := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun b => ?_)
    unfold alohaDepartureIndicator
    split_ifs <;> norm_num
  have he (b : Bool × Bool × Bool) : (lightDeparture q b : ℝ) =
      alohaDepartureIndicator 1 (q, b) + alohaDepartureIndicator 2 (q, b) := by
    simp [lightDeparture, alohaDepartureIndicator]
  simp_rw [he]
  rw [integral_add (hI 1) (hI 2), light_indicator_mean, light_indicator_mean]
  change (ENNReal.ofReal (alohaDepartureProb2 P q)).toReal +
    (ENNReal.ofReal (alohaDepartureProb3 P q)).toReal = _
  by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
    simp [alohaDepartureProb2, alohaDepartureProb3, h2, h3, ENNReal.toReal_ofReal,
      P.r2_pos.le, P.r3_pos.le, P.s2_pos.le, P.s3_pos.le]

private theorem light_service_floor (P : Params3) (q : ℕ × ℕ) (hq : lightTotal q ≠ 0) :
    alohaLightServiceFloor P ≤ alohaDepartureProb2 P q + alohaDepartureProb3 P q := by
  by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0
  · exact (hq (by simp [lightTotal, h2, h3])).elim
  · simpa [alohaLightServiceFloor, alohaDepartureProb2, alohaDepartureProb3, h2, h3] using
      (min_le_right P.r2 (min P.r3 (P.s2 + P.s3))).trans (min_le_left _ _)
  · simpa [alohaLightServiceFloor, alohaDepartureProb2, alohaDepartureProb3, h2, h3] using
      (min_le_left P.r2 (min P.r3 (P.s2 + P.s3)))
  · simpa [alohaLightServiceFloor, alohaDepartureProb2, alohaDepartureProb3, h2, h3] using
      (min_le_right P.r2 (min P.r3 (P.s2 + P.s3))).trans (min_le_right _ _)

private theorem light_arrival_pgf (A : PMF ℕ) (z lam : ℝ)
    (hA : ∀ᵐ n ∂A.toMeasure, n ≤ 1)
    (hmean : (∫ n, (n : ℝ) ∂A.toMeasure) = lam) :
    (∫ n, z ^ n ∂A.toMeasure) = 1 + lam * (z - 1) := by
  have hI : Integrable (fun n : ℕ => (n : ℝ)) A.toMeasure := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (hA.mono ?_)
    intro n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hn
  have hpow : (fun n : ℕ => z ^ n) =ᵐ[A.toMeasure] (fun n => 1 + (n : ℝ) * (z - 1)) := by
    filter_upwards [hA] with n hn
    have hor : n = 0 ∨ n = 1 := by omega
    rcases hor with h | h <;> simp [h]
  rw [integral_congr_ae hpow, integral_add (integrable_const _) (hI.mul_const _),
    integral_const, probReal_univ, one_smul, integral_mul_const, hmean]

private theorem light_service_pgf (P : Params3) (q : ℕ × ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (∫ b, z ^ (lightTotal q - lightDeparture q b) ∂(alohaAccessBitsLaw P).toMeasure) =
      z ^ (lightTotal q) * (1 - (1 - 1 / z) *
        (alohaDepartureProb2 P q + alohaDepartureProb3 P q)) := by
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hI : Integrable (fun b => (lightDeparture q b : ℝ))
      (alohaAccessBitsLaw P).toMeasure := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun b => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast lightDeparture_le_one q b
  have he (b : Bool × Bool × Bool) : z ^ (lightTotal q - lightDeparture q b) =
      z ^ (lightTotal q) * (1 - (1 - 1 / z) * (lightDeparture q b : ℝ)) := by
    have hd := lightDeparture_le_one q b
    have hor : lightDeparture q b = 0 ∨ lightDeparture q b = 1 := by omega
    rcases hor with h | h
    · simp [h]
    · have hS : 1 ≤ lightTotal q := h ▸ lightDeparture_le_total q b
      rw [h, Nat.cast_one]
      have hp : z ^ (lightTotal q - 1) * z = z ^ lightTotal q := by
        rw [← pow_succ, Nat.sub_add_cancel hS]
      field_simp [hz₀.ne']
      linarith only [hp]
  simp_rw [he]
  rw [integral_const_mul, integral_sub (integrable_const _) (hI.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, light_departure_mean]

/-- The stationary tail of the total queue length is bounded by
(13/2) z⁻ᵏ, for the Bernoulli slot at the light-traffic generating argument. -/
theorem aloha_bernoulli_geometric_tail (P : Params3) (π : PMF (ℕ × ℕ))
    (A2 A3 : PMF ℕ) (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ᵐ n ∂A2.toMeasure, n ≤ 1) (hA3 : ∀ᵐ n ∂A3.toMeasure, n ≤ 1)
    (hmean2 : (∫ n, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    {z : ℝ} (hz : 4 ≤ z) (hload : (P.lam2 + P.lam3) * z ≤ alohaLightServiceFloor P / 4)
    (k : ℕ) :
    π.toMeasure.real {q | k ≤ q.1 + q.2} ≤ (13 / 2 : ℝ) / z ^ k := by
  let B := (alohaAccessBitsLaw P).toMeasure
  let A := A2.toMeasure.prod A3.toMeasure
  let ν : Measure LightNoise := B.prod A
  let step := fun z : (ℕ × ℕ) × LightNoise => alohaNextQueues ((z.1, z.2.1), z.2.2)
  let s := alohaLightServiceFloor P
  let φ := (1 + P.lam2 * (z - 1)) * (1 + P.lam3 * (z - 1))
  have hs : 0 < s := service_floor_pos P
  have hstat : (π.toMeasure.prod ν).map step = π.toMeasure := by
    have hmap : (alohaMomentMeasure P π A2 A3).map MeasurableEquiv.prodAssoc = π.toMeasure.prod ν :=
      (measurePreserving_prodAssoc π.toMeasure B A).map_eq
    rw [← hmap, Measure.map_map Measurable.of_discrete MeasurableEquiv.prodAssoc.measurable]
    change (alohaMomentMeasure P π A2 A3).map alohaNextQueues = π.toMeasure
    rw [aloha_slot_measure_map, hinv]
  have hleft : MeasurePreserving Prod.fst A A2.toMeasure := measurePreserving_fst
  have hright : MeasurePreserving Prod.snd A A3.toMeasure := measurePreserving_snd
  have hnoise : MeasurePreserving Prod.snd ν A := measurePreserving_snd
  have hbounds : ∀ᵐ u ∂ν, u.2.1 ≤ 1 ∧ u.2.2 ≤ 1 := by
    filter_upwards [(hleft.comp hnoise).quasiMeasurePreserving.tendsto_ae hA2,
      (hright.comp hnoise).quasiMeasurePreserving.tendsto_ae hA3] with u h2 h3
    exact ⟨h2, h3⟩
  have hz₁ : 1 ≤ z := by linarith
  have hz₀ : 0 < z := by linarith
  have hint (q : ℕ × ℕ) : Integrable (fun u => z ^ lightTotal (step (q, u))) ν := by
    refine (integrable_const (z ^ (lightTotal q + 2))).mono'
      Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards [hbounds] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz₀.le _)]
    apply pow_le_pow_right₀ hz₁
    change lightTotal (alohaNextQueues ((q, u.1), u.2)) ≤ _
    rw [light_total_update]
    omega
  have hnext (q : ℕ × ℕ) :
      (∫ u, z ^ lightTotal (step (q, u)) ∂ν) =
      (z ^ lightTotal q * (1 - (1 - 1 / z) *
        (alohaDepartureProb2 P q + alohaDepartureProb3 P q))) * φ := by
    have he (u : LightNoise) : z ^ lightTotal (step (q, u)) =
        z ^ (lightTotal q - lightDeparture q u.1) * (z ^ u.2.1 * z ^ u.2.2) := by
      change z ^ lightTotal (alohaNextQueues ((q, u.1), u.2)) = _
      rw [light_total_update]
      simp [pow_add, mul_assoc]
    simp_rw [he]
    rw [integral_prod_mul (fun b => z ^ (lightTotal q - lightDeparture q b))
      (fun a : ℕ × ℕ => z ^ a.1 * z ^ a.2),
      integral_prod_mul (fun n : ℕ => z ^ n) (fun n : ℕ => z ^ n),
      light_service_pgf P q hz₁,
      light_arrival_pgf A2 z P.lam2 hA2 hmean2, light_arrival_pgf A3 z P.lam3 hA3 hmean3]
  obtain ⟨hφ, hcontract⟩ := aloha_small_load_mgf_contraction hs (service_floor_le_one P)
    P.hlam2_pos.le P.hlam3_pos.le hz hload
  change φ ≤ _ at hφ
  change φ * (1 - s + s / z) ≤ 1 - s / 4 at hcontract
  have hφ₀ : 0 ≤ φ := by
    have hz' := sub_nonneg.mpr hz₁
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg P.hlam2_pos.le hz'))
      (add_nonneg zero_le_one (mul_nonneg P.hlam3_pos.le hz'))
  have hdrift (q : ℕ × ℕ) : (∫ u, z ^ lightTotal (step (q, u)) ∂ν) - z ^ lightTotal q ≤
      13 * s / 8 - (s / 4) * z ^ lightTotal q := by
    rw [hnext]
    by_cases hq : lightTotal q = 0
    · have h2 : q.1 = 0 := by unfold lightTotal at hq; omega
      have h3 : q.2 = 0 := by unfold lightTotal at hq; omega
      simp [hq, alohaDepartureProb2, alohaDepartureProb3, h2, h3]
      linarith only [hφ, hs]
    · have hfac : 1 - (1 - 1 / z) * (alohaDepartureProb2 P q + alohaDepartureProb3 P q) ≤
          1 - s + s / z := by
        have hi : 1 / z ≤ 1 := (div_le_iff₀ hz₀).mpr (by simpa using hz₁)
        have hm := mul_le_mul_of_nonneg_left (light_service_floor P q hq) (sub_nonneg.mpr hi)
        change (1 - 1 / z) * s ≤ _ at hm
        calc
          _ ≤ 1 - (1 - 1 / z) * s := sub_le_sub_left hm 1
          _ = _ := by ring
      have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac hφ₀)
        (pow_nonneg hz₀.le (lightTotal q))
      have hc := mul_le_mul_of_nonneg_left hcontract (pow_nonneg hz₀.le (lightTotal q))
      nlinarith only [hb, hc, hs]
  have htail := stationary_geometric_tail_of_drift π.toMeasure ν step lightTotal hz₁
    (by positivity : 0 ≤ 13 * s / 8) (by positivity : 0 < s / 4) hstat hint hdrift k
  have hc : (13 * s / 8) / (s / 4) = (13 / 2 : ℝ) := by
    field_simp [hs.ne']
    ring
  simpa [lightTotal, hc] using htail

/-- The total stationary queue tail is O(εᵏ) with an explicit constant
when both Bernoulli arrival rates scale linearly in ε. -/
theorem aloha_small_load_total_tail (P : Params3) (π : PMF (ℕ × ℕ))
    (A2 A3 : PMF ℕ) (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ᵐ n ∂A2.toMeasure, n ≤ 1) (hA3 : ∀ᵐ n ∂A3.toMeasure, n ≤ 1)
    (hmean2 : (∫ n, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    {ε α₂ α₃ : ℝ} (hε : 0 < ε) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hscale2 : P.lam2 = ε * α₂) (hscale3 : P.lam3 = ε * α₃)
    (hsmall : 16 * (α₂ + α₃) * ε ≤ alohaLightServiceFloor P) (k : ℕ) :
    π.toMeasure.real {q | k ≤ q.1 + q.2} ≤
      (13 / 2 : ℝ) * (4 * (α₂ + α₃) * ε / alohaLightServiceFloor P) ^ k := by
  let s := alohaLightServiceFloor P
  let t := 4 * (α₂ + α₃) * ε
  let z := s / t
  have hs : 0 < s := service_floor_pos P
  have ht : 0 < t := by dsimp [t]; positivity
  have hz : 4 ≤ z := (le_div_iff₀ ht).mpr (by dsimp [t, s]; nlinarith only [hsmall])
  have hload : (P.lam2 + P.lam3) * z ≤ s / 4 := by
    rw [hscale2, hscale3]
    have he : (ε * α₂ + ε * α₃) * z = s / 4 := by
      dsimp only [z, t]
      field_simp <;> ring
    exact he.le
  have h := aloha_bernoulli_geometric_tail P π A2 A3 hinv hA2 hA3 hmean2 hmean3 hz hload k
  change _ ≤ (13 / 2 : ℝ) * (t / s) ^ k
  simpa only [z, div_pow, div_div_eq_mul_div, mul_div_assoc] using h

open Lean Elab Command in
run_cmd do
  for n in [``alohaLightServiceFloor, ``aloha_bernoulli_geometric_tail, ``aloha_small_load_total_tail] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
