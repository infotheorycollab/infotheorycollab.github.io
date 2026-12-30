import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInteriorLeadingDrift
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.WeightedCubicStationarity
import Lean.Util.CollectAxioms

/-! In the actual independent-access ALOHA model, the one-slot
increments are bounded by arrivals plus one possible departure. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Independent input to one actual slot: access bits and the two arrivals. -/
abbrev AlohaSlotNoise := (Bool × Bool × Bool) × (ℕ × ℕ)

/-- The product law of the access bits and arrivals. -/
def alohaSlotNoiseMeasure (P : Params3) (A2 A3 : PMF ℕ) : Measure AlohaSlotNoise :=
  (alohaAccessBitsLaw P).toMeasure.prod (A2.toMeasure.prod A3.toMeasure)

instance (P : Params3) (A2 A3 : PMF ℕ) : IsProbabilityMeasure (alohaSlotNoiseMeasure P A2 A3) :=
  inferInstanceAs
    (IsProbabilityMeasure ((alohaAccessBitsLaw P).toMeasure.prod (A2.toMeasure.prod A3.toMeasure)))

/-- Actual queue update from a queue state and the associated slot noise. -/
def alohaSlotUpdate (z : (ℕ × ℕ) × AlohaSlotNoise) : ℕ × ℕ :=
  alohaNextQueues ((z.1,z.2.1),z.2.2)

/-- Pushing the product of the incumbent law and slot noise forward
is the actual one-step Markov update. -/
theorem aloha_slot_update_map (P : Params3) (p : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ) :
    (p.toMeasure.prod (alohaSlotNoiseMeasure P A2 A3)).map alohaSlotUpdate =
      (p.bind (alohaAccessBitSlotLaw P A2 A3)).toMeasure := by
  have ha := measurePreserving_prodAssoc p.toMeasure (alohaAccessBitsLaw P).toMeasure
    (A2.toMeasure.prod A3.toMeasure)
  have hmap : (alohaMomentMeasure P p A2 A3).map MeasurableEquiv.prodAssoc =
      p.toMeasure.prod (alohaSlotNoiseMeasure P A2 A3) := ha.map_eq
  rw [← hmap, Measure.map_map Measurable.of_discrete MeasurableEquiv.prodAssoc.measurable]
  exact aloha_slot_measure_map P p A2 A3

private theorem departure_probability (P : Params3) (q : ℕ × ℕ) (d : Fin 3) :
    (∫ b, alohaDepartureIndicator d (q, b) ∂(alohaAccessBitsLaw P).toMeasure) =
      (alohaDepartureLaw P q d).toReal := by
  let f := alohaDepartureFromBits q
  have hf : Measurable f := Measurable.of_discrete
  have hm : MeasurableSet ({d} : Set (Fin 3)) := measurableSet_singleton _
  have heq : (fun b => alohaDepartureIndicator d (q,b)) = (f ⁻¹' {d}).indicator 1 := by
    funext b
    by_cases h : f b = d <;> simp [f] at h <;> simp [alohaDepartureIndicator,f,h]
  rw [heq, integral_indicator_one (hm.preimage hf), measureReal_def, ← Measure.map_apply hf hm,
    PMF.toMeasure_map _ _ hf, aloha_access_bits_departure_map, PMF.toMeasure_apply_singleton _ _ hm]

private theorem departure_rates (P : Params3) (q : ℕ × ℕ) :
    (∫ b, alohaDepartureIndicator 1 (q, b) ∂(alohaAccessBitsLaw P).toMeasure) = alohaDepartureProb2 P q ∧
    (∫ b, alohaDepartureIndicator 2 (q, b) ∂(alohaAccessBitsLaw P).toMeasure) = alohaDepartureProb3 P q := by
  have h2 : 0 ≤ alohaDepartureProb2 P q := by
    unfold alohaDepartureProb2
    split_ifs <;> first | exact le_rfl | exact P.r2_pos.le | exact P.s2_pos.le
  have h3 : 0 ≤ alohaDepartureProb3 P q := by
    unfold alohaDepartureProb3
    split_ifs <;> first | exact le_rfl | exact P.r3_pos.le | exact P.s3_pos.le
  constructor
  · rw [departure_probability]
    exact ENNReal.toReal_ofReal h2
  · rw [departure_probability]
    exact ENNReal.toReal_ofReal h3

private theorem aloha_mean_increment (P : Params3) (A2 A3 : PMF ℕ)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (q : ℕ × ℕ) :
    let ν := (alohaAccessBitsLaw P).toMeasure.prod (A2.toMeasure.prod A3.toMeasure)
    let X := fun z : AlohaSlotNoise => (z.2.1 : ℝ) - alohaDepartureIndicator 1 (q,z.1)
    let Y := fun z : AlohaSlotNoise => (z.2.2 : ℝ) - alohaDepartureIndicator 2 (q,z.1)
    Integrable X ν ∧ Integrable Y ν ∧
      (∫ z, X z ∂ν) = P.lam2 - alohaDepartureProb2 P q ∧
      (∫ z, Y z ∂ν) = P.lam3 - alohaDepartureProb3 P q := by
  dsimp only
  let ν := (alohaAccessBitsLaw P).toMeasure.prod (A2.toMeasure.prod A3.toMeasure)
  have hA (A : PMF ℕ) (h : Integrable (fun n : ℕ => (n : ℝ)^3) A.toMeasure) :
      Integrable (fun n : ℕ => (n : ℝ)) A.toMeasure := by
    apply h.mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)
  have hprod2 : MeasurePreserving Prod.fst (A2.toMeasure.prod A3.toMeasure) A2.toMeasure := measurePreserving_fst
  have hprod3 : MeasurePreserving Prod.snd (A2.toMeasure.prod A3.toMeasure) A3.toMeasure := measurePreserving_snd
  have hp : MeasurePreserving Prod.snd ν (A2.toMeasure.prod A3.toMeasure) := measurePreserving_snd
  have h2 : Integrable (fun z : AlohaSlotNoise => (z.2.1 : ℝ)) ν :=
    (hprod2.comp hp).integrable_comp_of_integrable (hA A2 hA2)
  have h3 : Integrable (fun z : AlohaSlotNoise => (z.2.2 : ℝ)) ν :=
    (hprod3.comp hp).integrable_comp_of_integrable (hA A3 hA3)
  have hd (d : Fin 3) : Integrable (fun z : AlohaSlotNoise => alohaDepartureIndicator d (q,z.1)) ν := by
    apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun z => by unfold alohaDepartureIndicator; split_ifs <;> norm_num
  have hr := departure_rates P q
  refine ⟨h2.sub (hd 1), h3.sub (hd 2), ?_, ?_⟩
  · rw [integral_sub h2 (hd 1)]
    unfold ν
    rw [integral_fun_snd (fun a : ℕ × ℕ => (a.1 : ℝ)), probReal_univ, one_smul,
      integral_fun_fst (fun n : ℕ => (n : ℝ)), probReal_univ, one_smul,
      integral_fun_fst (fun b => alohaDepartureIndicator 1 (q,b)), probReal_univ, one_smul, hmean2, hr.1]
  · rw [integral_sub h3 (hd 2)]
    unfold ν
    rw [integral_fun_snd (fun a : ℕ × ℕ => (a.2 : ℝ)), probReal_univ, one_smul,
      integral_fun_snd (fun n : ℕ => (n : ℝ)), probReal_univ, one_smul,
      integral_fun_fst (fun b => alohaDepartureIndicator 2 (q,b)), probReal_univ, one_smul, hmean3, hr.2]

private theorem interior_envelope_integrable (P : Params3) (A2 A3 : PMF ℕ)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure) (k : ℝ) (hk : 0 ≤ k) :
    Integrable (fun z : AlohaSlotNoise => (k*((z.2.1 : ℝ)+z.2.2+1))^3)
      ((alohaAccessBitsLaw P).toMeasure.prod (A2.toMeasure.prod A3.toMeasure)) := by
  let μ := A2.toMeasure.prod A3.toMeasure
  let ν := (alohaAccessBitsLaw P).toMeasure.prod μ
  have hprod2 : MeasurePreserving Prod.fst μ A2.toMeasure := measurePreserving_fst
  have hprod3 : MeasurePreserving Prod.snd μ A3.toMeasure := measurePreserving_snd
  have hp : MeasurePreserving Prod.snd ν μ := measurePreserving_snd
  have h2 : Integrable (fun z : AlohaSlotNoise => (z.2.1 : ℝ)^3) ν :=
    (hprod2.comp hp).integrable_comp_of_integrable hA2
  have h3 : Integrable (fun z : AlohaSlotNoise => (z.2.2 : ℝ)^3) ν :=
    (hprod3.comp hp).integrable_comp_of_integrable hA3
  have hdom := ((h2.add h3).add (integrable_const (1 : ℝ))).const_mul (27*k^3)
  apply hdom.mono' Measurable.of_discrete.aestronglyMeasurable
  apply ae_of_all
  intro z
  let a : ℝ := z.2.1
  let b : ℝ := z.2.2
  let m := max a (max b 1)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have ham : a ≤ m := le_max_left _ _
  have hbm : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h1m : 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hsum : a+b+1 ≤ 3*m := by linarith only [ham,hbm,h1m]
  have hm : m^3 ≤ a^3+b^3+1 := by
    dsimp only [m]
    rcases le_total a (max b 1) with h | h
    · rw [max_eq_right h]
      rcases le_total b 1 with h' | h'
      · rw [max_eq_right h']; nlinarith only [pow_nonneg ha 3, pow_nonneg hb 3]
      · rw [max_eq_left h']; nlinarith only [pow_nonneg ha 3]
    · rw [max_eq_left h]; nlinarith only [pow_nonneg hb 3]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change (k*(a+b+1))^3 ≤ (27*k^3)*(a^3+b^3+1)
  calc
    _ ≤ (k*(3*m))^3 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsum hk) _
    _ = (27*k^3)*m^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- The first strict stability branch has cubic Foster drift under the
actual slot law, also before stationarity. -/
theorem aloha_branch_one_slot_drift (P : Params3) (A2 A3 : PMF ℕ)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) (hB : P.Branch1) :
    ∃ V : ℕ × ℕ → ℕ, ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧
      (∀ q, q.1^2+q.2^2 ≤ V q) ∧
      ∀ q, Integrable (fun z => (V (alohaSlotUpdate (q,z)) : ℝ)) (alohaSlotNoiseMeasure P A2 A3) ∧
        (∫ z, (V (alohaSlotUpdate (q,z)) : ℝ) ∂alohaSlotNoiseMeasure P A2 A3) - (V q : ℝ) ≤
          C-ε*((q.1 : ℝ)^2+(q.2 : ℝ)^2) := by
  obtain ⟨u,v,c,hu,hv,ε,hε,hL⟩ := aloha_branch_one_leading_drift P hB
  let ν := alohaSlotNoiseMeasure P A2 A3
  let step := alohaSlotUpdate
  let H := fun z : AlohaSlotNoise => ((u : ℝ)+v)*((z.2.1 : ℝ)+z.2.2+1)
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu.ne'
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv.ne'
  have hk : 1 ≤ (u : ℝ)+v := by linarith only [hu',hv']
  have hH (z : AlohaSlotNoise) : 1 ≤ H z := by
    have h : 1 ≤ (z.2.1 : ℝ)+z.2.2+1 := by
      linarith only [Nat.cast_nonneg (α := ℝ) z.2.1, Nat.cast_nonneg (α := ℝ) z.2.2]
    exact one_le_mul_of_one_le_of_one_le hk h
  have hX (q : ℕ × ℕ) (z : AlohaSlotNoise) :
      (step (q,z)).1 - (q.1 : ℝ) = (z.2.1 : ℝ)-alohaDepartureIndicator 1 (q,z.1) := by
    dsimp only [step, alohaSlotUpdate]
    rw [(aloha_next_queues_real ((q,z.1),z.2)).1]
    ring
  have hY (q : ℕ × ℕ) (z : AlohaSlotNoise) :
      (step (q,z)).2 - (q.2 : ℝ) = (z.2.2 : ℝ)-alohaDepartureIndicator 2 (q,z.1) := by
    dsimp only [step, alohaSlotUpdate]
    rw [(aloha_next_queues_real ((q,z.1),z.2)).2]
    ring
  suffices h : ∃ C : ℝ, 0 ≤ C ∧
      let V := fun q : ℕ × ℕ => (v*q.1+u*q.2)^3+c*q.1^3
      let W := fun q : ℕ × ℕ => q.1^2+q.2^2
      (∀ q, W q ≤ V q) ∧
      ∀ q, Integrable (fun z => (V (step (q,z)) : ℝ)) ν ∧
        (∫ z, (V (step (q,z)) : ℝ) ∂ν) - (V q : ℝ) ≤ C-ε*(W q : ℝ) by
    obtain ⟨C,hC,hWV,hstep⟩ := h
    exact ⟨_,C,ε,hC,hε,hWV,fun q => by simpa only [Nat.cast_add, Nat.cast_pow] using hstep q⟩
  refine weighted_cubic_slot_drift ν step u v c hu hv H hH
    (interior_envelope_integrable P A2 A3 hA2 hA3 _ (by positivity)) ?_ hε ?_
  · intro q z
    rw [hX, hY]
    let E : ℝ := (z.2.1 : ℝ)+z.2.2+1
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hb (a : ℝ) (ha : 0 ≤ a) (haE : a+1 ≤ E) (d : Fin 3) :
        |a-alohaDepartureIndicator d (q,z.1)| ≤ E := by
      apply abs_le.mpr
      unfold alohaDepartureIndicator
      split_ifs <;> constructor <;> linarith only [ha,haE]
    have hx := hb z.2.1 (Nat.cast_nonneg _) (by dsimp [E]; linarith only [Nat.cast_nonneg (α := ℝ) z.2.2]) 1
    have hy := hb z.2.2 (Nat.cast_nonneg _) (by dsimp [E]; linarith only [Nat.cast_nonneg (α := ℝ) z.2.1]) 2
    constructor
    · exact hx.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hE)
    · calc
        _ ≤ |(v : ℝ)*((z.2.1 : ℝ)-alohaDepartureIndicator 1 (q,z.1))| +
            |(u : ℝ)*((z.2.2 : ℝ)-alohaDepartureIndicator 2 (q,z.1))| := abs_add_le _ _
        _ ≤ (v : ℝ)*E+(u : ℝ)*E := by
          simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg u : 0 ≤ (u : ℝ)),
            abs_of_nonneg (Nat.cast_nonneg v : 0 ≤ (v : ℝ))]
          exact add_le_add (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))
        _ = H z := by dsimp [H,E]; ring
  · intro q
    simp only [hX, hY]
    obtain ⟨h2,h3,hm2,hm3⟩ := aloha_mean_increment P A2 A3 hA2 hA3 hmean2 hmean3 q
    have hsum := integral_add (h2.const_mul (v : ℝ)) (h3.const_mul (u : ℝ))
    dsimp only [ν, alohaSlotNoiseMeasure]
    rw [hsum, integral_const_mul, integral_const_mul, hm2, hm3]
    exact hL q

/-- Finite third arrival moments imply finite stationary second moments
throughout the first strict two-queue stability branch. -/
theorem aloha_branch_one_stationary_squares (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) (hB : P.Branch1) :
    Integrable (fun q : ℕ × ℕ => (q.1 : ℝ)^2) π.toMeasure ∧
    Integrable (fun q : ℕ × ℕ => (q.2 : ℝ)^2) π.toMeasure := by
  obtain ⟨V,C,ε,hC,hε,hWV,hstep⟩ :=
    aloha_branch_one_slot_drift P A2 A3 hA2 hA3 hmean2 hmean3 hB
  let W := fun q : ℕ × ℕ => q.1^2+q.2^2
  have hstat : (π.toMeasure.prod (alohaSlotNoiseMeasure P A2 A3)).map alohaSlotUpdate =
      π.toMeasure := by rw [aloha_slot_update_map, hinv]
  have h := stationary_integrable_of_drift π.toMeasure (alohaSlotNoiseMeasure P A2 A3)
    alohaSlotUpdate V W hWV hC hε hstat (fun q => (hstep q).1)
      (fun q => by simpa only [W, Nat.cast_add, Nat.cast_pow] using (hstep q).2)
  constructor <;> apply h.mono' Measurable.of_discrete.aestronglyMeasurable
  · exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [W, Nat.cast_add, Nat.cast_pow]
      linarith only [sq_nonneg (q.2 : ℝ)]
  · exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [W, Nat.cast_add, Nat.cast_pow]
      linarith only [sq_nonneg (q.1 : ℝ)]

open Lean Elab Command in
run_cmd do
  for n in [``alohaSlotNoiseMeasure, ``alohaSlotUpdate, ``aloha_slot_update_map,
      ``aloha_branch_one_slot_drift, ``aloha_branch_one_stationary_squares] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
