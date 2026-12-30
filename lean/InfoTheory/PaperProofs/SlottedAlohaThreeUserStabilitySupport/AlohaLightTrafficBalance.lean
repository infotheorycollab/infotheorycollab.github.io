import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.QueueRateBalance
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The exact one-slot inflow to state (1,1), used by the light-traffic
expansion. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def arriveToOne (A : PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  if n ≤ 1 then A (1 - n) else 0

private theorem arriveToOne_ne_top (A : PMF ℕ) (n : ℕ) : arriveToOne A n ≠ ∞ := by
  unfold arriveToOne
  split_ifs
  · exact A.apply_ne_top _
  · exact ENNReal.zero_ne_top

private theorem arriveToOne_tsum (A : PMF ℕ) (n : ℕ) :
    (∑' a, A a * (if 1 = n + a then 1 else 0)) = arriveToOne A n := by
  by_cases hn : n ≤ 1
  · rw [tsum_eq_single (1 - n)]
    · have he : 1 = n + (1 - n) := by omega
      rw [ite_eq_left he, mul_one, arriveToOne, ite_eq_left hn]
    · intro a ha
      have he : 1 ≠ n + a := by omega
      simp [he]
  · have he (a : ℕ) : 1 ≠ n + a := by omega
    simp [he, arriveToOne, hn]

private theorem arrivePairToOne (A2 A3 : PMF ℕ) (n k : ℕ) :
    (A2.bind fun a2 => A3.bind fun a3 => PMF.pure (n + a2, k + a3)) (1, 1) =
      arriveToOne A2 n * arriveToOne A3 k := by
  simp only [PMF.bind_apply, PMF.pure_apply, Prod.mk.injEq]
  have ht (a2 : ℕ) :
      (∑' a3, A3 a3 * (if 1 = n + a2 ∧ 1 = k + a3 then 1 else 0)) =
        (if 1 = n + a2 then 1 else 0) * arriveToOne A3 k := by
    by_cases h : 1 = n + a2
    · simpa [h] using arriveToOne_tsum A3 k
    · simp [h]
  simp_rw [ht, ← mul_assoc]
  rw [ENNReal.tsum_mul_right, arriveToOne_tsum]

def alohaOneOneProbability (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) : ℝ :=
  (alohaSlotLaw P A2 A3 q (1, 1)).toReal

private theorem departure_weights_nonnegative (P : Params3) (q : ℕ × ℕ) :
    0 ≤ alohaDepartureProb2 P q ∧ 0 ≤ alohaDepartureProb3 P q ∧
      0 ≤ 1 - (alohaDepartureProb2 P q + alohaDepartureProb3 P q) := by
  have hr2 : P.r2 ≤ 1 := by
    calc
      _ ≤ P.q1 * 1 := mul_le_mul_of_nonneg_left P.hp2_lt.le P.q1_pos.le
      _ ≤ 1 := by simpa using P.q1_le_one
  have hr3 : P.r3 ≤ 1 := by
    calc
      _ ≤ P.q1 * 1 := mul_le_mul_of_nonneg_left P.hp3_lt.le P.q1_pos.le
      _ ≤ 1 := by simpa using P.q1_le_one
  by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
    simp [alohaDepartureProb2, alohaDepartureProb3, h2, h3, P.r2_pos.le,
      P.r3_pos.le, P.s2_pos.le, P.s3_pos.le, sub_nonneg, hr2, hr3, P.s2_add_s3_lt_one.le]

private theorem one_one_probability_formula (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) :
    let r2 := alohaDepartureProb2 P q
    let r3 := alohaDepartureProb3 P q
    alohaOneOneProbability P A2 A3 q =
      (1-r2-r3) * (arriveToOne A2 q.1).toReal * (arriveToOne A3 q.2).toReal +
      r2 * (arriveToOne A2 (q.1-1)).toReal * (arriveToOne A3 q.2).toReal +
      r3 * (arriveToOne A2 q.1).toReal * (arriveToOne A3 (q.2-1)).toReal := by
  let L := alohaDepartureLaw P q
  let w := fun d : Fin 3 => arriveToOne A2 (q.1 - if d = 1 then 1 else 0) *
    arriveToOne A3 (q.2 - if d = 2 then 1 else 0)
  have hraw : alohaSlotLaw P A2 A3 q (1, 1) = ∑ d, L d * w d := by
    unfold alohaSlotLaw
    rw [PMF.bind_apply, tsum_fintype]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    exact arrivePairToOne A2 A3 _ _
  have hfin (d : Fin 3) : L d * w d ≠ ∞ := ENNReal.mul_ne_top (L.apply_ne_top d)
    (ENNReal.mul_ne_top (arriveToOne_ne_top _ _) (arriveToOne_ne_top _ _))
  obtain ⟨h2,h3,h0⟩ := departure_weights_nonnegative P q
  have hL0 : (L 0).toReal = 1 - (alohaDepartureProb2 P q + alohaDepartureProb3 P q) :=
    ENNReal.toReal_ofReal h0
  have hL1 : (L 1).toReal = alohaDepartureProb2 P q := ENNReal.toReal_ofReal h2
  have hL2 : (L 2).toReal = alohaDepartureProb3 P q := ENNReal.toReal_ofReal h3
  unfold alohaOneOneProbability
  rw [hraw, ENNReal.toReal_sum (fun d _ => hfin d), Fin.sum_univ_three]
  simp only [ENNReal.toReal_mul, hL0, hL1, hL2, w]
  norm_num <;> ring

private theorem one_one_prob_bounds (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) :
    0 ≤ alohaOneOneProbability P A2 A3 q ∧ alohaOneOneProbability P A2 A3 q ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using (alohaSlotLaw P A2 A3 q).coe_le_one (1, 1))⟩

private theorem one_one_prob_integrable (P : Params3) (A2 A3 : PMF ℕ) (π : PMF (ℕ × ℕ)) :
    Integrable (alohaOneOneProbability P A2 A3) π.toMeasure := by
  apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
  exact ae_of_all _ fun q => by
    obtain ⟨h0,h1⟩ := one_one_prob_bounds P A2 A3 q
    simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1

/-- The target state's invariant mass is the stationary average of its
exact one-step arrival probability. -/
theorem aloha_stationary_one_one_inflow (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) :
    (π (1, 1)).toReal = ∫ q, alohaOneOneProbability P A2 A3 q ∂π.toMeasure := by
  have hI := one_one_prob_integrable P A2 A3 π
  have hstat : π.bind (alohaSlotLaw P A2 A3) = π := by
    have hslot : alohaAccessBitSlotLaw P A2 A3 = alohaSlotLaw P A2 A3 :=
      funext (aloha_access_bit_slot_eq P A2 A3)
    exact hslot ▸ hinv
  rw [PMF.integral_eq_tsum _ _ hI]
  calc
    _ = ((π.bind (alohaSlotLaw P A2 A3)) (1, 1)).toReal := by rw [hstat]
    _ = _ := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun q => ENNReal.mul_ne_top (π.apply_ne_top q)
        ((alohaSlotLaw P A2 A3 q).apply_ne_top _)]
      simp only [ENNReal.toReal_mul, alohaOneOneProbability, smul_eq_mul]

/-- For an arrival count supported on zero and one, the two masses are
exactly its Bernoulli mean and the complement of that mean. -/
theorem aloha_one_bit_arrival_masses (A : PMF ℕ) (hA : ∀ᵐ n ∂A.toMeasure, n ≤ 1)
    {lam : ℝ} (hm : (∫ n, (n : ℝ) ∂A.toMeasure) = lam) :
    (A 0).toReal = 1-lam ∧ (A 1).toReal = lam := by
  have hcast : (fun n : ℕ => (n : ℝ)) =ᵐ[A.toMeasure] ({1} : Set ℕ).indicator 1 := by
    filter_upwards [hA] with n hn
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with h | h <;> simp [h]
  have hm' : (A 1).toReal = lam := by
    rw [integral_congr_ae hcast, integral_indicator_one .of_discrete, measureReal_def,
      A.toMeasure_apply_singleton _ .of_discrete] at hm
    exact hm
  have hnull : A.toMeasure ({0} ∪ ({1} : Set ℕ))ᶜ = 0 := by
    apply ae_iff.mp
    filter_upwards [hA] with n hn
    have h : n = 0 ∨ n = 1 := by omega
    simpa using h.symm
  have htot := (prob_compl_eq_zero_iff
    (.of_discrete : MeasurableSet ({0} ∪ ({1} : Set ℕ)))).mp hnull
  have hr : A.toMeasure.real ({0} ∪ ({1} : Set ℕ)) = 1 := by
    rw [measureReal_def, htot, ENNReal.toReal_one]
  rw [measureReal_union (by simp) .of_discrete] at hr
  simp only [measureReal_def, A.toMeasure_apply_singleton _ .of_discrete] at hr
  exact ⟨by linarith only [hr, hm'], hm'⟩

/-- The four low-occupancy contributions to the stationary (1,1)
equation, with arrival probabilities at zero and one left explicit. -/
theorem aloha_light_one_one_low_slots (P : Params3) (A2 A3 : PMF ℕ)
    (h2 : (A2 1).toReal = P.lam2) (h3 : (A3 1).toReal = P.lam3)
    (h20 : (A2 0).toReal = 1 - P.lam2) (h30 : (A3 0).toReal = 1 - P.lam3) :
    alohaOneOneProbability P A2 A3 (0, 0) = P.lam2 * P.lam3 ∧
    alohaOneOneProbability P A2 A3 (1, 0) =
      (1-P.r2) * (1-P.lam2) * P.lam3 + P.r2 * P.lam2 * P.lam3 ∧
    alohaOneOneProbability P A2 A3 (0, 1) =
      (1-P.r3) * P.lam2 * (1-P.lam3) + P.r3 * P.lam2 * P.lam3 ∧
    alohaOneOneProbability P A2 A3 (1, 1) =
      (1-P.s2-P.s3) * (1-P.lam2) * (1-P.lam3) +
        P.s2 * P.lam2 * (1-P.lam3) + P.s3 * (1-P.lam2) * P.lam3 := by
  simp [one_one_probability_formula, arriveToOne, alohaDepartureProb2, alohaDepartureProb3,
    h2, h3, h20, h30]

/-- From total queue length two away from (1,1), the inflow to
(1,1) requires a successful departure and a new arrival in the idle queue. -/
theorem aloha_light_one_one_second_axis_slots (P : Params3) (A2 A3 : PMF ℕ)
    (h2 : (A2 1).toReal = P.lam2) (h3 : (A3 1).toReal = P.lam3)
    (h20 : (A2 0).toReal = 1 - P.lam2) (h30 : (A3 0).toReal = 1 - P.lam3) :
    alohaOneOneProbability P A2 A3 (2, 0) = P.r2 * (1-P.lam2) * P.lam3 ∧
    alohaOneOneProbability P A2 A3 (0, 2) = P.r3 * P.lam2 * (1-P.lam3) := by
  norm_num [one_one_probability_formula, arriveToOne, alohaDepartureProb2, alohaDepartureProb3,
    h2, h3, h20, h30]

/-- All states of total size at least three contribute to the (1,1)
balance by at most their stationary mass. -/
theorem aloha_light_one_one_high_remainder (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ) :
    let E := {q : ℕ × ℕ | 3 ≤ q.1 + q.2}
    0 ≤ (∫ q in E, alohaOneOneProbability P A2 A3 q ∂π.toMeasure) ∧
    (∫ q in E, alohaOneOneProbability P A2 A3 q ∂π.toMeasure) ≤ π.toMeasure.real E := by
  intro E
  refine ⟨integral_nonneg fun q => (one_one_prob_bounds P A2 A3 q).1, ?_⟩
  calc
    _ ≤ ∫ _q in E, (1 : ℝ) ∂π.toMeasure :=
      integral_mono (one_one_prob_integrable P A2 A3 π).integrableOn
        (integrable_const _) (fun q => (one_one_prob_bounds P A2 A3 q).2)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]

/-- The exact (1,1) inflow separates into six low-population atoms and
the residual inflow from total queue length at least three. -/
theorem aloha_stationary_one_one_finite_balance (P : Params3) (π : PMF (ℕ × ℕ))
    (A2 A3 : PMF ℕ) (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) :
    let K := alohaOneOneProbability P A2 A3
    (π (1, 1)).toReal =
      (π (0, 0)).toReal * K (0, 0) + (π (1, 0)).toReal * K (1, 0) +
      (π (0, 1)).toReal * K (0, 1) + (π (1, 1)).toReal * K (1, 1) +
      (π (2, 0)).toReal * K (2, 0) + (π (0, 2)).toReal * K (0, 2) +
      ∫ q in {q : ℕ × ℕ | 3 ≤ q.1 + q.2}, K q ∂π.toMeasure := by
  intro K
  let L := ((((({(0, 0)} ∪ {(1, 0)}) ∪ {(0, 1)}) ∪ {(1, 1)}) ∪ {(2, 0)}) ∪
    ({(0, 2)} : Set (ℕ × ℕ)))
  have he : Lᶜ = {q : ℕ × ℕ | 3 ≤ q.1 + q.2} := by
    ext ⟨n,k⟩
    simp [L]
    omega
  have hI := one_one_prob_integrable P A2 A3 π
  conv_lhs => rw [aloha_stationary_one_one_inflow P π A2 A3 hinv]
  rw [← integral_add_compl (s := L) .of_discrete hI, he]
  unfold L
  have hsplit {S T : Set (ℕ × ℕ)} (hd : Disjoint S T) :
      (∫ q in S ∪ T, K q ∂π.toMeasure) =
        (∫ q in S, K q ∂π.toMeasure) + ∫ q in T, K q ∂π.toMeasure :=
    setIntegral_union hd .of_discrete hI.integrableOn hI.integrableOn
  rw [hsplit (by simp), hsplit (by simp), hsplit (by simp),
    hsplit (by simp), hsplit (by simp)]
  simp [K, smul_eq_mul, π.toMeasure_apply_singleton _ .of_discrete]

/-- The contribution omitted by the four main (1,1) inflow terms is
controlled by the second and third total-queue tails with explicit coefficients. -/
theorem aloha_light_one_one_balance_remainder (P : Params3) (π : PMF (ℕ × ℕ))
    (A2 A3 : PMF ℕ) (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ᵐ n ∂A2.toMeasure, n ≤ 1) (hA3 : ∀ᵐ n ∂A3.toMeasure, n ≤ 1)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) :
    let K := alohaOneOneProbability P A2 A3
    let T := fun k => π.toMeasure.real {q : ℕ × ℕ | k ≤ q.1 + q.2}
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ (P.lam2 + P.lam3) * T 2 + T 3 ∧
      (π (1, 1)).toReal =
        (π (0, 0)).toReal * K (0, 0) + (π (1, 0)).toReal * K (1, 0) +
        (π (0, 1)).toReal * K (0, 1) + (π (1, 1)).toReal * K (1, 1) + R := by
  intro K T
  let E := {q : ℕ × ℕ | 3 ≤ q.1 + q.2}
  let R := (π (2, 0)).toReal * K (2, 0) + (π (0, 2)).toReal * K (0, 2) +
    ∫ q in E, K q ∂π.toMeasure
  obtain ⟨h20,h2⟩ := aloha_one_bit_arrival_masses A2 hA2 hm2
  obtain ⟨h30,h3⟩ := aloha_one_bit_arrival_masses A3 hA3 hm3
  obtain ⟨hs20,hs02⟩ := aloha_light_one_one_second_axis_slots P A2 A3 h2 h3 h20 h30
  obtain ⟨hE0,hE⟩ := aloha_light_one_one_high_remainder P π A2 A3
  have hr2 : P.r2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left P.hp2_lt.le P.q1_pos.le
    unfold Params3.r2
    exact h.trans (by simpa using P.q1_le_one)
  have hr3 : P.r3 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left P.hp3_lt.le P.q1_pos.le
    unfold Params3.r3
    exact h.trans (by simpa using P.q1_le_one)
  have h20' : 0 ≤ 1 - P.lam2 := h20 ▸ ENNReal.toReal_nonneg
  have h30' : 0 ≤ 1 - P.lam3 := h30 ▸ ENNReal.toReal_nonneg
  have hK20 : K (2, 0) ≤ P.lam3 := by
    rw [show K (2, 0) = _ from hs20]
    calc
      _ ≤ (1 * 1) * P.lam3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hr2 (sub_le_self _ P.hlam2_pos.le) h20' zero_le_one) P.hlam3_pos.le
      _ = _ := by ring
  have hK02 : K (0, 2) ≤ P.lam2 := by
    rw [show K (0, 2) = _ from hs02]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul hr3 (sub_le_self _ P.hlam3_pos.le) h30' zero_le_one) P.hlam2_pos.le
    convert h using 1 <;> ring
  have hT (q : ℕ × ℕ) (hq : 2 ≤ q.1 + q.2) : (π q).toReal ≤ T 2 := by
    have hs : ({q} : Set (ℕ × ℕ)) ⊆ {r | 2 ≤ r.1 + r.2} := by
      intro r hr
      simpa [mem_singleton_iff.mp hr] using hq
    simpa [T, measureReal_def, π.toMeasure_apply_singleton _ .of_discrete] using
      (measureReal_mono (μ := π.toMeasure) hs)
  have hr20 := mul_le_mul (hT (2,0) (by decide)) hK20
    (one_one_prob_bounds P A2 A3 (2,0)).1 (show 0 ≤ T 2 from measureReal_nonneg)
  have hr02 := mul_le_mul (hT (0,2) (by decide)) hK02
    (one_one_prob_bounds P A2 A3 (0,2)).1 (show 0 ≤ T 2 from measureReal_nonneg)
  have hE' : ∫ q in E, K q ∂π.toMeasure ≤ T 3 := hE
  refine ⟨R, add_nonneg (add_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (one_one_prob_bounds P A2 A3 (2,0)).1)
    (mul_nonneg ENNReal.toReal_nonneg (one_one_prob_bounds P A2 A3 (0,2)).1)) hE0, ?_, ?_⟩
  · dsimp only [R]
    nlinarith only [hr20, hr02, hE']
  · have h := aloha_stationary_one_one_finite_balance P π A2 A3 hinv
    change _ = _ + R
    dsimp only [R, K, E]
    linear_combination h

/-- The two exact busy probabilities differ from their single-user
leading terms by the joint-busy mass times the other access probability. -/
theorem aloha_light_busy_rate_identities (P : Params3) (π : PMF (ℕ × ℕ))
    (A2 A3 : PMF ℕ) (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) :
    π.toMeasure.real alohaQuadrant10 + π.toMeasure.real alohaQuadrant11 =
      P.lam2 / P.r2 + P.p3 * π.toMeasure.real alohaQuadrant11 ∧
    π.toMeasure.real alohaQuadrant01 + π.toMeasure.real alohaQuadrant11 =
      P.lam3 / P.r3 + P.p2 * π.toMeasure.real alohaQuadrant11 := by
  obtain ⟨ha, hb⟩ := aloha_stationary_quadrant_rate_balance P π A2 A3 hinv h2 h3 hm2 hm3
  constructor
  · unfold Params3.a2 Params3.r2 at *
    field_simp [P.q1_pos.ne', P.hp2_pos.ne']
    field_simp [P.q1_pos.ne'] at ha
    nlinarith only [ha]
  · unfold Params3.a3 Params3.r3 at *
    field_simp [P.q1_pos.ne', P.hp3_pos.ne']
    field_simp [P.q1_pos.ne'] at hb
    nlinarith only [hb]

/-- Subtracting the leading product of the two busy probabilities gives
the stated light-traffic covariance coefficient. -/
theorem aloha_light_covariance_coefficient (P : Params3) :
    (P.r2 + P.r3 - P.r2 * P.r3) / (P.r2 * P.r3 * (P.s2 + P.s3)) -
      1 / (P.r2 * P.r3) =
      (1 + P.p1) / (P.q1 ^ 2 * (P.p2 + P.p3 - 2 * P.p2 * P.p3)) := by
  let δ := P.p2 + P.p3 - 2 * P.p2 * P.p3
  have hδ : 0 < δ := by
    dsimp only [δ]
    nlinarith only [mul_pos P.hp2_pos (sub_pos.mpr P.hp3_lt),
      mul_pos P.hp3_pos (sub_pos.mpr P.hp2_lt)]
  have hs : 0 < P.s2 + P.s3 := add_pos P.s2_pos P.s3_pos
  have hfact : P.s2 + P.s3 = P.q1 * δ := by dsimp [δ, Params3.s2, Params3.s3]; ring
  have hnum : P.r2 + P.r3 - P.r2 * P.r3 - (P.s2 + P.s3) =
      P.q1 * P.p2 * P.p3 * (1 + P.p1) := by
    unfold Params3.r2 Params3.r3 Params3.s2 Params3.s3 Params3.q1
    ring
  change _ = (1+P.p1) / (P.q1^2*δ)
  calc
    _ = (P.r2+P.r3-P.r2*P.r3-(P.s2+P.s3)) / (P.r2*P.r3*(P.s2+P.s3)) := by
      field_simp [P.r2_pos.ne', P.r3_pos.ne', hs.ne']
    _ = _ := by
      rw [hnum,hfact]
      unfold Params3.r2 Params3.r3
      field_simp [P.q1_pos.ne', P.hp2_pos.ne', P.hp3_pos.ne', hδ.ne']

open Lean Elab Command in
run_cmd do
  for n in [``alohaOneOneProbability, ``aloha_stationary_one_one_inflow,
      ``aloha_one_bit_arrival_masses, ``aloha_light_one_one_low_slots,
      ``aloha_light_one_one_second_axis_slots, ``aloha_light_one_one_high_remainder,
      ``aloha_stationary_one_one_finite_balance, ``aloha_light_one_one_balance_remainder,
      ``aloha_light_busy_rate_identities,
      ``aloha_light_covariance_coefficient] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
