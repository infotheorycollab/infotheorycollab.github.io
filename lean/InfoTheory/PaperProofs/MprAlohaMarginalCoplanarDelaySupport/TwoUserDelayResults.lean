import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TwoUserDelayStationary
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TwoUserDelayExistence
import Lean.Util.CollectAxioms

/-! Delay identities for the actual stationary MPR queue. -/

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay.TwoUserParams

noncomputable section

variable (P : TwoUserParams)

/-- Naware–Mergen–Tong (2005), Lemma 1 and Section VIII-A, in the symmetric Bernoulli case.
    The two strict inequalities are for the saturated queue and the other queue in the
    dominant system, where `μ / 2` is the service rate when both queues are active. -/
structure NawareStabilityInput where
  invariant : ∀ Q : TwoUserParams,
    Q.lam < muTwoUser Q.q1 Q.q2 Q.p / 2 →
    Q.lam < Q.p * Q.q1 - (Q.p * Q.q1 - muTwoUser Q.q1 Q.q2 Q.p / 2) *
      (Q.lam / (muTwoUser Q.q1 Q.q2 Q.p / 2)) →
    ∃ π : PMF (ℕ × ℕ), π.bind Q.slotLaw = π

/-- Every printed stable symmetric parameter tuple satisfies the strict cited region. -/
theorem stationary_law_exists (input : NawareStabilityInput) :
    ∃ π : PMF (ℕ × ℕ), π.bind P.slotLaw = π := by
  let r := muTwoUser P.q1 P.q2 P.p / 2
  have hlam : P.lam < r := P.lam_lt_half_mu
  have hr : 0 < r := P.lam_pos.trans hlam
  have hdiff : 0 ≤ P.p * P.q1 - r := sub_nonneg.mpr P.half_mu_le_pq1
  have hrank := mul_le_mul_of_nonneg_left ((div_le_one₀ hr).mpr hlam.le) hdiff
  apply input.invariant P hlam
  change P.lam < P.p * P.q1 - (P.p * P.q1 - r) * (P.lam / r)
  linarith only [hlam, hrank]

/-- Theorem 6(1), with moments and quadrant probability of the actual queue law. -/
theorem stationary_delay_master (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π) :
    (∀ k : ℕ, 1 ≤ k → Integrable (fun x => (fnS x) ^ k) π.toMeasure) ∧
    P.p * P.q1 * (∫ x, fnB x ∂π.toMeasure) =
      P.lam * (2 - P.lam) - P.p ^ 2 * P.q12 * (∫ x, fn11 x ∂π.toMeasure) ∧
    (muTwoUser P.q1 P.q2 P.p - 2 * P.lam) * (∫ x, fnS x ∂π.toMeasure) =
      2 * P.lam - 3 * P.lam ^ 2 +
      (1 - 2 * P.p + 2 * P.p * (P.q2 / P.q1)) * P.lam * (2 - P.lam) +
      2 * P.p ^ 3 * (1 - P.q2 / P.q1) * P.q12 * (∫ x, fn11 x ∂π.toMeasure) :=
  P.theorem6_part1 (P.stationaryChain π) rfl (P.stationaryFosterInput π hπ)

/-- The capture law has the same marginals, arrival rate, and access as `P`. -/
def captureParams (hq2 : P.q2 ≤ 1 / 2) : TwoUserParams :=
  { P with
    q12 := 0
    q12_nonneg := le_rfl
    q12_ge := by linarith only [hq2]
    q12_le := P.q2_pos.le }

/-- Mean delay in a stationary symmetric system, in slots. -/
def stationaryDelay (π : PMF (ℕ × ℕ)) : ℝ :=
  (∫ x, fnS x ∂π.toMeasure) / (2 * P.lam)

/-- Theorem 6(2), the exact capture delay throughout the printed capture domain. -/
theorem stationary_capture_delay (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π)
    (hcap : P.q12 = 0) : P.stationaryDelay π = delayCapture P.q1 P.q2 P.p P.lam := by
  have h := (P.stationary_delay_master π hπ).2.2
  simp only [hcap, mul_zero, zero_mul, add_zero] at h
  unfold stationaryDelay delayCapture
  rw [← h]
  field_simp [P.lam_pos.ne', P.mu_sub_two_lam_pos.ne']

/-- The persistent capture formula holds at every stable capture tuple. -/
theorem stationary_capture_persistent_formula (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π)
    (hcap : P.q12 = 0) (hp : P.p = 1) :
    P.stationaryDelay π =
      (P.q2 * (2 - P.lam) - P.q1 * P.lam) / (2 * P.q1 * (P.q2 - P.lam)) := by
  have hlam := P.lam_lt_half_mu
  rw [hp] at hlam
  have hμ : muTwoUser P.q1 P.q2 1 / 2 = P.q2 := by unfold muTwoUser; ring
  rw [hμ] at hlam
  rw [P.stationary_capture_delay π hπ hcap, hp, delayCapture_one P.q1_pos P.lam_pos hlam]

/-- Persistent access is stable whenever a common access is stable in the upper regime. -/
def persistentParams (hlow : P.q1 / 2 ≤ P.q2) : TwoUserParams :=
  { P with
    p := 1
    p_pos := by norm_num
    p_le_one := le_rfl
    lam_lt_half_mu := by
      have hgap : 0 ≤ (1 - P.p) * ((1 - P.p) * P.q2 + P.p * (2 * P.q2 - P.q1)) :=
        mul_nonneg (sub_nonneg.mpr P.p_le_one) <|
          add_nonneg (mul_nonneg (sub_nonneg.mpr P.p_le_one) P.q2_pos.le)
            (mul_nonneg P.p_pos.le (by linarith only [hlow]))
      calc
        P.lam < muTwoUser P.q1 P.q2 P.p / 2 := P.lam_lt_half_mu
        _ ≤ P.q2 := by unfold muTwoUser; nlinarith only [hgap]
        _ = muTwoUser P.q1 P.q2 1 / 2 := by unfold muTwoUser; ring }

/-- In the upper capture regime the persistent queue has a stationary law and minimizes
    the delay among all stable common access probabilities. -/
theorem stationary_capture_minimum (input : NawareStabilityInput)
    (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π)
    (hcap : P.q12 = 0) (hlow : P.q1 / 2 ≤ P.q2) :
    let Q := P.persistentParams hlow
    ∃ π₁ : PMF (ℕ × ℕ), π₁.bind Q.slotLaw = π₁ ∧
      Q.stationaryDelay π₁ ≤ P.stationaryDelay π ∧
      (P.p < 1 → Q.stationaryDelay π₁ < P.stationaryDelay π) := by
  let Q := P.persistentParams hlow
  obtain ⟨π₁, hπ₁⟩ := Q.stationary_law_exists input
  have hQcap : Q.q12 = 0 := hcap
  have hstrict (hp : P.p < 1) : Q.stationaryDelay π₁ < P.stationaryDelay π := by
    have hhalf : P.q2 ≤ 1 / 2 := by linarith only [P.q12_ge, hcap]
    rw [Q.stationary_capture_delay π₁ hπ₁ hQcap, P.stationary_capture_delay π hπ hcap]
    exact (theorem6_part2_capture_optimal P.q2_pos P.q2_le_q1 P.q1_le_one hlow hhalf
      P.p_pos hp P.lam_pos P.lam_lt_half_mu).2
  refine ⟨π₁, hπ₁, ?_, hstrict⟩
  rcases P.p_le_one.lt_or_eq with hp | hp
  · exact (hstrict hp).le
  · rw [Q.stationary_capture_delay π₁ hπ₁ hQcap, P.stationary_capture_delay π hπ hcap]
    change delayCapture P.q1 P.q2 1 P.lam ≤ delayCapture P.q1 P.q2 P.p P.lam
    rw [hp]

/-- The persistent capture comparison with invariant-law existence proved by drift. -/
theorem stationary_capture_minimum_of_drift
    (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π)
    (hcap : P.q12 = 0) (hlow : P.q1 / 2 ≤ P.q2) :
    let Q := P.persistentParams hlow
    ∃ π₁ : PMF (ℕ × ℕ), π₁.bind Q.slotLaw = π₁ ∧
      Q.stationaryDelay π₁ ≤ P.stationaryDelay π ∧
      (P.p < 1 → Q.stationaryDelay π₁ < P.stationaryDelay π) :=
  P.stationary_capture_minimum ⟨fun Q _ _ => Q.stationary_law_exists_of_drift⟩ π hπ hcap hlow

/-- Theorem 6(3), comparing actual stationary laws with the same reception marginals. -/
theorem stationary_delay_gap (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π)
    (hq2 : P.q2 ≤ 1 / 2) (hlt : P.q2 < P.q1) (hpos : 0 < P.q12)
    (πcap : PMF (ℕ × ℕ)) (hπcap : πcap.bind (P.captureParams hq2).slotLaw = πcap) :
    let gap := P.stationaryDelay π - (P.captureParams hq2).stationaryDelay πcap
    gap = P.p ^ 3 * (P.q1 - P.q2) * P.q12 * (∫ x, fn11 x ∂π.toMeasure) /
        (P.q1 * P.lam * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) ∧
    P.p ^ 3 * (P.q1 - P.q2) * P.q12 * P.lam /
      (P.q1 * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) ≤ gap ∧
    0 < P.p ^ 3 * (P.q1 - P.q2) * P.q12 * P.lam /
      (P.q1 * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) := by
  dsimp only
  rw [(P.captureParams hq2).stationary_capture_delay πcap hπcap rfl]
  exact P.theorem6_part3_mpr_exceeds_capture (P.stationaryChain π) rfl
    (P.stationaryFosterInput π hπ) hlt hpos

/-- The exact-arithmetic certificates need only test a finite box and two constants. -/
theorem stationary_delay_certificate (π : PMF (ℕ × ℕ)) (hπ : π.bind P.slotLaw = π)
    (a : ℝ) (M : ℕ) (h : ℕ × ℕ → ℝ) (hsupp : ∀ i j, M < max i j → h (i, j) = 0) :
    let V := fun x => P.V0 a x + h x
    let drift := fun x => P.twoUserP V x - V x + fnS x
    (∀ U : ℝ, (∀ x : ℕ × ℕ, max x.1 x.2 ≤ M + 1 → drift x ≤ U) →
      P.K_int a ≤ U → P.K_ax a ≤ U → P.stationaryDelay π ≤ U / (2 * P.lam)) ∧
    (∀ L : ℝ, (∀ x : ℕ × ℕ, max x.1 x.2 ≤ M + 1 → L ≤ drift x) →
      L ≤ P.K_int a → L ≤ P.K_ax a → L / (2 * P.lam) ≤ P.stationaryDelay π) := by
  dsimp only
  have hh₀ (x : ℕ × ℕ) : |h x| ≤ ∑ i ∈ (Finset.range (M + 1)).product (Finset.range (M + 1)), |h i| := by
    by_cases hx : max x.1 x.2 ≤ M
    · have hx' := max_le_iff.mp hx
      exact Finset.single_le_sum (fun i _ => abs_nonneg (h i))
        (by simp [hx'.1, hx'.2])
    · rw [hsupp _ _ (lt_of_not_ge hx), abs_zero]
      exact Finset.sum_nonneg fun i _ => abs_nonneg (h i)
  have hh : Integrable h π.toMeasure :=
    (integrable_const _).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hh₀ x)
  have hm := (P.stationary_delay_master π hπ).1
  have hS : Integrable fnS π.toMeasure := by simpa only [pow_one] using hm 1 le_rfl
  have hS₂ : Integrable (fun x => fnS x ^ 2) π.toMeasure := hm 2 (by decide)
  have hΔ₂ : Integrable (fun x => fnDelta x ^ 2) π.toMeasure := by
    apply hS₂.mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [fnS, fnDelta]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) x.1) (Nat.cast_nonneg x.2)]
  have hV : Integrable (fun x => P.V0 a x + h x) π.toMeasure :=
    (((hS₂.const_mul P.cS).add (hΔ₂.const_mul P.cDelta)).add (hS.const_mul a)).add hh
  obtain ⟨hupper, hlower⟩ := P.theorem7_foster_lyapunov_bounds (P.stationaryChain π) rfl
    (P.stationaryFosterInput π hπ)
  have hd : 0 ≤ 2 * P.lam := mul_nonneg (by norm_num) P.lam_pos.le
  refine ⟨?_, ?_⟩
  · intro U hfinite hInt hAx
    apply div_le_div_of_nonneg_right _ hd
    apply hupper _ U hV
    intro x
    by_cases hx : max x.1 x.2 ≤ M + 1
    · exact hfinite x hx
    · rcases (P.theorem7_exterior_invariance a M h hsupp x.1 x.2 (by omega)).2 with he | he
      · exact he.le.trans hInt
      · exact he.le.trans hAx
  · intro L hfinite hInt hAx
    apply div_le_div_of_nonneg_right _ hd
    apply hlower _ L hV
    intro x
    by_cases hx : max x.1 x.2 ≤ M + 1
    · exact hfinite x hx
    · rcases (P.theorem7_exterior_invariance a M h hsupp x.1 x.2 (by omega)).2 with he | he
      · exact hInt.trans he.ge
      · exact hAx.trans he.ge

open Lean Elab Command in
run_cmd do
  for n in [``stationary_law_exists, ``stationary_delay_master, ``stationary_capture_delay,
      ``stationary_capture_persistent_formula, ``stationary_capture_minimum, ``stationary_capture_minimum_of_drift,
      ``stationary_delay_gap, ``stationary_delay_certificate] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay.TwoUserParams
