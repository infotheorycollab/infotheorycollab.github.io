import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryPgfBalance
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Asymptotics.Basic
import Lean.Util.CollectAxioms

/-! Continuous-time covariance after a short interval, by exact uniformization. -/

open Asymptotics Filter ProbabilityTheory Set Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- One rate-one contention clock and the two independent arrival clocks. -/
def alohaCTPairClockRate (P : Params3) : ℝ := 1 + P.lam2 + P.lam3

private theorem alohaCTPairClockRate_pos (P : Params3) : 0 < alohaCTPairClockRate P := by
  unfold alohaCTPairClockRate
  linarith only [P.hlam2_pos, P.hlam3_pos]

/-- One uniformization tick of the continuous-time two-queue dominant system.
An arrival or a successful contention changes exactly one coordinate. -/
def alohaCTPairTick (P : Params3) (f : ℕ × ℕ → ℝ) (q : ℕ × ℕ) : ℝ :=
  (P.lam2 * f (q.1 + 1, q.2) + P.lam3 * f (q.1, q.2 + 1) +
    alohaDepartureProb2 P q * f (q.1 - 1, q.2) +
    alohaDepartureProb3 P q * f (q.1, q.2 - 1) +
    (1 - (alohaDepartureProb2 P q + alohaDepartureProb3 P q)) * f q) / alohaCTPairClockRate P

private theorem pair_departure_weight_bounds (P : Params3) (q : ℕ × ℕ) :
    0 ≤ alohaDepartureProb2 P q ∧ 0 ≤ alohaDepartureProb3 P q ∧
      alohaDepartureProb2 P q + alohaDepartureProb3 P q ≤ 1 := by
  have h2 : P.r2 ≤ 1 := by
    unfold Params3.r2
    exact (mul_le_of_le_one_right P.q1_pos.le P.hp2_lt.le).trans P.q1_le_one
  have h3 : P.r3 ≤ 1 := by
    unfold Params3.r3
    exact (mul_le_of_le_one_right P.q1_pos.le P.hp3_lt.le).trans P.q1_le_one
  by_cases hz₂ : q.1 = 0 <;> by_cases hz₃ : q.2 = 0 <;>
    simp [alohaDepartureProb2, alohaDepartureProb3, hz₂, hz₃, P.r2_pos.le, P.r3_pos.le,
      P.s2_pos.le, P.s3_pos.le, h2, h3, P.s2_add_s3_lt_one.le]

private theorem pair_tick_unit (P : Params3) {f : ℕ × ℕ → ℝ} (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1)
    (q : ℕ × ℕ) : 0 ≤ alohaCTPairTick P f q ∧ alohaCTPairTick P f q ≤ 1 := by
  obtain ⟨h2, h3, hsum⟩ := pair_departure_weight_bounds P q
  unfold alohaCTPairTick
  refine ⟨div_nonneg ?_ (alohaCTPairClockRate_pos P).le, ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg P.hlam2_pos.le (hf (q.1 + 1, q.2)).1)
      (mul_nonneg P.hlam3_pos.le (hf (q.1, q.2 + 1)).1))
      (mul_nonneg h2 (hf (q.1 - 1, q.2)).1)) (mul_nonneg h3 (hf (q.1, q.2 - 1)).1))
      (mul_nonneg (sub_nonneg.mpr hsum) (hf q).1)
  apply (div_le_one (alohaCTPairClockRate_pos P)).2
  have hA2 := mul_le_of_le_one_right P.hlam2_pos.le (hf (q.1 + 1, q.2)).2
  have hA3 := mul_le_of_le_one_right P.hlam3_pos.le (hf (q.1, q.2 + 1)).2
  have hD2 := mul_le_of_le_one_right h2 (hf (q.1 - 1, q.2)).2
  have hD3 := mul_le_of_le_one_right h3 (hf (q.1, q.2 - 1)).2
  have hI := mul_le_of_le_one_right (sub_nonneg.mpr hsum) (hf q).2
  unfold alohaCTPairClockRate
  linarith only [hA2, hA3, hD2, hD3, hI]

private theorem pair_tick_iterate_unit (P : Params3) {f : ℕ × ℕ → ℝ} (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1)
    (n : ℕ) (q : ℕ × ℕ) : 0 ≤ (alohaCTPairTick P)^[n] f q ∧ (alohaCTPairTick P)^[n] f q ≤ 1 := by
  induction n generalizing q with
  | zero => exact hf q
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact pair_tick_unit P (fun q => ih q) q

private def poissonTickWeight (x : ℝ) (n : ℕ) : ℝ := Real.exp (-x) * x ^ n / n.factorial

private theorem poissonTickWeight_hasSum (x : ℝ) (hx : 0 ≤ x) : HasSum (poissonTickWeight x) 1 :=
  hasSum_one_poissonMeasure ⟨x, hx⟩

/-- Poisson mixture of the iterated uniformization kernel. -/
def alohaCTPairExpectation (P : Params3) (q : ℕ × ℕ) (t : ℝ) (f : ℕ × ℕ → ℝ) : ℝ :=
  ∑' n, poissonTickWeight (alohaCTPairClockRate P * t) n * (alohaCTPairTick P)^[n] f q

private theorem poisson_mixture_tail (x : ℝ) (hx : 0 ≤ x) {v : ℕ → ℝ}
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) (k : ℕ) :
    0 ≤ (∑' n, poissonTickWeight x n * v n) - ∑ n ∈ range k, poissonTickWeight x n * v n ∧
      (∑' n, poissonTickWeight x n * v n) - ∑ n ∈ range k, poissonTickWeight x n * v n ≤ x ^ k := by
  have hs := poissonTickWeight_hasSum x hx
  have hn (n : ℕ) : 0 ≤ poissonTickWeight x n := by unfold poissonTickWeight; positivity
  have hsm : Summable (fun n => poissonTickWeight x n * v n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hn n) (hv n).1)
      (fun n => mul_le_of_le_one_right (hn n) (hv n).2) hs.summable
  have ht : Summable (fun n => poissonTickWeight x (n + k) * v (n + k)) :=
    (summable_nat_add_iff k).mpr hsm
  have hbound (n : ℕ) : poissonTickWeight x (n + k) * v (n + k) ≤ x ^ k * poissonTickWeight x n := by
    apply (mul_le_of_le_one_right (hn _) (hv _).2).trans
    unfold poissonTickWeight
    rw [pow_add]
    have hfac : (n.factorial : ℝ) ≤ (n + k).factorial := by exact_mod_cast Nat.factorial_le (by omega : n ≤ n + k)
    calc
      _ ≤ Real.exp (-x) * (x ^ n * x ^ k) / n.factorial :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = _ := by ring
  have heq : (∑' n, poissonTickWeight x n * v n) - ∑ n ∈ range k, poissonTickWeight x n * v n =
      ∑' n, poissonTickWeight x (n + k) * v (n + k) := by
    rw [← hsm.sum_add_tsum_nat_add k, add_sub_cancel_left]
  rw [heq]
  refine ⟨tsum_nonneg (fun n => mul_nonneg (hn _) (hv _).1), ?_⟩
  calc
    _ ≤ ∑' n, x ^ k * poissonTickWeight x n := ht.tsum_le_tsum hbound (hs.summable.mul_left _)
    _ = x ^ k := by rw [tsum_mul_left, hs.tsum_eq, mul_one]

private def pairEmpty₂ (q : ℕ × ℕ) : ℝ := if q.1 = 0 then 1 else 0
private def pairEmpty₃ (q : ℕ × ℕ) : ℝ := if q.2 = 0 then 1 else 0
private def pairEmptyBoth (q : ℕ × ℕ) : ℝ := if q = (0, 0) then 1 else 0

/-- Emptiness probabilities at time `t` after starting from `(1,1)`. -/
def alohaCTEmpty₂ (P : Params3) (t : ℝ) : ℝ := alohaCTPairExpectation P (1, 1) t pairEmpty₂
def alohaCTEmpty₃ (P : Params3) (t : ℝ) : ℝ := alohaCTPairExpectation P (1, 1) t pairEmpty₃
def alohaCTEmptyBoth (P : Params3) (t : ℝ) : ℝ := alohaCTPairExpectation P (1, 1) t pairEmptyBoth

/-- Covariance is the same for busy indicators and their empty complements. -/
def alohaCTBusyCovariance (P : Params3) (t : ℝ) : ℝ :=
  alohaCTEmptyBoth P t - alohaCTEmpty₂ P t * alohaCTEmpty₃ P t

private theorem pairEmpty₂_first (P : Params3) :
    alohaCTPairTick P pairEmpty₂ (1, 1) = P.s2 / alohaCTPairClockRate P := by
  norm_num [alohaCTPairTick, pairEmpty₂, alohaDepartureProb2, alohaDepartureProb3]

private theorem pairEmpty₃_first (P : Params3) :
    alohaCTPairTick P pairEmpty₃ (1, 1) = P.s3 / alohaCTPairClockRate P := by
  norm_num [alohaCTPairTick, pairEmpty₃, alohaDepartureProb2, alohaDepartureProb3]

private theorem pairEmptyBoth_first (P : Params3) : alohaCTPairTick P pairEmptyBoth (1, 1) = 0 := by
  norm_num [alohaCTPairTick, pairEmptyBoth, alohaDepartureProb2, alohaDepartureProb3]

private theorem pairEmptyBoth_second (P : Params3) :
    (alohaCTPairTick P)^[2] pairEmptyBoth (1, 1) =
      (P.s2 * P.r3 + P.s3 * P.r2) / (alohaCTPairClockRate P) ^ 2 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  norm_num [alohaCTPairTick, pairEmptyBoth, alohaDepartureProb2, alohaDepartureProb3]
  ring

/-- The rate of the two possible ordered departures controls the first
nonzero term of the joint emptiness probability. -/
def alohaCTJointCoefficient (P : Params3) : ℝ := (P.s2 * P.r3 + P.s3 * P.r2) / 2

private theorem ct_short_time_one_event (P : Params3) {f : ℕ × ℕ → ℝ} (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1)
    (h0 : f (1, 1) = 0) {s : ℝ} (hs : 0 ≤ s) (h1 : alohaCTPairTick P f (1, 1) = s / alohaCTPairClockRate P)
    {t : ℝ} (ht : 0 ≤ t) :
    |alohaCTPairExpectation P (1, 1) t f - s * t| ≤
      (s * alohaCTPairClockRate P + alohaCTPairClockRate P ^ 2) * t ^ 2 := by
  let R := alohaCTPairClockRate P
  have hR : 0 < R := alohaCTPairClockRate_pos P
  have htail := poisson_mixture_tail (R * t) (mul_nonneg hR.le ht) (fun n => pair_tick_iterate_unit P hf n (1, 1)) 2
  have hsum : (∑ n ∈ range 2, poissonTickWeight (R * t) n * (alohaCTPairTick P)^[n] f (1, 1)) =
      Real.exp (-(R * t)) * (s * t) := by
    norm_num [Finset.sum_range_succ, poissonTickWeight, h0, h1]
    change Real.exp (-(R * t)) * (R * t) * (s / R) = _
    field_simp [hR.ne']
  have he : 0 ≤ 1 - Real.exp (-(R * t)) ∧ 1 - Real.exp (-(R * t)) ≤ R * t := by
    refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hR.le ht))), ?_⟩
    have he := Real.add_one_le_exp (-(R * t))
    linarith only [he]
  let first := ∑ n ∈ range 2, poissonTickWeight (R * t) n * (alohaCTPairTick P)^[n] f (1, 1)
  change 0 ≤ alohaCTPairExpectation P (1, 1) t f - first ∧
    alohaCTPairExpectation P (1, 1) t f - first ≤ (R * t) ^ 2 at htail
  dsimp only [first] at htail
  rw [hsum] at htail
  have hm := mul_le_mul_of_nonneg_right he.2 (mul_nonneg hs ht)
  have hm₀ := mul_nonneg he.1 (mul_nonneg hs ht)
  rcases htail with ⟨hlo, hhi⟩
  change _ ≤ (s * R + R ^ 2) * t ^ 2
  apply abs_le.mpr
  constructor <;> nlinarith only [hlo, hhi, hm, hm₀, mul_nonneg (mul_nonneg hs hR.le) (sq_nonneg t)]

private theorem ct_short_time_two_events (P : Params3) {t : ℝ} (ht : 0 ≤ t) :
    |alohaCTEmptyBoth P t - alohaCTJointCoefficient P * t ^ 2| ≤
      (alohaCTJointCoefficient P * alohaCTPairClockRate P + alohaCTPairClockRate P ^ 3) * t ^ 3 := by
  let R := alohaCTPairClockRate P
  let C := alohaCTJointCoefficient P
  have hR : 0 < R := alohaCTPairClockRate_pos P
  have hC : 0 ≤ C := div_nonneg
    (add_nonneg (mul_nonneg P.s2_pos.le P.r3_pos.le) (mul_nonneg P.s3_pos.le P.r2_pos.le)) (by norm_num)
  have hf (q : ℕ × ℕ) : 0 ≤ pairEmptyBoth q ∧ pairEmptyBoth q ≤ 1 := by
    unfold pairEmptyBoth
    split_ifs <;> norm_num
  have htail := poisson_mixture_tail (R * t) (mul_nonneg hR.le ht)
    (fun n => pair_tick_iterate_unit P hf n (1, 1)) 3
  have hsum : (∑ n ∈ range 3, poissonTickWeight (R * t) n *
      (alohaCTPairTick P)^[n] pairEmptyBoth (1, 1)) = Real.exp (-(R * t)) * (C * t ^ 2) := by
    norm_num [Finset.sum_range_succ, poissonTickWeight, pairEmptyBoth_first, pairEmptyBoth_second, pairEmptyBoth]
    change Real.exp (-(R * t)) * (R * t) ^ 2 / 2 * ((P.s2 * P.r3 + P.s3 * P.r2) / R ^ 2) = _
    unfold C alohaCTJointCoefficient
    field_simp [hR.ne']
  have he : 0 ≤ 1 - Real.exp (-(R * t)) ∧ 1 - Real.exp (-(R * t)) ≤ R * t := by
    refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hR.le ht))), ?_⟩
    linarith only [Real.add_one_le_exp (-(R * t))]
  let first := ∑ n ∈ range 3, poissonTickWeight (R * t) n * (alohaCTPairTick P)^[n] pairEmptyBoth (1, 1)
  change 0 ≤ alohaCTEmptyBoth P t - first ∧ alohaCTEmptyBoth P t - first ≤ (R * t) ^ 3 at htail
  dsimp only [first] at htail
  rw [hsum] at htail
  have hm := mul_le_mul_of_nonneg_right he.2 (mul_nonneg hC (sq_nonneg t))
  have hm₀ := mul_nonneg he.1 (mul_nonneg hC (sq_nonneg t))
  rcases htail with ⟨hlo, hhi⟩
  change |alohaCTEmptyBoth P t - C * t ^ 2| ≤ (C * R + R ^ 3) * t ^ 3
  apply abs_le.mpr
  constructor <;> nlinarith only [hlo, hhi, hm, hm₀, mul_nonneg (mul_nonneg hC hR.le) (pow_nonneg ht 3)]

/-- The coefficient of the continuous-time busy-indicator covariance. -/
def alohaCTCovarianceCoefficient (P : Params3) : ℝ := alohaCTJointCoefficient P - P.s2 * P.s3

theorem aloha_ct_covariance_coefficient_pos (P : Params3) : 0 < alohaCTCovarianceCoefficient P := by
  have h : alohaCTCovarianceCoefficient P = (P.s2 + P.s3) * P.c / 2 := by
    unfold alohaCTCovarianceCoefficient alohaCTJointCoefficient
    rw [← P.s2_add_c, ← P.s3_add_c]
    ring
  rw [h]
  exact div_pos (mul_pos (add_pos P.s2_pos P.s3_pos) P.c_pos) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem ct_covariance_error_bound (P : Params3) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      |alohaCTBusyCovariance P t - alohaCTCovarianceCoefficient P * t ^ 2| ≤ K * t ^ 3 := by
  let R := alohaCTPairClockRate P
  let C := alohaCTJointCoefficient P
  let E₂ := P.s2 * R + R ^ 2
  let E₃ := P.s3 * R + R ^ 2
  let J := C * R + R ^ 3
  have hR : 0 < R := alohaCTPairClockRate_pos P
  have hC : 0 ≤ C := div_nonneg
    (add_nonneg (mul_nonneg P.s2_pos.le P.r3_pos.le) (mul_nonneg P.s3_pos.le P.r2_pos.le)) (by norm_num)
  have hE₂ : 0 ≤ E₂ := add_nonneg (mul_nonneg P.s2_pos.le hR.le) (sq_nonneg R)
  have hE₃ : 0 ≤ E₃ := add_nonneg (mul_nonneg P.s3_pos.le hR.le) (sq_nonneg R)
  have hJ : 0 < J := add_pos_of_nonneg_of_pos (mul_nonneg hC hR.le) (pow_pos hR 3)
  refine ⟨J + (E₂ * E₃ + P.s2 * E₃ + P.s3 * E₂), ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg hJ
      (add_nonneg (add_nonneg (mul_nonneg hE₂ hE₃) (mul_nonneg P.s2_pos.le hE₃))
        (mul_nonneg P.s3_pos.le hE₂))
  intro t ht
  let u := alohaCTEmpty₂ P t
  let v := alohaCTEmpty₃ P t
  have h₂ : |u - P.s2 * t| ≤ E₂ * t ^ 2 :=
    ct_short_time_one_event P (fun q => by unfold pairEmpty₂; split_ifs <;> norm_num)
      rfl P.s2_pos.le (pairEmpty₂_first P) ht.1
  have h₃ : |v - P.s3 * t| ≤ E₃ * t ^ 2 :=
    ct_short_time_one_event P (fun q => by unfold pairEmpty₃; split_ifs <;> norm_num)
      rfl P.s3_pos.le (pairEmpty₃_first P) ht.1
  have hJt : |alohaCTEmptyBoth P t - C * t ^ 2| ≤ J * t ^ 3 :=
    ct_short_time_two_events P ht.1
  have he : u * v - (P.s2 * t) * (P.s3 * t) =
      ((u - P.s2 * t) * (v - P.s3 * t) + (P.s2 * t) * (v - P.s3 * t)) +
        (P.s3 * t) * (u - P.s2 * t) := by ring
  have hdiff : |u * v - (P.s2 * t) * (P.s3 * t)| ≤
      (E₂ * E₃ + P.s2 * E₃ + P.s3 * E₂) * t ^ 3 := by
    rw [he]
    calc
      _ ≤ (|(u - P.s2 * t) * (v - P.s3 * t)| + |(P.s2 * t) * (v - P.s3 * t)|) +
          |(P.s3 * t) * (u - P.s2 * t)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ((E₂ * t ^ 2) * (E₃ * t ^ 2) + (P.s2 * t) * (E₃ * t ^ 2)) +
          (P.s3 * t) * (E₂ * t ^ 2) := by
        simp only [abs_mul, abs_of_nonneg (mul_nonneg P.s2_pos.le ht.1),
          abs_of_nonneg (mul_nonneg P.s3_pos.le ht.1)]
        exact add_le_add (add_le_add (mul_le_mul h₂ h₃ (abs_nonneg _) (mul_nonneg hE₂ (sq_nonneg t)))
          (mul_le_mul_of_nonneg_left h₃ (mul_nonneg P.s2_pos.le ht.1)))
          (mul_le_mul_of_nonneg_left h₂ (mul_nonneg P.s3_pos.le ht.1))
      _ = (E₂ * E₃) * t ^ 4 + (P.s2 * E₃ + P.s3 * E₂) * t ^ 3 := by ring
      _ ≤ _ := by
        have hp : t ^ 4 ≤ t ^ 3 := by
          rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg ht.1 3) ht.2
        calc
          _ ≤ (E₂ * E₃) * t ^ 3 + (P.s2 * E₃ + P.s3 * E₂) * t ^ 3 :=
            add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg hE₂ hE₃)) le_rfl
          _ = (E₂ * E₃ + P.s2 * E₃ + P.s3 * E₂) * t ^ 3 := by ring
  have hc : alohaCTBusyCovariance P t - alohaCTCovarianceCoefficient P * t ^ 2 =
      (alohaCTEmptyBoth P t - C * t ^ 2) - (u * v - (P.s2 * t) * (P.s3 * t)) := by
    unfold alohaCTBusyCovariance alohaCTCovarianceCoefficient u v C
    ring
  rw [hc, add_mul]
  have htriangle : |(alohaCTEmptyBoth P t - C * t ^ 2) - (u * v - (P.s2 * t) * (P.s3 * t))| ≤
      |alohaCTEmptyBoth P t - C * t ^ 2| + |u * v - (P.s2 * t) * (P.s3 * t)| := by
    let a := alohaCTEmptyBoth P t - C * t ^ 2
    let b := u * v - (P.s2 * t) * (P.s3 * t)
    change |a - b| ≤ |a| + |b|
    calc
      |a - b| = |a + -b| := congrArg abs (sub_eq_add_neg a b)
      _ ≤ |a| + |-b| := abs_add_le a (-b)
      _ = _ := by rw [abs_neg]
  exact htriangle.trans (add_le_add hJt hdiff)

/-- For positive times tending to zero, the actual continuous-time covariance
has the displayed quadratic coefficient, with a cubic remainder, and is positive. -/
theorem aloha_ct_one_step_covariance (P : Params3) :
    (fun t => alohaCTBusyCovariance P t - alohaCTCovarianceCoefficient P * t ^ 2) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ 3) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < alohaCTBusyCovariance P t := by
  obtain ⟨K, hK, hbound⟩ := ct_covariance_error_bound P
  constructor
  · apply IsBigO.of_bound K
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le 3)] using hbound t ⟨ht.1.le, ht.2.le⟩
  · have hc := aloha_ct_covariance_coefficient_pos P
    have hδ : 0 < min 1 (alohaCTCovarianceCoefficient P / K) := lt_min (by norm_num) (div_pos hc hK)
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have htK : K * t < alohaCTCovarianceCoefficient P := by
      simpa only [mul_comm] using (lt_div_iff₀ hK).1 (ht.2.trans_le (min_le_right _ _))
    have hmain := mul_lt_mul_of_pos_right htK (pow_pos ht.1 2)
    rw [mul_assoc, ← pow_succ'] at hmain
    change K * t ^ 3 < alohaCTCovarianceCoefficient P * t ^ 2 at hmain
    have herr := (abs_le.mp (hbound t ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩)).1
    linarith only [herr, hmain]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_covariance_coefficient_pos, ``aloha_ct_one_step_covariance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
