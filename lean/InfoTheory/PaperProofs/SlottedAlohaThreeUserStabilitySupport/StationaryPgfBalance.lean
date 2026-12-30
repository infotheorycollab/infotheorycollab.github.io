import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ExactMomentIdentities
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The exact PGF of one slot of the dominant ALOHA system. -/

open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def pmfAverage {α : Type*} (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑' a, (p a).toReal * f a

private theorem pmfAverage_nonneg {α : Type*} (p : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ pmfAverage p f :=
  tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (hf a)

private theorem pmfAverage_toReal {α : Type*} (p : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (∑' a, p a * ENNReal.ofReal (f a)).toReal = pmfAverage p f := by
  rw [ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top)]
  exact tsum_congr (fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf a)])

private theorem pmfAverage_of_bind {α β : Type*} (p : PMF α) (k : α → PMF β)
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) (hb : ∀ b, f b ≤ 1) :
    pmfAverage (p.bind k) f = pmfAverage p (fun a => pmfAverage (k a) f) := by
  have hinter (a : α) : (∑' b, k a b * ENNReal.ofReal (f b)) = ENNReal.ofReal (pmfAverage (k a) f) := by
    have hle : (∑' b, k a b * ENNReal.ofReal (f b)) ≤ 1 := by
      calc
        _ ≤ ∑' b, k a b := tsum_le_tsum fun b => by
          have hb' : ENNReal.ofReal (f b) ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal (hb b)
          exact mul_le_of_le_one_right' hb'
        _ = 1 := (k a).tsum_coe
    rw [← pmfAverage_toReal (k a) hf, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)]
  rw [← pmfAverage_toReal (p.bind k) hf, ← pmfAverage_toReal p (fun a => pmfAverage_nonneg (k a) hf)]
  congr 1
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left, hinter]

private theorem pmfAverage_pure {α : Type*} (a : α) (f : α → ℝ) :
    pmfAverage (PMF.pure a) f = f a := by
  classical
  unfold pmfAverage
  rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]
  simp

private theorem pmfAverage_const_mul {α : Type*} (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfAverage p (fun a => c * f a) = c * pmfAverage p f := by
  unfold pmfAverage
  calc
    _ = ∑' a, c * ((p a).toReal * f a) := tsum_congr fun a => mul_left_comm _ _ _
    _ = _ := tsum_mul_left

private theorem pmfAverage_pow (A : PMF ℕ) (x : ℝ) :
    pmfAverage A (fun n => x ^ n) = stationaryArrivalPGF A x := rfl

/-- Given a queue pair, the probability that a packet leaves queue 2. -/
def alohaDepartureProb2 (P : Params3) (q : ℕ × ℕ) : ℝ :=
  if q.1 = 0 then 0 else if q.2 = 0 then P.r2 else P.s2

/-- Given a queue pair, the probability that a packet leaves queue 3. -/
def alohaDepartureProb3 (P : Params3) (q : ℕ × ℕ) : ℝ :=
  if q.2 = 0 then 0 else if q.1 = 0 then P.r3 else P.s3

private theorem alohaDepartureProb2_nonneg (P : Params3) (q : ℕ × ℕ) : 0 ≤ alohaDepartureProb2 P q := by
  unfold alohaDepartureProb2
  split_ifs <;> first | exact le_rfl | exact P.r2_pos.le | exact P.s2_pos.le

private theorem alohaDepartureProb3_nonneg (P : Params3) (q : ℕ × ℕ) : 0 ≤ alohaDepartureProb3 P q := by
  unfold alohaDepartureProb3
  split_ifs <;> first | exact le_rfl | exact P.r3_pos.le | exact P.s3_pos.le

private theorem alohaDepartureProb_sum_le (P : Params3) (q : ℕ × ℕ) :
    alohaDepartureProb2 P q + alohaDepartureProb3 P q ≤ 1 := by
  have hr2 : P.r2 ≤ 1 := by
    calc
      P.r2 ≤ P.q1 * 1 := mul_le_mul_of_nonneg_left P.hp2_lt.le P.q1_pos.le
      _ ≤ 1 := by simpa using P.q1_le_one
  have hr3 : P.r3 ≤ 1 := by
    calc
      P.r3 ≤ P.q1 * 1 := mul_le_mul_of_nonneg_left P.hp3_lt.le P.q1_pos.le
      _ ≤ 1 := by simpa using P.q1_le_one
  by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
    simp [alohaDepartureProb2, alohaDepartureProb3, h2, h3, hr2, hr3, P.s2_add_s3_lt_one.le]

private def alohaDepartureWeight (P : Params3) (q : ℕ × ℕ) (d : Fin 3) : ℝ :=
  if d = 0 then 1 - (alohaDepartureProb2 P q + alohaDepartureProb3 P q)
  else if d = 1 then alohaDepartureProb2 P q else alohaDepartureProb3 P q

private theorem alohaDepartureWeight_nonneg (P : Params3) (q : ℕ × ℕ) (d : Fin 3) :
    0 ≤ alohaDepartureWeight P q d := by
  unfold alohaDepartureWeight
  split_ifs
  · exact sub_nonneg.mpr (alohaDepartureProb_sum_le P q)
  · exact alohaDepartureProb2_nonneg P q
  · exact alohaDepartureProb3_nonneg P q

/-- The exclusive departure outcomes of the attempts are no departure (`0`),
a departure from queue 2 (`1`), and a departure from queue 3 (`2`). -/
def alohaDepartureLaw (P : Params3) (q : ℕ × ℕ) : PMF (Fin 3) :=
  PMF.ofFintype (fun d => ENNReal.ofReal (alohaDepartureWeight P q d)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => alohaDepartureWeight_nonneg P q d), Fin.sum_univ_three]
    norm_num [alohaDepartureWeight, ENNReal.ofReal_one] <;> ring)

private theorem alohaDepartureLaw_real_apply (P : Params3) (q : ℕ × ℕ) (d : Fin 3) :
    (alohaDepartureLaw P q d).toReal = alohaDepartureWeight P q d := by
  rw [alohaDepartureLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (alohaDepartureWeight_nonneg P q d)]

private def queueAfterDeparture (q : ℕ × ℕ) (d : Fin 3) : ℕ × ℕ :=
  (q.1 - if d = 1 then 1 else 0, q.2 - if d = 2 then 1 else 0)

private def queueAfterSlot (q : ℕ × ℕ) (d : Fin 3) (a2 a3 : ℕ) : ℕ × ℕ :=
  ((queueAfterDeparture q d).1 + a2, (queueAfterDeparture q d).2 + a3)

/-- The one-slot transition, with departures before the independent arrivals. -/
def alohaSlotLaw (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) : PMF (ℕ × ℕ) :=
  (alohaDepartureLaw P q).bind fun d =>
    A2.bind fun a2 => A3.bind fun a3 => PMF.pure (queueAfterSlot q d a2 a3)

private def queuePgfWeight (x y : ℝ) (q : ℕ × ℕ) : ℝ := x ^ q.1 * y ^ q.2

private theorem queuePgfWeight_bounds {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (q : ℕ × ℕ) :
    0 ≤ queuePgfWeight x y q ∧ queuePgfWeight x y q ≤ 1 :=
  ⟨mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hy0 _),
    mul_le_one₀ (pow_le_one₀ hx0 hx1) (pow_nonneg hy0 _) (pow_le_one₀ hy0 hy1)⟩

private theorem post_departure_power {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    x ^ (n - 1) = x ^ n * x⁻¹ := by
  rw [← pow_sub_one_mul hn x, mul_assoc, mul_inv_cancel₀ hx, mul_one]

private theorem alohaDeparturePGF (P : Params3) (q : ℕ × ℕ) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    pmfAverage (alohaDepartureLaw P q) (fun d => queuePgfWeight x y (queueAfterDeparture q d)) =
      queuePgfWeight x y q *
        (1 + alohaDepartureProb2 P q * (x⁻¹ - 1) + alohaDepartureProb3 P q * (y⁻¹ - 1)) := by
  have h2 : alohaDepartureProb2 P q * queuePgfWeight x y (q.1 - 1, q.2) =
      alohaDepartureProb2 P q * queuePgfWeight x y q * x⁻¹ := by
    by_cases hq : q.1 = 0
    · simp [alohaDepartureProb2, hq]
    · simp only [queuePgfWeight, post_departure_power hx hq]
      ring
  have h3 : alohaDepartureProb3 P q * queuePgfWeight x y (q.1, q.2 - 1) =
      alohaDepartureProb3 P q * queuePgfWeight x y q * y⁻¹ := by
    by_cases hq : q.2 = 0
    · simp [alohaDepartureProb3, hq]
    · simp only [queuePgfWeight, post_departure_power hy hq]
      ring
  unfold pmfAverage
  rw [tsum_fintype, Fin.sum_univ_three]
  simp only [alohaDepartureLaw_real_apply]
  norm_num [alohaDepartureWeight, queueAfterDeparture]
  rw [h2, h3]
  ring

/-- The bivariate PGF of an actual transition from a given queue pair. The
arrival factors are independent, and only the occupied competing queues
contribute departure terms. -/
theorem aloha_one_step_pgf (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    stationaryQueuePGF (alohaSlotLaw P A2 A3 q) x y =
      stationaryArrivalPGF A2 x * stationaryArrivalPGF A3 y * (x ^ q.1 * y ^ q.2) *
        (1 + alohaDepartureProb2 P q * (x⁻¹ - 1) + alohaDepartureProb3 P q * (y⁻¹ - 1)) := by
  have hnonneg q' := (queuePgfWeight_bounds hx0.le hx1 hy0.le hy1 q').1
  have hle q' := (queuePgfWeight_bounds hx0.le hx1 hy0.le hy1 q').2
  have hq (d : Fin 3) (a2 a3 : ℕ) : queuePgfWeight x y (queueAfterSlot q d a2 a3) =
      queuePgfWeight x y (queueAfterDeparture q d) * x ^ a2 * y ^ a3 := by
    simp only [queueAfterSlot, queuePgfWeight, pow_add]
    ring
  have havg : stationaryQueuePGF (alohaSlotLaw P A2 A3 q) x y =
      pmfAverage (alohaSlotLaw P A2 A3 q) (queuePgfWeight x y) := by
    simp only [stationaryQueuePGF, pmfAverage, queuePgfWeight, mul_assoc]
  rw [havg, alohaSlotLaw]
  simp_rw [pmfAverage_of_bind _ _ hnonneg hle, pmfAverage_pure, hq]
  simp_rw [pmfAverage_const_mul, pmfAverage_pow]
  have hfactor (d : Fin 3) :
      pmfAverage A2 (fun a2 => queuePgfWeight x y (queueAfterDeparture q d) * x ^ a2 * stationaryArrivalPGF A3 y) =
        (stationaryArrivalPGF A2 x * stationaryArrivalPGF A3 y) * queuePgfWeight x y (queueAfterDeparture q d) := by
    simp_rw [mul_right_comm (queuePgfWeight x y (queueAfterDeparture q d)) _ (stationaryArrivalPGF A3 y),
      pmfAverage_const_mul, pmfAverage_pow]
    ring
  simp_rw [hfactor, pmfAverage_const_mul, alohaDeparturePGF P q hx0.ne' hy0.ne', queuePgfWeight]
  ring

private theorem pmfAverage_queue_weight (π : PMF (ℕ × ℕ)) (x y : ℝ) :
    pmfAverage π (queuePgfWeight x y) = stationaryQueuePGF π x y := by
  simp only [stationaryQueuePGF, pmfAverage, queuePgfWeight, mul_assoc]

private theorem pmfAverage_summable {α : Type*} (π : PMF α) {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) : Summable (fun a => (π a).toReal * f a) :=
  Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hf0 a))
    (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 a))
    (ENNReal.summable_toReal π.tsum_coe_ne_top)

private theorem stationaryArrivalPGF_pos (A : PMF ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < stationaryArrivalPGF A x := by
  obtain ⟨n, hn⟩ := A.support_nonempty
  have hterm : 0 < (A n).toReal * x ^ n :=
    mul_pos (ENNReal.toReal_pos ((A.mem_support_iff n).mp hn) (A.apply_ne_top n)) (pow_pos hx0 _)
  have hsum := pmfAverage_summable A (fun n => pow_nonneg hx0.le n) (fun n => pow_le_one₀ hx0.le hx1)
  exact hterm.trans_le (hsum.le_tsum n (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0.le _)))

private theorem stationaryQueuePGF_at_origin (π : PMF (ℕ × ℕ)) :
    stationaryQueuePGF π 0 0 = (π (0, 0)).toReal := by
  unfold stationaryQueuePGF
  rw [tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨n, m⟩ h
    cases n <;> cases m <;> simp_all

private theorem queue_weight_occupancy (P : Params3) (q : ℕ × ℕ) (x y u v : ℝ) :
    queuePgfWeight x y q * (1 + alohaDepartureProb2 P q * u + alohaDepartureProb3 P q * v) =
      (1 + P.s2 * u + P.s3 * v) * queuePgfWeight x y q +
      (P.c * u - P.s3 * v) * queuePgfWeight x 0 q +
      (P.c * v - P.s2 * u) * queuePgfWeight 0 y q - P.c * (u + v) * queuePgfWeight 0 0 q := by
  obtain ⟨n, m⟩ := q
  cases n <;> cases m <;>
    simp [queuePgfWeight, alohaDepartureProb2, alohaDepartureProb3, Params3.r2, Params3.r3,
      Params3.s2, Params3.s3, Params3.c] <;> ring

private theorem pmfAverage_queue_occupancy (P : Params3) (π : PMF (ℕ × ℕ))
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (u v : ℝ) :
    pmfAverage π (fun q => queuePgfWeight x y q *
      (1 + alohaDepartureProb2 P q * u + alohaDepartureProb3 P q * v)) =
      (1 + P.s2 * u + P.s3 * v) * stationaryQueuePGF π x y +
      (P.c * u - P.s3 * v) * stationaryQueuePGF π x 0 +
      (P.c * v - P.s2 * u) * stationaryQueuePGF π 0 y - P.c * (u + v) * (π (0, 0)).toReal := by
  let a := 1 + P.s2 * u + P.s3 * v
  let b := P.c * u - P.s3 * v
  let c := P.c * v - P.s2 * u
  let d := P.c * (u + v)
  have hsum {l r : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
      Summable (fun q => (π q).toReal * queuePgfWeight l r q) :=
    pmfAverage_summable π (fun q => (queuePgfWeight_bounds hl0 hl1 hr0 hr1 q).1)
      (fun q => (queuePgfWeight_bounds hl0 hl1 hr0 hr1 q).2)
  have ha := (hsum hx0 hx1 hy0 hy1).mul_left a
  have hb := (hsum hx0 hx1 le_rfl zero_le_one).mul_left b
  have hc := (hsum le_rfl zero_le_one hy0 hy1).mul_left c
  have hd := (hsum le_rfl zero_le_one le_rfl zero_le_one).mul_left d
  have hlocal (q : ℕ × ℕ) : (π q).toReal * (queuePgfWeight x y q *
        (1 + alohaDepartureProb2 P q * u + alohaDepartureProb3 P q * v)) =
      a * ((π q).toReal * queuePgfWeight x y q) + b * ((π q).toReal * queuePgfWeight x 0 q) +
      c * ((π q).toReal * queuePgfWeight 0 y q) - d * ((π q).toReal * queuePgfWeight 0 0 q) := by
    rw [queue_weight_occupancy]
    dsimp only [a, b, c, d]
    ring
  unfold pmfAverage
  simp_rw [hlocal]
  rw [((ha.add hb).add hc).tsum_sub hd, (ha.add hb).tsum_add hc, ha.tsum_add hb]
  simp_rw [tsum_mul_left]
  change a * pmfAverage π (queuePgfWeight x y) + b * pmfAverage π (queuePgfWeight x 0) +
    c * pmfAverage π (queuePgfWeight 0 y) - d * pmfAverage π (queuePgfWeight 0 0) = _
  simp only [pmfAverage_queue_weight, stationaryQueuePGF_at_origin] <;> rfl

/-- Invariance under the explicitly defined one-slot transition gives the
stationary real PGF equation on the punctured unit square. -/
theorem stationary_pgf_balance (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaSlotLaw P A2 A3) = π) {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    stationaryQueuePGFEquation P π A2 A3 x y := by
  let ϕ := stationaryArrivalPGF A2 x * stationaryArrivalPGF A3 y
  let u := x⁻¹ - 1
  let v := y⁻¹ - 1
  have hϕ : ϕ ≠ 0 :=
    (mul_pos (stationaryArrivalPGF_pos A2 hx0 hx1) (stationaryArrivalPGF_pos A3 hy0 hy1)).ne'
  let f := fun q => queuePgfWeight x y q *
    (1 + alohaDepartureProb2 P q * u + alohaDepartureProb3 P q * v)
  have hbind : stationaryQueuePGF π x y = ϕ * pmfAverage π f := by
    calc
      _ = pmfAverage (π.bind (alohaSlotLaw P A2 A3)) (queuePgfWeight x y) := by
        rw [hinv, pmfAverage_queue_weight]
      _ = pmfAverage π (fun q => pmfAverage (alohaSlotLaw P A2 A3 q) (queuePgfWeight x y)) :=
        pmfAverage_of_bind _ _ (fun q => (queuePgfWeight_bounds hx0.le hx1 hy0.le hy1 q).1)
          (fun q => (queuePgfWeight_bounds hx0.le hx1 hy0.le hy1 q).2)
      _ = _ := by
        have he (q : ℕ × ℕ) : pmfAverage (alohaSlotLaw P A2 A3 q) (queuePgfWeight x y) = ϕ * f q := by
          rw [pmfAverage_queue_weight, aloha_one_step_pgf P A2 A3 q hx0 hx1 hy0 hy1]
          dsimp only [ϕ, f, queuePgfWeight, u, v]
          ring
        simp_rw [he, pmfAverage_const_mul]
  have hnormalized : ϕ⁻¹ * stationaryQueuePGF π x y = pmfAverage π f := by
    rw [hbind, ← mul_assoc, inv_mul_cancel₀ hϕ, one_mul]
  change ϕ⁻¹ * stationaryQueuePGF π x y = pmfAverage π (fun q => queuePgfWeight x y q *
    (1 + alohaDepartureProb2 P q * u + alohaDepartureProb3 P q * v)) at hnormalized
  rw [pmfAverage_queue_occupancy P π hx0.le hx1 hy0.le hy1 u v] at hnormalized
  change (ϕ⁻¹ - 1 - P.s2 * u - P.s3 * v) * stationaryQueuePGF π x y =
    (P.c * u - P.s3 * v) * (stationaryQueuePGF π x 0 - (π (0, 0)).toReal) +
    (P.c * v - P.s2 * u) * (stationaryQueuePGF π 0 y - (π (0, 0)).toReal) -
    (P.s2 * u + P.s3 * v) * (π (0, 0)).toReal
  linear_combination hnormalized

/-- The published diagonal formula for an invariant law of the actual
one-slot transition at equal attempt probabilities one half. -/
theorem exact_diagonal_pgf_of_invariant (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaSlotLaw P A2 A3) = π) (hp2 : P.p2 = 1 / 2) (hp3 : P.p3 = 1 / 2)
    (hπ00 : 0 < (π (0, 0)).toReal) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    stationaryQueuePGF π x x =
      (P.q1 / 2 * (x⁻¹ - 1)) /
        (1 + P.q1 / 2 * (x⁻¹ - 1) - (stationaryArrivalPGF A2 x * stationaryArrivalPGF A3 x)⁻¹) *
        (π (0, 0)).toReal :=
  exact_diagonal_pgf π A2 A3 hp2 hp3 hπ00 hx0 hx1
    (stationary_pgf_balance P π A2 A3 hinv hx0 hx1.le hx0 hx1.le)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_one_step_pgf, ``stationary_pgf_balance, ``exact_diagonal_pgf_of_invariant] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
