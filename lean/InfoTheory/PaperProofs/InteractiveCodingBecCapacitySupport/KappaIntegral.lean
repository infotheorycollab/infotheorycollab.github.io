import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.CapacityBounds
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.FiniteInfo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues

open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

noncomputable def kappaFn (η₀ : ℝ) : ℝ :=
  (1 / 2) * ∫ η in η₀..(1 / 2 : ℝ), (1 - binaryEntropy η) / (1 - η) ^ 2

noncomputable def constCFn (η₀ : ℝ) : ℝ :=
  (1 / 2) * ∫ η in η₀..(1 / 2 : ℝ), (1 - binaryEntropy η) / ((1 - η) ^ 2 * binaryEntropy η)

noncomputable def kappaInt : ℝ :=
  Real.pi ^ 2 / (24 * Real.log 2) - 1 / 2

theorem genieBeta_eq_kappaInt : genieBeta = kappaInt / (1 + kappaInt) := by
  unfold genieBeta kappaInt
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : Real.pi ^ 2 / (24 * Real.log 2) - 1 / 2 =
      (Real.pi ^ 2 - 12 * Real.log 2) / (24 * Real.log 2) := by
    field_simp [hlog.ne']; ring
  have h2 : 1 + (Real.pi ^ 2 / (24 * Real.log 2) - 1 / 2) =
      (Real.pi ^ 2 + 12 * Real.log 2) / (24 * Real.log 2) := by
    field_simp [hlog.ne']; ring
  rw [h2, h1, div_div_div_cancel_right₀ (by positivity : (24 : ℝ) * Real.log 2 ≠ 0)]

/-- Alternating Basel series: `∑' n : ℕ, (-1)^n / (n+1)^2 = π^2 / 12`. -/
theorem hasSum_alt_zeta_two :
    HasSum (fun n : ℕ => ((-1 : ℝ) ^ n) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 12) := by
  let g : ℕ → ℝ := fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hzeta : HasSum g (Real.pi ^ 2 / 6) := by
    have h0 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h0
    simpa [g, Nat.cast_add, Nat.cast_one] using h0
  have hodd : HasSum (fun k : ℕ => g (2 * k + 1)) (Real.pi ^ 2 / 24) := by
    have hscaled := hzeta.mul_left (1 / 4 : ℝ)
    have hfun : (fun k : ℕ => g (2 * k + 1)) = fun k => (1 / 4 : ℝ) * g k := by
      funext k
      dsimp only [g]
      have hk : ((2 * k + 1 + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hk]; field_simp; norm_num
    rw [hfun]
    rw [show (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 by ring] at hscaled
    exact hscaled
  have heven_summ : Summable (fun k : ℕ => g (2 * k)) :=
    hzeta.summable.comp_injective (fun a b h => by change 2 * a = 2 * b at h; omega)
  have hsplit : HasSum g ((∑' k : ℕ, g (2 * k)) + Real.pi ^ 2 / 24) :=
    heven_summ.hasSum.even_add_odd hodd
  have heven_val : (∑' k : ℕ, g (2 * k)) = Real.pi ^ 2 / 8 := by
    have htot := hsplit.unique hzeta
    linarith
  have heven : HasSum (fun k : ℕ => g (2 * k)) (Real.pi ^ 2 / 8) :=
    heven_val ▸ heven_summ.hasSum
  let f : ℕ → ℝ := fun n => ((-1 : ℝ) ^ n) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hneven : HasSum (fun k : ℕ => f (2 * k)) (Real.pi ^ 2 / 8) := by
    have hfun : (fun k : ℕ => f (2 * k)) = fun k => g (2 * k) := by
      funext k; simp [f, g, pow_mul]
    rw [hfun]; exact heven
  have hnodd : HasSum (fun k : ℕ => f (2 * k + 1)) (-(Real.pi ^ 2 / 24)) := by
    have hfun : (fun k : ℕ => f (2 * k + 1)) = fun k => -g (2 * k + 1) := by
      funext k; simp [f, g, pow_succ, pow_mul, neg_div]
    rw [hfun]; exact hodd.neg
  have hcomb : HasSum f (Real.pi ^ 2 / 8 + -(Real.pi ^ 2 / 24)) :=
    hneven.even_add_odd hnodd
  rw [show Real.pi ^ 2 / 8 + -(Real.pi ^ 2 / 24) = Real.pi ^ 2 / 12 by ring] at hcomb
  exact hcomb

/-- Antiderivative of `-x^n * log x` on `(0, 1]`. -/
private theorem hasDerivAt_neg_pow_log (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -(t ^ (n + 1) * Real.log t) / (n + 1 : ℝ) +
        t ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      (-(x ^ n * Real.log x)) x := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ (n + 1)) ((n + 1 : ℝ) * x ^ n) x := by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (n + 1) x
  have h2 : HasDerivAt (fun t : ℝ => t ^ (n + 1) * Real.log t)
      (((n + 1 : ℝ) * x ^ n) * Real.log x + x ^ (n + 1) * x⁻¹) x :=
    h1.mul (Real.hasDerivAt_log hx.ne')
  have h3 := (h2.neg.div_const (n + 1 : ℝ)).add (h1.div_const ((n + 1 : ℝ) ^ 2))
  convert h3 using 1
  have hpow : x ^ (n + 1) * x⁻¹ = x ^ n := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
  rw [hpow]
  field_simp [hn]
  ring

/-- Exact integral `∫ x in x₀..1, (-x^n * log x) = (1 - x₀^(n+1))/(n+1)^2 + x₀^(n+1) * log x₀ / (n+1)`. -/
private theorem integral_neg_pow_log (n : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ 1) :
    ∫ x in x₀..1, -(x ^ n * Real.log x) =
      (1 - x₀ ^ (n + 1)) / ((n + 1 : ℝ) ^ 2) + x₀ ^ (n + 1) * Real.log x₀ / (n + 1 : ℝ) := by
  have hcont : ContinuousOn (fun x : ℝ => -(x ^ n * Real.log x)) (uIcc x₀ 1) := by
    rw [uIcc_of_le hx₁]
    exact ((continuousOn_pow n).mul (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc x₀ 1) =>
      ne_of_gt (lt_of_lt_of_le hx₀ hx.1))).neg
  rw [integral_eq_sub_of_hasDerivAt (a := x₀) (b := 1)
    (f := fun t : ℝ => -(t ^ (n + 1) * Real.log t) / (n + 1 : ℝ) + t ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
    (fun x hx => by
      rw [uIcc_of_le hx₁] at hx
      exact hasDerivAt_neg_pow_log n (lt_of_lt_of_le hx₀ hx.1))
    hcont.intervalIntegrable]
  simp [Real.log_one]
  ring

private theorem tendsto_range_sum {α : Type*} {l : Filter α} (N : ℕ)
    (f : ℕ → α → ℝ) (L : ℕ → ℝ) (hf : ∀ n < N, Tendsto (f n) l (𝓝 (L n))) :
    Tendsto (fun a => ∑ n ∈ Finset.range N, f n a) l (𝓝 (∑ n ∈ Finset.range N, L n)) := by
  induction N with
  | zero => simp [tendsto_const_nhds]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun n hn => hf n (Nat.lt_succ_of_lt hn)).add (hf N (Nat.lt_succ_self N))

/-- Limit `∫ x in x₀..1, (-log x) / (1 + x) → π^2 / 12` as `x₀ → 0^+`. -/
private theorem tendsto_integral_neg_log_div_one_add :
    Tendsto (fun x₀ : ℝ => ∫ x in x₀..1, (-Real.log x) / (1 + x))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 12)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hsum := hasSum_alt_zeta_two.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨N₁, hN₁⟩ := hsum (δ / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, (1 : ℝ) / ((N₂ + 1 : ℝ) ^ 2) < δ / 3 := by
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.sqrt (3 / δ))
    refine ⟨N₂, ?_⟩
    have hpos : (0 : ℝ) < (N₂ + 1 : ℝ) := by positivity
    have hsq : 3 / δ < (N₂ + 1 : ℝ) ^ 2 := by
      have h1 : Real.sqrt (3 / δ) < (N₂ + 1 : ℝ) := by linarith
      have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 / δ)
      nlinarith [Real.sqrt_nonneg (3 / δ)]
    rw [div_lt_iff₀ (sq_pos_of_pos hpos)]
    have h3 : 3 < δ * (N₂ + 1 : ℝ) ^ 2 := by
      have := (div_lt_iff₀ hδ).mp hsq
      linarith
    linarith
  let N := max N₁ N₂
  have hN_sum : dist (∑ n ∈ Finset.range N, ((-1 : ℝ) ^ n) / ((n + 1 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 12) < δ / 3 := hN₁ N (le_max_left _ _)
  have hN_rem : (1 : ℝ) / ((N + 1 : ℝ) ^ 2) < δ / 3 := by
    calc (1 : ℝ) / ((N + 1 : ℝ) ^ 2) ≤ (1 : ℝ) / ((N₂ + 1 : ℝ) ^ 2) := by
          gcongr; exact_mod_cast le_max_right N₁ N₂
      _ < δ / 3 := hN₂
  have htend_fin : Tendsto (fun x₀ : ℝ =>
      ∑ n ∈ Finset.range N, ((-1 : ℝ) ^ n) *
        ((1 - x₀ ^ (n + 1)) / ((n + 1 : ℝ) ^ 2) + x₀ ^ (n + 1) * Real.log x₀ / (n + 1 : ℝ)))
      (𝓝[>] 0) (𝓝 (∑ n ∈ Finset.range N, ((-1 : ℝ) ^ n) / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    apply tendsto_range_sum
    intro n _
    have hpow : Tendsto (fun x₀ : ℝ => x₀ ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_pow (n + 1)).tendsto (0 : ℝ)
      simp only [zero_pow (Nat.succ_ne_zero n)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlog : Tendsto (fun x₀ : ℝ => x₀ ^ (n + 1) * Real.log x₀) (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun x₀ : ℝ => x₀ * Real.log x₀) (𝓝[>] 0) (𝓝 0) := by
        simpa using Real.continuous_mul_log.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
      have hpow0 : Tendsto (fun x₀ : ℝ => x₀ ^ n) (𝓝[>] 0) (𝓝 (0 ^ n)) :=
        ((continuous_pow n).tendsto 0).mono_left nhdsWithin_le_nhds
      have hcomb := hpow0.mul hmul
      simp only [mul_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards with x₀
      rw [pow_succ, mul_assoc]
    have hterm : Tendsto (fun x₀ : ℝ =>
        (1 - x₀ ^ (n + 1)) / ((n + 1 : ℝ) ^ 2) + x₀ ^ (n + 1) * Real.log x₀ / (n + 1 : ℝ))
        (𝓝[>] 0) (𝓝 ((1 - 0) / ((n + 1 : ℝ) ^ 2) + 0 / (n + 1 : ℝ))) :=
      ((tendsto_const_nhds.sub hpow).div_const _).add (hlog.div_const _)
    have hterm' := hterm.const_mul ((-1 : ℝ) ^ n)
    simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using hterm'
  rw [Metric.tendsto_nhds] at htend_fin
  filter_upwards [htend_fin (δ / 3) (by linarith), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x₀ hfin hx₀ hlt1
  have hx₀' : 0 < x₀ := hx₀
  have hlt1' : x₀ < 1 := hlt1
  have hx₀_le : x₀ ≤ 1 := le_of_lt hlt1'
  have hdecomp : ∀ x ∈ Set.Icc x₀ 1,
      (-Real.log x) / (1 + x) =
        (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (-(x ^ n * Real.log x))) +
        ((-1 : ℝ) ^ N * (-(x ^ N * Real.log x)) / (1 + x)) := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [hx₀', hx.1]
    have hgeom : (∑ n ∈ Finset.range N, (-x) ^ n) * (1 + x) = 1 - (-x) ^ N := by
      have := geom_sum_mul (-x) N
      linarith
    have hsum_eq : ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (-(x ^ n * Real.log x)) =
        (-Real.log x) * ∑ n ∈ Finset.range N, (-x) ^ n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [neg_eq_neg_one_mul x, mul_pow]
      ring
    rw [hsum_eq]
    field_simp [h1x]
    have hpowN : (-x) ^ N = (-1 : ℝ) ^ N * x ^ N := by rw [neg_eq_neg_one_mul x, mul_pow]
    have h1 : (-Real.log x) * (∑ n ∈ Finset.range N, (-x) ^ n) * (1 + x) =
        (-Real.log x) * (1 - (-1 : ℝ) ^ N * x ^ N) := by
      rw [mul_assoc, hgeom, hpowN]
    linarith
  have hint_eq : ∫ x in x₀..1, (-Real.log x) / (1 + x) =
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ∫ x in x₀..1, -(x ^ n * Real.log x)) +
      ∫ x in x₀..1, ((-1 : ℝ) ^ N * (-(x ^ N * Real.log x)) / (1 + x)) := by
    have hcongr : ∫ x in x₀..1, (-Real.log x) / (1 + x) =
        ∫ x in x₀..1, ((∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (-(x ^ n * Real.log x))) +
          ((-1 : ℝ) ^ N * (-(x ^ N * Real.log x)) / (1 + x))) := by
      apply integral_congr
      intro x hx
      rw [uIcc_of_le hx₀_le] at hx
      exact hdecomp x hx
    rw [hcongr]
    have hint1 : ∀ n ∈ Finset.range N,
        IntervalIntegrable (fun x : ℝ => (-1 : ℝ) ^ n * (-(x ^ n * Real.log x))) volume x₀ 1 := by
      intro n _
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx₀_le]
      exact continuousOn_const.mul (((continuousOn_pow n).mul
        (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc x₀ 1) =>
          ne_of_gt (lt_of_lt_of_le hx₀' hx.1))).neg)
    have hint2 : IntervalIntegrable
        (fun x : ℝ => (-1 : ℝ) ^ N * (-(x ^ N * Real.log x)) / (1 + x)) volume x₀ 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx₀_le]
      exact (continuousOn_const.mul (((continuousOn_pow N).mul
        (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc x₀ 1) =>
          ne_of_gt (lt_of_lt_of_le hx₀' hx.1))).neg)).div
        (continuousOn_const.add continuousOn_id) (fun x hx => by change (1 : ℝ) + x ≠ 0; linarith [hx₀', hx.1])
    have hint1_sum : ∀ k ≤ N,
        IntervalIntegrable (fun x : ℝ => ∑ n ∈ Finset.range k, (-1 : ℝ) ^ n * (-(x ^ n * Real.log x))) volume x₀ 1 ∧
        ∫ x in x₀..1, (∑ n ∈ Finset.range k, (-1 : ℝ) ^ n * (-(x ^ n * Real.log x))) =
          ∑ n ∈ Finset.range k, ∫ x in x₀..1, (-1 : ℝ) ^ n * (-(x ^ n * Real.log x)) := by
      intro k
      induction k with
      | zero => intro _; simp [intervalIntegrable_const]
      | succ k ih =>
        intro hk
        obtain ⟨hi, heq⟩ := ih (Nat.le_of_succ_le hk)
        have hlast := hint1 k (Finset.mem_range.mpr hk)
        simp_rw [Finset.sum_range_succ]
        exact ⟨hi.add hlast, by rw [integral_add hi hlast, heq]⟩
    rw [integral_add (hint1_sum N le_rfl).1 hint2, (hint1_sum N le_rfl).2]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact intervalIntegral.integral_const_mul _ _
  have hrem_bound : |∫ x in x₀..1, ((-1 : ℝ) ^ N * (-(x ^ N * Real.log x)) / (1 + x))| ≤
      1 / ((N + 1 : ℝ) ^ 2) := by
    have hle1 : ‖∫ x in x₀..1, ((-1 : ℝ) ^ N * (-(x ^ N * Real.log x)) / (1 + x))‖ ≤
        ∫ x in x₀..1, -(x ^ N * Real.log x) := by
      apply norm_integral_le_of_norm_le hx₀_le
      · filter_upwards with x hx
        have hxpos : 0 < x := lt_trans hx₀' hx.1
        have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hx.2
        have hnn : 0 ≤ -(x ^ N * Real.log x) := by nlinarith [pow_nonneg hxpos.le N]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hnn, abs_of_pos (by linarith : 0 < 1 + x)]
        exact div_le_self hnn (by linarith)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hx₀_le]
        exact ((continuousOn_pow N).mul
          (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc x₀ 1) =>
            ne_of_gt (lt_of_lt_of_le hx₀' hx.1))).neg
    rw [Real.norm_eq_abs] at hle1
    refine hle1.trans ?_
    rw [integral_neg_pow_log N hx₀' hx₀_le]
    have hlog0 : Real.log x₀ ≤ 0 := Real.log_nonpos hx₀'.le hx₀_le
    have h1 : x₀ ^ (N + 1) * Real.log x₀ / (N + 1 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx₀'.le _) hlog0)
        (by positivity)
    have h2 : (1 - x₀ ^ (N + 1)) / ((N + 1 : ℝ) ^ 2) ≤ 1 / ((N + 1 : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith [pow_nonneg hx₀'.le (N + 1)]
    linarith
  have hfin_eq : (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ∫ x in x₀..1, -(x ^ n * Real.log x)) =
      ∑ n ∈ Finset.range N, ((-1 : ℝ) ^ n) *
        ((1 - x₀ ^ (n + 1)) / ((n + 1 : ℝ) ^ 2) + x₀ ^ (n + 1) * Real.log x₀ / (n + 1 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_neg_pow_log n hx₀' hx₀_le]
  let A := ∑ n ∈ Finset.range N, ((-1 : ℝ) ^ n) *
      ((1 - x₀ ^ (n + 1)) / ((n + 1 : ℝ) ^ 2) + x₀ ^ (n + 1) * Real.log x₀ / (n + 1 : ℝ))
  let B := ∑ n ∈ Finset.range N, ((-1 : ℝ) ^ n) / ((n + 1 : ℕ) : ℝ) ^ 2
  let C := ∫ x in x₀..1, ((-1 : ℝ) ^ N * (-(x ^ N * Real.log x)) / (1 + x))
  let L := Real.pi ^ 2 / 12
  rw [Real.dist_eq, hint_eq, hfin_eq]
  rw [Real.dist_eq] at hfin hN_sum
  change |A + C - L| < δ
  change |A - B| < δ / 3 at hfin
  change |B - L| < δ / 3 at hN_sum
  change |C| ≤ 1 / ((N + 1 : ℝ) ^ 2) at hrem_bound
  have h1 : |A + C - L| ≤ |A - B| + |B - L| + |C| := by
    calc |A + C - L| = |(A - B) + (B - L) + C| := by ring_nf
      _ ≤ |(A - B) + (B - L)| + |C| := abs_add_le _ _
      _ ≤ |A - B| + |B - L| + |C| := by gcongr; exact abs_add_le _ _
  linarith

private theorem hasDerivAt_div_one_sub {η : ℝ} (hη1 : 1 - η ≠ 0) :
    HasDerivAt (fun t : ℝ => t / (1 - t)) (1 / (1 - η) ^ 2) η := by
  have hd := (hasDerivAt_id' η).div ((hasDerivAt_id' η).const_sub (1 : ℝ)) hη1
  exact hd.congr_deriv (by ring)

private theorem kappa_integrand_eq {η₀ : ℝ} (hη₀0 : 0 < η₀) (hη₀1 : η₀ < 1 / 2) :
    kappaFn η₀ = (1 / 2) * (
      (-1) - ((η₀ / (1 - η₀)) * (1 - binaryEntropy η₀) +
        (η₀ * Real.log (η₀ / (1 - η₀)) + Real.log (1 - η₀)) / Real.log 2) +
      (1 / Real.log 2) * ∫ x in (η₀ / (1 - η₀))..1, (-Real.log x) / (1 + x)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let Φ : ℝ → ℝ := fun η =>
    (η / (1 - η)) * (1 - binaryEntropy η) +
      (η * Real.log (η / (1 - η)) + Real.log (1 - η)) / Real.log 2
  have hΦ_deriv : ∀ η ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Φ
        ((1 - binaryEntropy η) / (1 - η) ^ 2 + Real.log (η / (1 - η)) / ((1 - η) * Real.log 2)) η := by
    intro η hη
    have hη0 : 0 < η := hη.1
    have hη1 : 0 < 1 - η := by linarith [hη.2]
    have hdiv := hasDerivAt_div_one_sub hη1.ne'
    have hbe := hasDerivAt_binaryEntropy hη0 hη.2
    have hpart1 : HasDerivAt (fun t : ℝ => (t / (1 - t)) * (1 - binaryEntropy t))
        ((1 / (1 - η) ^ 2) * (1 - binaryEntropy η) +
          (η / (1 - η)) * (-(Real.log ((1 - η) / η) / Real.log 2))) η :=
      hdiv.mul (hbe.const_sub 1)
    have hlogq : HasDerivAt (fun t : ℝ => Real.log (t / (1 - t)))
        ((η / (1 - η))⁻¹ * (1 / (1 - η) ^ 2)) η := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log (div_pos hη0 hη1).ne').comp η hdiv
    have hmulq : HasDerivAt (fun t : ℝ => t * Real.log (t / (1 - t)))
        (1 * Real.log (η / (1 - η)) + η * ((η / (1 - η))⁻¹ * (1 / (1 - η) ^ 2))) η :=
      (hasDerivAt_id' η).mul hlogq
    have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - η)⁻¹ * (-1)) η := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hη1.ne').comp η ((hasDerivAt_id' η).const_sub 1)
    have hpart2 := (hmulq.add hlog1).div_const (Real.log 2)
    refine (hpart1.add hpart2).congr_deriv ?_
    have hlog_inv : Real.log ((1 - η) / η) = -Real.log (η / (1 - η)) := by
      rw [Real.log_div hη1.ne' hη0.ne', Real.log_div hη0.ne' hη1.ne']
      ring
    rw [hlog_inv]
    field_simp [hη0.ne', hη1.ne', hlog2.ne']
    ring
  have hsubst : ∫ η in η₀..(1 / 2 : ℝ), (-Real.log (η / (1 - η))) / (1 - η) =
      ∫ x in (η₀ / (1 - η₀))..1, (-Real.log x) / (1 + x) := by
    have hf_cont : ContinuousOn (fun t : ℝ => t / (1 - t)) (uIcc η₀ (1 / 2 : ℝ)) := by
      rw [uIcc_of_le hη₀1.le]
      exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
        (fun η hx => by change (1 : ℝ) - η ≠ 0; linarith [hx.2])
    have h1 : ∀ η ∈ Set.Ioo (min η₀ (1 / 2 : ℝ)) (max η₀ (1 / 2 : ℝ)),
        HasDerivWithinAt (fun t : ℝ => t / (1 - t)) (1 / (1 - η) ^ 2) (Set.Ioi η) η := by
      intro η hη
      rw [min_eq_left hη₀1.le, max_eq_right hη₀1.le] at hη
      exact (hasDerivAt_div_one_sub (by linarith [hη.2])).hasDerivWithinAt
    have h2 : ContinuousOn (fun η : ℝ => 1 / (1 - η) ^ 2) (uIcc η₀ (1 / 2 : ℝ)) := by
      rw [uIcc_of_le hη₀1.le]
      exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun η hx => by change ((1 : ℝ) - η) ^ 2 ≠ 0; nlinarith [hx.2])
    have h3 : ContinuousOn (fun x : ℝ => (-Real.log x) / (1 + x))
        ((fun t : ℝ => t / (1 - t)) '' uIcc η₀ (1 / 2 : ℝ)) := by
      intro x hx
      rcases hx with ⟨η, hη, rfl⟩
      rw [uIcc_of_le hη₀1.le] at hη
      have hη0 : 0 < η := lt_of_lt_of_le hη₀0 hη.1
      have hη1 : 0 < 1 - η := by linarith [hη.2]
      have hx0 : 0 < η / (1 - η) := div_pos hη0 hη1
      exact (((Real.continuousAt_log hx0.ne').neg).div
        (continuousAt_const.add continuousAt_id) (by change (1 : ℝ) + η / (1 - η) ≠ 0; linarith)).continuousWithinAt
    have hcomp := integral_comp_mul_deriv'' hf_cont h1 h2 h3
    have hhalf : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    rw [hhalf] at hcomp
    rw [← hcomp]
    apply integral_congr
    intro η hη
    rw [uIcc_of_le hη₀1.le] at hη
    have hη1 : 1 - η ≠ 0 := by linarith [hη.2]
    dsimp only [Function.comp_apply]
    field_simp [hη1]
    ring
  have hc1 : ContinuousOn (fun η : ℝ => (1 - binaryEntropy η) / (1 - η) ^ 2) (Set.Icc η₀ (1 / 2)) :=
    (continuousOn_const.sub (continuousOn_binaryEntropy.mono fun x (hx : x ∈ Set.Icc η₀ (1 / 2)) =>
      ⟨le_trans hη₀0.le hx.1, by linarith [hx.2]⟩)).div
      ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun x hx => by change ((1 : ℝ) - x) ^ 2 ≠ 0; nlinarith [hx.2])
  have hc2 : ContinuousOn (fun η : ℝ => Real.log (η / (1 - η)) / ((1 - η) * Real.log 2))
      (Set.Icc η₀ (1 / 2)) := by
    have hq : ContinuousOn (fun η : ℝ => η / (1 - η)) (Set.Icc η₀ (1 / 2)) :=
      continuousOn_id.div (continuousOn_const.sub continuousOn_id)
        (fun x hx => by change (1 : ℝ) - x ≠ 0; linarith [hx.2])
    exact (Real.continuousOn_log.comp hq fun x (hx : x ∈ Set.Icc η₀ (1 / 2)) =>
      (div_pos (lt_of_lt_of_le hη₀0 hx.1) (by linarith [hx.2])).ne').div
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
      (fun x hx => by change ((1 : ℝ) - x) * Real.log 2 ≠ 0; exact mul_ne_zero (by linarith [hx.2]) hlog2.ne')
  have hftc : ∫ η in η₀..(1 / 2 : ℝ),
      ((1 - binaryEntropy η) / (1 - η) ^ 2 + Real.log (η / (1 - η)) / ((1 - η) * Real.log 2)) =
      Φ (1 / 2) - Φ η₀ := by
    apply integral_eq_sub_of_hasDerivAt (a := η₀) (b := 1 / 2)
    · intro η hη
      rw [uIcc_of_le hη₀1.le] at hη
      exact hΦ_deriv η ⟨lt_of_lt_of_le hη₀0 hη.1, by linarith [hη.2]⟩
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hη₀1.le]
      exact hc1.add hc2
  have hint1 : IntervalIntegrable (fun η : ℝ => (1 - binaryEntropy η) / (1 - η) ^ 2) volume η₀ (1 / 2) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hη₀1.le]; exact hc1
  have hint2 : IntervalIntegrable (fun η : ℝ => Real.log (η / (1 - η)) / ((1 - η) * Real.log 2))
      volume η₀ (1 / 2) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hη₀1.le]; exact hc2
  rw [integral_add hint1 hint2] at hftc
  have hneg : ∫ η in η₀..(1 / 2 : ℝ), Real.log (η / (1 - η)) / ((1 - η) * Real.log 2) =
      -(1 / Real.log 2) * ∫ η in η₀..(1 / 2 : ℝ), (-Real.log (η / (1 - η))) / (1 - η) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro η hη
    rw [uIcc_of_le hη₀1.le] at hη
    have hη1 : 1 - η ≠ 0 := by linarith [hη.2]
    field_simp [hη1, hlog2.ne']
  have hΦ_half : Φ (1 / 2) = -1 := by
    simp only [Φ, binaryEntropy_half, sub_self, mul_zero, zero_add]
    have h1 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    have h2 : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
    rw [h1, Real.log_one, mul_zero, zero_add, h2, Real.log_inv]
    exact neg_div_self hlog2.ne'
  rw [hneg, hsubst, hΦ_half] at hftc
  unfold kappaFn
  linarith

/-- Exact evaluation of the layer-cake integral: `lim_{η₀ → 0^+} κ(η₀) = π^2 / (24 ln 2) - 1/2`. -/
theorem tendsto_kappaFn : Tendsto kappaFn (𝓝[>] 0) (𝓝 kappaInt) := by
  have hq0 : Tendsto (fun η : ℝ => η / (1 - η)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun η : ℝ => η / (1 - η)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by change (1 : ℝ) - 0 ≠ 0; norm_num)
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hΦ_zero : Tendsto (fun η : ℝ =>
      (η / (1 - η)) * (1 - binaryEntropy η) +
        (η * Real.log (η / (1 - η)) + Real.log (1 - η)) / Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => (η / (1 - η)) * (1 - binaryEntropy η)) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun η : ℝ => 1 - binaryEntropy η) (𝓝[>] 0) (𝓝 1) := by
        have hcont : ContinuousWithinAt binaryEntropy (Set.Icc 0 1) 0 :=
          continuousOn_binaryEntropy 0 ⟨le_rfl, zero_le_one⟩
        have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 := by
          rw [nhdsWithin_le_iff]
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx1 hx2
          exact ⟨le_of_lt hx1, le_of_lt hx2⟩
        have h0 := hcont.tendsto.mono_left hsub
        rw [binaryEntropy_zero] at h0
        simpa using tendsto_const_nhds.sub h0
      simpa using hq0.mul hb
    have h2 : Tendsto (fun η : ℝ => (η * Real.log (η / (1 - η)) + Real.log (1 - η)) / Real.log 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun η : ℝ => η * Real.log η) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hlog1 : Tendsto (fun η : ℝ => Real.log (1 - η)) (𝓝[>] 0) (𝓝 0) := by
        have hsub : ContinuousAt (fun η : ℝ => (1 : ℝ) - η) 0 :=
          continuousAt_const.sub continuousAt_id
        have hcont : ContinuousAt (fun η : ℝ => Real.log ((1 : ℝ) - η)) 0 :=
          (Real.continuousAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp hsub
        simpa [Real.log_one] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hcomb : Tendsto (fun η : ℝ =>
          (η * Real.log η - η * Real.log (1 - η) + Real.log (1 - η)) / Real.log 2)
          (𝓝[>] 0) (𝓝 0) := by
        have h := ((hmul.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hlog1)).add hlog1).div_const
          (Real.log 2)
        simpa using h
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with η hη0 hη1
      have hη0' : 0 < η := hη0
      have hη1' : η < 1 := hη1
      rw [Real.log_div hη0'.ne' (by linarith)]
      ring
    simpa using h1.add h2
  have hq_tend : Tendsto (fun η₀ : ℝ => η₀ / (1 - η₀)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hq0, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with η₀ h0 h1
    have h0' : 0 < η₀ := h0
    have h1' : η₀ < 1 := h1
    exact div_pos h0' (sub_pos.mpr h1')
  have hint_tend := tendsto_integral_neg_log_div_one_add.comp hq_tend
  have hrhs : Tendsto (fun η₀ : ℝ => (1 / 2) * (
      (-1) - ((η₀ / (1 - η₀)) * (1 - binaryEntropy η₀) +
        (η₀ * Real.log (η₀ / (1 - η₀)) + Real.log (1 - η₀)) / Real.log 2) +
      (1 / Real.log 2) * ∫ x in (η₀ / (1 - η₀))..1, (-Real.log x) / (1 + x)))
      (𝓝[>] 0) (𝓝 ((1 / 2) * ((-1) - 0 + (1 / Real.log 2) * (Real.pi ^ 2 / 12)))) :=
    ((tendsto_const_nhds.sub hΦ_zero).add (hint_tend.const_mul _)).const_mul _
  have hval : (1 / 2) * ((-1) - 0 + (1 / Real.log 2) * (Real.pi ^ 2 / 12)) = kappaInt := by
    unfold kappaInt
    ring
  rw [hval] at hrhs
  refine hrhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with η₀ h0 h1
  have h0' : 0 < η₀ := h0
  have h1' : η₀ < 1 / 2 := h1
  exact (kappa_integrand_eq h0' h1').symm

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
