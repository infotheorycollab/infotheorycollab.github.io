import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Channel
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Density

/-!
# The Cheraghchi--Ribeiro entropy lift for the single-duplication channel

For an output run of length `L` put

`h_L = L h(p)/(1+p) + ∫_0^1 N_L(τ) dτ / (-τ log(1-τ))`,
`N_L(τ) = v(1-pτ)^L + v(1-qτ)^L - v(1-τ)^L - 1`,

where `v(y)` is the root in `[0,1]` of `q v + p v² = y` (`q = 1-p`); here `V p u = v(1-u)`.
Then `E[h_{S} | input run n] = H(W_n)` on every row (the entropy lift), and `e^{-h_L}` is
completely monotone, hence a Hausdorff moment sequence.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

open InfoTheory.Problems.BinaryDuplicationChannel
open InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity (nab CM hausdorff den_pos den_ge
  bern log_choose_integral)

variable {p : ℝ}

/-! ### The principal inverse `v` of `w(z) = q z + p z²` -/

/-- `√((1+p)² - 4 p u)`. -/
noncomputable def rt (p u : ℝ) : ℝ := Real.sqrt ((1 + p) ^ 2 - 4 * p * u)

/-- `V p u = v(1-u)`: the root in `[0,1]` of `(1-p) x + p x² = 1 - u`. -/
noncomputable def V (p u : ℝ) : ℝ := (rt p u - (1 - p)) / (2 * p)

lemma rt_sq (h0 : 0 < p) (h1 : p < 1) {u : ℝ} (hu : u ≤ 1) :
    rt p u ^ 2 = (1 + p) ^ 2 - 4 * p * u :=
  Real.sq_sqrt (by nlinarith [mul_nonneg h0.le (sub_nonneg.2 hu), sq_nonneg (1 - p)])

lemma rt_ge (h0 : 0 < p) (h1 : p < 1) {u : ℝ} (hu : u ≤ 1) : 1 - p ≤ rt p u :=
  calc 1 - p = Real.sqrt ((1 - p) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ rt p u := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h0.le (sub_nonneg.2 hu)])

lemma rt_le (h0 : 0 < p) {u : ℝ} (hu : 0 ≤ u) : rt p u ≤ 1 + p :=
  calc rt p u ≤ Real.sqrt ((1 + p) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h0.le hu])
    _ = 1 + p := Real.sqrt_sq (by linarith)

lemma one_sub_V (h0 : 0 < p) (h1 : p < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - V p u = 2 * u / (1 + p + rt p u) := by
  have hs := rt_sq h0 h1 hu1
  have hr := rt_ge h0 h1 hu1
  have hp2 : 2 * p ≠ 0 := (mul_pos two_pos h0).ne'
  have e : 1 - V p u = (1 + p - rt p u) / (2 * p) := by
    unfold V
    rw [eq_div_iff hp2, sub_mul, div_mul_cancel₀ _ hp2]; ring
  rw [e, div_eq_div_iff hp2 (by linarith)]
  linear_combination -hs

lemma one_sub_V_nonneg (h0 : 0 < p) (h1 : p < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ 1 - V p u := by
  rw [one_sub_V h0 h1 hu0 hu1]
  have := rt_ge h0 h1 hu1
  exact div_nonneg (by linarith) (by linarith)

lemma one_sub_V_le (h0 : 0 < p) (h1 : p < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - V p u ≤ 2 * u := by
  rw [one_sub_V h0 h1 hu0 hu1]
  have := rt_ge h0 h1 hu1
  exact div_le_self (by linarith) (by linarith)

lemma V_nonneg (h0 : 0 < p) (h1 : p < 1) {u : ℝ} (hu1 : u ≤ 1) : 0 ≤ V p u :=
  div_nonneg (sub_nonneg.2 (rt_ge h0 h1 hu1)) (by linarith)

lemma V_le_one (h0 : 0 < p) (h1 : p < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : V p u ≤ 1 := by
  have := one_sub_V_nonneg h0 h1 hu0 hu1; linarith

/-- `w(v(y)) = y`. -/
lemma V_eq (h0 : 0 < p) (h1 : p < 1) {u : ℝ} (hu1 : u ≤ 1) :
    (1 - p) * V p u + p * V p u ^ 2 = 1 - u := by
  have hs := rt_sq h0 h1 hu1
  have hp : p ≠ 0 := h0.ne'
  have e1 : (1 - p) * V p u + p * V p u ^ 2 = (rt p u ^ 2 - (1 - p) ^ 2) / (4 * p) := by
    unfold V; field_simp; ring
  rw [e1, hs, div_eq_iff (by positivity)]; ring

lemma sq_one_sub_V_le (h0 : 0 < p) (h1 : p < 1) {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hut : u ≤ t) : (1 - V p u) ^ 2 ≤ 4 * t ^ 2 :=
  calc (1 - V p u) ^ 2 ≤ (2 * t) ^ 2 :=
        pow_le_pow_left₀ (one_sub_V_nonneg h0 h1 hu0 hu1)
          ((one_sub_V_le h0 h1 hu0 hu1).trans (by linarith)) 2
    _ = 4 * t ^ 2 := by ring

/-! ### The function `h_L` -/

/-- Numerator `N_L(τ)`. -/
noncomputable def Nd (p : ℝ) (L : ℕ) (t : ℝ) : ℝ :=
  V p (p * t) ^ L + V p ((1 - p) * t) ^ L - V p t ^ L - 1

/-- `g(L) = ∫_0^1 N_L(τ) dτ / (-τ log(1-τ))`. -/
noncomputable def gC (p : ℝ) (L : ℕ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, Nd p L t / -(t * Real.log (1 - t))

/-- `h_L = L h(p)/(1+p) + g(L)` (nats). -/
noncomputable def hL (p : ℝ) (L : ℕ) : ℝ := L * Real.binEntropy p / (1 + p) + gC p L

/-- `b_L = -h_L`, the logarithm of the moment sequence. -/
noncomputable def bL (p : ℝ) (L : ℕ) : ℝ := -hL p L

lemma fpow_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (L : ℕ) :
    0 ≤ y ^ L - 1 + L * (1 - y) ∧ y ^ L - 1 + L * (1 - y) ≤ (L : ℝ) ^ 2 * (1 - y) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hb := bern hy0 L
    have hb0 : 0 ≤ 1 - y ^ L := sub_nonneg.2 (pow_le_one₀ hy0 hy1)
    have h1y : 0 ≤ 1 - y := by linarith
    have e : y ^ (L + 1) - 1 + ((L + 1 : ℕ) : ℝ) * (1 - y) =
        (y ^ L - 1 + L * (1 - y)) + (1 - y) * (1 - y ^ L) := by push_cast; ring
    rw [e]
    have hL := Nat.cast_nonneg (α := ℝ) L
    constructor
    · nlinarith [ih.1, mul_nonneg h1y hb0]
    · have h2 := mul_le_mul_of_nonneg_left hb h1y
      have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ L + 1) (sq_nonneg (1 - y))
      push_cast
      nlinarith [ih.2]

lemma N_abs {a b c t p : ℝ} (L : ℕ) (h0 : 0 < p)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (xa : (1 - a) ^ 2 ≤ 4 * t ^ 2) (xb : (1 - b) ^ 2 ≤ 4 * t ^ 2) (xc : (1 - c) ^ 2 ≤ 4 * t ^ 2)
    (hΔ : (a + b - c - 1) * (1 + p) = p * ((1 - c) ^ 2 - (1 - a) ^ 2 - (1 - b) ^ 2)) :
    |a ^ L + b ^ L - c ^ L - 1| ≤ 12 * ((L : ℝ) ^ 2 + L) * t ^ 2 := by
  have fa := fpow_bounds a0 a1 L
  have fb := fpow_bounds b0 b1 L
  have fc := fpow_bounds c0 c1 L
  have hL := Nat.cast_nonneg (α := ℝ) L
  have hp1 : 0 < 1 + p := by linarith
  have hE : |(1 - c) ^ 2 - (1 - a) ^ 2 - (1 - b) ^ 2| ≤ 12 * t ^ 2 := by
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (1 - c), sq_nonneg t]
  have hD : |a + b - c - 1| ≤ 12 * t ^ 2 := by
    have e : a + b - c - 1 = p / (1 + p) * ((1 - c) ^ 2 - (1 - a) ^ 2 - (1 - b) ^ 2) := by
      rw [div_mul_eq_mul_div, eq_div_iff hp1.ne']; exact hΔ
    rw [e, abs_mul, abs_of_nonneg (div_nonneg h0.le hp1.le)]
    have : p / (1 + p) ≤ 1 := by rw [div_le_one hp1]; linarith
    calc p / (1 + p) * |(1 - c) ^ 2 - (1 - a) ^ 2 - (1 - b) ^ 2|
        ≤ 1 * |(1 - c) ^ 2 - (1 - a) ^ 2 - (1 - b) ^ 2| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hE
  have e : a ^ L + b ^ L - c ^ L - 1 = (a ^ L - 1 + L * (1 - a)) + (b ^ L - 1 + L * (1 - b)) -
      (c ^ L - 1 + L * (1 - c)) + L * (a + b - c - 1) := by ring
  rw [e]
  have hLD : |(L : ℝ) * (a + b - c - 1)| ≤ L * (12 * t ^ 2) := by
    rw [abs_mul, abs_of_nonneg hL]; exact mul_le_mul_of_nonneg_left hD hL
  rw [abs_le] at hLD ⊢
  have s1 := mul_le_mul_of_nonneg_left xa (sq_nonneg (L : ℝ))
  have s2 := mul_le_mul_of_nonneg_left xb (sq_nonneg (L : ℝ))
  have s3 := mul_le_mul_of_nonneg_left xc (sq_nonneg (L : ℝ))
  have s4 := mul_nonneg (sq_nonneg (L : ℝ)) (sq_nonneg t)
  constructor <;> nlinarith [fa.1, fa.2, fb.1, fb.2, fc.1, fc.2, hLD.1, hLD.2]

/-- Arguments of `V` in the numerator. -/
lemma args (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ p * t ∧ p * t ≤ 1 ∧ p * t ≤ t ∧ 0 ≤ (1 - p) * t ∧ (1 - p) * t ≤ 1 ∧ (1 - p) * t ≤ t := by
  obtain ⟨t0, t1⟩ := ht
  refine ⟨by positivity, by nlinarith, by nlinarith, mul_nonneg (by linarith) t0.le, by nlinarith,
    by nlinarith⟩

lemma Nd_bound (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (L : ℕ) :
    |Nd p L t| ≤ 12 * ((L : ℝ) ^ 2 + L) * t ^ 2 := by
  obtain ⟨u1, u1', u1t, u2, u2', u2t⟩ := args h0 h1 ht
  have t0 := ht.1.le
  have t1 := ht.2.le
  have ea := V_eq h0 h1 u1'
  have eb := V_eq h0 h1 u2'
  have ec := V_eq h0 h1 t1
  exact N_abs L h0 (V_nonneg h0 h1 u1') (V_le_one h0 h1 u1 u1') (V_nonneg h0 h1 u2')
    (V_le_one h0 h1 u2 u2') (V_nonneg h0 h1 t1) (V_le_one h0 h1 t0 t1)
    (sq_one_sub_V_le h0 h1 u1 u1' u1t) (sq_one_sub_V_le h0 h1 u2 u2' u2t)
    (sq_one_sub_V_le h0 h1 t0 t1 le_rfl) (by linear_combination ea + eb - ec)

lemma Nd_meas (p : ℝ) (L : ℕ) : Measurable fun t => Nd p L t / -(t * Real.log (1 - t)) := by
  unfold Nd V rt; fun_prop

lemma Nd_div_bound (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (L : ℕ) :
    ‖Nd p L t / -(t * Real.log (1 - t))‖ ≤ 12 * ((L : ℝ) ^ 2 + L) := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (den_pos ht), div_le_iff₀ (den_pos ht)]
  exact (Nd_bound h0 h1 ht L).trans (mul_le_mul_of_nonneg_left (den_ge ht) (by positivity))

lemma Nd_int (h0 : 0 < p) (h1 : p < 1) (L : ℕ) :
    IntegrableOn (fun t => Nd p L t / -(t * Real.log (1 - t))) (Set.Ioo 0 1) :=
  Integrable.of_bound (Nd_meas p L).aestronglyMeasurable (12 * ((L : ℝ) ^ 2 + L))
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun _ ht => Nd_div_bound h0 h1 ht L))

/-! ### Binomial weights and the entropy lift -/

/-- Binomial weight `C(n,k) p^k (1-p)^(n-k)`. -/
noncomputable def bwt (p : ℝ) (n k : ℕ) : ℝ := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

lemma bwt_sum_pow (n : ℕ) (y : ℝ) :
    ∑ k ∈ range (n + 1), bwt p n k * y ^ k = (p * y + (1 - p)) ^ n := by
  rw [add_pow]; exact sum_congr rfl fun k _ => by unfold bwt; ring

lemma bwt_sum_pow' (n : ℕ) (y : ℝ) :
    ∑ k ∈ range (n + 1), bwt p n k * y ^ (n - k) = (p + (1 - p) * y) ^ n := by
  rw [add_pow]; exact sum_congr rfl fun k _ => by unfold bwt; rw [mul_pow]; ring

lemma bwt_sum_one (n : ℕ) : ∑ k ∈ range (n + 1), bwt p n k = 1 := by
  have := bwt_sum_pow (p := p) n 1
  simp only [one_pow, mul_one, add_sub_cancel] at this
  exact this

lemma bwt_V (h0 : 0 < p) (h1 : p < 1) {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    ∑ k ∈ range (n + 1), bwt p n k * V p u ^ (n + k) = (1 - u) ^ n := by
  have e : ∀ k ∈ range (n + 1), bwt p n k * V p u ^ (n + k) =
      V p u ^ n * (bwt p n k * V p u ^ k) := fun k _ => by rw [pow_add]; ring
  rw [sum_congr rfl e, ← mul_sum, bwt_sum_pow, ← mul_pow, ← V_eq h0 h1 hu1]; ring

/-- Row average of the numerator. -/
lemma Nd_row (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∑ k ∈ range (n + 1), bwt p n k * Nd p (n + k) t =
      (1 - p * t) ^ n + (1 - (1 - p) * t) ^ n - (1 - t) ^ n - 1 := by
  obtain ⟨u1, u1', -, u2, u2', -⟩ := args h0 h1 ht
  unfold Nd
  simp_rw [mul_sub, mul_add, mul_one]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, bwt_V h0 h1 u1' n, bwt_V h0 h1 u2' n,
    bwt_V h0 h1 ht.2.le n, bwt_sum_one]

lemma logC_point (n : ℕ) (t D : ℝ) :
    ∑ k ∈ range (n + 1), bwt p n k * ((1 - (1 - t) ^ (n - k)) * (1 - (1 - t) ^ k) / D) =
      -(((1 - p * t) ^ n + (1 - (1 - p) * t) ^ n - (1 - t) ^ n - 1) / D) := by
  have e : ∀ k ∈ range (n + 1), bwt p n k * ((1 - (1 - t) ^ (n - k)) * (1 - (1 - t) ^ k) / D) =
      (bwt p n k - bwt p n k * (1 - t) ^ (n - k) - bwt p n k * (1 - t) ^ k +
        (1 - t) ^ n * bwt p n k) / D := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have : (1 - t) ^ (n - k) * (1 - t) ^ k = (1 - t) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [← this]; ring
  rw [sum_congr rfl e, ← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    bwt_sum_one, bwt_sum_pow, bwt_sum_pow',
    show p * (1 - t) + (1 - p) = 1 - p * t by ring,
    show p + (1 - p) * (1 - t) = 1 - (1 - p) * t by ring]
  ring

lemma logC_row (n : ℕ) :
    ∑ k ∈ range (n + 1), bwt p n k * Real.log (n.choose k) =
      -∫ t in Set.Ioo (0 : ℝ) 1,
        ((1 - p * t) ^ n + (1 - (1 - p) * t) ^ n - (1 - t) ^ n - 1) / -(t * Real.log (1 - t)) := by
  have hk : ∀ k ∈ range (n + 1), bwt p n k * Real.log (n.choose k) =
      ∫ t in Set.Ioo (0 : ℝ) 1, bwt p n k *
        ((1 - (1 - t) ^ (n - k)) * (1 - (1 - t) ^ k) / -(t * Real.log (1 - t))) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [integral_const_mul, (log_choose_integral (n - k) k).2, Nat.sub_add_cancel hkn]
  rw [sum_congr rfl hk, ← integral_finsetSum _ fun k _ =>
    ((log_choose_integral (n - k) k).1.const_mul (bwt p n k)), ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ => logC_point n t _

lemma gC_row (h0 : 0 < p) (h1 : p < 1) (n : ℕ) :
    ∑ k ∈ range (n + 1), bwt p n k * gC p (n + k) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ((1 - p * t) ^ n + (1 - (1 - p) * t) ^ n - (1 - t) ^ n - 1) / -(t * Real.log (1 - t)) := by
  unfold gC
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => (Nd_int h0 h1 (n + k)).const_mul (bwt p n k)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [← Nd_row h0 h1 ht n, sum_div]
  exact sum_congr rfl fun k _ => by rw [mul_div_assoc]

lemma bwt_pos (h0 : 0 < p) (h1 : p < 1) {n k : ℕ} (hk : k ≤ n) : 0 < bwt p n k := by
  have hq : 0 < 1 - p := by linarith
  have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  unfold bwt; positivity

lemma W_row (r : ℕ) (f : ℕ → ℝ) :
    HasSum (fun s => W p r s * f s) (∑ k ∈ range (r + 1 + 1), bwt p (r + 1) k * f (r + k)) :=
  W_hasSum_mul r f

/-- **Entropy lift.**  On every row, `E[b_{S}] = E[log W(S)] = -H(W_r)`, and `H(W_r) ≤ log(r+2)`. -/
theorem bL_row (h0 : 0 < p) (h1 : p < 1) (r : ℕ) :
    ∃ h : ℝ, HasSum (fun s => W p r s * Real.log (W p r s)) h ∧
      HasSum (fun s => W p r s * bL p (s + 1)) h ∧ -Real.log ((r + 2 : ℕ) : ℝ) ≤ h := by
  have hq : 0 < 1 - p := by linarith
  set n := r + 1 with hn
  have hW : ∀ k ∈ range (n + 1), W p r (r + k) = bwt p n k := fun k hk => by
    have : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [W_eq (by omega), bwt, show r + k - r = k by omega, show 2 * r + 1 - (r + k) = n - k by omega]
  have hs1 := bwt_sum_one (p := p) n
  have hs2 : ∑ k ∈ range (n + 1), bwt p n k * (k : ℝ) = n * p := binom_mean n
  -- the entropy sum
  have L1 : ∑ k ∈ range (n + 1), bwt p n k * Real.log (bwt p n k) =
      ∑ k ∈ range (n + 1), bwt p n k * Real.log (n.choose k) + n * p * Real.log p +
        (n - n * p) * Real.log (1 - p) := by
    have e : ∀ k ∈ range (n + 1), bwt p n k * Real.log (bwt p n k) =
        bwt p n k * Real.log (n.choose k) + bwt p n k * (k : ℝ) * Real.log p +
          ((n : ℝ) * bwt p n k - bwt p n k * (k : ℝ)) * Real.log (1 - p) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
      have : Real.log (bwt p n k) = Real.log (n.choose k) + k * Real.log p +
          ((n : ℝ) - k) * Real.log (1 - p) := by
        unfold bwt
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow, Real.log_pow, Nat.cast_sub hkn]
      rw [this]; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib,
      ← mul_sum, hs1, hs2]
    ring
  -- the dual sum
  have L2 : ∑ k ∈ range (n + 1), bwt p n k * bL p (n + k) =
      -(Real.binEntropy p / (1 + p) * (n + n * p)) -
        ∑ k ∈ range (n + 1), bwt p n k * gC p (n + k) := by
    have e : ∀ k ∈ range (n + 1), bwt p n k * bL p (n + k) =
        -(Real.binEntropy p / (1 + p)) * ((n : ℝ) * bwt p n k + bwt p n k * (k : ℝ)) -
          bwt p n k * gC p (n + k) := by
      intro k _
      unfold bL hL; push_cast; ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, hs1, hs2]
    ring
  have L3 := gC_row h0 h1 n
  have L4 := logC_row (p := p) n
  have hent : Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]; ring
  have hp1 : (1 + p) ≠ 0 := by linarith
  refine ⟨∑ k ∈ range (n + 1), bwt p n k * Real.log (bwt p n k), ?_, ?_, ?_⟩
  · have := W_row (p := p) r (fun s => Real.log (W p r s))
    convert this using 1
    exact sum_congr rfl fun k hk => by rw [hW k hk]
  · have := W_row (p := p) r (fun s => bL p (s + 1))
    convert this using 1
    refine Eq.trans ?_ (sum_congr rfl fun k _ => by rw [show r + k + 1 = n + k by omega])
    rw [L1, L2, L3, L4, hent]
    field_simp
    ring
  · -- `H(W_r) ≤ log (r + 2)`
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk : ∀ k ∈ range (n + 1), bwt p n k - ((n : ℝ) + 1)⁻¹ ≤
        bwt p n k * Real.log ((n : ℝ) + 1) + bwt p n k * Real.log (bwt p n k) := by
      intro k hk
      have hb := bwt_pos h0 h1 (Nat.lt_succ_iff.1 (mem_range.1 hk))
      have h2 := Real.one_sub_inv_le_log_of_pos (mul_pos hN hb)
      rw [Real.log_mul hN.ne' hb.ne'] at h2
      have e : bwt p n k * (1 - (((n : ℝ) + 1) * bwt p n k)⁻¹) = bwt p n k - ((n : ℝ) + 1)⁻¹ := by
        rw [mul_inv, mul_sub, mul_one]; field_simp
      rw [← e, ← mul_add]
      exact mul_le_mul_of_nonneg_left h2 hb.le
    have h3 := sum_le_sum hk
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hs1, sum_const, card_range, nsmul_eq_mul]
      at h3
    have h4 : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹ = 1 := by push_cast; field_simp
    have h5 : ((r + 2 : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [hn]; push_cast; ring
    rw [h5]
    linarith

/-! ### Complete monotonicity -/

lemma Nd_iter (t : ℝ) (j s : ℕ) :
    nab^[j + 1] (fun L => Nd p L t) s =
      V p (p * t) ^ s * (1 - V p (p * t)) ^ (j + 1) +
        V p ((1 - p) * t) ^ s * (1 - V p ((1 - p) * t)) ^ (j + 1) -
          V p t ^ s * (1 - V p t) ^ (j + 1) := by
  induction j generalizing s with
  | zero => simp only [zero_add, Function.iterate_one, nab, Nd]; ring
  | succ j ih => rw [Function.iterate_succ_apply', nab, ih, ih]; ring

lemma gC_iter (h0 : 0 < p) (h1 : p < 1) (n s : ℕ) :
    IntegrableOn (fun t => nab^[n] (fun L => Nd p L t) s / -(t * Real.log (1 - t)))
      (Set.Ioo 0 1) ∧
    nab^[n] (gC p) s =
      ∫ t in Set.Ioo (0 : ℝ) 1, nab^[n] (fun L => Nd p L t) s / -(t * Real.log (1 - t)) := by
  induction n generalizing s with
  | zero => exact ⟨Nd_int h0 h1 s, rfl⟩
  | succ n ih =>
    have e : ∀ t : ℝ, nab^[n + 1] (fun L => Nd p L t) s / -(t * Real.log (1 - t)) =
        nab^[n] (fun L => Nd p L t) s / -(t * Real.log (1 - t)) -
          nab^[n] (fun L => Nd p L t) (s + 1) / -(t * Real.log (1 - t)) := fun t => by
      rw [Function.iterate_succ_apply', nab, sub_div]
    simp_rw [e]
    refine ⟨(ih s).1.sub (ih (s + 1)).1, ?_⟩
    rw [integral_sub (ih s).1 (ih (s + 1)).1, Function.iterate_succ_apply', nab, (ih s).2,
      (ih (s + 1)).2]

/-- Linear change of variables on `(0,1)`. -/
lemma setIntegral_comp_mul_Ioo {x : ℝ} (hx : 0 < x) (G : ℝ → ℝ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, G (x * t) = x⁻¹ * ∫ u in Set.Ioo (0 : ℝ) x, G u := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_comp_mul_left (f := G) hx.ne', mul_zero, mul_one, smul_eq_mul]

/-- `φ(y) = y^s (1-y)^(k+2)`. -/
noncomputable def phi (k s : ℕ) (y : ℝ) : ℝ := y ^ s * (1 - y) ^ (k + 2)

lemma phi_nonneg {k s : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ phi k s y :=
  mul_nonneg (pow_nonneg hy0 s) (pow_nonneg (by linarith) _)

lemma phi_le {k s : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : phi k s y ≤ (1 - y) ^ 2 := by
  have hy' : 0 ≤ 1 - y := by linarith
  have a := pow_le_one₀ hy0 hy1 (n := s)
  have b := pow_le_one₀ hy' (by linarith : 1 - y ≤ 1) (n := k)
  unfold phi
  rw [pow_add]
  calc y ^ s * ((1 - y) ^ k * (1 - y) ^ 2) ≤ 1 * ((1 - y) ^ k * (1 - y) ^ 2) :=
        mul_le_mul_of_nonneg_right a (mul_nonneg (pow_nonneg hy' k) (sq_nonneg _))
    _ ≤ 1 * (1 * (1 - y) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (sq_nonneg _)) zero_le_one
    _ = (1 - y) ^ 2 := by ring

lemma phi_meas (p : ℝ) (k s : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable fun t => phi k s (V p (f t)) := by
  unfold phi V rt; fun_prop

/-- A piece of the iterated difference, `∫_0^1 φ(v(1-xτ)) dτ / (-τ log(1-τ))`. -/
noncomputable def Pc (p : ℝ) (k s : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, phi k s (V p (x * t)) / -(t * Real.log (1 - t))

lemma Pc_int (h0 : 0 < p) (h1 : p < 1) (k s : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    IntegrableOn (fun t => phi k s (V p (x * t)) / -(t * Real.log (1 - t))) (Set.Ioo 0 1) := by
  refine Integrable.of_bound ((phi_meas p k s _ (by fun_prop)).div (by fun_prop)).aestronglyMeasurable
    4 ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
  have u0 : 0 ≤ x * t := mul_nonneg hx0.le ht.1.le
  have u1 : x * t ≤ 1 := by nlinarith [ht.1, ht.2]
  have ut : x * t ≤ t := by nlinarith [ht.1, ht.2]
  have hd := den_pos ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (phi_nonneg (V_nonneg h0 h1 u1)
    (V_le_one h0 h1 u0 u1)) hd.le), div_le_iff₀ hd]
  calc phi k s (V p (x * t)) ≤ (1 - V p (x * t)) ^ 2 := phi_le (V_nonneg h0 h1 u1) (V_le_one h0 h1 u0 u1)
    _ ≤ 4 * t ^ 2 := sq_one_sub_V_le h0 h1 u0 u1 ut
    _ ≤ 4 * -(t * Real.log (1 - t)) := by linarith [den_ge ht]

/-- The `u`-form of a piece is integrable on `(0, x)`. -/
lemma Pu_int (h0 : 0 < p) (h1 : p < 1) (k s : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    IntegrableOn (fun u => phi k s (V p u) / -(u * Real.log (1 - u / x))) (Set.Ioo 0 x) := by
  refine Integrable.of_bound ((phi_meas p k s _ measurable_id).div (by fun_prop)).aestronglyMeasurable
    (4 * x) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => ?_))
  have u1 : u ≤ 1 := by linarith [hu.2]
  have hv : u / x ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hu.1 hx0, (div_lt_one hx0).2 hu.2⟩
  have hd : 0 < -(u * Real.log (1 - u / x)) := by
    have := den_pos hv
    have e : -(u * Real.log (1 - u / x)) = x * -(u / x * Real.log (1 - u / x)) := by
      field_simp
    rw [e]; positivity
  have hd2 : u ^ 2 / x ≤ -(u * Real.log (1 - u / x)) := by
    have := den_ge hv
    have e : -(u * Real.log (1 - u / x)) = x * -(u / x * Real.log (1 - u / x)) := by
      field_simp
    rw [e]
    calc u ^ 2 / x = x * (u / x) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hx0.le
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (phi_nonneg (V_nonneg h0 h1 u1)
    (V_le_one h0 h1 hu.1.le u1)) hd.le), div_le_iff₀ hd]
  calc phi k s (V p u) ≤ (1 - V p u) ^ 2 := phi_le (V_nonneg h0 h1 u1) (V_le_one h0 h1 hu.1.le u1)
    _ ≤ 4 * u ^ 2 := sq_one_sub_V_le h0 h1 hu.1.le u1 le_rfl
    _ = 4 * x * (u ^ 2 / x) := by field_simp
    _ ≤ 4 * x * -(u * Real.log (1 - u / x)) := mul_le_mul_of_nonneg_left hd2 (by positivity)

/-- Change of variables `u = x τ` in a piece. -/
lemma Pc_eq (k s : ℕ) {x : ℝ} (hx0 : 0 < x) :
    Pc p k s x = ∫ u in Set.Ioo (0 : ℝ) x, phi k s (V p u) / -(u * Real.log (1 - u / x)) := by
  unfold Pc
  have e : ∀ t ∈ Set.Ioo (0 : ℝ) 1, phi k s (V p (x * t)) / -(t * Real.log (1 - t)) =
      x * (phi k s (V p (x * t)) / -(x * t * Real.log (1 - x * t / x))) := by
    intro t _
    rw [mul_div_cancel_left₀ t hx0.ne',
      show -(x * t * Real.log (1 - t)) = x * -(t * Real.log (1 - t)) by ring, ← mul_div_assoc,
      mul_div_mul_left _ _ hx0.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo e, integral_const_mul]
  have h := setIntegral_comp_mul_Ioo hx0 (fun u => phi k s (V p u) / -(u * Real.log (1 - u / x)))
  beta_reduce at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]

/-- `-log(1-u) ≤ x (-log(1 - u/x))` for `0 < u < x ≤ 1` (concavity of `log`). -/
lemma log_scale {u x : ℝ} (hu : 0 < u) (hux : u < x) (hx1 : x ≤ 1) :
    -Real.log (1 - u) ≤ x * -Real.log (1 - u / x) := by
  have hx0 : 0 < x := hu.trans hux
  have hv : 0 < 1 - u / x := by rw [sub_pos, div_lt_one hx0]; exact hux
  have := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hv)
    (show (0 : ℝ) ≤ 1 - x by linarith) hx0.le (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at this
  have e : (1 - x) * 1 + x * (1 - u / x) = 1 - u := by field_simp; ring
  rw [e] at this
  rw [mul_neg]
  linarith

/-- Each piece is at most `x` times the full piece. -/
lemma Pc_le (h0 : 0 < p) (h1 : p < 1) (k s : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Pc p k s x ≤ x * Pc p k s 1 := by
  rw [Pc_eq k s hx0, Pc_eq k s one_pos]
  have hg : IntegrableOn (fun u => phi k s (V p u) / -(u * Real.log (1 - u / 1))) (Set.Ioo 0 1) :=
    Pu_int h0 h1 k s one_pos le_rfl
  have hgn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ phi k s (V p u) / -(u * Real.log (1 - u / 1)) := by
    intro u hu
    rw [div_one]
    exact div_nonneg (phi_nonneg (V_nonneg h0 h1 hu.2.le) (V_le_one h0 h1 hu.1.le hu.2.le))
      (den_pos hu).le
  calc ∫ u in Set.Ioo (0 : ℝ) x, phi k s (V p u) / -(u * Real.log (1 - u / x))
      ≤ ∫ u in Set.Ioo (0 : ℝ) x, x * (phi k s (V p u) / -(u * Real.log (1 - u / 1))) := by
        refine setIntegral_mono_on (Pu_int h0 h1 k s hx0 hx1)
          ((hg.mono_set (Set.Ioo_subset_Ioo le_rfl hx1)).const_mul x) measurableSet_Ioo
          fun u hu => ?_
        have hu1 : u < 1 := hu.2.trans_le hx1
        have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu1⟩
        have hφ := phi_nonneg (k := k) (s := s) (V_nonneg h0 h1 hu1.le)
          (V_le_one h0 h1 hu.1.le hu1.le)
        have hd1 := den_pos hu'
        have hls := log_scale hu.1 hu.2 hx1
        rw [div_one, ← mul_div_assoc, div_le_div_iff₀ (by nlinarith [hu.1]) hd1]
        have : -(u * Real.log (1 - u)) ≤ x * -(u * Real.log (1 - u / x)) := by
          nlinarith [hu.1]
        calc phi k s (V p u) * -(u * Real.log (1 - u)) ≤
            phi k s (V p u) * (x * -(u * Real.log (1 - u / x))) :=
              mul_le_mul_of_nonneg_left this hφ
          _ = _ := by ring
    _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, x * (phi k s (V p u) / -(u * Real.log (1 - u / 1))) := by
        refine setIntegral_mono_set (hg.const_mul x) ?_
          (ae_of_all _ fun u hu => Set.Ioo_subset_Ioo le_rfl hx1 hu)
        exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu =>
          mul_nonneg hx0.le (hgn u hu))
    _ = x * ∫ u in Set.Ioo (0 : ℝ) 1, phi k s (V p u) / -(u * Real.log (1 - u / 1)) :=
        integral_const_mul _ _

/-- **Iterated differences of order `≥ 2` of `g` are nonpositive.** -/
theorem gC_diff_nonpos (h0 : 0 < p) (h1 : p < 1) (k s : ℕ) : nab^[k + 2] (gC p) s ≤ 0 := by
  have hq : 0 < 1 - p := by linarith
  rw [(gC_iter h0 h1 (k + 2) s).2]
  have e : ∀ t ∈ Set.Ioo (0 : ℝ) 1, nab^[k + 2] (fun L => Nd p L t) s / -(t * Real.log (1 - t)) =
      phi k s (V p (p * t)) / -(t * Real.log (1 - t)) +
        phi k s (V p ((1 - p) * t)) / -(t * Real.log (1 - t)) -
          phi k s (V p (1 * t)) / -(t * Real.log (1 - t)) := by
    intro t _
    rw [show k + 2 = (k + 1) + 1 by ring, Nd_iter, one_mul]
    unfold phi; ring
  have hA := Pc_int h0 h1 k s h0 h1.le
  have hB := Pc_int h0 h1 k s hq (by linarith)
  have hC := Pc_int h0 h1 k s one_pos le_rfl
  rw [setIntegral_congr_fun measurableSet_Ioo e, integral_sub _ hC, integral_add hA hB]
  · have a := Pc_le h0 h1 k s h0 h1.le
    have b := Pc_le h0 h1 k s hq (by linarith)
    unfold Pc at a b
    linarith
  · exact hA.add hB

lemma gC_zero (p : ℝ) : gC p 0 = 0 := by simp [gC, Nd]

lemma bL_zero (p : ℝ) : bL p 0 = 0 := by simp [bL, hL, gC_zero]

lemma bL_nab2 (p : ℝ) : nab (nab (bL p)) = fun s => -nab (nab (gC p)) s := by
  funext s; simp only [nab, bL, hL]; push_cast; ring

lemma W_le_one (h0 : 0 < p) (h1 : p < 1) (r s : ℕ) : W p r s ≤ 1 :=
  le_hasSum (W_hasSum r) s fun j _ => W_nonneg h0 h1 r j

/-- `b` is nonincreasing, by concavity and the entropy lift. -/
lemma bL_anti (h0 : 0 < p) (h1 : p < 1) (s : ℕ) : 0 ≤ nab (bL p) s := by
  by_contra hneg
  push_neg at hneg
  set δ := -nab (bL p) s with hδ
  have hδ0 : 0 < δ := by linarith
  have hconv : Antitone (nab (bL p)) := antitone_nat_of_succ_le fun k => by
    have h2 := gC_diff_nonpos h0 h1 0 k
    have h3 : nab (nab (bL p)) k = -nab^[0 + 2] (gC p) k := by rw [bL_nab2]; rfl
    have : nab (nab (bL p)) k = nab (bL p) k - nab (bL p) (k + 1) := rfl
    linarith
  have hgrow : ∀ k : ℕ, bL p s + δ * k ≤ bL p (s + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := hconv (Nat.le_add_right s k)
      have h3 : nab (bL p) (s + k) = bL p (s + k) - bL p (s + k + 1) := rfl
      rw [← add_assoc]; push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (-bL p s / δ)
  rw [div_lt_iff₀ hδ0] at hk
  obtain ⟨h, a1, a2, -⟩ := bL_row h0 h1 (s + k)
  have h2 : h ≤ 0 := hasSum_le (fun j => mul_nonpos_of_nonneg_of_nonpos
    (W_nonneg h0 h1 _ j) (Real.log_nonpos (W_nonneg h0 h1 _ j) (W_le_one h0 h1 _ j)))
    a1 hasSum_zero
  have h3 := hasSum_le (fun j => ?_) ((W_hasSum (p := p) (s + k)).mul_right (bL p s + δ * k)) a2
  · nlinarith
  · by_cases hj : s + k ≤ j
    · apply mul_le_mul_of_nonneg_left _ (W_nonneg h0 h1 _ j)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      have := hgrow (k + i + 1)
      rw [show s + k + i + 1 = s + (k + i + 1) by ring]
      push_cast at this
      nlinarith [Nat.cast_nonneg (α := ℝ) i, mul_nonneg hδ0.le (Nat.cast_nonneg (α := ℝ) i)]
    · rw [W_zero (by omega)]; simp

/-- **`e^{-h_L}` is completely monotone.** -/
theorem bL_cm (h0 : 0 < p) (h1 : p < 1) : CM (fun s => Real.exp (bL p s)) := by
  apply InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity.CM.exp
  intro j s
  rcases j with _ | j
  · exact bL_anti h0 h1 s
  · have := gC_diff_nonpos h0 h1 j s
    rw [Function.iterate_add_apply] at this
    rw [Function.iterate_succ_apply, bL_nab2]
    have e : nab^[j] (fun s => -nab (nab (gC p)) s) s = -nab^[j] (nab (nab (gC p))) s := by
      have key : ∀ (f : ℕ → ℝ) (j s : ℕ), nab^[j] (fun s => -f s) s = -nab^[j] f s := by
        intro f j
        induction j with
        | zero => intro s; rfl
        | succ j ih =>
          intro s
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nab, nab, ih, ih]; ring
      exact key _ j s
    rw [e]
    have e2 : nab^[j] (nab (nab (gC p))) s = nab^[j] (nab^[2] (gC p)) s := rfl
    rw [e2]
    linarith

/-- **Moment representation** (Lemma 1): `e^{-h_L} = E[T^L]` for a law of `T` on `[0,1]`. -/
theorem moment_rep (h0 : 0 < p) (h1 : p < 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ L : ℕ, ∫ x, x ^ L ∂μ = Real.exp (bL p L) :=
  hausdorff (bL_cm h0 h1) (by simp [bL_zero])

/-- `h_L` is nondecreasing. -/
lemma bL_antitone (h0 : 0 < p) (h1 : p < 1) {s t : ℕ} (h : s ≤ t) : bL p t ≤ bL p s :=
  antitone_nat_of_succ_le (fun k => by have := bL_anti h0 h1 k; unfold nab at this; linarith) h

/-- `e^{-h_{r+1}} ≥ 1/(r+2)`. -/
lemma exp_bL_ge (h0 : 0 < p) (h1 : p < 1) (r : ℕ) :
    1 / ((r + 2 : ℕ) : ℝ) ≤ Real.exp (bL p (r + 1)) := by
  obtain ⟨h, a1, a2, a3⟩ := bL_row h0 h1 r
  have hle : h ≤ bL p (r + 1) := by
    have := hasSum_le (fun s => ?_) a2 ((W_hasSum (p := p) r).mul_right (bL p (r + 1)))
    · simpa using this
    · by_cases hs : r ≤ s
      · exact mul_le_mul_of_nonneg_left (bL_antitone h0 h1 (by omega)) (W_nonneg h0 h1 r s)
      · rw [W_zero (by omega)]; simp
  rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < ((r + 2 : ℕ) : ℝ)), ← Real.exp_neg]
  exact Real.exp_le_exp.2 (by linarith)

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
