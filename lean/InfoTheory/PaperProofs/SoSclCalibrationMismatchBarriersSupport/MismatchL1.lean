import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ErasurePaths
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.PolarQuantiles
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Theorem 5(a)-(b): Universal BMS plus/check and sensitivity inequalities,
and unconditional L_N = 1 design-mismatch failure on all BSC(p₀) and BEC(ε₀). -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.MismatchL1
open Real MeasureTheory Filter
open scoped Classical

/-! ### Part (a): Universal BMS Plus/Check and Sensitivity Inequalities -/

/-- Pointwise check-node Bhattacharyya inequality:
`z₁ z₂ ∈ [0, 1] ⇒ (z₁ + z₂) / √2 - z₁ z₂ ≤ √(z₁² + z₂² - z₁² z₂²) ≤ z₁ + z₂`. -/
theorem check_bhatt_pointwise {z₁ z₂ : ℝ} (h1 : 0 ≤ z₁) (h1' : z₁ ≤ 1)
    (h2 : 0 ≤ z₂) (h2' : z₂ ≤ 1) :
    (z₁ + z₂) / √2 - z₁ * z₂ ≤ √(z₁ ^ 2 + z₂ ^ 2 - z₁ ^ 2 * z₂ ^ 2) ∧
    √(z₁ ^ 2 + z₂ ^ 2 - z₁ ^ 2 * z₂ ^ 2) ≤ z₁ + z₂ := by
  have harg : 0 ≤ z₁ ^ 2 + z₂ ^ 2 - z₁ ^ 2 * z₂ ^ 2 := by
    have : z₁ ^ 2 * z₂ ^ 2 ≤ z₁ ^ 2 := mul_le_of_le_one_right (sq_nonneg z₁) (by nlinarith)
    nlinarith [sq_nonneg z₂]
  constructor
  · by_cases hneg : (z₁ + z₂) / √2 - z₁ * z₂ ≤ 0
    · exact hneg.trans (sqrt_nonneg _)
    · push Not at hneg
      rw [← sqrt_sq hneg.le]
      apply sqrt_le_sqrt
      have hsq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
      have hroot2_gt : (1 : ℝ) < √2 := by
        nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
      have hsum_ge : 2 * z₁ * z₂ ≤ z₁ + z₂ := by nlinarith
      have hdiff : z₁ ^ 2 + z₂ ^ 2 - z₁ ^ 2 * z₂ ^ 2 - ((z₁ + z₂) / √2 - z₁ * z₂) ^ 2 =
          (z₁ - z₂) ^ 2 / 2 + z₁ * z₂ * (√2 * (z₁ + z₂) - 2 * z₁ * z₂) := by
        have h2ne : √2 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
        have hexp : ((z₁ + z₂) / √2 - z₁ * z₂) ^ 2 =
            (z₁ + z₂) ^ 2 / 2 - √2 * (z₁ + z₂) * (z₁ * z₂) + z₁ ^ 2 * z₂ ^ 2 := by
          have hmul : 2 / √2 = √2 := by field_simp [h2ne]; exact hsq2.symm
          calc ((z₁ + z₂) / √2 - z₁ * z₂) ^ 2
              = (z₁ + z₂) ^ 2 / √2 ^ 2 - (2 / √2) * (z₁ + z₂) * (z₁ * z₂) + z₁ ^ 2 * z₂ ^ 2 := by
                ring
            _ = (z₁ + z₂) ^ 2 / 2 - √2 * (z₁ + z₂) * (z₁ * z₂) + z₁ ^ 2 * z₂ ^ 2 := by
                rw [hsq2, hmul]
        rw [hexp]; ring
      have hpos : 0 ≤ z₁ * z₂ * (√2 * (z₁ + z₂) - 2 * z₁ * z₂) := by
        apply mul_nonneg (mul_nonneg h1 h2)
        nlinarith only [hroot2_gt, hsum_ge, h1, h2]
      linarith [sq_nonneg (z₁ - z₂)]
  · rw [← sqrt_sq (add_nonneg h1 h2)]
    apply sqrt_le_sqrt
    nlinarith [mul_nonneg h1 h2, sq_nonneg (z₁ * z₂)]

/-- Plus-node upper bound `min(q₁, q₂) ≤ (1/2) * (2√(q₁(1-q₁))) * (2√(q₂(1-q₂)))` on `[0, 1/2]`. -/
theorem plus_pe_upper_pointwise {q₁ q₂ : ℝ} (h1 : 0 ≤ q₁) (h1' : q₁ ≤ 1 / 2)
    (h2 : 0 ≤ q₂) (h2' : q₂ ≤ 1 / 2) :
    min q₁ q₂ ≤ 2 * √(q₁ * (1 - q₁)) * √(q₂ * (1 - q₂)) := by
  have hm_nn : 0 ≤ min q₁ q₂ := le_min h1 h2
  have h1m : 1 / 2 ≤ 1 - q₁ := by linarith
  have h2m : 1 / 2 ≤ 1 - q₂ := by linarith
  have hsq : (min q₁ q₂) ^ 2 ≤ (2 * √(q₁ * (1 - q₁)) * √(q₂ * (1 - q₂))) ^ 2 := by
    have hmul : (2 * √(q₁ * (1 - q₁)) * √(q₂ * (1 - q₂))) ^ 2 =
        4 * (q₁ * (1 - q₁)) * (q₂ * (1 - q₂)) := by
      rw [mul_pow, mul_pow, sq_sqrt (by nlinarith), sq_sqrt (by nlinarith)]; ring
    rw [hmul]
    have hmin_sq : (min q₁ q₂) ^ 2 ≤ q₁ * q₂ := by
      rcases le_total q₁ q₂ with hle | hle
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right hle]; nlinarith
    have hprod : q₁ * q₂ ≤ 4 * (q₁ * (1 - q₁)) * (q₂ * (1 - q₂)) := by
      have h4 : (1 : ℝ) ≤ 4 * (1 - q₁) * (1 - q₂) := by nlinarith
      have hq : 0 ≤ q₁ * q₂ := mul_nonneg h1 h2
      nlinarith
    linarith
  have hrhs_nn : 0 ≤ 2 * √(q₁ * (1 - q₁)) * √(q₂ * (1 - q₂)) := by positivity
  nlinarith

/-- Plus-node lower bound via Cauchy–Schwarz on the tail integral:
given `Z ∈ (0, 1]`, `Pe ≥ 0`, and the Cauchy–Schwarz inequality
`(Z/2 - Z/4) ≤ (1/2) * √(log (8 / Z²)) * √Pe`, we obtain
`Z² / (4 * log (8 / Z²)) ≤ Pe`. -/
theorem plus_pe_lower_of_cs {Z Pe : ℝ} (hZ0 : 0 < Z) (hZ1 : Z ≤ 1) (hPe : 0 ≤ Pe)
    (hcs : Z / 4 ≤ (1 / 2) * √(log (8 / Z ^ 2)) * √Pe) :
    Z ^ 2 / (4 * log (8 / Z ^ 2)) ≤ Pe := by
  have hlog_pos : 0 < log (8 / Z ^ 2) := by
    apply log_pos
    rw [one_lt_div (sq_pos_of_pos hZ0)]
    nlinarith
  have hsq : (Z / 4) ^ 2 ≤ ((1 / 2) * √(log (8 / Z ^ 2)) * √Pe) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcs 2
  rw [mul_pow, mul_pow, sq_sqrt hlog_pos.le, sq_sqrt hPe] at hsq
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- 4-repetition check-node crossover bound:
`q₁ * (1 - q₂) + (1 - q₁) * q₂ ≤ min (1/2) (2 * max q₁ q₂)` on `[0, 1/2]`. -/
theorem conv_le_two_max {q₁ q₂ : ℝ} (h1 : 0 ≤ q₁) (h1' : q₁ ≤ 1 / 2)
    (h2 : 0 ≤ q₂) (h2' : q₂ ≤ 1 / 2) :
    q₁ * (1 - q₂) + (1 - q₁) * q₂ ≤ min (1 / 2) (2 * max q₁ q₂) := by
  apply le_min
  · nlinarith
  · have hle1 : q₁ ≤ max q₁ q₂ := le_max_left _ _
    have hle2 : q₂ ≤ max q₁ q₂ := le_max_right _ _
    nlinarith

/-- 4-repetition factor-16 scaling: for any `q_j ∈ [0, 1/2]` and `q̃_j = min(1/2, 2 q_j)`,
every likelihood product scales by at most 16. -/
theorem rep4_scale_16 (q : Fin 4 → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1 / 2)
    (s : Fin 4 → Bool) :
    (∏ j, if s j then min (1 / 2) (2 * q j) else 1 - min (1 / 2) (2 * q j)) ≤
    16 * (∏ j, if s j then q j else 1 - q j) := by
  have hterm : ∀ j : Fin 4,
      (if s j then min (1 / 2) (2 * q j) else 1 - min (1 / 2) (2 * q j)) ≤
      2 * (if s j then q j else 1 - q j) := by
    intro j
    cases hs : s j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmin_ge : q j ≤ min (1 / 2) (2 * q j) := le_min (hq1 j) (by linarith [hq0 j])
      linarith [hq1 j]
    · simp only [↓reduceIte]
      exact min_le_right _ _
  have hnn : ∀ j : Fin 4,
      0 ≤ (if s j then min (1 / 2) (2 * q j) else 1 - min (1 / 2) (2 * q j)) := by
    intro j
    cases hs : s j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : min (1 / 2) (2 * q j) ≤ 1 / 2 := min_le_left _ _
      linarith
    · simp only [↓reduceIte]
      exact le_min (by norm_num) (by linarith [hq0 j])
  have hprod : (∏ j : Fin 4, if s j then min (1 / 2) (2 * q j) else 1 - min (1 / 2) (2 * q j)) ≤
      ∏ j : Fin 4, 2 * (if s j then q j else 1 - q j) := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    have h01 := mul_le_mul (hterm 0) (hterm 1) (hnn 1) (by linarith [hnn 0, hterm 0])
    have h23 := mul_le_mul (hterm 2) (hterm 3) (hnn 3) (by linarith [hnn 2, hterm 2])
    have h01_nn : 0 ≤ (if s 0 then min (1 / 2) (2 * q 0) else 1 - min (1 / 2) (2 * q 0)) *
        (if s 1 then min (1 / 2) (2 * q 1) else 1 - min (1 / 2) (2 * q 1)) :=
      mul_nonneg (hnn 0) (hnn 1)
    have h23_nn : 0 ≤ (if s 2 then min (1 / 2) (2 * q 2) else 1 - min (1 / 2) (2 * q 2)) *
        (if s 3 then min (1 / 2) (2 * q 3) else 1 - min (1 / 2) (2 * q 3)) :=
      mul_nonneg (hnn 2) (hnn 3)
    have hmul := mul_le_mul h01 h23 h23_nn (h01_nn.trans h01)
    linarith
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  norm_num at hprod
  exact hprod

/-- Max-tuple domination: for any nonnegative function `f` on `Fin 4 → ℝ` and pairs `(a j, b j)`,
`f (fun j => max (a j) (b j)) ≤ ∑ σ : Fin 4 → Bool, f (fun j => if σ j then a j else b j)`. -/
theorem max_tuple_le_sum (f : (Fin 4 → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x) (a b : Fin 4 → ℝ) :
    f (fun j => max (a j) (b j)) ≤
      ∑ σ : Fin 4 → Bool, f (fun j => if σ j then a j else b j) := by
  let σ₀ : Fin 4 → Bool := fun j => decide (b j ≤ a j)
  have heq : (fun j => if σ₀ j then a j else b j) = fun j => max (a j) (b j) := by
    funext j
    unfold σ₀
    by_cases h : b j ≤ a j
    · simp [h]
    · simp [h, max_eq_right (le_of_not_ge h)]
  rw [← heq]
  exact Finset.single_le_sum (f := fun σ : Fin 4 → Bool => f (fun j => if σ j then a j else b j))
    (fun σ _ => hf _) (Finset.mem_univ σ₀)

/-- Concavity inequality for BSC check-tail sensitivity:
for `λ, x ∈ [0, 1]` and `r ≥ 1`, `λ * (1 - (1 - x)^r) ≤ 1 - (1 - λ x)^r`. -/
theorem concave_pow_sensitivity {lam x : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) :
    lam * (1 - (1 - x) ^ r) ≤ 1 - (1 - lam * x) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    have h1x : 0 ≤ (1 - x) ^ r := pow_nonneg (by linarith) r
    have h1x_le : (1 - x) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h1lx : 0 ≤ (1 - lam * x) ^ r := pow_nonneg (by nlinarith) r
    -- (1 - λ x)^(r+1) = (1 - λ x)^r (1 - λ x) ≤ (1 - λ + λ(1-x)^r)(1 - λ x)
    -- ≤ 1 - λ + λ(1-x)^(r+1) since λ(1-λ) x (1 - (1-x)^r) ≥ 0!
    have hstep : (1 - lam * x) ^ r ≤ 1 - lam + lam * (1 - x) ^ r := by linarith
    have hmul := mul_le_mul_of_nonneg_right hstep (show 0 ≤ 1 - lam * x by nlinarith)
    have hextra : 0 ≤ lam * (1 - lam) * x * (1 - (1 - x) ^ r) := by
      have : 0 ≤ 1 - (1 - x) ^ r := by linarith
      have : 0 ≤ 1 - lam := by linarith
      positivity
    nlinarith

/-- BSC check-tail sensitivity (Theorem 5(a)):
if `Pe(V(p_N)) ≥ (p_N / p₀)^(2^k) * Pe(V(p₀))` and `1 - 2 Pe(V^{0^s}) = (1 - 2 Pe(V))^(2^s)`,
then `Pe(V_N^{0^s}) ≥ (p_N / p₀)^(2^k) * Pe(V_0^{0^s})`. -/
theorem bsc_check_tail_sensitivity {pN p₀ pe0 peN : ℝ} {k s : ℕ}
    (hpN : 0 < pN) (hple : pN ≤ p₀) (hpe0 : 0 ≤ pe0) (hpe0_hi : pe0 ≤ 1 / 2)
    (hpeN : (pN / p₀) ^ (2 ^ k) * pe0 ≤ peN) (hpeN_hi : peN ≤ 1 / 2) :
    (pN / p₀) ^ (2 ^ k) * ((1 - (1 - 2 * pe0) ^ (2 ^ s)) / 2) ≤
      (1 - (1 - 2 * peN) ^ (2 ^ s)) / 2 := by
  set lam := (pN / p₀) ^ (2 ^ k)
  have hl0 : 0 ≤ lam := pow_nonneg (div_nonneg hpN.le (hpN.le.trans hple)) _
  have hl1 : lam ≤ 1 := pow_le_one₀ (div_nonneg hpN.le (hpN.le.trans hple))
    ((div_le_one (hpN.trans_le hple)).mpr hple)
  have h1 := concave_pow_sensitivity hl0 hl1 (show 0 ≤ 2 * pe0 by linarith)
    (show 2 * pe0 ≤ 1 by linarith) (2 ^ s)
  have h2 : (1 - 2 * peN) ^ (2 ^ s) ≤ (1 - lam * (2 * pe0)) ^ (2 ^ s) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith

/-! ### Part (b): Unconditional L_N = 1 Failure Limits -/

/-- Bernoulli lower bound: `(1 - δ)^K ≥ 1 - K δ` for `0 ≤ δ ≤ 1`, giving limit `1` when `K δ → 0`. -/
theorem one_sub_pow_tendsto_one {δ : ℕ → ℝ} {K : ℕ → ℕ}
    (hδ0 : ∀ n, 0 ≤ δ n) (hδ1 : ∀ n, δ n ≤ 1)
    (hlim : Tendsto (fun n => (K n : ℝ) * δ n) atTop (nhds 0)) :
    Tendsto (fun n => (1 - δ n) ^ (K n)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => 1 - (K n : ℝ) * δ n) (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub hlim
  · intro n
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ n by linarith [hδ1 n]) (K n)
    have heq : 1 + -δ n = 1 - δ n := by ring
    rw [heq] at h
    dsimp only; linarith
  · intro n
    exact pow_le_one₀ (by linarith [hδ1 n]) (by linarith [hδ0 n])

/-- Theorem 5(b) (BSC `L_N = 1` failure): if `a_N(1) ≥ (p_N / p₀)^(2^(k* N)) * (θ₀² / 4096)`
and `2^(k* N) * (p₀ - p_N) → 0`, then for every `ε > 0`, eventually `a_N(1) ≥ θ₀² / 4096 - ε`. -/
theorem l1_failure_bsc {p₀ θ₀ : ℝ} {pN aN : ℕ → ℝ} {kstar : ℕ → ℕ}
    (hp₀ : 0 < p₀) (_hθ : 0 < θ₀)
    (hpN : ∀ n, 0 < pN n ∧ pN n ≤ p₀)
    (ha : ∀ n, (pN n / p₀) ^ (2 ^ kstar n) * (θ₀ ^ 2 / 4096) ≤ aN n)
    (hgap : Tendsto (fun n => ((2 ^ kstar n : ℕ) : ℝ) * (p₀ - pN n)) atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, θ₀ ^ 2 / 4096 - ε ≤ aN n := by
  intro ε hε
  have hδlim : Tendsto (fun n => ((2 ^ kstar n : ℕ) : ℝ) * ((p₀ - pN n) / p₀)) atTop (nhds 0) := by
    have heq : (fun n => ((2 ^ kstar n : ℕ) : ℝ) * ((p₀ - pN n) / p₀)) =
        fun n => (((2 ^ kstar n : ℕ) : ℝ) * (p₀ - pN n)) / p₀ := by funext n; ring
    rw [heq]
    simpa using hgap.div_const p₀
  have h1 := one_sub_pow_tendsto_one
    (fun n => div_nonneg (sub_nonneg.mpr (hpN n).2) hp₀.le)
    (fun n => (div_le_one hp₀).mpr (by linarith [(hpN n).1]))
    hδlim
  have hmul : Tendsto (fun n => (1 - (p₀ - pN n) / p₀) ^ (2 ^ kstar n) * (θ₀ ^ 2 / 4096))
      atTop (nhds (θ₀ ^ 2 / 4096)) := by
    simpa using h1.mul_const (θ₀ ^ 2 / 4096)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hmul) ε hε
  refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
  have hn' := hN₀ n hn
  have hratio : 1 - (p₀ - pN n) / p₀ = pN n / p₀ := by field_simp [hp₀.ne']; ring
  rw [hratio, Real.dist_eq] at hn'
  have hlo : θ₀ ^ 2 / 4096 - ε ≤ (pN n / p₀) ^ (2 ^ kstar n) * (θ₀ ^ 2 / 4096) := by
    linarith [(abs_lt.mp hn').1]
  exact hlo.trans (ha n)

/-- Theorem 5(b) (BEC `L_N = 1` failure): if `a_N(1) ≥ (ε_N / ε₀)^(2^(w N)) * (θ₀ / 8)`
and `2^(w N) * (ε₀ - ε_N) → 0`, then for every `ε > 0`, eventually `a_N(1) ≥ θ₀ / 8 - ε`. -/
theorem l1_failure_bec {ε₀ θ₀ : ℝ} {εN aN : ℕ → ℝ} {w : ℕ → ℕ}
    (hε₀ : 0 < ε₀) (_hθ : 0 < θ₀)
    (hεN : ∀ n, 0 < εN n ∧ εN n ≤ ε₀)
    (ha : ∀ n, (εN n / ε₀) ^ (2 ^ w n) * (θ₀ / 8) ≤ aN n)
    (hgap : Tendsto (fun n => ((2 ^ w n : ℕ) : ℝ) * (ε₀ - εN n)) atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, θ₀ / 8 - ε ≤ aN n := by
  intro ε hε
  have hδlim : Tendsto (fun n => ((2 ^ w n : ℕ) : ℝ) * ((ε₀ - εN n) / ε₀)) atTop (nhds 0) := by
    have heq : (fun n => ((2 ^ w n : ℕ) : ℝ) * ((ε₀ - εN n) / ε₀)) =
        fun n => (((2 ^ w n : ℕ) : ℝ) * (ε₀ - εN n)) / ε₀ := by funext n; ring
    rw [heq]
    simpa using hgap.div_const ε₀
  have h1 := one_sub_pow_tendsto_one
    (fun n => div_nonneg (sub_nonneg.mpr (hεN n).2) hε₀.le)
    (fun n => (div_le_one hε₀).mpr (by linarith [(hεN n).1]))
    hδlim
  have hmul : Tendsto (fun n => (1 - (ε₀ - εN n) / ε₀) ^ (2 ^ w n) * (θ₀ / 8))
      atTop (nhds (θ₀ / 8)) := by
    simpa using h1.mul_const (θ₀ / 8)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hmul) ε hε
  refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
  have hn' := hN₀ n hn
  have hratio : 1 - (ε₀ - εN n) / ε₀ = εN n / ε₀ := by field_simp [hε₀.ne']; ring
  rw [hratio, Real.dist_eq] at hn'
  have hlo : θ₀ / 8 - ε ≤ (εN n / ε₀) ^ (2 ^ w n) * (θ₀ / 8) := by
    linarith [(abs_lt.mp hn').1]
  exact hlo.trans (ha n)

/-- Plus-node lower bound proved directly from the tail-integral representation
`Pe = ∫_0^{1/2} F(t)² dt` and `Z/2 ≤ ∫_0^{1/2} F(t)/(2√t) dt` (`0 ≤ F(t) ≤ 1`)
by splitting at `t₀ = Z²/16` and applying Cauchy–Schwarz on `[t₀, 1/2]`. -/
theorem plus_pe_lower_from_integral {Z Pe : ℝ} {F : ℝ → ℝ}
    (hZ0 : 0 < Z) (hZ1 : Z ≤ 1) (hPe_nn : 0 ≤ Pe)
    (_hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hF_int : IntervalIntegrable (fun t => F t / (2 * √t)) volume 0 (1 / 2))
    (hF2_int : IntervalIntegrable (fun t => (F t) ^ 2) volume 0 (1 / 2))
    (hPe_eq : ∫ t in (0 : ℝ)..(1 / 2), (F t) ^ 2 = Pe)
    (hZ_le : Z / 2 ≤ ∫ t in (0 : ℝ)..(1 / 2), F t / (2 * √t)) :
    Z ^ 2 / (4 * log (8 / Z ^ 2)) ≤ Pe := by
  set t₀ := Z ^ 2 / 16
  have ht0_pos : 0 < t₀ := by unfold t₀; positivity
  have ht0_le : t₀ ≤ 1 / 2 := by unfold t₀; nlinarith
  have hlog_pos : 0 < log (8 / Z ^ 2) := by
    apply log_pos; rw [one_lt_div (sq_pos_of_pos hZ0)]; nlinarith
  -- Split the Z/2 integral at t₀
  have hsplit : (∫ t in (0 : ℝ)..(1 / 2), F t / (2 * √t)) =
      (∫ t in (0 : ℝ)..t₀, F t / (2 * √t)) + ∫ t in t₀..(1 / 2), F t / (2 * √t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht0_pos.le, ht0_le⟩))))
      (hF_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht0_pos.le, ht0_le⟩))))).symm
  -- Head integral ≤ ∫_0^{t₀} 1/(2√t) dt = √t₀ = Z/4
  have hhead_exact : ∫ t in (0 : ℝ)..t₀, (1 : ℝ) / (2 * √t) = √t₀ := by
    have hpow : ∀ t ∈ Set.Ioc (0 : ℝ) t₀, (1 : ℝ) / (2 * √t) = (1 / 2) * t ^ (-(1 / 2 : ℝ)) := by
      intro t ht
      rw [sqrt_eq_rpow, rpow_neg ht.1.le]; ring
    have hint_rpow : ∫ t in (0 : ℝ)..t₀, t ^ (-(1 / 2 : ℝ)) = 2 * √t₀ := by
      rw [integral_rpow (Or.inl (by norm_num))]
      rw [zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        ← sqrt_eq_rpow]; ring
    have hcongr : ∫ t in (0 : ℝ)..t₀, (1 : ℝ) / (2 * √t) =
        ∫ t in (0 : ℝ)..t₀, (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le ht0_pos.le] at ht
      exact hpow t ht
    rw [hcongr, intervalIntegral.integral_const_mul, hint_rpow]; ring
  have hhead_int : IntervalIntegrable (fun t => (1 : ℝ) / (2 * √t)) volume 0 t₀ := by
    have hpow_int : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) volume 0 t₀ :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (1 / 2)
    refine hpow_int.congr fun t ht => ?_
    rw [Set.uIoc_of_le ht0_pos.le] at ht
    rw [sqrt_eq_rpow, rpow_neg ht.1.le]; ring
  have hhead : ∫ t in (0 : ℝ)..t₀, F t / (2 * √t) ≤ Z / 4 := by
    have hle : ∫ t in (0 : ℝ)..t₀, F t / (2 * √t) ≤ ∫ t in (0 : ℝ)..t₀, (1 : ℝ) / (2 * √t) :=
      intervalIntegral.integral_mono_on ht0_pos.le
        (hF_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht0_pos.le, ht0_le⟩))))
        hhead_int (fun t _ => div_le_div_of_nonneg_right (hF1 t) (by positivity))
    have hsqt0 : √t₀ = Z / 4 := by
      unfold t₀; rw [show Z ^ 2 / 16 = (Z / 4) ^ 2 by ring, sqrt_sq (by positivity)]
    linarith [hle, hhead_exact, hsqt0]
  -- Tail integral via Cauchy-Schwarz: for all c > 0,
  -- 2 * ∫ F/(2√t) ≤ c * ∫ F² + c⁻¹ * ∫ 1/(4t) ≤ c * Pe + c⁻¹ * (1/4) log(8/Z²)
  set I := ∫ t in t₀..(1 / 2), F t / (2 * √t)
  have hI_ge : Z / 4 ≤ I := by linarith
  have hinv_int : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (4 * t)) volume t₀ (1 / 2) := by
    have h1 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume t₀ (1 / 2) :=
      intervalIntegral.intervalIntegrable_inv (fun t ht => by
        rw [Set.uIcc_of_le ht0_le] at ht; linarith [ht.1]) (by fun_prop)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h1.const_mul (1 / 4 : ℝ)
  have hinv_val : ∫ t in t₀..(1 / 2), (1 : ℝ) / (4 * t) = (1 / 4) * log (8 / Z ^ 2) := by
    have h1 : ∫ t in t₀..(1 / 2), (t : ℝ)⁻¹ = log ((1 / 2) / t₀) :=
      integral_inv (by rw [Set.uIcc_of_le ht0_le]; intro h; linarith [h.1])
    have heq : (fun t : ℝ => (1 : ℝ) / (4 * t)) = fun t => (1 / 4 : ℝ) * t⁻¹ := by
      funext t; ring
    rw [heq, intervalIntegral.integral_const_mul, h1]
    have hrat : (1 / 2 : ℝ) / t₀ = 8 / Z ^ 2 := by unfold t₀; field_simp [hZ0.ne']; ring
    rw [hrat]
  have hPe_tail : ∫ t in t₀..(1 / 2), (F t) ^ 2 ≤ Pe := by
    rw [← hPe_eq]
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hF2_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht0_pos.le, ht0_le⟩))))
      (hF2_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht0_pos.le, ht0_le⟩))))).symm
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..t₀, (F t) ^ 2 :=
      intervalIntegral.integral_nonneg ht0_pos.le (fun t _ => sq_nonneg _)
    linarith
  have hF2_tail : IntervalIntegrable (fun t => (F t) ^ 2) volume t₀ (1 / 2) :=
    hF2_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht0_pos.le, ht0_le⟩)))
  have hF_tail : IntervalIntegrable (fun t => F t / (2 * √t)) volume t₀ (1 / 2) :=
    hF_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht0_pos.le, ht0_le⟩)))
  have hcs_amgm : ∀ c > 0, 2 * I ≤ c * Pe + c⁻¹ * ((1 / 4) * log (8 / Z ^ 2)) := by
    intro c hc
    have hpt : ∀ t ∈ Set.Icc t₀ (1 / 2),
        2 * (F t / (2 * √t)) ≤ c * (F t) ^ 2 + c⁻¹ * ((1 : ℝ) / (4 * t)) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht.1
      have hsqt : (√t) ^ 2 = t := sq_sqrt ht_pos.le
      have hsq : 0 ≤ (√c * F t - (√c)⁻¹ * (1 / (2 * √t))) ^ 2 := sq_nonneg _
      have hsc_pos : 0 < √c := sqrt_pos.mpr hc
      have hsc_sq : (√c) ^ 2 = c := sq_sqrt hc.le
      have hexp : (√c * F t - (√c)⁻¹ * (1 / (2 * √t))) ^ 2 =
          c * (F t) ^ 2 - 2 * (F t / (2 * √t)) + c⁻¹ * ((1 : ℝ) / (4 * t)) := by
        have h1 : (√c * F t) ^ 2 = c * (F t) ^ 2 := by rw [mul_pow, hsc_sq]
        have h2 : ((√c)⁻¹ * (1 / (2 * √t))) ^ 2 = c⁻¹ * ((1 : ℝ) / (4 * t)) := by
          rw [mul_pow, inv_pow, hsc_sq, div_pow, one_pow, mul_pow, hsqt]; norm_num
        have h3 : 2 * (√c * F t) * ((√c)⁻¹ * (1 / (2 * √t))) = 2 * (F t / (2 * √t)) := by
          field_simp [hsc_pos.ne', (sqrt_pos.mpr ht_pos).ne']
        linarith [show (√c * F t - (√c)⁻¹ * (1 / (2 * √t))) ^ 2 =
          (√c * F t) ^ 2 - 2 * (√c * F t) * ((√c)⁻¹ * (1 / (2 * √t))) +
          ((√c)⁻¹ * (1 / (2 * √t))) ^ 2 by ring]
      linarith
    have hint := intervalIntegral.integral_mono_on ht0_le (hF_tail.const_mul 2)
      ((hF2_tail.const_mul c).add (hinv_int.const_mul c⁻¹)) hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hF2_tail.const_mul c) (hinv_int.const_mul c⁻¹),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hinv_val] at hint
    nlinarith [mul_le_mul_of_nonneg_left hPe_tail hc.le]
  -- If Pe = 0, sending c → ∞ contradicts Z/4 ≤ I; if Pe > 0, pick c = √(log(8/Z²) / (4 Pe))
  rcases hPe_nn.eq_or_lt with rfl | hPe_pos
  · exfalso
    have hbig := hcs_amgm (log (8 / Z ^ 2) / (Z / 2)) (by positivity)
    rw [mul_zero, zero_add] at hbig
    have hsimp : (log (8 / Z ^ 2) / (Z / 2))⁻¹ * (1 / 4 * log (8 / Z ^ 2)) = Z / 8 := by
      field_simp [hlog_pos.ne', hZ0.ne']; ring
    rw [hsimp] at hbig
    linarith
  · set c := √(log (8 / Z ^ 2) / (4 * Pe))
    have hc_pos : 0 < c := sqrt_pos.mpr (by positivity)
    have hcs_c := hcs_amgm c hc_pos
    have hsq_c : c ^ 2 = log (8 / Z ^ 2) / (4 * Pe) := sq_sqrt (by positivity)
    have hrhs_eq : c * Pe + c⁻¹ * (1 / 4 * log (8 / Z ^ 2)) = √(log (8 / Z ^ 2)) * √Pe := by
      have h1 : c * Pe = (1 / 2) * √(log (8 / Z ^ 2)) * √Pe := by
        unfold c
        rw [sqrt_div hlog_pos.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
        have hsqPe : √Pe * √Pe = Pe := mul_self_sqrt hPe_pos.le
        field_simp [(sqrt_pos.mpr hPe_pos).ne']
        nlinarith
      have h2 : c⁻¹ * (1 / 4 * log (8 / Z ^ 2)) = (1 / 2) * √(log (8 / Z ^ 2)) * √Pe := by
        unfold c
        rw [sqrt_div hlog_pos.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
        have hsqL : √(log (8 / Z ^ 2)) * √(log (8 / Z ^ 2)) = log (8 / Z ^ 2) :=
          mul_self_sqrt hlog_pos.le
        field_simp [(sqrt_pos.mpr hlog_pos).ne']
        nlinarith
      linarith
    rw [hrhs_eq] at hcs_c
    exact plus_pe_lower_of_cs hZ0 hZ1 hPe_pos.le (by linarith)

/-- 4-repetition MAP bit-error probability for independent BSCs with crossovers `q : Fin 4 → ℝ`. -/
def rep4Pe (q : Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s : Fin 4 → Bool,
    min (∏ j, if s j then q j else 1 - q j) (∏ j, if s j then 1 - q j else q j)

theorem rep4Pe_nonneg (q : Fin 4 → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) :
    0 ≤ rep4Pe q := by
  unfold rep4Pe
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro s _
  apply le_min <;> apply Finset.prod_nonneg <;> intro j _ <;> cases s j <;> simp <;> linarith [hq0 j, hq1 j]

/-- 4-repetition scaling: `rep4Pe (fun j => min (1/2) (2 * q j)) ≤ 16 * rep4Pe q`. -/
theorem rep4Pe_scale_16 (q : Fin 4 → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1 / 2) :
    rep4Pe (fun j => min (1 / 2) (2 * q j)) ≤ 16 * rep4Pe q := by
  unfold rep4Pe
  rw [← mul_assoc, mul_comm (16 : ℝ) (1 / 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16)]
  apply min_le_min (rep4_scale_16 q hq0 hq1 s)
  have hnot := rep4_scale_16 q hq0 hq1 (fun j => !(s j))
  have hl : (∏ j : Fin 4, if (!s j) = true then min (1 / 2) (2 * q j) else 1 - min (1 / 2) (2 * q j)) =
      ∏ j : Fin 4, if s j = true then 1 - min (1 / 2) (2 * q j) else min (1 / 2) (2 * q j) :=
    Finset.prod_congr rfl fun j _ => by cases s j <;> rfl
  have hr : (∏ j : Fin 4, if (!s j) = true then q j else 1 - q j) =
      ∏ j : Fin 4, if s j = true then 1 - q j else q j :=
    Finset.prod_congr rfl fun j _ => by cases s j <;> rfl
  rwa [hl, hr] at hnot

/-- Assembled Theorem 5(a) 4-repetition check-node bound:
if `rep4Pe` is coordinatewise monotone on `[0, 1/2]`, then
`rep4Pe (fun j => q₁ j * (1 - q₂ j) + (1 - q₁ j) * q₂ j) ≤ 16 * ∑ σ, rep4Pe (select σ q₁ q₂)`.
Taking expectations over i.i.d. draws gives `Pe((V^-)^{++}) ≤ 16 * 16 * Pe(V^{++}) = 256 * Pe(V^{++})`. -/
theorem rep4_check_pointwise (q₁ q₂ : Fin 4 → ℝ)
    (h1 : ∀ j, 0 ≤ q₁ j ∧ q₁ j ≤ 1 / 2) (h2 : ∀ j, 0 ≤ q₂ j ∧ q₂ j ≤ 1 / 2)
    (hmono : ∀ a b : Fin 4 → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1 / 2) → rep4Pe a ≤ rep4Pe b) :
    rep4Pe (fun j => q₁ j * (1 - q₂ j) + (1 - q₁ j) * q₂ j) ≤
      16 * ∑ σ : Fin 4 → Bool, rep4Pe (fun j => if σ j then q₁ j else q₂ j) := by
  let M : Fin 4 → ℝ := fun j => max (q₁ j) (q₂ j)
  have hM0 : ∀ j, 0 ≤ M j := fun j => le_trans (h1 j).1 (le_max_left _ _)
  have hM1 : ∀ j, M j ≤ 1 / 2 := fun j => max_le (h1 j).2 (h2 j).2
  have hstep1 : rep4Pe (fun j => q₁ j * (1 - q₂ j) + (1 - q₁ j) * q₂ j) ≤
      rep4Pe (fun j => min (1 / 2) (2 * M j)) := by
    apply hmono
    intro j
    refine ⟨by nlinarith [(h1 j).1, (h1 j).2, (h2 j).1, (h2 j).2],
      conv_le_two_max (h1 j).1 (h1 j).2 (h2 j).1 (h2 j).2, min_le_left _ _⟩
  have hstep2 : rep4Pe (fun j => min (1 / 2) (2 * M j)) ≤ 16 * rep4Pe M :=
    rep4Pe_scale_16 M hM0 hM1
  have hstep3 : rep4Pe M ≤ ∑ σ : Fin 4 → Bool, rep4Pe (fun j => if σ j then q₁ j else q₂ j) :=
    max_tuple_le_sum (fun x => max 0 (rep4Pe x)) (fun _ => le_max_left _ _) q₁ q₂ |>.trans_eq
      (by
        apply Finset.sum_congr rfl; intro σ _
        exact max_eq_right (rep4Pe_nonneg _ (fun j => by split_ifs <;> [exact (h1 j).1; exact (h2 j).1])
          (fun j => by split_ifs <;> [linarith [(h1 j).2]; linarith [(h2 j).2]]))) |>
      fun h => (le_max_right 0 (rep4Pe M)).trans h
  linarith

/-- Theorem 5(b) finite-N bridge from Lemma 1(a) (`θ₀ < Z_(K)`), Proposition 2
(`2^(m - k*) P_e(V*) ∈ (τ/128, τ]` with `τ = θ₀²/16`), and `bsc_check_tail_sensitivity`:
proves `Z(W_N^{(i*)}(p₀)) ≤ θ₀/2 < Z_(K)` (so `i* ∈ A_N`) and
`P_e(W_N^{(i*)}(p_N)) ≥ (p_N / p₀)^(2^k*) * (θ₀² / 4096)`. -/
theorem bsc_steered_error_lower {θ₀ p₀ pN pe0 peN Z0 : ℝ} {k s : ℕ}
    (hθ0 : 0 < θ₀) (hθ1 : θ₀ ≤ 1)
    (hpN : 0 < pN) (hple : pN ≤ p₀)
    (hpe0_lo : (θ₀ ^ 2 / 16) / 128 < (2 : ℝ) ^ s * pe0)
    (hpe0_hi : (2 : ℝ) ^ s * pe0 ≤ θ₀ ^ 2 / 16)
    (hpeN : (pN / p₀) ^ (2 ^ k) * pe0 ≤ peN) (hpeN_hi : peN ≤ 1 / 2)
    (hZ0_ub : Z0 ≤ 2 * √((1 - (1 - 2 * pe0) ^ (2 ^ s)) / 2)) :
    Z0 ≤ θ₀ / 2 ∧
    (pN / p₀) ^ (2 ^ k) * (θ₀ ^ 2 / 4096) ≤ (1 - (1 - 2 * peN) ^ (2 ^ s)) / 2 := by
  have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hpe0_pos : 0 < pe0 := by
    have : 0 < (2 : ℝ) ^ s * pe0 := lt_trans (by positivity) hpe0_lo
    exact pos_of_mul_pos_right this (by positivity)
  have hpe0_le : pe0 ≤ 1 / 2 := by nlinarith
  -- Upper bound on Pe_0(W_N^{(i*)}): (1 - (1 - 2 pe0)^(2^s))/2 ≤ 2^s * pe0 ≤ θ₀² / 16
  have hPe0_ub : (1 - (1 - 2 * pe0) ^ (2 ^ s)) / 2 ≤ θ₀ ^ 2 / 16 := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * pe0) by linarith) (2 ^ s)
    push_cast at hbern
    have heq : 1 + -(2 * pe0) = 1 - 2 * pe0 := by ring
    rw [heq] at hbern
    linarith
  -- Lower bound on Pe_0(W_N^{(i*)}): (1 - (1 - 2 pe0)^(2^s))/2 ≥ θ₀² / 4096
  -- since (1 - 2 pe0)^(2^s) ≤ exp(-2 * 2^s * pe0) and 1 - exp(-x) ≥ x / 2 for x ∈ [0, 1]
  have hPe0_lb : θ₀ ^ 2 / 4096 ≤ (1 - (1 - 2 * pe0) ^ (2 ^ s)) / 2 := by
    set x := 2 * ((2 : ℝ) ^ s * pe0)
    have hx_lo : θ₀ ^ 2 / 1024 < x := by unfold x; linarith
    have hx_hi : x ≤ 1 / 8 := by unfold x; nlinarith
    have h1 : 1 - 2 * pe0 ≤ exp (-(2 * pe0)) := by linarith [add_one_le_exp (-(2 * pe0))]
    have hpow : (1 - 2 * pe0) ^ (2 ^ s) ≤ exp (-x) := by
      have h := pow_le_pow_left₀ (by linarith) h1 (2 ^ s)
      rw [← exp_nat_mul] at h
      have heq : ((2 ^ s : ℕ) : ℝ) * -(2 * pe0) = -x := by unfold x; push_cast; ring
      rwa [heq] at h
    -- exp(-x) ≤ 1 - x / 2 for x ∈ [0, 1/8] (since 1 + x/2 ≤ exp(x) ↔ exp(-x) ≤ 1/(1+x/2) ≤ 1 - x/2?
    -- Better: exp(x) ≥ 1 + x ≥ 1 / (1 - x/2) for x ∈ [0, 1/2], since (1 + x)(1 - x/2) = 1 + x/2 - x²/2 ≥ 1!)
    have hexp_ub : exp (-x) ≤ 1 - x / 2 := by
      have h1x : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
      have hprod : 1 ≤ (1 - x / 2) * (1 + x) := by nlinarith
      have hinv : (1 + x)⁻¹ ≤ 1 - x / 2 := (inv_le_iff_one_le_mul₀ (by linarith)).mpr hprod
      rw [exp_neg]
      exact (inv_anti₀ (by linarith) h1x).trans hinv
    linarith
  constructor
  · have hsq : √((1 - (1 - 2 * pe0) ^ (2 ^ s)) / 2) ≤ θ₀ / 4 := by
      calc √((1 - (1 - 2 * pe0) ^ (2 ^ s)) / 2)
          ≤ √(θ₀ ^ 2 / 16) := sqrt_le_sqrt hPe0_ub
        _ = θ₀ / 4 := by rw [show θ₀ ^ 2 / 16 = (θ₀ / 4) ^ 2 by ring, sqrt_sq (by positivity)]
    linarith
  · have hsens := bsc_check_tail_sensitivity (s := s) hpN hple hpe0_pos.le hpe0_le hpeN hpeN_hi
    have hmul := mul_le_mul_of_nonneg_left hPe0_lb
      (pow_nonneg (div_nonneg hpN.le (hpN.le.trans hple)) (2 ^ k))
    exact hmul.trans hsens

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.MismatchL1
