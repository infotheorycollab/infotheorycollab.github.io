import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.CssGF
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Generating-Function Barriers for Stabilizer and CSS Codes

Formalizes Theorems 2 and 5 (`thm:stab-gf-barrier`, `thm:css-gf-barrier`) and
Appendices A–B of `css-stabilizer-gv-barriers`:
- Binary entropy `H_2(δ)`, QGV curve `R_QGV(δ)`, CSS-GV curve `R_CSS(δ)`,
  and the Legendre–Chernoff variational identities (`eq:var-qgv`, `eq:var-css`).
- **Theorem 2 (`thm:stab-gf-barrier`):** For every binary `[[n, k]]` stabilizer code,
  `0 < δ ≤ 16/125`, and `z ∈ (0, 1]`,
  `k - log₂ L(z) + n δ log₂ z ≤ n R_QGV(δ)`.
- **Theorem 5 (`thm:css-gf-barrier`):** For every binary `[[n, k]]` CSS code,
  `0 < δ ≤ 1/13`, and `z ∈ (0, 1]`,
  `k - log₂ (L_X(z) L_Z(z)) + 2 n δ log₂ z ≤ n R_CSS(δ)`.
-/

open scoped BigOperators Classical
open Real Set

namespace InfoTheory.PaperProofs.CssStabilizerGvBarriers

/-- Binary Shannon entropy `H_2(δ) = -δ log₂ δ - (1 - δ) log₂ (1 - δ)`. -/
noncomputable def binEnt (δ : ℝ) : ℝ :=
  -δ * logb 2 δ - (1 - δ) * logb 2 (1 - δ)

/-- Quantum Gilbert–Varshamov rate curve `R_QGV(δ) = 1 - H_2(δ) - δ log₂ 3`. -/
noncomputable def rQGV (δ : ℝ) : ℝ :=
  1 - binEnt δ - δ * logb 2 3

/-- CSS Gilbert–Varshamov rate curve `R_CSS(δ) = 1 - 2 H_2(δ)`. -/
noncomputable def rCSS (δ : ℝ) : ℝ :=
  1 - 2 * binEnt δ

/-- Nonnegativity of binary KL divergence: `δ log₂(δ/q) + (1-δ) log₂((1-δ)/(1-q)) ≥ 0`. -/
lemma binKL_nonneg {δ q : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ δ * logb 2 (δ / q) + (1 - δ) * logb 2 ((1 - δ) / (1 - q)) := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have h1 : log (q / δ) ≤ q / δ - 1 := log_le_sub_one_of_pos (div_pos hq0 hδ0)
  have h2 : log ((1 - q) / (1 - δ)) ≤ (1 - q) / (1 - δ) - 1 :=
    log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hsum : δ * log (q / δ) + (1 - δ) * log ((1 - q) / (1 - δ)) ≤ 0 := by
    have ha := mul_le_mul_of_nonneg_left h1 hδ0.le
    have hb := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - δ)
    have hca : δ * (q / δ - 1) = q - δ := by field_simp [hδ0.ne']
    have hcb : (1 - δ) * ((1 - q) / (1 - δ) - 1) = δ - q := by
      field_simp [(by linarith : 1 - δ ≠ 0)]; ring
    linarith
  have hneg1 : log (δ / q) = -log (q / δ) := by rw [← log_inv, inv_div]
  have hneg2 : log ((1 - δ) / (1 - q)) = -log ((1 - q) / (1 - δ)) := by rw [← log_inv, inv_div]
  have hln : 0 ≤ δ * log (δ / q) + (1 - δ) * log ((1 - δ) / (1 - q)) := by
    rw [hneg1, hneg2]; linarith
  simp only [logb]
  have heq : δ * (log (δ / q) / log 2) + (1 - δ) * (log ((1 - δ) / (1 - q)) / log 2) =
      (δ * log (δ / q) + (1 - δ) * log ((1 - δ) / (1 - q))) / log 2 := by ring
  rw [heq]; exact div_nonneg hln hlog2.le

/-- **Variational QGV Identity (`eq:var-qgv`):**
for `δ ∈ (0, 1)` and `z > 0`, `1 - log₂(1 + 3 z) + δ log₂ z ≤ R_QGV(δ)`. -/
theorem var_qgv {δ z : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hz0 : 0 < z) :
    1 - logb 2 (1 + 3 * z) + δ * logb 2 z ≤ rQGV δ := by
  have h13 : 0 < 1 + 3 * z := by linarith
  set q := 3 * z / (1 + 3 * z)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one h13).mpr (by linarith)
  have h1mq : 1 - q = 1 / (1 + 3 * z) := by
    dsimp only [q]; field_simp [h13.ne']; ring
  have hkl := binKL_nonneg hδ0 hδ1 hq0 hq1
  have hlogq : logb 2 q = logb 2 3 + logb 2 z - logb 2 (1 + 3 * z) := by
    dsimp only [q]
    rw [logb_div (by positivity) h13.ne', logb_mul (by norm_num) hz0.ne']
  have hlog1mq : logb 2 (1 / (1 + 3 * z)) = -logb 2 (1 + 3 * z) := by
    rw [logb_div one_ne_zero h13.ne', logb_one, zero_sub]
  rw [logb_div hδ0.ne' hq0.ne', hlogq, h1mq, logb_div (by linarith) (by positivity), hlog1mq] at hkl
  unfold rQGV binEnt
  linarith

/-- **Variational CSS-GV Identity (`eq:var-css`):**
for `δ ∈ (0, 1)` and `z > 0`, `1 - 2 log₂(1 + z) + 2 δ log₂ z ≤ R_CSS(δ)`. -/
theorem var_css {δ z : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hz0 : 0 < z) :
    1 - 2 * logb 2 (1 + z) + 2 * δ * logb 2 z ≤ rCSS δ := by
  have h1z : 0 < 1 + z := by linarith
  set q := z / (1 + z)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one h1z).mpr (by linarith)
  have h1mq : 1 - q = 1 / (1 + z) := by
    dsimp only [q]; field_simp [h1z.ne']; ring
  have hkl := binKL_nonneg hδ0 hδ1 hq0 hq1
  have hlogq : logb 2 q = logb 2 z - logb 2 (1 + z) := by
    dsimp only [q]; exact logb_div hz0.ne' h1z.ne'
  have hlog1mq : logb 2 (1 / (1 + z)) = -logb 2 (1 + z) := by
    rw [logb_div one_ne_zero h1z.ne', logb_one, zero_sub]
  rw [logb_div hδ0.ne' hq0.ne', hlogq, h1mq, logb_div (by linarith) (by positivity), hlog1mq] at hkl
  unfold rCSS binEnt
  linarith

/-- Helper: `logb 2 x < p / q` from `x ^ q < 2 ^ p` for `x > 0` and `q > 0`. -/
lemma logb2_lt_div_of_pow_lt {x : ℝ} {p q : ℕ} (hx : 0 < x) (hq : 0 < q)
    (h : x ^ q < (2 : ℝ) ^ p) : logb 2 x < (p : ℝ) / (q : ℝ) := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [lt_div_iff₀ hq']
  have h1 := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos hx q) h
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at h1
  linarith

/-- Helper: `p / q < logb 2 x` from `2 ^ p < x ^ q` for `x > 0` and `q > 0`. -/
lemma div_lt_logb2_of_pow_lt {x : ℝ} {p q : ℕ} (hx : 0 < x) (hq : 0 < q)
    (h : (2 : ℝ) ^ p < x ^ q) : (p : ℝ) / (q : ℝ) < logb 2 x := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_lt_iff₀ hq']
  have h1 := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at h1
  linarith

/-- Stabilizer pivot envelope `h(z) = (1 - log₂(1 + z)) / (1 + log₂((1 + 3 z)/(1 + z)))`. -/
noncomputable def stabH (z : ℝ) : ℝ :=
  (1 - logb 2 (1 + z)) / (1 + logb 2 ((1 + 3 * z) / (1 + z)))

lemma stabB_log_pos {z : ℝ} (hz0 : 0 < z) : 0 < logb 2 ((1 + 3 * z) / (1 + z)) := by
  have h1z : 0 < 1 + z := by linarith
  have hgt : 1 < (1 + 3 * z) / (1 + z) := (one_lt_div h1z).mpr (by linarith)
  exact logb_pos (by norm_num) hgt

/-- Appendix A Step 1: `stabH (791/5000) < 31/53 < logb 2 (3/2)`. -/
lemma appA_step1 :
    stabH (791 / 5000) < 31 / 53 ∧ (31 / 53 : ℝ) < logb 2 (3 / 2) := by
  constructor
  · unfold stabH
    have hB0 := stabB_log_pos (by norm_num : (0 : ℝ) < 791 / 5000)
    have hden : 0 < 1 + logb 2 ((1 + 3 * (791 / 5000 : ℝ)) / (1 + 791 / 5000)) := by linarith
    rw [div_lt_iff₀ hden]
    have hdiv : logb 2 ((1 + 3 * (791 / 5000 : ℝ)) / (1 + 791 / 5000)) =
        logb 2 (7373 / 5000) - logb 2 (5791 / 5000) := by
      have heq : (1 + 3 * (791 / 5000 : ℝ)) / (1 + 791 / 5000) = (7373 / 5000) / (5791 / 5000) := by norm_num
      rw [heq, logb_div (by norm_num) (by norm_num)]
    have h1z : (1 + 791 / 5000 : ℝ) = 5791 / 5000 := by norm_num
    rw [hdiv, h1z]
    -- Need `22 < 31 * logb 2 (7373/5000) + 22 * logb 2 (5791/5000)`:
    have hpow : (2 : ℝ) ^ 22 < (7373 / 5000 : ℝ) ^ 31 * (5791 / 5000 : ℝ) ^ 22 := by norm_num
    have hlog := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [logb_pow, logb_self_eq_one (by norm_num), mul_one,
      logb_mul (by positivity) (by positivity), logb_pow, logb_pow] at hlog
    push_cast at hlog
    linarith
  · exact div_lt_logb2_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) ^ 31 < (3 / 2 : ℝ) ^ 53)

/-- Appendix A Step 2: on `[791/5000, 1]`, `h(z) + δ log₂ z` is antitone for `0 < δ ≤ 16/125`. -/
lemma appA_step2 {δ : ℝ} (hδ1 : δ ≤ 16 / 125) {z : ℝ} (hzL : 791 / 5000 ≤ z) (hzR : z ≤ 1) :
    stabH z + δ * logb 2 z ≤ stabH (791 / 5000) + δ * logb 2 (791 / 5000) := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  set z0 : ℝ := 791 / 5000
  have hz0_pos : 0 < z0 := by positivity
  -- Prove `AntitoneOn (fun x => stabH x + δ * logb 2 x) (Icc z0 1)` via `antitoneOn_of_deriv_nonpos`:
  have hanti : AntitoneOn (fun x : ℝ => stabH x + δ * logb 2 x) (Icc z0 1) := by
    have hcont_den : ∀ x ∈ Icc z0 1, 1 + logb 2 ((1 + 3 * x) / (1 + x)) ≠ 0 := fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le hz0_pos hx.1
      linarith [stabB_log_pos hx0]
    have hderiv_at : ∀ x ∈ Icc z0 1,
        HasDerivAt (fun t : ℝ => stabH t + δ * logb 2 t)
          ((-(x / (1 + x) + stabH x * (2 * x / ((1 + x) * (1 + 3 * x)))) /
            (1 + logb 2 ((1 + 3 * x) / (1 + x))) + δ) / (x * log 2)) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hz0_pos hx.1
      have h1x : 0 < 1 + x := by linarith
      have h13x : 0 < 1 + 3 * x := by linarith
      have hden_ne : 1 + logb 2 ((1 + 3 * x) / (1 + x)) ≠ 0 := hcont_den x hx
      have h_log1x : HasDerivAt (fun t => logb 2 (1 + t)) (1 / ((1 + x) * log 2)) x := by
        have h1 : HasDerivAt (fun t => log (1 + t)) (1 / (1 + x)) x := by
          convert ((hasDerivAt_id' x).const_add 1).log h1x.ne' using 1
        have h2 : HasDerivAt (fun t => log (1 + t) / log 2) (1 / (1 + x) / log 2) x :=
          h1.div_const (log 2)
        have heq : (1 / (1 + x) / log 2 : ℝ) = 1 / ((1 + x) * log 2) := by
          field_simp [h1x.ne', hlog2.ne']
        simpa only [logb, heq] using h2
      have h_log13x : HasDerivAt (fun t => logb 2 (1 + 3 * t)) (3 / ((1 + 3 * x) * log 2)) x := by
        have h1 : HasDerivAt (fun t => 1 + 3 * t) 3 x := by
          convert ((hasDerivAt_id' x).const_mul 3).const_add 1 using 1; ring
        have h2 := (h1.log h13x.ne').div_const (log 2)
        have heq : (3 / (1 + 3 * x) / log 2 : ℝ) = 3 / ((1 + 3 * x) * log 2) := by
          field_simp [h13x.ne', hlog2.ne']
        simpa only [logb, heq] using h2
      have h_num : HasDerivAt (fun t => 1 - logb 2 (1 + t)) (-(1 / ((1 + x) * log 2))) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub h_log1x using 1; ring
      have h_den : HasDerivAt (fun t => 1 + logb 2 ((1 + 3 * t) / (1 + t)))
          (2 / ((1 + x) * (1 + 3 * x) * log 2)) x := by
        have hsub : HasDerivAt (fun t => 1 + (logb 2 (1 + 3 * t) - logb 2 (1 + t)))
            (3 / ((1 + 3 * x) * log 2) - 1 / ((1 + x) * log 2)) x := by
          convert (hasDerivAt_const x (1 : ℝ)).add (h_log13x.sub h_log1x) using 1; ring
        have heq_f : (fun t => 1 + logb 2 ((1 + 3 * t) / (1 + t))) =ᶠ[nhds x]
            (fun t => 1 + (logb 2 (1 + 3 * t) - logb 2 (1 + t))) := by
          filter_upwards [eventually_gt_nhds hx0] with t ht
          rw [logb_div (by linarith) (by linarith)]
        have hval : 3 / ((1 + 3 * x) * log 2) - 1 / ((1 + x) * log 2) =
            2 / ((1 + x) * (1 + 3 * x) * log 2) := by
          field_simp [h1x.ne', h13x.ne', hlog2.ne']; ring
        rw [hval] at hsub
        exact hsub.congr_of_eventuallyEq heq_f
      have h_stabH : HasDerivAt stabH
          ((-(1 / ((1 + x) * log 2)) * (1 + logb 2 ((1 + 3 * x) / (1 + x))) -
            (1 - logb 2 (1 + x)) * (2 / ((1 + x) * (1 + 3 * x) * log 2))) /
            (1 + logb 2 ((1 + 3 * x) / (1 + x))) ^ 2) x := h_num.div h_den hden_ne
      have h_logx : HasDerivAt (fun t => δ * logb 2 t) (δ / (x * log 2)) x := by
        have h1 : HasDerivAt (fun t => log t) (1 / x) x := by
          convert (hasDerivAt_id' x).log hx0.ne' using 1
        have h2 := (h1.div_const (log 2)).const_mul δ
        have heq : (δ * (1 / x / log 2) : ℝ) = δ / (x * log 2) := by
          field_simp [hx0.ne', hlog2.ne']
        simpa only [logb, heq] using h2
      have h_sum := h_stabH.add h_logx
      have hdv : (-(1 / ((1 + x) * log 2)) * (1 + logb 2 ((1 + 3 * x) / (1 + x))) -
            (1 - logb 2 (1 + x)) * (2 / ((1 + x) * (1 + 3 * x) * log 2))) /
            (1 + logb 2 ((1 + 3 * x) / (1 + x))) ^ 2 + δ / (x * log 2) =
          (-(x / (1 + x) + stabH x * (2 * x / ((1 + x) * (1 + 3 * x)))) /
            (1 + logb 2 ((1 + 3 * x) / (1 + x))) + δ) / (x * log 2) := by
        unfold stabH
        set D : ℝ := 1 + logb 2 ((1 + 3 * x) / (1 + x))
        have hD : D ≠ 0 := hden_ne
        field_simp [hx0.ne', h1x.ne', h13x.ne', hlog2.ne', hD]
        ring
      rwa [hdv] at h_sum
    apply antitoneOn_of_deriv_nonpos (convex_Icc z0 1)
    · exact fun x hx => (hderiv_at x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv_at x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_mem : x ∈ Icc z0 1 := interior_subset hx
      rw [(hderiv_at x hx_mem).deriv]
      have hx0 : 0 < x := lt_of_lt_of_le hz0_pos hx_mem.1
      have h1x : 0 < 1 + x := by linarith
      have h13x : 0 < 1 + 3 * x := by linarith
      have hden_pos : 0 < 1 + logb 2 ((1 + 3 * x) / (1 + x)) := by linarith [stabB_log_pos hx0]
      have hH_nn : 0 ≤ stabH x := by
        unfold stabH
        apply div_nonneg _ hden_pos.le
        have : logb 2 (1 + x) ≤ 1 := by
          calc logb 2 (1 + x) ≤ logb 2 2 := logb_le_logb_of_le (by norm_num) h1x (by linarith [hx_mem.2])
            _ = 1 := logb_self_eq_one (by norm_num)
        linarith
      -- Show `-(dh/d(log₂ x)) ≥ 16/125 ≥ δ` on the 3 subintervals:
      have hslope : (16 / 125 : ℝ) ≤
          (x / (1 + x) + stabH x * (2 * x / ((1 + x) * (1 + 3 * x)))) /
            (1 + logb 2 ((1 + 3 * x) / (1 + x))) := by
        have hmono_ratio : ∀ {u v : ℝ}, 0 < u → u ≤ v → (1 + 3 * u) / (1 + u) ≤ (1 + 3 * v) / (1 + v) := by
          intro u v hu huv
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        by_cases hx_half : 1 / 2 ≤ x
        · -- Subinterval `[1/2, 1]`: `x/(1+x) ≥ 1/3`, `1 + B(x) ≤ 2`, `(1/3)/2 = 1/6 > 16/125`:
          have h1 : (1 / 3 : ℝ) ≤ x / (1 + x) := by rw [le_div_iff₀ h1x]; linarith
          have hB : logb 2 ((1 + 3 * x) / (1 + x)) ≤ 1 := by
            calc logb 2 ((1 + 3 * x) / (1 + x))
                ≤ logb 2 ((1 + 3 * 1) / (1 + 1)) :=
                  logb_le_logb_of_le (by norm_num) (by positivity) (hmono_ratio hx0 hx_mem.2)
              _ = logb 2 2 := by norm_num
              _ = 1 := logb_self_eq_one (by norm_num)
          have h2 : 0 ≤ stabH x * (2 * x / ((1 + x) * (1 + 3 * x))) := by positivity
          rw [le_div_iff₀ hden_pos]; linarith
        · by_cases hx_third : 1 / 3 ≤ x
          · -- Subinterval `[1/3, 1/2]`: `x/(1+x) ≥ 1/4`, `1 + B(x) ≤ 1 + log₂(5/3) < 7/4`, `(1/4)/(7/4) = 1/7 > 16/125`:
            have h1 : (1 / 4 : ℝ) ≤ x / (1 + x) := by rw [le_div_iff₀ h1x]; linarith
            have h53 : logb 2 (5 / 3) < 3 / 4 :=
              logb2_lt_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (5 / 3 : ℝ) ^ 4 < 2 ^ 3)
            have hB : logb 2 ((1 + 3 * x) / (1 + x)) ≤ logb 2 (5 / 3) := by
              have hle : (1 + 3 * x) / (1 + x) ≤ 5 / 3 := by
                have := hmono_ratio hx0 (le_of_not_ge hx_half); norm_num at this; exact this
              exact logb_le_logb_of_le (by norm_num) (by positivity) hle
            have h2 : 0 ≤ stabH x * (2 * x / ((1 + x) * (1 + 3 * x))) := by positivity
            rw [le_div_iff₀ hden_pos]; linarith
          · -- Subinterval `[z0, 1/3]`: `1 + B(x) ≤ 65/41`, `stabH x ≥ 31/84`, `2x/((1+x)(1+3x)) ≥ 2z0/((1+z0)(1+3z0))`:
            have hx_le : x ≤ 1 / 3 := le_of_not_ge hx_third
            have h32_hi : logb 2 (3 / 2) < 24 / 41 :=
              logb2_lt_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (3 / 2 : ℝ) ^ 41 < 2 ^ 24)
            have hB : logb 2 ((1 + 3 * x) / (1 + x)) ≤ logb 2 (3 / 2) := by
              have hle : (1 + 3 * x) / (1 + x) ≤ 3 / 2 := by
                have := hmono_ratio hx0 hx_le; norm_num at this; exact this
              exact logb_le_logb_of_le (by norm_num) (by positivity) hle
            have h1pB_le : 1 + logb 2 ((1 + 3 * x) / (1 + x)) ≤ 65 / 41 := by linarith
            -- `stabH x ≥ 31 / 84`:
            have hH_ge : (31 / 84 : ℝ) ≤ stabH x := by
              unfold stabH
              rw [le_div_iff₀ hden_pos]
              have hnum_ge : logb 2 (3 / 2) ≤ 1 - logb 2 (1 + x) := by
                have hle : logb 2 (1 + x) ≤ logb 2 (4 / 3) :=
                  logb_le_logb_of_le (by norm_num) h1x (by linarith)
                have heq : 1 - logb 2 (4 / 3) = logb 2 (3 / 2) := by
                  calc 1 - logb 2 (4 / 3)
                      = logb 2 2 - logb 2 (4 / 3) := by rw [logb_self_eq_one (by norm_num)]
                    _ = logb 2 (2 / (4 / 3)) := (logb_div (by norm_num) (by norm_num)).symm
                    _ = logb 2 (3 / 2) := by norm_num
                linarith
              have hA_gt := appA_step1.2
              nlinarith
            have hfrac1 : z0 / (1 + z0) ≤ x / (1 + x) := by
              rw [div_le_div_iff₀ (by linarith) h1x]; nlinarith [hx_mem.1]
            have hfrac2 : 2 * z0 / ((1 + z0) * (1 + 3 * z0)) ≤ 2 * x / ((1 + x) * (1 + 3 * x)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              -- `2 z0 (1 + x)(1 + 3x) ≤ 2 x (1 + z0)(1 + 3 z0) ↔ 2 (x - z0) (1 - 3 x z0) ≥ 0`:
              have h1m3 : 0 ≤ 1 - 3 * x * z0 := by dsimp only [z0]; nlinarith [hx_le]
              nlinarith [hx_mem.1]
            have hterm2 : (31 / 84 : ℝ) * (2 * z0 / ((1 + z0) * (1 + 3 * z0))) ≤
                stabH x * (2 * x / ((1 + x) * (1 + 3 * x))) :=
              mul_le_mul hH_ge hfrac2 (by positivity) hH_nn
            rw [le_div_iff₀ hden_pos]
            have hnum_eval : (16 / 125 : ℝ) * (65 / 41) ≤
                z0 / (1 + z0) + (31 / 84) * (2 * z0 / ((1 + z0) * (1 + 3 * z0))) := by
              dsimp only [z0]; norm_num
            nlinarith
      have hneg : -(x / (1 + x) + stabH x * (2 * x / ((1 + x) * (1 + 3 * x)))) /
          (1 + logb 2 ((1 + 3 * x) / (1 + x))) + δ ≤ 0 := by
        rw [neg_div]; linarith
      exact div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
  exact hanti ⟨le_refl z0, by dsimp only [z0]; norm_num⟩ ⟨hzL, hzR⟩ hzL

private lemma appA_step3_nat :
    (3 : ℕ) ^ 125 * 2373 ^ 16 * 125 ^ 109 < 4 ^ 125 * 640 ^ 16 * 109 ^ 109 := by
  decide

set_option maxRecDepth 2000 in
private lemma appA_step3_end :
    logb 2 (3 / 2) + (16 / 125 : ℝ) * logb 2 (791 / 5000) < rQGV (16 / 125) := by
  unfold rQGV binEnt
  have hreal : (3 : ℝ) ^ 125 * (2373 : ℝ) ^ 16 * (125 : ℝ) ^ 109 <
      (4 : ℝ) ^ 125 * (640 : ℝ) ^ 16 * (109 : ℝ) ^ 109 := by
    have h := (Nat.cast_lt (α := ℝ)).mpr appA_step3_nat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have h2p : (0 : ℝ) < (2 : ℝ) ^ 125 := pow_pos (by norm_num : (0 : ℝ) < 2) 125
  have h5000p : (0 : ℝ) < (5000 : ℝ) ^ 16 := pow_pos (by norm_num : (0 : ℝ) < 5000) 16
  have h125p : (0 : ℝ) < (125 : ℝ) ^ 109 := pow_pos (by norm_num : (0 : ℝ) < 125) 109
  have hdiv := div_lt_div_of_pos_right hreal (mul_pos (mul_pos h2p h5000p) h125p)
  have hl : (3 : ℝ) ^ 125 * (2373 : ℝ) ^ 16 * (125 : ℝ) ^ 109 /
      ((2 : ℝ) ^ 125 * (5000 : ℝ) ^ 16 * (125 : ℝ) ^ 109) =
      (3 / 2 : ℝ) ^ 125 * (3 * (791 / 5000 : ℝ)) ^ 16 := by
    rw [mul_div_mul_right _ _ h125p.ne', mul_div_mul_comm, ← div_pow, ← div_pow]
    have h3z : (2373 : ℝ) / 5000 = 3 * (791 / 5000 : ℝ) := by norm_num
    rw [h3z]
  have hr : (4 : ℝ) ^ 125 * (640 : ℝ) ^ 16 * (109 : ℝ) ^ 109 /
      ((2 : ℝ) ^ 125 * (5000 : ℝ) ^ 16 * (125 : ℝ) ^ 109) =
      (2 : ℝ) ^ 125 * (16 / 125 : ℝ) ^ 16 * (109 / 125 : ℝ) ^ 109 := by
    rw [mul_div_mul_comm, mul_div_mul_comm, ← div_pow, ← div_pow, ← div_pow]
    have h1 : (4 : ℝ) / 2 = 2 := by norm_num
    have h2 : (640 : ℝ) / 5000 = 16 / 125 := by norm_num
    rw [h1, h2]
  have hpow : (3 / 2 : ℝ) ^ 125 * (3 * (791 / 5000 : ℝ)) ^ 16 <
      (2 : ℝ) ^ 125 * (16 / 125 : ℝ) ^ 16 * (109 / 125 : ℝ) ^ 109 := by linarith
  have hp1 : (0 : ℝ) < (3 / 2 : ℝ) ^ 125 := pow_pos (by norm_num : (0 : ℝ) < 3 / 2) 125
  have hp2 : (0 : ℝ) < (3 * (791 / 5000 : ℝ)) ^ 16 := pow_pos (by norm_num : (0 : ℝ) < 3 * (791 / 5000)) 16
  have hp4 : (0 : ℝ) < (16 / 125 : ℝ) ^ 16 := pow_pos (by norm_num : (0 : ℝ) < 16 / 125) 16
  have hp5 : (0 : ℝ) < (109 / 125 : ℝ) ^ 109 := pow_pos (by norm_num : (0 : ℝ) < 109 / 125) 109
  have hlog := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (mul_pos hp1 hp2) hpow
  rw [logb_mul hp1.ne' hp2.ne',
    logb_mul (mul_pos h2p hp4).ne' hp5.ne',
    logb_mul h2p.ne' hp4.ne',
    logb_pow, logb_pow, logb_pow, logb_pow, logb_pow,
    logb_self_eq_one (by norm_num), mul_one,
    logb_mul (by norm_num) (by norm_num)] at hlog
  push_cast at hlog
  have h1m : (1 - 16 / 125 : ℝ) = 109 / 125 := by norm_num
  rw [h1m]; linarith

/-- Appendix A Step 3: for `0 < δ ≤ 16/125`, `log₂(3/2) + δ log₂(791/5000) < R_QGV(δ)`. -/
lemma appA_step3 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 16 / 125) :
    logb 2 (3 / 2) + δ * logb 2 (791 / 5000) < rQGV δ := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  set z0 : ℝ := 791 / 5000
  set δ1 : ℝ := 16 / 125
  have hend : logb 2 (3 / 2) + δ1 * logb 2 z0 < rQGV δ1 := appA_step3_end
  -- Show `Δ(t) = rQGV t - (logb 2 (3/2) + t * logb 2 z0)` is antitone on `(0, δ1]`:
  have hanti : AntitoneOn (fun t : ℝ => rQGV t - (logb 2 (3 / 2) + t * logb 2 z0)) (Icc δ δ1) := by
    have hderiv_at : ∀ t ∈ Icc δ δ1,
        HasDerivAt (fun s : ℝ => rQGV s - (logb 2 (3 / 2) + s * logb 2 z0))
          (logb 2 (t / (3 * (1 - t))) - logb 2 z0) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
      have ht1 : t < 1 := by dsimp only [δ1] at ht; linarith [ht.2]
      have h1mt : 0 < 1 - t := by linarith
      have hd1 : HasDerivAt (fun s => s * logb 2 s) (logb 2 t + 1 / log 2) t := by
        have h1 : HasDerivAt (fun s => s * log s) (log t + 1) t := by
          convert (hasDerivAt_id' t).mul ((hasDerivAt_id' t).log ht0.ne') using 1
          field_simp [ht0.ne']
        have h2 := h1.div_const (log 2)
        have hfn : (fun s => s * log s / log 2) = (fun s => s * logb 2 s) := by
          ext s; simp [logb, mul_div_assoc]
        have hdv : (log t + 1) / log 2 = logb 2 t + 1 / log 2 := by simp [logb]; ring
        rwa [hfn, hdv] at h2
      have hd2 : HasDerivAt (fun s => (1 - s) * logb 2 (1 - s)) (-logb 2 (1 - t) - 1 / log 2) t := by
        have h1 : HasDerivAt (fun s => (1 - s) * log (1 - s)) (-log (1 - t) - 1) t := by
          have hlin : HasDerivAt (fun s => 1 - s) (-1) t := by
            convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
          convert hlin.mul (hlin.log h1mt.ne') using 1
          field_simp [h1mt.ne']; ring
        have h2 := h1.div_const (log 2)
        have hfn : (fun s => (1 - s) * log (1 - s) / log 2) = (fun s => (1 - s) * logb 2 (1 - s)) := by
          ext s; simp [logb, mul_div_assoc]
        have hdv : (-log (1 - t) - 1) / log 2 = -logb 2 (1 - t) - 1 / log 2 := by simp [logb]; ring
        rwa [hfn, hdv] at h2
      have hd_H : HasDerivAt binEnt (logb 2 (1 - t) - logb 2 t) t := by
        have heq : binEnt = fun s => -(s * logb 2 s) - (1 - s) * logb 2 (1 - s) := by
          ext s; unfold binEnt; ring
        rw [heq]
        convert hd1.neg.sub hd2 using 1; ring
      have hd_rQGV : HasDerivAt rQGV (logb 2 t - logb 2 (1 - t) - logb 2 3) t := by
        unfold rQGV
        have hd3 : HasDerivAt (fun s => s * logb 2 3) (logb 2 3) t := by
          convert (hasDerivAt_id' t).mul_const (logb 2 3) using 1; ring
        convert ((hasDerivAt_const t (1 : ℝ)).sub hd_H).sub hd3 using 1; ring
      have hd_lin : HasDerivAt (fun s => logb 2 (3 / 2) + s * logb 2 z0) (logb 2 z0) t := by
        convert (hasDerivAt_const t (logb 2 (3 / 2))).add ((hasDerivAt_id' t).mul_const (logb 2 z0)) using 1; ring
      convert hd_rQGV.sub hd_lin using 1
      rw [logb_div ht0.ne' (by positivity), logb_mul (by norm_num) h1mt.ne']; ring
    apply antitoneOn_of_deriv_nonpos (convex_Icc δ δ1)
    · exact fun t ht => (hderiv_at t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_at t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_mem := interior_subset ht
      rw [(hderiv_at t ht_mem).deriv]
      have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht_mem.1
      have h1mt : 0 < 1 - t := by dsimp only [δ1] at ht_mem; linarith [ht_mem.2]
      have hle : t / (3 * (1 - t)) ≤ z0 := by
        rw [div_le_iff₀ (by positivity)]
        dsimp only [z0, δ1] at ht_mem ⊢; linarith [ht_mem.2]
      have hlog_le : logb 2 (t / (3 * (1 - t))) ≤ logb 2 z0 :=
        logb_le_logb_of_le (by norm_num) (by positivity) hle
      linarith
  have hge := hanti ⟨le_refl δ, hδ1⟩ ⟨hδ1, le_refl δ1⟩ hδ1
  linarith

/-- **Theorem 2 (`thm:stab-gf-barrier`) — General-Stabilizer QGV Generating-Function Barrier:**
for every binary `[[n, k]]` stabilizer code `S ≤ S^⊥` (`n ≥ 1`, `0 ≤ k ≤ n`, `dim S = n - k`),
every `0 < δ ≤ 16/125`, and every `z ∈ (0, 1]`,
`k - log₂ L(z) + n δ log₂ z ≤ n R_QGV(δ)`. -/
theorem stab_gf_barrier {n k : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hn : 1 ≤ n) (hk : k ≤ n)
    {δ z : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 16 / 125) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (k : ℝ) - logb 2 (cosetGF S z) + (n : ℝ) * δ * logb 2 z ≤ (n : ℝ) * rQGV δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set F : ℝ → ℝ := fun w => ((k : ℝ) - logb 2 (cosetGF S w)) / (n : ℝ)
  suffices hF : F z + δ * logb 2 z ≤ rQGV δ by
    have hmul := mul_le_mul_of_nonneg_left hF hn_pos.le
    dsimp only [F] at hmul
    have hdiv : (n : ℝ) * (((k : ℝ) - logb 2 (cosetGF S z)) / (n : ℝ) + δ * logb 2 z) =
        (k : ℝ) - logb 2 (cosetGF S z) + (n : ℝ) * δ * logb 2 z := by
      field_simp [hn_pos.ne']
    linarith
  -- Bound on `(0, 1/9]`: `F w ≤ 1 - log₂(1 + 3 w)`:
  have hsmall : ∀ w : ℝ, 0 < w → w ≤ 1 / 9 → F w ≤ 1 - logb 2 (1 + 3 * w) := by
    intro w hw0 hw9
    have hratio := stab_cauchy_schwarz_ratio S hiso hdim hk hw0 (by linarith)
    have htb : stabB w ≤ stabT w := (stabT_ge_stabB_iff hw0).mpr hw9
    have hb0 : 0 ≤ stabB w := by unfold stabB; positivity
    have hW_ge : weightEnum S (stabB w) ≤ weightEnum S (stabT w) := weightEnum_mono_z S hb0 htb
    have hWb_pos : 0 < weightEnum S (stabB w) := by linarith [weightEnum_ge_one S hb0]
    have hW_ratio : 1 ≤ weightEnum S (stabT w) / weightEnum S (stabB w) := (one_le_div hWb_pos).mpr hW_ge
    have hL_lb : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + 3 * w) ^ n ≤ cosetGF S w := by
      have h1 : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + 3 * w) ^ n * 1 ≤
          ((2 : ℝ) ^ (n - k))⁻¹ * (1 + 3 * w) ^ n * (weightEnum S (stabT w) / weightEnum S (stabB w)) :=
        mul_le_mul_of_nonneg_left hW_ratio (by positivity)
      linarith
    have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hL_lb
    rw [logb_mul (by positivity) (by positivity), logb_inv, logb_pow, logb_pow,
      logb_self_eq_one (by norm_num), mul_one] at hlog
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
    rw [hnk_cast] at hlog
    dsimp only [F]
    rw [div_le_iff₀ hn_pos]; linarith
  by_cases hz9 : z ≤ 1 / 9
  · linarith [hsmall z hz0 hz9, var_qgv hδ0 (by linarith) hz0]
  · -- Regime 2: `1/9 < z ≤ 1`:
    have hz_ge9 : 1 / 9 ≤ z := le_of_not_ge hz9
    -- Flat cap `F z ≤ log₂(3/2)`:
    have hflat : F z ≤ logb 2 (3 / 2) := by
      have hmono : cosetGF S (1 / 9) ≤ cosetGF S z := cosetGF_mono S (by norm_num) hz_ge9
      have hL9_pos : 0 < cosetGF S (1 / 9) := by linarith [cosetGF_ge_one S (by norm_num : (0 : ℝ) ≤ 1 / 9)]
      have hlog : logb 2 (cosetGF S (1 / 9)) ≤ logb 2 (cosetGF S z) :=
        logb_le_logb_of_le (by norm_num) hL9_pos hmono
      have hF_le : F z ≤ F (1 / 9) := by
        dsimp only [F]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hF9 := hsmall (1 / 9) (by norm_num) (le_refl _)
      have heq : 1 - logb 2 (1 + 3 * (1 / 9 : ℝ)) = logb 2 (3 / 2) := by
        calc 1 - logb 2 (1 + 3 * (1 / 9 : ℝ))
            = logb 2 2 - logb 2 (4 / 3) := by rw [logb_self_eq_one (by norm_num)]; norm_num
          _ = logb 2 (2 / (4 / 3)) := (logb_div (by norm_num) (by norm_num)).symm
          _ = logb 2 (3 / 2) := by norm_num
      linarith
    -- Pivot envelope `F z ≤ stabH z`:
    have hpivot : F z ≤ stabH z := by
      obtain ⟨P, hPcard, hcompl⟩ := exists_pivot_set S
      rw [hdim] at hPcard
      have hpf := (stab_full_pivot_fourier S hiso hdim hk P hPcard hcompl hz0 hz1)
      have hpf_le := hpf.2.trans hpf.1
      have ht0 : 0 ≤ stabT z := div_nonneg (by linarith) (by linarith)
      have hW_ge1 : 1 ≤ weightEnum S (stabT z) := weightEnum_ge_one S ht0
      have hL_lb : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k ≤ cosetGF S z := by
        have h1 : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k * 1 ≤
            ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k * weightEnum S (stabT z) :=
          mul_le_mul_of_nonneg_left hW_ge1 (by positivity)
        linarith
      have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hL_lb
      rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
        logb_inv, logb_pow, logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
      rw [hnk_cast] at hlog
      set r := (k : ℝ) / (n : ℝ)
      have hF_le_r : F z ≤ r := by
        dsimp only [F, r]
        have hL1 : 0 ≤ logb 2 (cosetGF S z) := logb_nonneg (by norm_num) (cosetGF_ge_one S hz0.le)
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hF_le_lin : F z ≤ 1 - logb 2 (1 + z) - r * logb 2 ((1 + 3 * z) / (1 + z)) := by
        rw [logb_div (by linarith) (by linarith)]
        dsimp only [F, r]
        have hmul : (n : ℝ) * (((k : ℝ) - logb 2 (cosetGF S z)) / (n : ℝ)) ≤
            (n : ℝ) * (1 - logb 2 (1 + z) - ((k : ℝ) / (n : ℝ)) * (logb 2 (1 + 3 * z) - logb 2 (1 + z))) := by
          have hl : (n : ℝ) * (((k : ℝ) - logb 2 (cosetGF S z)) / (n : ℝ)) = (k : ℝ) - logb 2 (cosetGF S z) := by
            field_simp [hn_pos.ne']
          have hr : (n : ℝ) * (1 - logb 2 (1 + z) - ((k : ℝ) / (n : ℝ)) * (logb 2 (1 + 3 * z) - logb 2 (1 + z))) =
              (n : ℝ) - ((n : ℝ) - (k : ℝ)) * logb 2 (1 + z) - (k : ℝ) * logb 2 (1 + 3 * z) := by
            field_simp [hn_pos.ne']; ring
          rw [hl, hr]; linarith
        exact le_of_mul_le_mul_left hmul hn_pos
      have hB_pos : 0 < logb 2 ((1 + 3 * z) / (1 + z)) := stabB_log_pos hz0
      unfold stabH
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    -- Merge flat cap on `[1/9, 791/5000]` and pivot envelope on `[791/5000, 1]`:
    by_cases hz0_le : z ≤ 791 / 5000
    · have hlogz : logb 2 z ≤ logb 2 (791 / 5000) := logb_le_logb_of_le (by norm_num) hz0 hz0_le
      have hstep : F z + δ * logb 2 z ≤ logb 2 (3 / 2) + δ * logb 2 (791 / 5000) := by
        nlinarith
      exact hstep.trans (appA_step3 hδ0 hδ1).le
    · have hz0_ge : 791 / 5000 ≤ z := le_of_not_ge hz0_le
      have hstep1 : F z + δ * logb 2 z ≤ stabH z + δ * logb 2 z := by linarith
      have hstep2 := appA_step2 hδ1 hz0_ge hz1
      have hstep3 : stabH (791 / 5000) < logb 2 (3 / 2) := appA_step1.1.trans appA_step1.2
      have hstep4 := appA_step3 hδ0 hδ1
      linarith

/-- CSS pivot envelope `h_CSS(z) = (1 - log₂(1 + z)) / (1 + log₂(1 + z))`. -/
noncomputable def cssH (z : ℝ) : ℝ :=
  (1 - logb 2 (1 + z)) / (1 + logb 2 (1 + z))

/-- CSS flat cap `A_CSS = 1 - 2 log₂(4 - 2 √2)`. -/
noncomputable def cssACap : ℝ :=
  1 - 2 * logb 2 (4 - 2 * sqrt 2)

/-- Appendix B Step 1: `cssH (57/250) < 19/35 < cssACap`. -/
lemma appB_step1 : cssH (57 / 250) < 19 / 35 ∧ (19 / 35 : ℝ) < cssACap := by
  constructor
  · unfold cssH
    have hlog_pos : 0 < logb 2 (1 + 57 / 250 : ℝ) := logb_pos (by norm_num) (by norm_num)
    rw [div_lt_iff₀ (by linarith)]
    have h1 : (1 + 57 / 250 : ℝ) = 307 / 250 := by norm_num
    rw [h1]
    have hpow : (2 : ℝ) ^ 8 < (307 / 250 : ℝ) ^ 27 := by norm_num
    have hlog := div_lt_logb2_of_pow_lt (by norm_num) (by norm_num) hpow
    linarith
  · unfold cssACap
    have hsq2_gt : (14142 / 10000 : ℝ) < sqrt 2 := by
      have : (14142 / 10000 : ℝ) ^ 2 < 2 := by norm_num
      have h2 := sqrt_lt_sqrt (by positivity) this
      rwa [sqrt_sq (by positivity)] at h2
    have h4m : 4 - 2 * sqrt 2 < 2929 / 2500 := by linarith
    have h4m_pos : 0 < 4 - 2 * sqrt 2 := by
      have hsq2_lt : sqrt 2 < 3 / 2 := by
        have : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
        have h2 := sqrt_lt_sqrt (by positivity) this
        rwa [sqrt_sq (by positivity)] at h2
      linarith
    have hlog1 : logb 2 (4 - 2 * sqrt 2) < logb 2 (2929 / 2500) :=
      logb_lt_logb (by norm_num) h4m_pos h4m
    have hlog2 : logb 2 (2929 / 2500) < 16 / 70 :=
      logb2_lt_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (2929 / 2500 : ℝ) ^ 70 < 2 ^ 16)
    linarith

/-- Appendix B Step 2: on `[57/250, 1]`, `cssH z + 2 δ log₂ z` is antitone for `0 < δ ≤ 1/13`. -/
lemma appB_step2 {δ : ℝ} (hδ1 : δ ≤ 1 / 13) {z : ℝ} (hzL : 57 / 250 ≤ z) (hzR : z ≤ 1) :
    cssH z + 2 * δ * logb 2 z ≤ cssH (57 / 250) + 2 * δ * logb 2 (57 / 250) := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  set z0 : ℝ := 57 / 250
  have hz0_pos : 0 < z0 := by positivity
  have hanti : AntitoneOn (fun x : ℝ => cssH x + 2 * δ * logb 2 x) (Icc z0 1) := by
    have hderiv_at : ∀ x ∈ Icc z0 1,
        HasDerivAt (fun t : ℝ => cssH t + 2 * δ * logb 2 t)
          ((-2 * x / ((1 + x) * (1 + logb 2 (1 + x)) ^ 2) + 2 * δ) / (x * log 2)) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hz0_pos hx.1
      have h1x : 0 < 1 + x := by linarith
      have hden_pos : 0 < 1 + logb 2 (1 + x) := by linarith [logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < 1 + x)]
      have h_log1x : HasDerivAt (fun t => logb 2 (1 + t)) (1 / ((1 + x) * log 2)) x := by
        have h1 : HasDerivAt (fun t => log (1 + t)) (1 / (1 + x)) x := by
          convert ((hasDerivAt_id' x).const_add 1).log h1x.ne' using 1
        have h2 := h1.div_const (log 2)
        have heq : (1 / (1 + x) / log 2 : ℝ) = 1 / ((1 + x) * log 2) := by
          field_simp [h1x.ne', hlog2.ne']
        simpa only [logb, heq] using h2
      have h_num : HasDerivAt (fun t => 1 - logb 2 (1 + t)) (-(1 / ((1 + x) * log 2))) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub h_log1x using 1; ring
      have h_den : HasDerivAt (fun t => 1 + logb 2 (1 + t)) (1 / ((1 + x) * log 2)) x := by
        convert (hasDerivAt_const x (1 : ℝ)).add h_log1x using 1; ring
      have h_cssH : HasDerivAt cssH
          ((-(1 / ((1 + x) * log 2)) * (1 + logb 2 (1 + x)) -
            (1 - logb 2 (1 + x)) * (1 / ((1 + x) * log 2))) /
            (1 + logb 2 (1 + x)) ^ 2) x := h_num.div h_den hden_pos.ne'
      have h_logx : HasDerivAt (fun t => 2 * δ * logb 2 t) (2 * δ / (x * log 2)) x := by
        have h1 : HasDerivAt (fun t => log t) (1 / x) x := by
          convert (hasDerivAt_id' x).log hx0.ne' using 1
        have h2 := (h1.div_const (log 2)).const_mul (2 * δ)
        have heq : (2 * δ * (1 / x / log 2) : ℝ) = 2 * δ / (x * log 2) := by
          field_simp [hx0.ne', hlog2.ne']
        simpa only [logb, heq] using h2
      have h_sum := h_cssH.add h_logx
      have hdv : (-(1 / ((1 + x) * log 2)) * (1 + logb 2 (1 + x)) -
            (1 - logb 2 (1 + x)) * (1 / ((1 + x) * log 2))) /
            (1 + logb 2 (1 + x)) ^ 2 + 2 * δ / (x * log 2) =
          (-2 * x / ((1 + x) * (1 + logb 2 (1 + x)) ^ 2) + 2 * δ) / (x * log 2) := by
        field_simp [hx0.ne', h1x.ne', hlog2.ne', hden_pos.ne']; ring
      rwa [hdv] at h_sum
    apply antitoneOn_of_deriv_nonpos (convex_Icc z0 1)
    · exact fun x hx => (hderiv_at x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv_at x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_mem := interior_subset hx
      rw [(hderiv_at x hx_mem).deriv]
      have hx0 : 0 < x := lt_of_lt_of_le hz0_pos hx_mem.1
      have h1x : 0 < 1 + x := by linarith
      have hden_pos : 0 < 1 + logb 2 (1 + x) := by
        linarith [logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < 1 + x)]
      have hslope : (2 / 13 : ℝ) ≤ 2 * x / ((1 + x) * (1 + logb 2 (1 + x)) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        by_cases hx_half : 1 / 2 ≤ x
        · have hlog_le : logb 2 (1 + x) ≤ 1 := by
            calc logb 2 (1 + x) ≤ logb 2 2 := logb_le_logb_of_le (by norm_num) h1x (by linarith [hx_mem.2])
              _ = 1 := logb_self_eq_one (by norm_num)
          have hsq : (1 + logb 2 (1 + x)) ^ 2 ≤ 4 := by nlinarith
          nlinarith
        · by_cases hx_third : 1 / 3 ≤ x
          · have hlog_le : logb 2 (1 + x) < 24 / 41 := by
              have h1 : logb 2 (1 + x) ≤ logb 2 (3 / 2) :=
                logb_le_logb_of_le (by norm_num) h1x (by linarith)
              have h2 := logb2_lt_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (3 / 2 : ℝ) ^ 41 < 2 ^ 24)
              linarith
            have hsq : (1 + logb 2 (1 + x)) ^ 2 ≤ (65 / 41 : ℝ) ^ 2 := by nlinarith
            nlinarith
          · have hlog_le : logb 2 (1 + x) < 5 / 12 := by
              have h1 : logb 2 (1 + x) ≤ logb 2 (4 / 3) :=
                logb_le_logb_of_le (by norm_num) h1x (by linarith)
              have h2 := logb2_lt_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (4 / 3 : ℝ) ^ 12 < 2 ^ 5)
              linarith
            have hsq : (1 + logb 2 (1 + x)) ^ 2 ≤ (17 / 12 : ℝ) ^ 2 := by nlinarith
            have hfrac : 2 * z0 / (1 + z0) ≤ 2 * x / (1 + x) := by
              rw [div_le_div_iff₀ (by positivity) h1x]; nlinarith [hx_mem.1]
            have hmul : (2 / 13 : ℝ) * (17 / 12 : ℝ) ^ 2 ≤ 2 * z0 / (1 + z0) := by
              dsimp only [z0]; norm_num
            have h2x : (2 / 13 : ℝ) * (17 / 12 : ℝ) ^ 2 * (1 + x) ≤ 2 * x := by
              have := (le_div_iff₀ h1x).mp (hmul.trans hfrac); linarith
            nlinarith
      have hneg : -2 * x / ((1 + x) * (1 + logb 2 (1 + x)) ^ 2) + 2 * δ ≤ 0 := by
        have heq : -2 * x / ((1 + x) * (1 + logb 2 (1 + x)) ^ 2) =
            -(2 * x / ((1 + x) * (1 + logb 2 (1 + x)) ^ 2)) := by ring
        rw [heq]; linarith
      exact div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
  exact hanti ⟨le_refl z0, by dsimp only [z0]; norm_num⟩ ⟨hzL, hzR⟩ hzL

/-- Appendix B Step 3: for `0 < δ ≤ 1/13`, `cssACap + 2 δ log₂(57/250) < rCSS δ`. -/
lemma appB_step3 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 13) :
    cssACap + 2 * δ * logb 2 (57 / 250) < rCSS δ := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  set z0 : ℝ := 57 / 250
  set δ1 : ℝ := 1 / 13
  -- Endpoint inequality at `δ1 = 1/13`:
  have hend : cssACap + 2 * δ1 * logb 2 z0 < rCSS δ1 := by
    have hsq2_lt : sqrt 2 < 14143 / 10000 := by
      have : (2 : ℝ) < (14143 / 10000 : ℝ) ^ 2 := by norm_num
      have h2 := sqrt_lt_sqrt (by positivity) this
      rwa [sqrt_sq (by positivity)] at h2
    have h4m_gt : (5857 / 5000 : ℝ) < 4 - 2 * sqrt 2 := by linarith
    have hA_lt : cssACap < 1 - 2 * logb 2 (5857 / 5000) := by
      unfold cssACap
      have := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h4m_gt
      linarith
    have hpow : z0 / (5857 / 5000 : ℝ) ^ 13 < (1 / 13 : ℝ) * (12 / 13 : ℝ) ^ 12 := by
      dsimp only [z0]; norm_num
    have hlog := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by dsimp only [z0]; positivity) hpow
    rw [logb_div (by dsimp only [z0]; positivity) (by positivity), logb_pow,
      logb_mul (by norm_num) (by positivity), logb_pow] at hlog
    push_cast at hlog
    unfold rCSS binEnt
    have h1m : (1 - δ1 : ℝ) = 12 / 13 := by dsimp only [δ1]; norm_num
    rw [h1m]; dsimp only [δ1] at *; linarith
  -- Antitonicity of `Δ_CSS(t) = rCSS t - (cssACap + 2 t log₂ z0)` on `[δ, δ1]`:
  have hanti : AntitoneOn (fun t : ℝ => rCSS t - (cssACap + 2 * t * logb 2 z0)) (Icc δ δ1) := by
    have hderiv_at : ∀ t ∈ Icc δ δ1,
        HasDerivAt (fun s : ℝ => rCSS s - (cssACap + 2 * s * logb 2 z0))
          (2 * (logb 2 (t / (1 - t)) - logb 2 z0)) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
      have ht1 : t < 1 := by dsimp only [δ1] at ht; linarith [ht.2]
      have h1mt : 0 < 1 - t := by linarith
      have hd1 : HasDerivAt (fun s => s * logb 2 s) (logb 2 t + 1 / log 2) t := by
        have h1 : HasDerivAt (fun s => s * log s) (log t + 1) t := by
          convert (hasDerivAt_id' t).mul ((hasDerivAt_id' t).log ht0.ne') using 1
          field_simp [ht0.ne']
        have h2 := h1.div_const (log 2)
        have hfn : (fun s => s * log s / log 2) = (fun s => s * logb 2 s) := by
          ext s; simp [logb, mul_div_assoc]
        have hdv : (log t + 1) / log 2 = logb 2 t + 1 / log 2 := by simp [logb]; ring
        rwa [hfn, hdv] at h2
      have hd2 : HasDerivAt (fun s => (1 - s) * logb 2 (1 - s)) (-logb 2 (1 - t) - 1 / log 2) t := by
        have h1 : HasDerivAt (fun s => (1 - s) * log (1 - s)) (-log (1 - t) - 1) t := by
          have hlin : HasDerivAt (fun s => 1 - s) (-1) t := by
            convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
          convert hlin.mul (hlin.log h1mt.ne') using 1
          field_simp [h1mt.ne']; ring
        have h2 := h1.div_const (log 2)
        have hfn : (fun s => (1 - s) * log (1 - s) / log 2) = (fun s => (1 - s) * logb 2 (1 - s)) := by
          ext s; simp [logb, mul_div_assoc]
        have hdv : (-log (1 - t) - 1) / log 2 = -logb 2 (1 - t) - 1 / log 2 := by simp [logb]; ring
        rwa [hfn, hdv] at h2
      have hd_H : HasDerivAt binEnt (logb 2 (1 - t) - logb 2 t) t := by
        have heq : binEnt = fun s => -(s * logb 2 s) - (1 - s) * logb 2 (1 - s) := by
          ext s; unfold binEnt; ring
        rw [heq]; convert hd1.neg.sub hd2 using 1; ring
      have hd_rCSS : HasDerivAt rCSS (2 * (logb 2 t - logb 2 (1 - t))) t := by
        unfold rCSS
        convert (hasDerivAt_const t (1 : ℝ)).sub (hd_H.const_mul 2) using 1; ring
      have hd_lin : HasDerivAt (fun s => cssACap + 2 * s * logb 2 z0) (2 * logb 2 z0) t := by
        have h1 : HasDerivAt (fun s => 2 * s * logb 2 z0) (2 * logb 2 z0) t := by
          convert ((hasDerivAt_id' t).const_mul 2).mul_const (logb 2 z0) using 1; ring
        convert (hasDerivAt_const t cssACap).add h1 using 1; ring
      convert hd_rCSS.sub hd_lin using 1
      rw [logb_div ht0.ne' h1mt.ne']; ring
    apply antitoneOn_of_deriv_nonpos (convex_Icc δ δ1)
    · exact fun t ht => (hderiv_at t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_at t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_mem := interior_subset ht
      rw [(hderiv_at t ht_mem).deriv]
      have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht_mem.1
      have h1mt : 0 < 1 - t := by dsimp only [δ1] at ht_mem; linarith [ht_mem.2]
      have hle : t / (1 - t) ≤ z0 := by
        rw [div_le_iff₀ h1mt]; dsimp only [z0, δ1] at ht_mem ⊢; linarith [ht_mem.2]
      have hlog_le := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
      linarith
  have hge := hanti ⟨le_refl δ, hδ1⟩ ⟨hδ1, le_refl δ1⟩ hδ1
  linarith

/-- **Theorem 5 (`thm:css-gf-barrier`) — CSS-GV Generating-Function Barrier:**
for every binary `[[n, k]]` CSS code `(S_X, S_Z)` (`S_X ≤ S_Z^⊥`, `dim S_X + dim S_Z = n - k`,
`n ≥ 1`, `k ≤ n`), every `0 < δ ≤ 1/13`, and every `z ∈ (0, 1]`,
`k - log₂ (L_X(z) L_Z(z)) + 2 n δ log₂ z ≤ n R_CSS(δ)`. -/
theorem css_gf_barrier {n k : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ)
    (hsum : Module.finrank (ZMod 2) SX + Module.finrank (ZMod 2) SZ = n - k)
    (hn : 1 ≤ n) (hk : k ≤ n)
    {δ z : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 13) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (k : ℝ) - logb 2 (cssCosetGF SX SZ z * cssCosetGF SZ SX z) + 2 * (n : ℝ) * δ * logb 2 z ≤
      (n : ℝ) * rCSS δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set F : ℝ → ℝ := fun w => ((k : ℝ) - logb 2 (cssCosetGF SX SZ w * cssCosetGF SZ SX w)) / (n : ℝ)
  suffices hF : F z + 2 * δ * logb 2 z ≤ rCSS δ by
    have hmul := mul_le_mul_of_nonneg_left hF hn_pos.le
    dsimp only [F] at hmul
    have hdiv : (n : ℝ) * (((k : ℝ) - logb 2 (cssCosetGF SX SZ z * cssCosetGF SZ SX z)) / (n : ℝ) +
        2 * δ * logb 2 z) =
        (k : ℝ) - logb 2 (cssCosetGF SX SZ z * cssCosetGF SZ SX z) + 2 * (n : ℝ) * δ * logb 2 z := by
      field_simp [hn_pos.ne']
    linarith
  have hsmall : ∀ w : ℝ, 0 < w → w ≤ cssZCut → F w ≤ 1 - 2 * logb 2 (1 + w) := by
    intro w hw0 hwcut
    have hcut_le1 : cssZCut ≤ 1 := by
      unfold cssZCut
      have h1 : (1 : ℝ) ≤ sqrt 2 := by
        have := sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2); simpa using this
      linarith
    have hratio := css_cross_paired_ratio SX SZ hcss hsum hw0 (hwcut.trans hcut_le1)
    have htb : cssB w ≤ cssT w := (cssT_ge_cssB_iff hw0).mpr hwcut
    have hb0 : 0 ≤ cssB w := by unfold cssB; positivity
    have hWX := binWeightEnum_mono_z SX hb0 htb
    have hWZ := binWeightEnum_mono_z SZ hb0 htb
    have hWXb_pos : 0 < binWeightEnum SX (cssB w) := by linarith [binWeightEnum_ge_one SX hb0]
    have hWZb_pos : 0 < binWeightEnum SZ (cssB w) := by linarith [binWeightEnum_ge_one SZ hb0]
    have hW_ratio : 1 ≤ (binWeightEnum SX (cssT w) * binWeightEnum SZ (cssT w)) /
        (binWeightEnum SX (cssB w) * binWeightEnum SZ (cssB w)) :=
      (one_le_div (mul_pos hWXb_pos hWZb_pos)).mpr (mul_le_mul hWX hWZ hWZb_pos.le (hWXb_pos.le.trans hWX))
    have hL_lb : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + w) ^ (2 * n) ≤ cssCosetGF SX SZ w * cssCosetGF SZ SX w := by
      have h1 : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + w) ^ (2 * n) * 1 ≤
          ((2 : ℝ) ^ (n - k))⁻¹ * (1 + w) ^ (2 * n) *
            ((binWeightEnum SX (cssT w) * binWeightEnum SZ (cssT w)) /
              (binWeightEnum SX (cssB w) * binWeightEnum SZ (cssB w))) :=
        mul_le_mul_of_nonneg_left hW_ratio (by positivity)
      linarith
    have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hL_lb
    rw [logb_mul (by positivity) (by positivity), logb_inv, logb_pow, logb_pow,
      logb_self_eq_one (by norm_num), mul_one] at hlog
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
    rw [hnk_cast] at hlog
    push_cast at hlog
    dsimp only [F]
    rw [div_le_iff₀ hn_pos]; linarith
  by_cases hzcut : z ≤ cssZCut
  · linarith [hsmall z hz0 hzcut, var_css hδ0 (by linarith) hz0]
  · have hz_ge_cut : cssZCut ≤ z := le_of_not_ge hzcut
    have hcut_pos : 0 < cssZCut := by
      unfold cssZCut
      have hsq2 : sqrt 2 < 3 / 2 := by
        have := sqrt_lt_sqrt (by positivity) (by norm_num : (2 : ℝ) < (3 / 2 : ℝ) ^ 2)
        rwa [sqrt_sq (by positivity)] at this
      linarith
    -- Flat cap `F z ≤ cssACap`:
    have hflat : F z ≤ cssACap := by
      have hX_mono := cssCosetGF_mono SX SZ hcut_pos.le hz_ge_cut
      have hZ_mono := cssCosetGF_mono SZ SX hcut_pos.le hz_ge_cut
      have hX_pos : 0 < cssCosetGF SX SZ cssZCut := by linarith [cssCosetGF_ge_one SX SZ hcut_pos.le]
      have hZ_pos : 0 < cssCosetGF SZ SX cssZCut := by linarith [cssCosetGF_ge_one SZ SX hcut_pos.le]
      have hprod_mono : cssCosetGF SX SZ cssZCut * cssCosetGF SZ SX cssZCut ≤
          cssCosetGF SX SZ z * cssCosetGF SZ SX z :=
        mul_le_mul hX_mono hZ_mono hZ_pos.le (hX_pos.le.trans hX_mono)
      have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hX_pos hZ_pos) hprod_mono
      have hF_le : F z ≤ F cssZCut := by
        dsimp only [F]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hFcut := hsmall cssZCut hcut_pos (le_refl _)
      have heq : 1 + cssZCut = 4 - 2 * sqrt 2 := by unfold cssZCut; ring
      unfold cssACap; rw [← heq]; linarith
    -- Pivot envelope `F z ≤ cssH z`:
    have hpivot : F z ≤ cssH z := by
      have hpf := css_full_pivot_fourier SX SZ hcss hsum hk hz0 hz1
      have ht0 : 0 ≤ cssT z := div_nonneg (by linarith) (by linarith)
      have hW_ge1 : 1 ≤ binWeightEnum SX (cssT z) * binWeightEnum SZ (cssT z) := by
        have h1 := binWeightEnum_ge_one SX ht0
        have h2 := binWeightEnum_ge_one SZ ht0
        nlinarith
      have hL_lb : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n + k) ≤ cssCosetGF SX SZ z * cssCosetGF SZ SX z := by
        have h1 : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n + k) * 1 ≤
            ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n + k) * (binWeightEnum SX (cssT z) * binWeightEnum SZ (cssT z)) :=
          mul_le_mul_of_nonneg_left hW_ge1 (by positivity)
        linarith
      have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hL_lb
      rw [logb_mul (by positivity) (by positivity), logb_inv, logb_pow, logb_pow,
        logb_self_eq_one (by norm_num), mul_one] at hlog
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
      rw [hnk_cast] at hlog
      push_cast at hlog
      set r := (k : ℝ) / (n : ℝ)
      have hF_le_r : F z ≤ r := by
        dsimp only [F, r]
        have hprod_ge1 : 1 ≤ cssCosetGF SX SZ z * cssCosetGF SZ SX z := by
          have h1 := cssCosetGF_ge_one SX SZ hz0.le
          have h2 := cssCosetGF_ge_one SZ SX hz0.le
          nlinarith
        have hL1 : 0 ≤ logb 2 (cssCosetGF SX SZ z * cssCosetGF SZ SX z) :=
          logb_nonneg (by norm_num) hprod_ge1
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hF_le_lin : F z ≤ 1 - (1 + r) * logb 2 (1 + z) := by
        dsimp only [F, r]
        have hmul : (n : ℝ) * (((k : ℝ) - logb 2 (cssCosetGF SX SZ z * cssCosetGF SZ SX z)) / (n : ℝ)) ≤
            (n : ℝ) * (1 - (1 + (k : ℝ) / (n : ℝ)) * logb 2 (1 + z)) := by
          have hl : (n : ℝ) * (((k : ℝ) - logb 2 (cssCosetGF SX SZ z * cssCosetGF SZ SX z)) / (n : ℝ)) =
              (k : ℝ) - logb 2 (cssCosetGF SX SZ z * cssCosetGF SZ SX z) := by field_simp [hn_pos.ne']
          have hr : (n : ℝ) * (1 - (1 + (k : ℝ) / (n : ℝ)) * logb 2 (1 + z)) =
              (n : ℝ) - ((n : ℝ) + (k : ℝ)) * logb 2 (1 + z) := by field_simp [hn_pos.ne']
          rw [hl, hr]; linarith
        exact le_of_mul_le_mul_left hmul hn_pos
      have hlog_pos : 0 < logb 2 (1 + z) := logb_pos (by norm_num) (by linarith)
      unfold cssH
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    -- Merge flat cap on `[z_cut, 57/250]` and pivot envelope on `[57/250, 1]`:
    by_cases hz0_le : z ≤ 57 / 250
    · have hlogz : logb 2 z ≤ logb 2 (57 / 250) := logb_le_logb_of_le (by norm_num) hz0 hz0_le
      have hstep : F z + 2 * δ * logb 2 z ≤ cssACap + 2 * δ * logb 2 (57 / 250) := by nlinarith
      exact hstep.trans (appB_step3 hδ0 hδ1).le
    · have hz0_ge : 57 / 250 ≤ z := le_of_not_ge hz0_le
      have hstep1 : F z + 2 * δ * logb 2 z ≤ cssH z + 2 * δ * logb 2 z := by linarith
      have hstep2 := appB_step2 hδ1 hz0_ge hz1
      have hstep3 : cssH (57 / 250) < cssACap := appB_step1.1.trans appB_step1.2
      have hstep4 := appB_step3 hδ0 hδ1
      linarith

end InfoTheory.PaperProofs.CssStabilizerGvBarriers
