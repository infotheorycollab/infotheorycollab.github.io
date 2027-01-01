import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.CitedInputs

/-!
# Section IV: Jointly Gaussian Helpers Near Reverse Degradation (Theorem 3)

First-principles Lean 4 proofs of Theorem 3 (`thm:gaussian-helper`):

* **Part (1) (`theorem3_part1`)**: For all `d ≥ 0` and all `d ≤ -2`, `C_G(d) = 0`.
* **Part (2) Converse (`theorem3_lagrange_identity`, `theorem3_quad_gap_identity`,
  `theorem3_Gu_uniform_expansion`, `theorem3_Gu_sup_bound`, `theorem3_part2_converse`)**:
  Exact Lagrange-cost identity (eq. (10)), uniform expansion (eq. (11)),
  quadratic-gap identity `1 - g_0(t, a) = (t - 1)² + t(2 - t)(a - (1 - w))² / H(a)` (eq. (12)),
  quantitative maximizer localization `δ_u = O(u)`, and upper bound
  `C_G(-u) ≤ (V / (2 D)) u² (1 - ((1 - w)/2 + (1 + w) c) u + O(u²))`.
* **Part (2) Achievability (`theorem3_part2_achievability`)**:
  Bursty Gaussian jamming hitting `(t, a) = (1, 1 - w)` with `α W = V`.
* **Part (2) Combined (`theorem3_part2_CG_asymp`)** and **Cubic Deficit (`theorem3_cubic_coeff_identity`)**:
  Exact expansion (eq. (7)) and strict cubic deficit coefficient
  `(V / (2 D)) (-2 w c + (1 - w) / 2 + (1 + w) c) = V (1 - w) (1 + τ²) / (4 D²)`.
-/

noncomputable section

open Real Filter Topology BigOperators

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer

/-! ### Part (1): Vanishing of `C_G(d)` for `d ≥ 0` and `d ≤ -2` -/

/-- **Theorem 3(1) (`thm:gaussian-helper`, part 1)**: For `P, Q > 0`, `τ ∈ (0, 1)`,
and all `d ≥ 0` or `d ≤ -2`, `C_G_weak(d) = 0` and `C_G_strong(d) = 0`. -/
theorem theorem3_part1 {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ d : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hd : 0 ≤ d ∨ d ≤ -2) :
    M.C_G_weak P Q τ d = 0 ∧ M.C_G_strong P Q τ d = 0 := by
  have hd2 : 1 ≤ (1 + d) ^ 2 := by
    rcases hd with h | h <;> nlinarith
  have hτ2 : τ ^ 2 < 1 := by nlinarith
  have hle0 : M.C_G_weak P Q τ d ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n, p, q, hn, hp0, hq0, _, _, hbound⟩ :=
      hSato.gaussian_helper_parallel hP hQ hτ0 hτ1 hε
    have hsum0 : ∑ i : Fin n,
        max (C (p i / (1 + (1 + d) ^ 2 * q i)) - C (p i / (τ ^ 2 + q i))) 0 = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply max_eq_right
      have hBT : τ ^ 2 + q i < 1 + (1 + d) ^ 2 * q i := by nlinarith [hq0 i]
      have hτq_pos : 0 < τ ^ 2 + q i := by linarith [sq_pos_of_pos hτ0, hq0 i]
      have hBq_pos : 0 < 1 + (1 + d) ^ 2 * q i := by nlinarith [hq0 i, sq_nonneg (1 + d)]
      have hdiv : p i / (1 + (1 + d) ^ 2 * q i) ≤ p i / (τ ^ 2 + q i) :=
        div_le_div_of_nonneg_left (hp0 i) hτq_pos hBT.le
      have hnn : 0 ≤ p i / (1 + (1 + d) ^ 2 * q i) := div_nonneg (hp0 i) hBq_pos.le
      have hC := C_le_C (by linarith) hdiv
      linarith
    rw [hsum0, mul_zero, zero_add] at hbound
    linarith
  have hnn := M.CG_strong_nonneg P Q τ d hP hQ hτ0
  have hsw := M.CG_strong_le_weak P Q τ d hP hQ hτ0
  exact ⟨by linarith, by linarith⟩

/-! ### Part (2): Exact Lagrange Dual Definitions and Algebraic Identities -/

/-- Lagrange weight `H_w(a) = w² a + (1 - w)² (1 - a)`. -/
def H_weight (w a : ℝ) : ℝ := w ^ 2 * a + (1 - w) ^ 2 * (1 - a)

/-- Helper function `f_a(x) = ln(1 + (1 - a) x) - ln(1 + x)`. -/
def f_a (a x : ℝ) : ℝ := Real.log (1 + (1 - a) * x) - Real.log (1 + x)

/-- Leading term `g_0(t, a) = t (2 - t) a (1 - a) / H_w(a)`. -/
def g_0 (w t a : ℝ) : ℝ := t * (2 - t) * a * (1 - a) / H_weight w a

/-- First-order correction `g_1(t, a)`. -/
def g_1 (w c t a : ℝ) : ℝ :=
  t * (1 - a) / H_weight w a * (-a - a * (2 - a) / 2 * (2 - t) * ((1 + 2 * c) * t - 2))

/-- Rescaled per-cost rate function `G_u(t, a)` from eq. (10). -/
def G_u (w D c u t a : ℝ) : ℝ :=
  (t * (1 - a) / (u * H_weight w a)) *
    (f_a a ((t / D - 2) * u + u ^ 2) - f_a a (c * t * u))

lemma H_weight_pos {w a : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 < H_weight w a := by
  unfold H_weight
  have h1 : 0 < w ^ 2 := sq_pos_of_pos hw0
  have h2 : 0 < (1 - w) ^ 2 := sq_pos_of_pos (by linarith)
  have hmin : min (w ^ 2) ((1 - w) ^ 2) ≤ w ^ 2 * a + (1 - w) ^ 2 * (1 - a) := by
    have ha := mul_le_mul_of_nonneg_right (min_le_left (w ^ 2) ((1 - w) ^ 2)) ha0
    have hb := mul_le_mul_of_nonneg_right (min_le_right (w ^ 2) ((1 - w) ^ 2)) (by linarith : 0 ≤ 1 - a)
    linarith
  exact lt_of_lt_of_le (lt_min h1 h2) hmin

lemma H_weight_ge_min {w a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min (w ^ 2) ((1 - w) ^ 2) ≤ H_weight w a := by
  unfold H_weight
  have ha := mul_le_mul_of_nonneg_right (min_le_left (w ^ 2) ((1 - w) ^ 2)) ha0
  have hb := mul_le_mul_of_nonneg_right (min_le_right (w ^ 2) ((1 - w) ^ 2)) (by linarith : 0 ≤ 1 - a)
  linarith

lemma H_weight_lt_one {w a : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    H_weight w a < 1 := by
  unfold H_weight
  have h1 : w ^ 2 < 1 := by nlinarith
  have h2 : (1 - w) ^ 2 < 1 := by nlinarith
  nlinarith

/-- **Quadratic-gap identity (eq. (12))**:
`1 - g_0(t, a) = (t - 1)² + t(2 - t) (a - (1 - w))² / H_w(a)`. -/
theorem theorem3_quad_gap_identity {w t a : ℝ} (hH : H_weight w a ≠ 0) :
    1 - g_0 w t a = (t - 1) ^ 2 + t * (2 - t) * (a - (1 - w)) ^ 2 / H_weight w a := by
  apply mul_right_cancel₀ hH
  unfold g_0
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hH, add_mul, div_mul_cancel₀ _ hH]
  unfold H_weight
  ring

/-- Value of `g_1` at the unique maximizer `(1, 1 - w)`:
`g_1(1, 1 - w) = -((1 - w) / 2 + (1 + w) c)`. -/
theorem g_1_at_opt {w c : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    g_1 w c 1 (1 - w) = -((1 - w) / 2 + (1 + w) * c) := by
  unfold g_1 H_weight
  have hH : w ^ 2 * (1 - w) + (1 - w) ^ 2 * (1 - (1 - w)) = w * (1 - w) := by ring
  rw [hH]
  have hw_ne : w ≠ 0 := hw0.ne'
  have h1w_ne : 1 - w ≠ 0 := by linarith
  field_simp [hw_ne, h1w_ne]
  ring

/-- **Exact Lagrange-cost identity (eq. (10))**:
For `p ≥ 0`, `q > 0`, `u ∈ (0, 1)`, `τ ∈ (0, 1)`, `D = 1 - τ²`, `c = τ² / D`,
`t = D / (u q)`, `a = p / (p + q)`, `W = w² p + (1 - w)² q`, `B = 1 + (1 - u)² q`, `T = τ² + q`:
`(2 / W) * (C(p / B) - C(p / T)) = (u² / D) * G_u(t, a)`. -/
theorem theorem3_lagrange_identity {w τ u p q : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hp : 0 ≤ p) (hq : 0 < q) :
    let D := D_param τ
    let c := c_param τ
    let W := w ^ 2 * p + (1 - w) ^ 2 * q
    let B := 1 + (1 - u) ^ 2 * q
    let T := τ ^ 2 + q
    let t := D / (u * q)
    let a := p / (p + q)
    (2 / W) * (C (p / B) - C (p / T)) = (u ^ 2 / D) * G_u w D c u t a := by
  intro D c W B T t a
  have hD : 0 < D := D_pos hτ0.le hτ1
  have hpq : 0 < p + q := by linarith
  have hW : 0 < W := by dsimp [W]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have ha0 : 0 ≤ a := div_nonneg hp hpq.le
  have ha1 : a < 1 := by dsimp [a]; rw [div_lt_one hpq]; linarith
  have h1ma : 1 - a = q / (p + q) := by dsimp [a]; field_simp [hpq.ne']; ring
  have hH : H_weight w a = W / (p + q) := by
    unfold H_weight; rw [h1ma]; dsimp [a, W]; field_simp [hpq.ne']
  have hH_pos : 0 < H_weight w a := H_weight_pos hw0 hw1 ha0 ha1.le
  -- Check B / q = 1 + x_B and T / q = 1 + x_T
  set xB := (t / D - 2) * u + u ^ 2
  set xT := c * t * u
  have hD_ne : 1 - τ ^ 2 ≠ 0 := hD.ne'
  have hBq : B / q = 1 + xB := by
    dsimp [B, xB, t, D, D_param]
    field_simp [hq.ne', hu0.ne', hD_ne]
    ring
  have hTq : T / q = 1 + xT := by
    dsimp [T, xT, c, c_param, t, D, D_param]
    field_simp [hq.ne', hu0.ne', hD_ne]
    ring
  have hqB_eq : B = (1 + xB) * q := (div_eq_iff hq.ne').mp hBq
  have hqT_eq : T = (1 + xT) * q := (div_eq_iff hq.ne').mp hTq
  have h1pB : 1 + p / B = (1 + (1 - a) * xB) / ((1 - a) * (1 + xB)) := by
    rw [hqB_eq, h1ma]
    have h1xB_ne : 1 + xB ≠ 0 := by
      have : 0 < 1 + xB := by rw [← hBq]; positivity
      exact this.ne'
    field_simp [hq.ne', hpq.ne', h1xB_ne]
    ring
  have h1pT : 1 + p / T = (1 + (1 - a) * xT) / ((1 - a) * (1 + xT)) := by
    rw [hqT_eq, h1ma]
    have h1xT_ne : 1 + xT ≠ 0 := by
      have : 0 < 1 + xT := by rw [← hTq]; positivity
      exact this.ne'
    field_simp [hq.ne', hpq.ne', h1xT_ne]
    ring
  have h1xB : 0 < 1 + xB := by rw [← hBq]; positivity
  have h1xT : 0 < 1 + xT := by rw [← hTq]; positivity
  have h1axB : 0 < 1 + (1 - a) * xB := by
    have : 1 + (1 - a) * xB = (p + B) / (p + q) := by
      rw [h1ma, hqB_eq]
      field_simp [hpq.ne']; ring
    rw [this]; positivity
  have h1axT : 0 < 1 + (1 - a) * xT := by
    have : 1 + (1 - a) * xT = (p + T) / (p + q) := by
      rw [h1ma, hqT_eq]
      field_simp [hpq.ne']; ring
    rw [this]; positivity
  -- Compute log(1 + p/B) - log(1 + p/T) = f_a(xB) - f_a(xT)
  have hlog_eq : Real.log (1 + p / B) - Real.log (1 + p / T) = f_a a xB - f_a a xT := by
    rw [h1pB, h1pT]
    have h1ma_pos : 0 < 1 - a := by linarith
    rw [Real.log_div h1axB.ne' (mul_pos h1ma_pos h1xB).ne',
      Real.log_div h1axT.ne' (mul_pos h1ma_pos h1xT).ne',
      Real.log_mul h1ma_pos.ne' h1xB.ne',
      Real.log_mul h1ma_pos.ne' h1xT.ne']
    unfold f_a; ring
  unfold C G_u
  rw [show (2 / W) * ((1 / 2) * Real.log (1 + p / B) - (1 / 2) * Real.log (1 + p / T)) =
      (1 / W) * (Real.log (1 + p / B) - Real.log (1 + p / T)) by ring, hlog_eq]
  rw [hH, h1ma]
  have hfac : 1 / W = u ^ 2 / D * (t * (q / (p + q)) / (u * (W / (p + q)))) := by
    dsimp [t]
    field_simp [hW.ne', hD.ne', hu0.ne', hq.ne', hpq.ne']
  rw [hfac, mul_assoc]

/-- **Uniform expansion of `G_u(t, a)` (eq. (11))**:
There exists `K ≥ 0` (depending only on `w, τ`) such that for all `u ∈ (0, 1 / (4 * (2 / D + 2))]`,
`t ∈ [0, 2 - u]`, `a ∈ [0, 1]`,
`|G_u(t, a) - (g_0(t, a) + u * g_1(t, a))| ≤ K * u²`. -/
theorem theorem3_Gu_uniform_expansion {w τ : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let D := D_param τ
    let c := c_param τ
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u t a : ℝ,
      0 < u → u ≤ 1 / (4 * (2 / D + 2)) →
      0 ≤ t → t ≤ 2 - u → 0 ≤ a → a ≤ 1 →
      |G_u w D c u t a - (g_0 w t a + u * g_1 w c t a)| ≤ K * u ^ 2 := by
  intro D c
  have hD : 0 < D := D_pos hτ0.le hτ1
  have hc : 0 ≤ c := c_nonneg hτ0.le hτ1
  set Hmin := min (w ^ 2) ((1 - w) ^ 2)
  have hHmin : 0 < Hmin := lt_min (sq_pos_of_pos hw0) (sq_pos_of_pos (by linarith))
  set M_B := 2 / D + 1
  set M_T := 2 * c
  have hMB : 0 < M_B := by positivity
  have hMT : 0 ≤ M_T := by positivity
  -- Explicit constant K
  set K : ℝ := (2 / Hmin) * (1 + (2 * (1 + 2 * c) + 2) + (16 / 3) * (M_B ^ 3 + M_T ^ 3))
  refine ⟨K, by positivity, ?_⟩
  intro u t a hu0 hu_le ht0 ht_le ha0 ha1
  have hu1 : u < 1 := by
    have : 1 < 4 * (2 / D + 2) := by
      have : 0 < 2 / D := by positivity
      linarith
    exact lt_of_le_of_lt hu_le (by rw [div_lt_one (by linarith)]; linarith)
  have ht2 : t ≤ 2 := by linarith
  have hH : Hmin ≤ H_weight w a := H_weight_ge_min ha0 ha1
  have hH_pos : 0 < H_weight w a := lt_of_lt_of_le hHmin hH
  set xB := (t / D - 2) * u + u ^ 2
  set xT := c * t * u
  have hxB_le : |xB| ≤ M_B * u := by
    have h1 : |t / D - 2| ≤ 2 / D := by
      rw [abs_le]
      have hD1 : D ≤ 1 := by dsimp [D, D_param]; nlinarith
      have h2D : 2 ≤ 2 / D := by rw [le_div_iff₀ hD]; linarith
      constructor
      · linarith [div_nonneg ht0 hD.le]
      · have : t / D ≤ 2 / D := div_le_div_of_nonneg_right ht2 hD.le
        linarith
    calc |xB| ≤ |(t / D - 2) * u| + |u ^ 2| := abs_add_le _ _
      _ = |t / D - 2| * u + u ^ 2 := by rw [abs_mul, abs_of_pos hu0, abs_of_pos (sq_pos_of_pos hu0)]
      _ ≤ (2 / D) * u + 1 * u := by nlinarith
      _ = M_B * u := by dsimp [M_B]; ring
  have hxT_le : |xT| ≤ M_T * u := by
    rw [abs_of_nonneg (by positivity)]
    dsimp [xT, M_T]
    have h1 : c * t ≤ c * 2 := mul_le_mul_of_nonneg_left ht2 hc
    have h2 : c * t * u ≤ c * 2 * u := mul_le_mul_of_nonneg_right h1 hu0.le
    linarith
  have hxB_quarter : |xB| ≤ 1 / 4 := by
    have : M_B * u ≤ (2 / D + 2) * (1 / (4 * (2 / D + 2))) := by
      apply mul_le_mul (by dsimp [M_B]; linarith) hu_le hu0.le (by positivity)
    have hsimp : (2 / D + 2) * (1 / (4 * (2 / D + 2))) = 1 / 4 := by
      field_simp [(by positivity : (2 / D + 2) ≠ 0)]
    linarith
  have hxT_quarter : |xT| ≤ 1 / 4 := by
    have hc_le : c ≤ 1 / D := by
      dsimp [c, c_param, D, D_param]
      apply div_le_div_of_nonneg_right _ hD.le
      nlinarith
    have hMT_le : M_T ≤ 2 / D + 2 := by
      dsimp [M_T]; linarith [show 2 * (1 / D) = 2 / D by ring]
    have : M_T * u ≤ (2 / D + 2) * (1 / (4 * (2 / D + 2))) :=
      mul_le_mul hMT_le hu_le hu0.le (by positivity)
    have hsimp : (2 / D + 2) * (1 / (4 * (2 / D + 2))) = 1 / 4 := by
      field_simp [(by positivity : (2 / D + 2) ≠ 0)]
    linarith
  have hremB := f_a_cubic_remainder ha0 ha1 hxB_quarter
  have hremT := f_a_cubic_remainder ha0 ha1 hxT_quarter
  -- Algebra: f_a(xB) - f_a(xT) = -a(xB - xT) + a(2-a)/2 * (xB^2 - xT^2) + (RB - RT)
  set RB := f_a a xB - (-a * xB + a * (2 - a) / 2 * xB ^ 2)
  set RT := f_a a xT - (-a * xT + a * (2 - a) / 2 * xT ^ 2)
  have hD_ne : 1 - τ ^ 2 ≠ 0 := hD.ne'
  have hxB_sub_xT : xB - xT = -(2 - t) * u + u ^ 2 := by
    dsimp [xB, xT]
    have h1c : 1 / D - c = 1 := by
      dsimp [D, c, D_param, c_param]; field_simp [hD_ne]
    rw [show (t / D - 2) * u + u ^ 2 - c * t * u = (t * (1 / D - c) - 2) * u + u ^ 2 by ring, h1c]
    ring
  have hxB_add_xT : xB + xT = ((1 + 2 * c) * t - 2) * u + u ^ 2 := by
    dsimp [xB, xT]
    have h1c : 1 / D + c = 1 + 2 * c := by
      dsimp [D, c, D_param, c_param]; field_simp [hD_ne]; ring
    rw [show (t / D - 2) * u + u ^ 2 + c * t * u = (t * (1 / D + c) - 2) * u + u ^ 2 by ring, h1c]
    ring
  have hdiff_eq : G_u w D c u t a - (g_0 w t a + u * g_1 w c t a) =
      (t * (1 - a) / H_weight w a) *
        (a * (2 - a) / 2 * ((-(2 - t) + ((1 + 2 * c) * t - 2)) * u ^ 2 + u ^ 3) +
          (RB - RT) / u) := by
    unfold G_u g_0 g_1
    have hfa : f_a a xB - f_a a xT =
        -a * (xB - xT) + a * (2 - a) / 2 * ((xB - xT) * (xB + xT)) + (RB - RT) := by
      dsimp [RB, RT, f_a]; ring
    change t * (1 - a) / (u * H_weight w a) * (f_a a xB - f_a a xT) - _ = _
    rw [hfa, hxB_sub_xT, hxB_add_xT]
    field_simp [hu0.ne', hH_pos.ne']
    ring
  rw [hdiff_eq, abs_mul]
  have hfac_le : |t * (1 - a) / H_weight w a| ≤ 2 / Hmin := by
    rw [abs_of_nonneg (by positivity)]
    have hnum : t * (1 - a) ≤ 2 := by nlinarith
    calc t * (1 - a) / H_weight w a
        ≤ 2 / H_weight w a := div_le_div_of_nonneg_right hnum hH_pos.le
      _ ≤ 2 / Hmin := div_le_div_of_nonneg_left (by norm_num) hHmin hH
  have ha2a : 0 ≤ a * (2 - a) / 2 ∧ a * (2 - a) / 2 ≤ 1 := by
    constructor <;> nlinarith
  have hpoly_le : |a * (2 - a) / 2 * ((-(2 - t) + ((1 + 2 * c) * t - 2)) * u ^ 2 + u ^ 3)| ≤
      (1 + (2 * (1 + 2 * c) + 2)) * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg ha2a.1]
    have habs1 : |-(2 - t) + ((1 + 2 * c) * t - 2)| ≤ 2 * (1 + 2 * c) + 2 := by
      have hct0 : 0 ≤ (1 + 2 * c) * t := mul_nonneg (by linarith) ht0
      have hct2 : (1 + 2 * c) * t ≤ (1 + 2 * c) * 2 := mul_le_mul_of_nonneg_left ht2 (by linarith)
      rw [abs_le]; constructor <;> linarith only [ht0, ht2, hc, hct0, hct2]
    have hu3_le : u ^ 3 ≤ u ^ 2 := by
      have h1 : u ^ 3 = u ^ 2 * u := by ring
      rw [h1]
      exact mul_le_of_le_one_right (sq_nonneg u) hu1.le
    have hinner : |(-(2 - t) + ((1 + 2 * c) * t - 2)) * u ^ 2 + u ^ 3| ≤
        (2 * (1 + 2 * c) + 2 + 1) * u ^ 2 := by
      have h1 : |(-(2 - t) + ((1 + 2 * c) * t - 2)) * u ^ 2 + u ^ 3| ≤
          |(-(2 - t) + ((1 + 2 * c) * t - 2)) * u ^ 2| + |u ^ 3| := abs_add_le _ _
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hu0), abs_of_pos (pow_pos hu0 3)] at h1
      have h2 : |-(2 - t) + ((1 + 2 * c) * t - 2)| * u ^ 2 ≤ (2 * (1 + 2 * c) + 2) * u ^ 2 :=
        mul_le_mul_of_nonneg_right habs1 (sq_nonneg u)
      linarith only [h1, h2, hu3_le]
    have hstep := mul_le_mul ha2a.2 hinner (abs_nonneg _) zero_le_one
    linarith only [hstep]
  have hR_le : |(RB - RT) / u| ≤ (16 / 3) * (M_B ^ 3 + M_T ^ 3) * u ^ 2 := by
    rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
    have hB3 : |xB| ^ 3 ≤ M_B ^ 3 * u ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg xB) hxB_le 3
      rwa [mul_pow] at this
    have hT3 : |xT| ^ 3 ≤ M_T ^ 3 * u ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg xT) hxT_le 3
      rwa [mul_pow] at this
    have htri : |RB - RT| ≤ |RB| + |RT| := abs_sub _ _
    have hRB : |RB| ≤ (16 / 3) * |xB| ^ 3 := hremB
    have hRT : |RT| ≤ (16 / 3) * |xT| ^ 3 := hremT
    have hcomb : |RB - RT| ≤ (16 / 3) * (M_B ^ 3 + M_T ^ 3) * u ^ 3 := by
      linarith only [htri, hRB, hRT, hB3, hT3]
    have hu3 : (16 / 3) * (M_B ^ 3 + M_T ^ 3) * u ^ 2 * u =
        (16 / 3) * (M_B ^ 3 + M_T ^ 3) * u ^ 3 := by ring
    linarith only [hcomb, hu3]
  have hsum_le : |a * (2 - a) / 2 * ((-(2 - t) + ((1 + 2 * c) * t - 2)) * u ^ 2 + u ^ 3) +
      (RB - RT) / u| ≤ (1 + (2 * (1 + 2 * c) + 2) + (16 / 3) * (M_B ^ 3 + M_T ^ 3)) * u ^ 2 := by
    calc _ ≤ |a * (2 - a) / 2 * ((-(2 - t) + ((1 + 2 * c) * t - 2)) * u ^ 2 + u ^ 3)| +
            |(RB - RT) / u| := abs_add_le _ _
      _ ≤ _ := by linarith
  calc _ ≤ (2 / Hmin) * ((1 + (2 * (1 + 2 * c) + 2) + (16 / 3) * (M_B ^ 3 + M_T ^ 3)) * u ^ 2) :=
        mul_le_mul hfac_le hsum_le (abs_nonneg _) (by positivity)
    _ = K * u ^ 2 := by dsimp [K]; ring

/-- Lipschitz bound on `g_1(t, a)` relative to `(1, 1 - w)` on `[0, 2] × [0, 1]`. -/
lemma g_1_lipschitz_at_opt {w c : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hc : 0 ≤ c) :
    ∃ L1 : ℝ, 0 ≤ L1 ∧ ∀ t a : ℝ, 0 ≤ t → t ≤ 2 → 0 ≤ a → a ≤ 1 →
      |g_1 w c t a - g_1 w c 1 (1 - w)| ≤ L1 * (|t - 1| + |a - (1 - w)|) := by
  -- Both g_1(t, a) and g_1(1, 1-w) are rational functions with denominator H_weight w a ≥ Hmin > 0
  set Hmin := min (w ^ 2) ((1 - w) ^ 2)
  have hHmin : 0 < Hmin := lt_min (sq_pos_of_pos hw0) (sq_pos_of_pos (by linarith))
  -- Write g_1(t, a) = N(t, a) / H_weight(w, a) where N is a polynomial on [0, 2] × [0, 1]
  -- Use Lipschitz on compact box: |N(t,a)/H(a) - N(1,1-w)/H(1-w)|
  -- = |(N(t,a) - N(1,1-w)) * H(1-w) + N(1,1-w) * (H(1-w) - H(a))| / (H(a) * H(1-w))
  set N : ℝ → ℝ → ℝ := fun t a =>
    t * (1 - a) * (-a - a * (2 - a) / 2 * (2 - t) * ((1 + 2 * c) * t - 2))
  set N0 := N 1 (1 - w)
  set H0 := H_weight w (1 - w)
  have hH0 : 0 < H0 := H_weight_pos hw0 hw1 (by linarith) (by linarith)
  -- Polynomial Lipschitz bound on N(t, a) - N(1, 1-w) on [0, 2] × [0, 1]
  -- Bound |N(t, a) - N(1, a)| ≤ M_t * |t - 1| and |N(1, a) - N(1, 1-w)| ≤ M_a * |a - (1-w)|
  set M_t : ℝ := 20 * (1 + 2 * c) + 20
  set M_a : ℝ := 20 * (1 + 2 * c) + 20
  set L1 : ℝ := (H0 * max M_t M_a + |N0| * 2) / (Hmin * H0)
  refine ⟨L1, by positivity, ?_⟩
  intro t a ht0 ht2 ha0 ha1
  have hH : Hmin ≤ H_weight w a := H_weight_ge_min ha0 ha1
  have hH_pos : 0 < H_weight w a := lt_of_lt_of_le hHmin hH
  have hdiff : g_1 w c t a - g_1 w c 1 (1 - w) =
      ((N t a - N 1 (1 - w)) * H0 + N0 * (H0 - H_weight w a)) / (H_weight w a * H0) := by
    have hH0_ne : H_weight w (1 - w) ≠ 0 := hH0.ne'
    have hH_ne : H_weight w a ≠ 0 := hH_pos.ne'
    have hg1 : g_1 w c t a = N t a / H_weight w a := by unfold g_1; dsimp [N]; ring
    have hg0 : g_1 w c 1 (1 - w) = N 1 (1 - w) / H_weight w (1 - w) := by unfold g_1; dsimp [N]; ring
    rw [hg1, hg0]; dsimp [N0, H0]
    field_simp [hH_ne, hH0_ne]
    ring
  -- Bound |N t a - N 1 a| ≤ M_t * |t - 1|
  have hNt : |N t a - N 1 a| ≤ M_t * |t - 1| := by
    set P_t : ℝ := -(1 + 2 * c) * (t ^ 2 + t + 1) + (4 + 4 * c) * (t + 1) - 4
    have hfac : N t a - N 1 a = (t - 1) * (1 - a) * (-a - a * (2 - a) / 2 * P_t) := by
      dsimp [N, P_t]; ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - a)]
    have h1 : |-a - a * (2 - a) / 2 * P_t| ≤ M_t := by
      have ha2 : 0 ≤ a * (2 - a) / 2 ∧ a * (2 - a) / 2 ≤ 1 := by constructor <;> nlinarith
      have hpoly : |P_t| ≤ 19 * (1 + 2 * c) + 19 := by
        have ht2_le : t ^ 2 + t + 1 ≤ 7 := by nlinarith
        have ht2_nn : 0 ≤ t ^ 2 + t + 1 := by positivity
        dsimp [P_t]
        rw [abs_le]; constructor <;> nlinarith
      have htri : |-a - a * (2 - a) / 2 * P_t| ≤ a + (a * (2 - a) / 2) * |P_t| := by
        rw [show -a - a * (2 - a) / 2 * P_t = -(a + a * (2 - a) / 2 * P_t) by ring, abs_neg]
        calc |a + a * (2 - a) / 2 * P_t|
            ≤ |a| + |a * (2 - a) / 2 * P_t| := abs_add_le _ _
          _ = a + (a * (2 - a) / 2) * |P_t| := by
              rw [abs_of_nonneg ha0, abs_mul, abs_of_nonneg ha2.1]
      have hmul_p : (a * (2 - a) / 2) * |P_t| ≤ 1 * (19 * (1 + 2 * c) + 19) :=
        mul_le_mul ha2.2 hpoly (abs_nonneg _) zero_le_one
      dsimp [M_t]; linarith
    have h1a : 1 - a ≤ 1 := by linarith
    have hmul1 : |t - 1| * (1 - a) ≤ |t - 1| * 1 :=
      mul_le_mul_of_nonneg_left h1a (abs_nonneg _)
    have hmul2 := mul_le_mul hmul1 h1 (abs_nonneg _) (by linarith [abs_nonneg (t - 1)])
    linarith
  -- Bound |N 1 a - N 1 (1 - w)| ≤ M_a * |a - (1 - w)|
  have hNa : |N 1 a - N 1 (1 - w)| ≤ M_a * |a - (1 - w)| := by
    set b := 1 - w
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hb1 : b ≤ 1 := by dsimp [b]; linarith
    set Q_a : ℝ := (a ^ 2 + a * b + b ^ 2) - 3 * (a + b) + 2
    have hfac : N 1 a - N 1 b = (a - b) * (-(1 - a - b) - ((2 * c - 1) / 2) * Q_a) := by
      dsimp [N, Q_a]; ring
    rw [hfac, abs_mul]
    have h1 : |-(1 - a - b) - ((2 * c - 1) / 2) * Q_a| ≤ M_a := by
      have htri := abs_sub (-(1 - a - b)) (((2 * c - 1) / 2) * Q_a)
      have hA : |-(1 - a - b)| ≤ 1 := by rw [abs_neg, abs_le]; constructor <;> linarith
      have hB : |(2 * c - 1) / 2| ≤ 1 + 2 * c := by
        rw [abs_le]; constructor <;> linarith
      have hC : |Q_a| ≤ 6 := by
        have hsq : 0 ≤ a ^ 2 + a * b + b ^ 2 ∧ a ^ 2 + a * b + b ^ 2 ≤ 3 := by
          constructor <;> nlinarith
        dsimp [Q_a]
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul] at htri
      have hprod : |(2 * c - 1) / 2| * |Q_a| ≤ (1 + 2 * c) * 6 :=
        mul_le_mul hB hC (abs_nonneg _) (by linarith)
      dsimp [M_a]; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (abs_nonneg (a - b))
    linarith
  have hHdiff : |H0 - H_weight w a| ≤ 2 * |a - (1 - w)| := by
    have h1 : H0 - H_weight w a = ((1 - w) ^ 2 - w ^ 2) * (a - (1 - w)) := by
      dsimp [H0]; unfold H_weight; ring
    rw [h1, abs_mul]
    have h2 : |(1 - w) ^ 2 - w ^ 2| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith [abs_nonneg (a - (1 - w))]
  rw [hdiff, abs_div, abs_of_pos (mul_pos hH_pos hH0)]
  have hnum_le : |(N t a - N 1 (1 - w)) * H0 + N0 * (H0 - H_weight w a)| ≤
      (H0 * max M_t M_a + |N0| * 2) * (|t - 1| + |a - (1 - w)|) := by
    have hNdiff : |N t a - N 1 (1 - w)| ≤ max M_t M_a * (|t - 1| + |a - (1 - w)|) := by
      have htri : |N t a - N 1 (1 - w)| ≤ |N t a - N 1 a| + |N 1 a - N 1 (1 - w)| := by
        rw [show N t a - N 1 (1 - w) = (N t a - N 1 a) + (N 1 a - N 1 (1 - w)) by ring]
        exact abs_add_le _ _
      have h1 : M_t ≤ max M_t M_a := le_max_left _ _
      have h2 : M_a ≤ max M_t M_a := le_max_right _ _
      nlinarith [abs_nonneg (t - 1), abs_nonneg (a - (1 - w))]
    calc |(N t a - N 1 (1 - w)) * H0 + N0 * (H0 - H_weight w a)|
        ≤ |(N t a - N 1 (1 - w)) * H0| + |N0 * (H0 - H_weight w a)| := abs_add_le _ _
      _ = |N t a - N 1 (1 - w)| * H0 + |N0| * |H0 - H_weight w a| := by
          rw [abs_mul, abs_of_pos hH0, abs_mul]
      _ ≤ (max M_t M_a * (|t - 1| + |a - (1 - w)|)) * H0 + |N0| * (2 * |a - (1 - w)|) := by
          nlinarith [abs_nonneg N0]
      _ ≤ (H0 * max M_t M_a + |N0| * 2) * (|t - 1| + |a - (1 - w)|) := by
          nlinarith [abs_nonneg (t - 1), abs_nonneg N0]
  calc _ ≤ ((H0 * max M_t M_a + |N0| * 2) * (|t - 1| + |a - (1 - w)|)) / (H_weight w a * H0) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos hH_pos hH0).le
    _ ≤ ((H0 * max M_t M_a + |N0| * 2) * (|t - 1| + |a - (1 - w)|)) / (Hmin * H0) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hHmin hH0)
          (mul_le_mul_of_nonneg_right hH hH0.le)
    _ = L1 * (|t - 1| + |a - (1 - w)|) := by dsimp [L1]; ring

/-- **Quantitative uniform upper bound on `G_u(t, a)`**:
There exist `u₀ > 0` and `C_G2 ≥ 0` such that for all `u ∈ (0, u₀]`, `t ∈ [0, 2 - u]`, `a ∈ [0, 1]`,
`G_u(t, a) ≤ 1 - ((1 - w) / 2 + (1 + w) c) * u + C_G2 * u²`. -/
theorem theorem3_Gu_sup_bound {w τ : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let D := D_param τ
    let c := c_param τ
    ∃ (u₀ C_G2 : ℝ), 0 < u₀ ∧ 0 ≤ C_G2 ∧ ∀ u t a : ℝ,
      0 < u → u ≤ u₀ → 0 ≤ t → t ≤ 2 - u → 0 ≤ a → a ≤ 1 →
      G_u w D c u t a ≤ 1 - ((1 - w) / 2 + (1 + w) * c) * u + C_G2 * u ^ 2 := by
  intro D c
  have hD : 0 < D := D_pos hτ0.le hτ1
  have hc : 0 ≤ c := c_nonneg hτ0.le hτ1
  obtain ⟨K, hK, hexp⟩ := theorem3_Gu_uniform_expansion hw0 hw1 hτ0 hτ1
  obtain ⟨L1, hL1, hlip⟩ := g_1_lipschitz_at_opt hw0 hw1 hc
  set u₀ : ℝ := min (1 / (4 * (2 / D + 2))) (1 / (16 * (L1 + 1) + 8 * K + 4))
  have hu₀_pos : 0 < u₀ := lt_min (by positivity) (by positivity)
  set C_G2 : ℝ := 4 * L1 ^ 2 + K
  refine ⟨u₀, C_G2, hu₀_pos, by positivity, ?_⟩
  intro u t a hu0 hu_le ht0 ht_le ha0 ha1
  have hu_exp : u ≤ 1 / (4 * (2 / D + 2)) := hu_le.trans (min_le_left _ _)
  have hu_small : u ≤ 1 / (16 * (L1 + 1) + 8 * K + 4) := hu_le.trans (min_le_right _ _)
  have hG_bound := (abs_le.mp (hexp u t a hu0 hu_exp ht0 ht_le ha0 ha1)).2
  have hH_pos : 0 < H_weight w a := H_weight_pos hw0 hw1 ha0 ha1
  have hH_lt1 : H_weight w a < 1 := H_weight_lt_one hw0 hw1 ha0 ha1
  have hgap := theorem3_quad_gap_identity (w := w) (t := t) (a := a) hH_pos.ne'
  have hlip_ta := (abs_le.mp (hlip t a ht0 (by linarith) ha0 ha1)).2
  rw [g_1_at_opt hw0 hw1] at hlip_ta
  -- Case split on |t - 1| ≥ 1/2 vs |t - 1| < 1/2
  by_cases ht_far : 1 / 2 ≤ |t - 1|
  · -- Then 1 - g_0(t, a) ≥ (t - 1)² ≥ 1/4, while u * L1 * (|t - 1| + |a - (1 - w)|) ≤ 3 L1 u < 1/4!
    have ht_sq : 1 / 4 ≤ (t - 1) ^ 2 := by
      have := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_nonneg (t - 1)) |>.mpr ht_far
      rw [sq_abs] at this; linarith
    have ht2t : 0 ≤ t * (2 - t) := mul_nonneg ht0 (by linarith)
    have hgap_ge : 1 / 4 ≤ 1 - g_0 w t a := by
      rw [hgap]
      have : 0 ≤ t * (2 - t) * (a - (1 - w)) ^ 2 / H_weight w a := by positivity
      linarith
    have hdist_le : |t - 1| + |a - (1 - w)| ≤ 2 := by
      have h1 : |t - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h2 : |a - (1 - w)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      linarith
    have h2L1u : 2 * L1 * u ≤ 1 / 4 := by
      have hden : 0 < 16 * (L1 + 1) + 8 * K + 4 := by positivity
      have h1 : 8 * L1 ≤ 16 * (L1 + 1) + 8 * K + 4 := by linarith
      have := mul_le_mul_of_nonneg_left hu_small (by linarith : 0 ≤ 2 * L1)
      have h2 : 2 * L1 * (1 / (16 * (L1 + 1) + 8 * K + 4)) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]; linarith
      linarith
    have hL1u_bound : u * (g_1 w c t a + ((1 - w) / 2 + (1 + w) * c)) ≤ 1 / 4 := by
      have : g_1 w c t a + ((1 - w) / 2 + (1 + w) * c) ≤ L1 * 2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg u]
  · -- |t - 1| < 1/2 => t(2 - t) = 1 - (t - 1)² > 3/4, so 1 - g_0 ≥ (3/4)((t-1)² + (a-(1-w))²)
    push Not at ht_far
    have ht2t : 3 / 4 < t * (2 - t) := by
      have hsq : (t - 1) ^ 2 < 1 / 4 := by
        have := sq_lt_sq₀ (abs_nonneg (t - 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr ht_far
        rw [sq_abs] at this; linarith
      nlinarith
    have hgap_ge : (3 / 4) * ((t - 1) ^ 2 + (a - (1 - w)) ^ 2) ≤ 1 - g_0 w t a := by
      rw [hgap]
      have h1 : (a - (1 - w)) ^ 2 ≤ (a - (1 - w)) ^ 2 / H_weight w a :=
        le_div_self (sq_nonneg _) hH_pos hH_lt1.le
      have h2 : (3 / 4) * (a - (1 - w)) ^ 2 ≤ t * (2 - t) * (a - (1 - w)) ^ 2 / H_weight w a := by
        rw [mul_div_assoc]
        nlinarith [sq_nonneg (a - (1 - w))]
      nlinarith [sq_nonneg (t - 1)]
    -- Complete the square: -(3/4)(x² + y²) + L1 u (|x| + |y|) ≤ (2/3) L1² u² ≤ 4 L1² u²
    have hcs1 : L1 * u * |t - 1| - (3 / 4) * (t - 1) ^ 2 ≤ (1 / 3) * L1 ^ 2 * u ^ 2 := by
      have hsimp : (3 / 4) * (t - 1) ^ 2 - L1 * u * |t - 1| + (1 / 3) * L1 ^ 2 * u ^ 2 =
          (3 / 4) * (|t - 1| - (2 / 3) * L1 * u) ^ 2 := by
        rw [← sq_abs (t - 1)]; ring
      have hnn : 0 ≤ (3 / 4) * (|t - 1| - (2 / 3) * L1 * u) ^ 2 := by positivity
      linarith
    have hcs2 : L1 * u * |a - (1 - w)| - (3 / 4) * (a - (1 - w)) ^ 2 ≤ (1 / 3) * L1 ^ 2 * u ^ 2 := by
      have hsimp : (3 / 4) * (a - (1 - w)) ^ 2 - L1 * u * |a - (1 - w)| + (1 / 3) * L1 ^ 2 * u ^ 2 =
          (3 / 4) * (|a - (1 - w)| - (2 / 3) * L1 * u) ^ 2 := by
        rw [← sq_abs (a - (1 - w))]; ring
      have hnn : 0 ≤ (3 / 4) * (|a - (1 - w)| - (2 / 3) * L1 * u) ^ 2 := by positivity
      linarith
    have hL1u : u * (g_1 w c t a + ((1 - w) / 2 + (1 + w) * c)) ≤
        L1 * u * |t - 1| + L1 * u * |a - (1 - w)| := by
      have h1 : g_1 w c t a + ((1 - w) / 2 + (1 + w) * c) ≤ L1 * (|t - 1| + |a - (1 - w)|) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
      linarith
    have hsq_nn : 0 ≤ L1 ^ 2 * u ^ 2 := by positivity
    dsimp [C_G2]
    linarith [hG_bound, hgap_ge, hL1u, hcs1, hcs2, hsq_nn]

/-- The parallel scalar channel rates are uniformly bounded by the upper expansion
in Theorem 3(2) under the two average power budgets. -/
theorem theorem3_part2_allocation_bound {P Q τ : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    let c := c_param τ
    ∃ (u₀ K : ℝ), 0 < u₀ ∧ 0 ≤ K ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ →
      let bound := (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u + K * u ^ 2)
      0 ≤ bound ∧ ∀ (n : ℕ) (p q : Fin n → ℝ), 0 < n →
        (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
        (∑ i, p i) / (n : ℝ) ≤ P → (∑ i, q i) / (n : ℝ) ≤ Q →
        (1 / (n : ℝ)) * ∑ i : Fin n,
          max (C (p i / (1 + (1 + -u) ^ 2 * q i)) - C (p i / (τ ^ 2 + q i))) 0 ≤ bound := by
  intro V w D c
  have hw0 : 0 < w := w_pos hP hQ
  have hw1 : w < 1 := w_lt_one hP hQ
  have hD : 0 < D := D_pos hτ0.le hτ1
  have hV : 0 < V := V_pos hP hQ
  obtain ⟨u₀, C_G2, hu₀, hCG2, hsup⟩ := theorem3_Gu_sup_bound hw0 hw1 hτ0 hτ1
  refine ⟨min u₀ (1 / 4), C_G2, lt_min hu₀ (by norm_num), hCG2, ?_⟩
  intro u hu0 hu_le
  have hu_u0 : u ≤ u₀ := hu_le.trans (min_le_left _ _)
  have hu1 : u < 1 := lt_of_le_of_lt (hu_le.trans (min_le_right _ _)) (by norm_num)
  set U_bound : ℝ := 1 - ((1 - w) / 2 + (1 + w) * c) * u + C_G2 * u ^ 2
  have hU_nn : 0 ≤ U_bound := by
    have h1 := hsup u 1 (1 - w) hu0 hu_u0 zero_le_one (by linarith) (by linarith) (by linarith)
    -- Also U_bound ≥ G_u(1, 1-w) ≥ 0 since B < T at t = 1!
    have hq1 : 0 < D / u := by positivity
    have hp1 : 0 ≤ (1 - w) / w * (D / u) := by positivity
    have hid := theorem3_lagrange_identity hw0 hw1 hτ0 hτ1 hu0 hu1 hp1 hq1
    dsimp only at hid
    have ht1 : D / (u * (D / u)) = 1 := by field_simp [hu0.ne', hD.ne']
    have ha1 : (1 - w) / w * (D / u) / ((1 - w) / w * (D / u) + D / u) = 1 - w := by
      field_simp [hw0.ne', hq1.ne']; ring
    rw [ht1, ha1] at hid
    have hBT : 1 + (1 - u) ^ 2 * (D / u) ≤ τ ^ 2 + D / u := by
      have : (τ ^ 2 + D / u) - (1 + (1 - u) ^ 2 * (D / u)) = D * (1 - u) := by
        dsimp [D, D_param]; field_simp [hu0.ne']; ring
      nlinarith
    have hCge : 0 ≤ C ((1 - w) / w * (D / u) / (1 + (1 - u) ^ 2 * (D / u))) -
        C ((1 - w) / w * (D / u) / (τ ^ 2 + D / u)) := by
      have hdiv := div_le_div_of_nonneg_left hp1 (by positivity) hBT
      have hnn : 0 ≤ (1 - w) / w * (D / u) / (τ ^ 2 + D / u) := by positivity
      linarith [C_le_C (by linarith) hdiv]
    have hG_nn : 0 ≤ G_u w D c u 1 (1 - w) := by
      have hW_pos : 0 < w ^ 2 * ((1 - w) / w * (D / u)) + (1 - w) ^ 2 * (D / u) := by positivity
      have h1 : 0 ≤ (u ^ 2 / D) * G_u w D c u 1 (1 - w) := by rw [← hid]; positivity
      exact nonneg_of_mul_nonneg_right h1 (by positivity)
    exact hG_nn.trans h1
  intro bound
  have hBound : bound = (V / (2 * D)) * u ^ 2 * U_bound := rfl
  refine ⟨by rw [hBound]; positivity, ?_⟩
  intro n p q hn hp0 hq0 hpAvg hqAvg
  rw [hBound]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Per-coordinate bound: [C(p_i/B_i) - C(p_i/T_i)]_+ ≤ (u² / (2 D)) * U_bound * W_i
  have hcoord : ∀ i : Fin n,
      max (C (p i / (1 + (1 + -u) ^ 2 * q i)) - C (p i / (τ ^ 2 + q i))) 0 ≤
      (u ^ 2 / (2 * D)) * U_bound * (w ^ 2 * p i + (1 - w) ^ 2 * q i) := by
    intro i
    have hW_nn : 0 ≤ w ^ 2 * p i + (1 - w) ^ 2 * q i := by
      have := hp0 i; have := hq0 i; positivity
    apply max_le _ (by positivity)
    by_cases hact : 1 + (1 - u) ^ 2 * q i < τ ^ 2 + q i
    · have hqi_pos : 0 < q i := by
        by_contra hle; push Not at hle
        have hq0i : q i = 0 := le_antisymm hle (hq0 i)
        rw [hq0i] at hact
        have hτ2 : τ ^ 2 < 1 := by nlinarith
        linarith
      have ht_lt : D / (u * q i) < 2 - u := by
        rw [div_lt_iff₀ (mul_pos hu0 hqi_pos)]
        have : (τ ^ 2 + q i) - (1 + (1 - u) ^ 2 * q i) = u * q i * (2 - u) - D := by
          dsimp [D, D_param]; ring
        linarith
      have ht0 : 0 ≤ D / (u * q i) := by positivity
      have ha0 : 0 ≤ p i / (p i + q i) := div_nonneg (hp0 i) (by linarith [hp0 i])
      have ha1 : p i / (p i + q i) ≤ 1 := by
        rw [div_le_one (by linarith [hp0 i])]; linarith [hp0 i]
      have hid := theorem3_lagrange_identity hw0 hw1 hτ0 hτ1 hu0 hu1 (hp0 i) hqi_pos
      dsimp only at hid
      have hG : G_u w D c u (D / (u * q i)) (p i / (p i + q i)) ≤ U_bound :=
        hsup u (D / (u * q i)) (p i / (p i + q i)) hu0 hu_u0 ht0 ht_lt.le ha0 ha1
      have hW_pos : 0 < w ^ 2 * p i + (1 - w) ^ 2 * q i := by
        have := hp0 i; positivity
      have h1 : C (p i / (1 + (1 - u) ^ 2 * q i)) - C (p i / (τ ^ 2 + q i)) =
          (u ^ 2 / (2 * D)) * G_u w D c u (D / (u * q i)) (p i / (p i + q i)) *
            (w ^ 2 * p i + (1 - w) ^ 2 * q i) := by
        set Wi := w ^ 2 * p i + (1 - w) ^ 2 * q i
        have hmul := congrArg (fun z => (Wi / 2) * z) hid
        have hlhs : Wi / 2 * (2 / Wi * (C (p i / (1 + (1 - u) ^ 2 * q i)) - C (p i / (τ ^ 2 + q i)))) =
            C (p i / (1 + (1 - u) ^ 2 * q i)) - C (p i / (τ ^ 2 + q i)) := by
          field_simp [hW_pos.ne']
        rw [hlhs] at hmul
        rw [hmul]; ring
      rw [show 1 + -u = 1 - u by ring, h1]
      have hfac_pos : 0 < (u ^ 2 / (2 * D)) * (w ^ 2 * p i + (1 - w) ^ 2 * q i) := by positivity
      nlinarith
    · push Not at hact
      rw [show 1 + -u = 1 - u by ring]
      have hτq_pos : 0 < τ ^ 2 + q i := by linarith [sq_pos_of_pos hτ0, hq0 i]
      have hBq_pos : 0 < 1 + (1 - u) ^ 2 * q i := by linarith [hact]
      have hdiv := div_le_div_of_nonneg_left (hp0 i) hτq_pos hact
      have hnn : 0 ≤ p i / (1 + (1 - u) ^ 2 * q i) := div_nonneg (hp0 i) hBq_pos.le
      have hC := C_le_C (by linarith) hdiv
      have h0 : C (p i / (1 + (1 - u) ^ 2 * q i)) - C (p i / (τ ^ 2 + q i)) ≤ 0 := by linarith
      exact h0.trans (by positivity)
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
  rw [← Finset.mul_sum] at hsum_le
  have hW_avg : (1 / (n : ℝ)) * ∑ i : Fin n, (w ^ 2 * p i + (1 - w) ^ 2 * q i) ≤ V := by
    have hrew : (1 / (n : ℝ)) * ∑ i : Fin n, (w ^ 2 * p i + (1 - w) ^ 2 * q i) =
        w ^ 2 * ((∑ i, p i) / (n : ℝ)) + (1 - w) ^ 2 * ((∑ i, q i) / (n : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hV_eq : w ^ 2 * P + (1 - w) ^ 2 * Q = V := by
      dsimp [w, V, w_param, V_param]
      have hS : P + Q ≠ 0 := by linarith
      field_simp [hS]; ring
    rw [hrew, ← hV_eq]
    nlinarith [sq_nonneg w, sq_nonneg (1 - w)]
  have hfinal : (1 / (n : ℝ)) * ∑ i : Fin n,
      max (C (p i / (1 + (1 + -u) ^ 2 * q i)) - C (p i / (τ ^ 2 + q i))) 0 ≤
      (V / (2 * D)) * u ^ 2 * U_bound := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (n : ℝ))
    have h2 : (1 / (n : ℝ)) * ((u ^ 2 / (2 * D)) * U_bound *
        ∑ i : Fin n, (w ^ 2 * p i + (1 - w) ^ 2 * q i)) =
        ((u ^ 2 / (2 * D)) * U_bound) *
          ((1 / (n : ℝ)) * ∑ i : Fin n, (w ^ 2 * p i + (1 - w) ^ 2 * q i)) := by ring
    rw [h2] at h1
    have h3 : ((u ^ 2 / (2 * D)) * U_bound) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, (w ^ 2 * p i + (1 - w) ^ 2 * q i)) ≤
        ((u ^ 2 / (2 * D)) * U_bound) * V :=
      mul_le_mul_of_nonneg_left hW_avg (by positivity)
    linarith [show ((u ^ 2 / (2 * D)) * U_bound) * V = (V / (2 * D)) * u ^ 2 * U_bound by ring]
  exact hfinal

/-- The Gaussian-helper converse conditional on the parallel allocation upper bound. -/
theorem theorem3_part2_converse {M : WiretapHelperModel} (hSato : SatoFanoInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    let c := c_param τ
    ∃ (u₀ C_G2 : ℝ), 0 < u₀ ∧ 0 ≤ C_G2 ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ →
      M.C_G_weak P Q τ (-u) ≤
        (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u + C_G2 * u ^ 2) := by
  intro V w D c
  obtain ⟨u₀, K, hu₀, hK, hAllocation⟩ := theorem3_part2_allocation_bound hP hQ hτ0 hτ1
  refine ⟨u₀, K, hu₀, hK, fun u hu0 hu => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, p, q, hn, hp0, hq0, hpAvg, hqAvg, hbound⟩ :=
    hSato.gaussian_helper_parallel hP hQ hτ0 hτ1 hε (d := -u)
  exact hbound.trans (add_le_add ((hAllocation u hu0 hu).2 n p q hn hp0 hq0 hpAvg hqAvg) le_rfl)

/-- **Theorem 3(2) Achievability**: Bursty jointly Gaussian jamming achieves
`(V / (2 D)) u² (1 - ((1 - w)/2 + (1 + w) c) u - K u²)` with strong secrecy. -/
theorem theorem3_part2_achievability {M : WiretapHelperModel}
    (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    let c := c_param τ
    ∃ (u₀ K : ℝ), 0 < u₀ ∧ 0 ≤ K ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ →
      (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u - K * u ^ 2) ≤
        M.C_G_strong P Q τ (-u) := by
  intro V w D c
  have hw0 : 0 < w := w_pos hP hQ
  have hw1 : w < 1 := w_lt_one hP hQ
  have hD : 0 < D := D_pos hτ0.le hτ1
  have hV : 0 < V := V_pos hP hQ
  obtain ⟨K, hK, hexp⟩ := theorem3_Gu_uniform_expansion hw0 hw1 hτ0 hτ1
  set u₀ : ℝ := min (D / (2 * Q)) (min (1 / (4 * (2 / D + 2))) (1 / 4))
  refine ⟨u₀, K, lt_min (by positivity) (lt_min (by positivity) (by norm_num)), hK, ?_⟩
  intro u hu0 hu_le
  have hu_DQ : u ≤ D / (2 * Q) := hu_le.trans (min_le_left _ _)
  have hu_exp : u ≤ 1 / (4 * (2 / D + 2)) := hu_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu1 : u < 1 := lt_of_le_of_lt (hu_le.trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
  set α := Q * u / D
  set q := D / u
  set p := (P / Q) * q
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    dsimp [α]; rw [div_lt_one hD]
    have := mul_le_mul_of_nonneg_left hu_DQ (by positivity : 0 ≤ 2 * Q)
    rw [mul_div_cancel₀ _ (by positivity : (2 * Q) ≠ 0)] at this
    linarith
  have hq0 : 0 < q := by positivity
  have hp0 : 0 < p := by positivity
  have hαq : α * q ≤ Q := by dsimp [α, q]; field_simp [hD.ne', hu0.ne']; exact le_rfl
  have hαp : α * p ≤ P := by dsimp [α, p, q]; field_simp [hD.ne', hu0.ne', hQ.ne']; exact le_rfl
  have hach := hRes.bursty_gaussian_achievable hP hQ hτ0 hτ1 hα0 hα1 hp0 hq0 hαp hαq (d := -u)
  have hid := theorem3_lagrange_identity hw0 hw1 hτ0 hτ1 hu0 hu1 hp0.le hq0
  dsimp only at hid
  have ht1 : D / (u * q) = 1 := by dsimp [q]; field_simp [hu0.ne', hD.ne']
  have ha1 : p / (p + q) = 1 - w := by
    dsimp [p, q, w, w_param]; field_simp [hQ.ne', hu0.ne', (by linarith : P + Q ≠ 0)]; ring
  have hαW : α * (w ^ 2 * p + (1 - w) ^ 2 * q) = V := by
    dsimp [α, p, q, w, w_param, V, V_param]
    field_simp [hD.ne', hu0.ne', hQ.ne', (by linarith : P + Q ≠ 0)]; ring
  rw [ht1, ha1] at hid
  have hW_pos : 0 < w ^ 2 * p + (1 - w) ^ 2 * q := by positivity
  have hrate_eq : α * (C (p / (1 + (1 + -u) ^ 2 * q)) - C (p / (τ ^ 2 + q))) =
      (V / (2 * D)) * u ^ 2 * G_u w D c u 1 (1 - w) := by
    rw [show 1 + -u = 1 - u by ring]
    have hmul := congrArg (fun z => (α * (w ^ 2 * p + (1 - w) ^ 2 * q)) / 2 * z) hid
    have hlhs : α * (w ^ 2 * p + (1 - w) ^ 2 * q) / 2 *
        (2 / (w ^ 2 * p + (1 - w) ^ 2 * q) * (C (p / (1 + (1 - u) ^ 2 * q)) - C (p / (τ ^ 2 + q)))) =
        α * (C (p / (1 + (1 - u) ^ 2 * q)) - C (p / (τ ^ 2 + q))) := by
      field_simp [hW_pos.ne']
    rw [hlhs, hαW] at hmul
    rw [hmul]; ring
  have hG_lo := (abs_le.mp (hexp u 1 (1 - w) hu0 hu_exp zero_le_one (by linarith)
    (by linarith) (by linarith))).1
  have hg0_1 : g_0 w 1 (1 - w) = 1 := by
    have hH : H_weight w (1 - w) ≠ 0 := (H_weight_pos hw0 hw1 (by linarith) (by linarith)).ne'
    have := theorem3_quad_gap_identity (w := w) (t := 1) (a := 1 - w) hH
    simp at this; linarith
  rw [hg0_1, g_1_at_opt hw0 hw1] at hG_lo
  have hmax : α * (C (p / (1 + (1 + -u) ^ 2 * q)) - C (p / (τ ^ 2 + q))) ≤
      α * max (C (p / (1 + (1 + -u) ^ 2 * q)) - C (p / (τ ^ 2 + q))) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hα0.le
  rw [hrate_eq] at hmax
  have hstep : (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u - K * u ^ 2) ≤
      (V / (2 * D)) * u ^ 2 * G_u w D c u 1 (1 - w) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Theorem 3(2) (`thm:gaussian-helper`, eq. (7))**: Exact local expansion of `C_G(-u)`
as `u ↓ 0` under both weak and strong secrecy. -/
theorem theorem3_part2_CG_asymp {M : WiretapHelperModel}
    (hSato : SatoFanoInput M) (hRes : StrongSecrecyResolvabilityInput M)
    {P Q τ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    let c := c_param τ
    (fun u : ℝ => M.C_G_weak P Q τ (-u) -
      (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 4) ∧
    (fun u : ℝ => M.C_G_strong P Q τ (-u) -
      (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 4) := by
  intro V w D c
  have hD : 0 < D := D_pos hτ0.le hτ1
  have hV : 0 < V := V_pos hP hQ
  obtain ⟨u₁, C1, hu₁, hC1, hconv⟩ := theorem3_part2_converse hSato hP hQ hτ0 hτ1
  obtain ⟨u₂, C2, hu₂, hC2, hach⟩ := theorem3_part2_achievability hRes hP hQ hτ0 hτ1
  set u₀ := min u₁ u₂
  have hu₀ : 0 < u₀ := lt_min hu₁ hu₂
  set Cmax := (V / (2 * D)) * max C1 C2
  have hbound : ∀ f : ℝ → ℝ,
      (∀ u, 0 < u → u ≤ u₀ → M.C_G_strong P Q τ (-u) ≤ f u ∧ f u ≤ M.C_G_weak P Q τ (-u)) →
      (fun u : ℝ => f u - (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun u : ℝ => u ^ 4) := by
    intro f hf
    rw [Asymptotics.isBigO_iff]
    refine ⟨Cmax, ?_⟩
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨u₀, hu₀, fun u ⟨hu_dist, hu_pos⟩ => ?_⟩
    have hu0 : 0 < u := Set.mem_Ioi.mp hu_pos
    have hu_le : u ≤ u₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0] at hu_dist
      exact hu_dist.le
    obtain ⟨hflo, hfhi⟩ := hf u hu0 hu_le
    have hhi : f u ≤ (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u + C1 * u ^ 2) :=
      hfhi.trans (hconv u hu0 (hu_le.trans (min_le_left _ _)))
    have hlo : (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u - C2 * u ^ 2) ≤ f u :=
      (hach u hu0 (hu_le.trans (min_le_right _ _))).trans hflo
    simp only [Set.mem_ofPred_eq]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hu0 4), abs_le]
    have h1 : C1 ≤ max C1 C2 := le_max_left _ _
    have h2 : C2 ≤ max C1 C2 := le_max_right _ _
    have hu4 : 0 < u ^ 4 := pow_pos hu0 4
    have hfac : 0 < V / (2 * D) := by positivity
    have hC1_le : (V / (2 * D)) * C1 * u ^ 4 ≤ (V / (2 * D)) * max C1 C2 * u ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hfac.le) hu4.le
    have hC2_le : (V / (2 * D)) * C2 * u ^ 4 ≤ (V / (2 * D)) * max C1 C2 * u ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hfac.le) hu4.le
    constructor
    · dsimp [Cmax]
      linarith only [hlo, hC2_le, show (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u - C2 * u ^ 2) =
        (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u) - (V / (2 * D)) * C2 * u ^ 4 by ring]
    · dsimp [Cmax]
      linarith only [hhi, hC1_le, show (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u + C1 * u ^ 2) =
        (V / (2 * D)) * u ^ 2 * (1 - ((1 - w) / 2 + (1 + w) * c) * u) + (V / (2 * D)) * C1 * u ^ 4 by ring]
  constructor
  · exact hbound (fun u => M.C_G_weak P Q τ (-u))
      fun u _ _ => ⟨M.CG_strong_le_weak P Q τ (-u) hP hQ hτ0, le_rfl⟩
  · exact hbound (fun u => M.C_G_strong P Q τ (-u))
      fun u _ _ => ⟨le_rfl, M.CG_strong_le_weak P Q τ (-u) hP hQ hτ0⟩

/-- Exact cubic deficit coefficient identity for Theorem 3(2) eq. (8):
`(V / (2 D)) * (-2 w c + (1 - w) / 2 + (1 + w) c) = V (1 - w) (1 + τ²) / (4 D²)`. -/
theorem theorem3_cubic_coeff_identity {P Q τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    let c := c_param τ
    (V / (2 * D)) * (-2 * w * c + (1 - w) / 2 + (1 + w) * c) =
      V * (1 - w) * (1 + τ ^ 2) / (4 * D ^ 2) := by
  intro V w D c
  have hD : D ≠ 0 := (D_pos hτ0 hτ1).ne'
  dsimp [c, c_param, D, D_param] at hD ⊢
  field_simp [hD]
  ring

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer
