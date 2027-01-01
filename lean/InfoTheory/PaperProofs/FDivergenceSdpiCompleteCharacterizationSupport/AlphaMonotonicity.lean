import Mathlib

/-!
# Theorem 4 (`thm:alpha_mono`): Pointwise Kernel Dominance and Universal `α`-Monotonicity

Proves Theorem 4(a) of `main.tex`:
- For `0 < β₁ < β₂` and `q₁, q₂ ∈ (0, 1)`, `s > 0` satisfying the slope-matching condition
  `S(β₁, q₁) = S(β₂, q₂) = S(∞, s)`, we have
  `F_{β₁}(q₁, t) ≤ F_{β₂}(q₂, t) ≤ F_∞(s, t)` for all `t ≥ 0`,
  with strict inequality for all `t ∈ (0, ∞) \ {1}`.
-/

noncomputable section

open Real Set Filter Topology

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.AlphaMonotonicity

/-- Normalized binary-input `α`-divergence kernel `F_β(q, t)` (Eq. (28)). -/
def F_beta (β q t : ℝ) : ℝ :=
  ((q + (1 - q) * t) ^ (-β) - 1) / (q ^ (-β) - 1)

/-- Unit-point slope `S(β, q) = β(1 - q) / (q^{-β} - 1)` (Eq. (28)). -/
def S_beta (β q : ℝ) : ℝ :=
  β * (1 - q) / (q ^ (-β) - 1)

/-- Exponential limit kernel `F_∞(s, t) = (e^{s(1 - t)} - 1) / (e^s - 1)` (Eq. (28)). -/
def F_inf (s t : ℝ) : ℝ :=
  (Real.exp (s * (1 - t)) - 1) / (Real.exp s - 1)

/-- Exponential limit unit-point slope `S(∞, s) = s / (e^s - 1)` (Eq. (28)). -/
def S_inf (s : ℝ) : ℝ :=
  s / (Real.exp s - 1)

/-- Auxiliary function `g₀(u) = (e^u - 1) / u` for `u > 0`. -/
def g0 (u : ℝ) : ℝ := (Real.exp u - 1) / u

/-- Auxiliary log-derivative `φ(u) = 1 / (1 - e^{-u}) - 1 / u`. -/
def phi0 (u : ℝ) : ℝ := 1 / (1 - Real.exp (-u)) - 1 / u

lemma exp_neg_lt_quad {y : ℝ} (hy : 0 < y) : Real.exp (-y) < 1 - y + y ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have h0 : h 0 = 0 := by dsimp [h]; norm_num
  have h_deriv : ∀ t : ℝ, HasDerivAt h (t - 1 + Real.exp (-t)) t := fun t => by
    have hd1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (0 - 1 + (2 * t ^ 1) / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)
    have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    convert hd1.sub hd2 using 1; ring
  have hmono : StrictMonoOn h (Icc 0 y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 y)
    · exact ((by fun_prop : Continuous (fun t : ℝ => 1 - t + t ^ 2 / 2)).sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(h_deriv t).deriv]
      have := Real.add_one_lt_exp (ne_of_lt (neg_lt_zero.mpr ht.1))
      linarith
  have := hmono ⟨le_rfl, le_of_lt hy⟩ ⟨le_of_lt hy, le_rfl⟩ hy
  dsimp only [h] at this h0
  linarith

lemma exp_gt_quad {x : ℝ} (hx : 0 < x) : 1 + x + x ^ 2 / 2 < Real.exp x := by
  let h : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have h0 : h 0 = 0 := by dsimp [h]; norm_num
  have h_deriv : ∀ t : ℝ, HasDerivAt h (Real.exp t - 1 - t) t := fun t => by
    have hd2 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2) (0 + 1 + (2 * t ^ 1) / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)
    convert (Real.hasDerivAt_exp t).sub hd2 using 1; ring
  have hmono : StrictMonoOn h (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x)
    · exact (Real.continuous_exp.sub (by fun_prop)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(h_deriv t).deriv]
      linarith [Real.add_one_lt_exp (ne_of_gt ht.1)]
  have := hmono ⟨le_rfl, le_of_lt hx⟩ ⟨le_of_lt hx, le_rfl⟩ hx
  dsimp only [h] at this h0
  linarith

lemma phi0_pos {u : ℝ} (hu : 0 < u) : 0 < phi0 u := by
  unfold phi0
  have h1m : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hlt : 1 - Real.exp (-u) < u := by
    have := Real.add_one_lt_exp (ne_of_lt (neg_lt_zero.mpr hu))
    linarith
  rw [sub_pos, div_lt_div_iff₀ hu h1m]
  linarith

lemma phi0_lt_one {u : ℝ} (hu : 0 < u) : phi0 u < 1 := by
  unfold phi0
  have h1m : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  -- 1/(1 - e^{-u}) - 1/u < 1 ↔ u < (1 - e^{-u})(1 + u) ↔ e^{-u}(1 + u) < 1 ↔ 1 + u < e^u
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h1m]
  have hgt : 1 + u < Real.exp u := by linarith [Real.add_one_lt_exp (ne_of_gt hu)]
  have hprod : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hmul : Real.exp (-u) * (1 + u) < 1 := by
    calc Real.exp (-u) * (1 + u) < Real.exp (-u) * Real.exp u :=
          mul_lt_mul_of_pos_left hgt (Real.exp_pos _)
      _ = 1 := hprod
  have h1 : (1 + 1 / u) * (1 - Real.exp (-u)) = (1 + u) * (1 - Real.exp (-u)) / u := by
    field_simp [ne_of_gt hu]; ring
  rw [h1, lt_div_iff₀ hu]
  nlinarith

lemma y_add_inv_phi0_gt_two {y : ℝ} (hy : 0 < y) : 2 < y + 1 / phi0 y := by
  have hphi_pos : 0 < phi0 y := phi0_pos hy
  by_cases hy2 : 2 ≤ y
  · have : 0 < 1 / phi0 y := div_pos one_pos hphi_pos
    linarith
  · push Not at hy2
    -- For y ∈ (0, 2), 1 - e^{-y} > y - y^2/2 = y(2-y)/2, so phi0 y < 1/(2-y)
    have h1m : y * (2 - y) / 2 < 1 - Real.exp (-y) := by
      linarith [exp_neg_lt_quad hy]
    have h1m_pos : 0 < 1 - Real.exp (-y) := by
      have : 0 < y * (2 - y) / 2 := by positivity
      linarith
    have hphi_lt : phi0 y < 1 / (2 - y) := by
      unfold phi0
      have hdiv : 1 / (1 - Real.exp (-y)) < 1 / (y * (2 - y) / 2) :=
        one_div_lt_one_div_of_lt (by positivity) h1m
      have hident : 1 / (y * (2 - y) / 2) - 1 / y = 1 / (2 - y) := by
        have hy_ne : y ≠ 0 := ne_of_gt hy
        have h2y_ne : 2 - y ≠ 0 := by linarith
        field_simp [hy_ne, h2y_ne]; ring
      linarith
    have hinv : 2 - y < 1 / phi0 y := by
      rw [lt_div_iff₀ hphi_pos]
      have h2y : 0 < 2 - y := by linarith
      have hmul := mul_lt_mul_of_pos_right hphi_lt h2y
      rw [div_mul_cancel₀ _ (ne_of_gt h2y)] at hmul
      linarith
    linarith

lemma x_sub_inv_one_sub_phi0_gt_neg_two {x : ℝ} (hx : 0 < x) :
    -2 < x - 1 / (1 - phi0 x) := by
  have h1mphi_pos : 0 < 1 - phi0 x := sub_pos.mpr (phi0_lt_one hx)
  -- e^x - 1 > x(x + 2)/2 ⇒ 1 - phi0 x > 1/(x + 2)
  have hexp : x * (x + 2) / 2 < Real.exp x - 1 := by linarith [exp_gt_quad hx]
  have h1mphi_eq : 1 - phi0 x = 1 / x - 1 / (Real.exp x - 1) := by
    unfold phi0
    have h1m : 1 - Real.exp (-x) ≠ 0 := ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hex : Real.exp x - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
    have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have hinv : 1 / (1 - Real.exp (-x)) = 1 + 1 / (Real.exp x - 1) := by
      field_simp [h1m, hex]
      nlinarith [hprod]
    linarith
  have hgt : 1 / (x + 2) < 1 - phi0 x := by
    rw [h1mphi_eq]
    have hdiv : 1 / (Real.exp x - 1) < 1 / (x * (x + 2) / 2) :=
      one_div_lt_one_div_of_lt (by positivity) hexp
    have hident : 1 / x - 1 / (x * (x + 2) / 2) = 1 / (x + 2) := by
      have hx_ne : x ≠ 0 := ne_of_gt hx
      have hx2_ne : x + 2 ≠ 0 := by linarith
      field_simp [hx_ne, hx2_ne]; ring
    linarith
  have hinv : 1 / (1 - phi0 x) < x + 2 := by
    rw [div_lt_iff₀ h1mphi_pos]
    have hx2 : 0 < x + 2 := by linarith
    have hmul := mul_lt_mul_of_pos_right hgt hx2
    rw [div_mul_cancel₀ _ (ne_of_gt hx2)] at hmul
    linarith
  linarith

lemma hasDerivAt_log_g0 {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t => Real.log (g0 t)) (phi0 u) u := by
  have hex : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hg0_pos : 0 < g0 u := div_pos hex hu
  have hgd : HasDerivAt g0 ((Real.exp u * u - (Real.exp u - 1) * 1) / u ^ 2) u := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp u - 0) u :=
      (Real.hasDerivAt_exp u).sub (hasDerivAt_const u (1 : ℝ))
    have h2 : HasDerivAt g0
        (((Real.exp u - 0) * u - (Real.exp u - 1) * 1) / u ^ 2) u :=
      h1.div (hasDerivAt_id u) (ne_of_gt hu)
    convert h2 using 1
    ring
  have hlog := hgd.log (ne_of_gt hg0_pos)
  convert hlog using 1
  unfold phi0 g0
  have h1m : 1 - Real.exp (-u) ≠ 0 := ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hprod : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  field_simp [ne_of_gt hu, ne_of_gt hex, h1m]
  nlinarith [hprod]

/-- Along a level curve `S(β, q) = c`, `P = (β + 1)(1 - q)` is strictly increasing in `β`. -/
theorem slope_matched_P_strictMono {β₁ β₂ q₁ q₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ12 : β₁ < β₂)
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hS : S_beta β₁ q₁ = S_beta β₂ q₂) :
    (β₁ + 1) * (1 - q₁) < (β₂ + 1) * (1 - q₂) := by
  have hβ₂ : 0 < β₂ := lt_trans hβ₁ hβ12
  set x₁ := -Real.log q₁
  set x₂ := -Real.log q₂
  have hx₁ : 0 < x₁ := neg_pos.mpr (Real.log_neg hq₁0 hq₁1)
  have hx₂ : 0 < x₂ := neg_pos.mpr (Real.log_neg hq₂0 hq₂1)
  set y₁ := β₁ * x₁
  set y₂ := β₂ * x₂
  have hy₁ : 0 < y₁ := mul_pos hβ₁ hx₁
  have hy₂ : 0 < y₂ := mul_pos hβ₂ hx₂
  -- Rewrite S_beta β q = e^{-x} g0(x) / g0(y) where q = e^{-x}, y = β x
  have hS_rew : ∀ (β q x : ℝ), 0 < β → 0 < q → q < 1 → x = -Real.log q →
      S_beta β q = Real.exp (-x) * g0 x / g0 (β * x) := by
    intro β q x hβ hq0 hq1 hx
    have hq_eq : q = Real.exp (-x) := by rw [hx, neg_neg, Real.exp_log hq0]
    have hq_rpow : q ^ (-β) = Real.exp (β * x) := by
      rw [hq_eq, ← Real.exp_mul]; ring_nf
    have hx_pos : 0 < x := by rw [hx]; exact neg_pos.mpr (Real.log_neg hq0 hq1)
    have hβx_pos : 0 < β * x := mul_pos hβ hx_pos
    have hex_ne : Real.exp (β * x) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hβx_pos))
    unfold S_beta g0
    rw [hq_rpow, hq_eq]
    have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    field_simp [ne_of_gt hx_pos, ne_of_gt hβx_pos, hex_ne]
    nlinarith [hprod]
  -- Define L1(x) = log(e^{-x} g0(x)) = log(g0 x) - x (strictly decreasing on (0, ∞))
  -- and L2(y) = log(g0 y) (strictly increasing on (0, ∞)).
  let L1 : ℝ → ℝ := fun x => Real.log (g0 x) - x
  let L2 : ℝ → ℝ := fun y => Real.log (g0 y)
  have hL1_deriv : ∀ x > 0, HasDerivAt L1 (phi0 x - 1) x := fun x hx =>
    (hasDerivAt_log_g0 hx).sub (hasDerivAt_id x)
  have hL2_deriv : ∀ y > 0, HasDerivAt L2 (phi0 y) y := fun y hy => hasDerivAt_log_g0 hy
  have hL1_anti : StrictAntiOn L1 (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun x hx => (hL1_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hL1_deriv x hx).deriv]
      linarith [phi0_lt_one hx]
  have hL2_mono : StrictMonoOn L2 (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun y hy => (hL2_deriv y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      rw [(hL2_deriv y hy).deriv]
      exact phi0_pos hy
  have hS1_eq := hS_rew β₁ q₁ x₁ hβ₁ hq₁0 hq₁1 rfl
  have hS2_eq := hS_rew β₂ q₂ x₂ hβ₂ hq₂0 hq₂1 rfl
  set c := S_beta β₁ q₁
  have hc_pos : 0 < c := by
    rw [hS1_eq]
    have h1 : 0 < g0 x₁ := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx₁)) hx₁
    have h2 : 0 < g0 y₁ := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy₁)) hy₁
    positivity
  -- L1(x_i) - L2(y_i) = log c
  have hlog_eq : ∀ (x y : ℝ), 0 < x → 0 < y → Real.exp (-x) * g0 x / g0 y = c →
      L1 x - L2 y = Real.log c := by
    intro x y hx hy heq
    have hg1 : 0 < g0 x := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)) hx
    have hg2 : 0 < g0 y := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)) hy
    rw [← heq, Real.log_div (ne_of_gt (mul_pos (Real.exp_pos _) hg1)) (ne_of_gt hg2),
        Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hg1), Real.log_exp]
    dsimp only [L1, L2]; ring
  have hlog1 : L1 x₁ - L2 y₁ = Real.log c := hlog_eq x₁ y₁ hx₁ hy₁ hS1_eq.symm
  have hlog2 : L1 x₂ - L2 y₂ = Real.log c := hlog_eq x₂ y₂ hx₂ hy₂ (hS2_eq.symm.trans hS.symm)
  -- Deduce x₂ < x₁ and y₁ < y₂
  have hx21 : x₂ < x₁ := by
    by_contra hle; push Not at hle
    have hy12 : y₁ < y₂ := by dsimp only [y₁, y₂]; nlinarith
    have h1 : L1 x₂ ≤ L1 x₁ := hL1_anti.antitoneOn hx₁ hx₂ hle
    have h2 : L2 y₁ < L2 y₂ := hL2_mono hy₁ hy₂ hy12
    linarith
  have hy12 : y₁ < y₂ := by
    by_contra hle; push Not at hle
    have h1 : L1 x₁ < L1 x₂ := hL1_anti hx₂ hx₁ hx21
    have h2 : L2 y₂ ≤ L2 y₁ := hL2_mono.monotoneOn hy₂ hy₁ hle
    linarith
  -- For each y ∈ [y₁, y₂], there is a unique x(y) ∈ [x₂, x₁] with L1(x(y)) = L2(y) + log c.
  have hex_x : ∀ y ∈ Icc y₁ y₂, ∃ x ∈ Icc x₂ x₁, L1 x = L2 y + Real.log c := by
    intro y hy
    have hL1_cont : ContinuousOn L1 (Icc x₂ x₁) :=
      fun x hx => (hL1_deriv x (lt_of_lt_of_le hx₂ hx.1)).continuousAt.continuousWithinAt
    have hlo : L1 x₁ ≤ L2 y + Real.log c := by
      have hmon : L2 y₁ ≤ L2 y := hL2_mono.monotoneOn hy₁ (lt_of_lt_of_le hy₁ hy.1) hy.1
      linarith
    have hhi : L2 y + Real.log c ≤ L1 x₂ := by
      have hmon : L2 y ≤ L2 y₂ := hL2_mono.monotoneOn (lt_of_lt_of_le hy₁ hy.1) hy₂ hy.2
      linarith
    exact intermediate_value_Icc' (le_of_lt hx21) hL1_cont ⟨hlo, hhi⟩
  -- Define x_fn(y) via Classical.choose and show log((y + x_fn y) * g0 y) is strictly increasing on [y₁, y₂]
  let x_fn : ℝ → ℝ := fun y =>
    if h : y ∈ Icc y₁ y₂ then (hex_x y h).choose else x₁
  have hx_mem : ∀ y ∈ Icc y₁ y₂, x_fn y ∈ Icc x₂ x₁ := fun y hy => by
    simp only [x_fn, dite_eq_left, hy]; exact (hex_x y hy).choose_spec.1
  have hx_eq : ∀ y ∈ Icc y₁ y₂, L1 (x_fn y) = L2 y + Real.log c := fun y hy => by
    simp only [x_fn, dite_eq_left, hy]; exact (hex_x y hy).choose_spec.2
  have hx_y1 : x_fn y₁ = x₁ := by
    have h1 := hx_eq y₁ ⟨le_rfl, le_of_lt hy12⟩
    have hm := hx_mem y₁ ⟨le_rfl, le_of_lt hy12⟩
    exact hL1_anti.injOn (lt_of_lt_of_le hx₂ hm.1) hx₁ (by linarith)
  have hx_y2 : x_fn y₂ = x₂ := by
    have h2 := hx_eq y₂ ⟨le_of_lt hy12, le_rfl⟩
    have hm := hx_mem y₂ ⟨le_of_lt hy12, le_rfl⟩
    exact hL1_anti.injOn (lt_of_lt_of_le hx₂ hm.1) hx₂ (by linarith)
  -- Differentiate x_fn on (y₁, y₂) using HasDerivAt of inverse!
  have hx_cont : ContinuousOn x_fn (Icc y₁ y₂) := by
    -- x_fn is the inverse of the continuous strictly decreasing map L1 on compact [x₂, x₁],
    -- composed with continuous L2 + log c!
    intro y hy
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hx_pos : 0 < x_fn y := lt_of_lt_of_le hx₂ (hx_mem y hy).1
    -- For z ∈ [y₁, y₂], |x_fn z - x_fn y| < ε if L1(x_fn y + ε/2) < L1(x_fn z) < L1(x_fn y - ε/2)
    -- Using strict monotonicity of L1 on (0, ∞):
    let a := max x₂ (x_fn y - ε / 2)
    let b := min x₁ (x_fn y + ε / 2)
    have hL2_cont : ContinuousAt (fun z => L2 z + Real.log c) y :=
      ((hL2_deriv y (lt_of_lt_of_le hy₁ hy.1)).continuousAt).add continuousAt_const
    -- Even cleaner: by MVT on L1, |L1(u) - L1(v)| ≥ m * |u - v| where m = inf_{[x₂, x₁]} (1 - phi0) > 0!
    have hcomp : IsCompact (Icc x₂ x₁) := isCompact_Icc
    have h1mphi_cont : ContinuousOn (fun x => 1 - phi0 x) (Icc x₂ x₁) := by
      intro x hx
      have hx_p : 0 < x := lt_of_lt_of_le hx₂ hx.1
      unfold phi0
      have h1m : 1 - Real.exp (-x) ≠ 0 := ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
      exact (continuousAt_const.sub ((continuousAt_const.div
        (continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt) h1m).sub
        (continuousAt_const.div continuousAt_id (ne_of_gt hx_p)))).continuousWithinAt
    obtain ⟨x_m, hx_m_mem, hx_m_min⟩ := hcomp.exists_isMinOn ⟨x₂, le_rfl, le_of_lt hx21⟩ h1mphi_cont
    set m := 1 - phi0 x_m
    have hm_pos : 0 < m := sub_pos.mpr (phi0_lt_one (lt_of_lt_of_le hx₂ hx_m_mem.1))
    -- By MVT, for any u, v ∈ [x₂, x₁], m * |u - v| ≤ |L1 u - L1 v|
    have hmvt : ∀ u ∈ Icc x₂ x₁, ∀ v ∈ Icc x₂ x₁, m * |u - v| ≤ |L1 u - L1 v| := by
      intro u hu v hv
      rcases le_total u v with huv | hvu
      · rcases eq_or_lt_of_le huv with rfl | hlt
        · simp
        · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope L1 hlt
            (fun t ht => (hL1_deriv t (lt_of_lt_of_le hx₂ (le_trans hu.1 ht.1))).continuousAt.continuousWithinAt)
            (fun t ht => (hL1_deriv t (lt_of_lt_of_le hx₂ (le_trans hu.1 (le_of_lt ht.1)))).differentiableAt.differentiableWithinAt)
          have hξ_mem : ξ ∈ Icc x₂ x₁ := ⟨le_trans hu.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hv.2⟩
          rw [(hL1_deriv ξ (lt_of_lt_of_le hx₂ hξ_mem.1)).deriv] at hEq
          have h1 : L1 u - L1 v = (1 - phi0 ξ) * (v - u) := by
            have hne : v - u ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
            field_simp [hne] at hEq; linarith
          have hle_m : m ≤ 1 - phi0 ξ := hx_m_min hξ_mem
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), h1,
              abs_of_pos (mul_pos (lt_of_lt_of_le hm_pos hle_m) (sub_pos.mpr hlt))]
          exact mul_le_mul_of_nonneg_right hle_m (le_of_lt (sub_pos.mpr hlt))
      · rcases eq_or_lt_of_le hvu with rfl | hlt
        · simp
        · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope L1 hlt
            (fun t ht => (hL1_deriv t (lt_of_lt_of_le hx₂ (le_trans hv.1 ht.1))).continuousAt.continuousWithinAt)
            (fun t ht => (hL1_deriv t (lt_of_lt_of_le hx₂ (le_trans hv.1 (le_of_lt ht.1)))).differentiableAt.differentiableWithinAt)
          have hξ_mem : ξ ∈ Icc x₂ x₁ := ⟨le_trans hv.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hu.2⟩
          rw [(hL1_deriv ξ (lt_of_lt_of_le hx₂ hξ_mem.1)).deriv] at hEq
          have h1 : L1 v - L1 u = (1 - phi0 ξ) * (u - v) := by
            have hne : u - v ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
            field_simp [hne] at hEq; linarith
          have hle_m : m ≤ 1 - phi0 ξ := hx_m_min hξ_mem
          rw [abs_of_pos (sub_pos.mpr hlt), abs_sub_comm, h1,
              abs_of_pos (mul_pos (lt_of_lt_of_le hm_pos hle_m) (sub_pos.mpr hlt))]
          exact mul_le_mul_of_nonneg_right hle_m (le_of_lt (sub_pos.mpr hlt))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hL2_cont (m * ε) (mul_pos hm_pos hε)
    refine ⟨δ, hδ_pos, fun z hz hdist => ?_⟩
    have h1 := hmvt (x_fn z) (hx_mem z hz) (x_fn y) (hx_mem y hy)
    have h2 : L1 (x_fn z) - L1 (x_fn y) = (L2 z + Real.log c) - (L2 y + Real.log c) := by
      rw [hx_eq z hz, hx_eq y hy]
    have h3 := hδ hdist
    rw [Real.dist_eq] at h3 ⊢
    rw [h2] at h1
    nlinarith
  -- Compute HasDerivAt x_fn (-phi0 y / (1 - phi0 (x_fn y))) y for y ∈ (y₁, y₂)
  have hx_deriv : ∀ y ∈ Ioo y₁ y₂, HasDerivAt x_fn (-phi0 y / (1 - phi0 (x_fn y))) y := by
    intro y hy
    have hx_p : 0 < x_fn y := lt_of_lt_of_le hx₂ (hx_mem y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).1
    have hL1d := hL1_deriv (x_fn y) hx_p
    have hL2d := (hL2_deriv y (lt_trans hy₁ hy.1)).add (hasDerivAt_const y (Real.log c))
    have hden_ne : phi0 (x_fn y) - 1 ≠ 0 := ne_of_lt (sub_neg.mpr (phi0_lt_one hx_p))
    -- Use slope limit: (L1(x_fn z) - L1(x_fn y)) / (x_fn z - x_fn y) → phi0(x_fn y) - 1
    -- and (L1(x_fn z) - L1(x_fn y)) / (z - y) = (L2 z - L2 y) / (z - y) → phi0 y!
    rw [hasDerivAt_iff_tendsto_slope]
    have hcont_at : ContinuousAt x_fn y :=
      (hx_cont y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).continuousAt (Icc_mem_nhds hy.1 hy.2)
    have hx_inj : ∀ᶠ z in 𝓝[≠] y, x_fn z ≠ x_fn y := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hy.1 hy.2), self_mem_nhdsWithin] with z hz hzne
      intro heq
      have h1 := hx_eq z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      have h2 := hx_eq y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      rw [heq] at h1
      have : L2 z = L2 y := by linarith
      exact hzne (hL2_mono.injOn (lt_trans hy₁ hz.1) (lt_trans hy₁ hy.1) this)
    have hL1_slope : Tendsto (fun z => slope L1 (x_fn y) (x_fn z)) (𝓝[≠] y) (𝓝 (phi0 (x_fn y) - 1)) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp hL1d
      have h2 : Tendsto x_fn (𝓝[≠] y) (𝓝[≠] (x_fn y)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hcont_at.tendsto.mono_left nhdsWithin_le_nhds, hx_inj⟩
      exact h1.comp h2
    have hL2_slope : Tendsto (fun z => slope (fun t => L2 t + Real.log c) y z) (𝓝[≠] y) (𝓝 (phi0 y)) := by
      have h : HasDerivAt (fun t => L2 t + Real.log c) (phi0 y) y := by
        simpa using (hL2_deriv y (lt_trans hy₁ hy.1)).add_const (Real.log c)
      exact hasDerivAt_iff_tendsto_slope.mp h
    have hdiv := hL2_slope.div hL1_slope hden_ne
    have htarget : phi0 y / (phi0 (x_fn y) - 1) = -phi0 y / (1 - phi0 (x_fn y)) := by
      have h1m : 1 - phi0 (x_fn y) ≠ 0 := ne_of_gt (sub_pos.mpr (phi0_lt_one hx_p))
      field_simp [hden_ne, h1m]; ring
    rw [htarget] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hy.1 hy.2), self_mem_nhdsWithin, hx_inj] with z hz hzne hxne
    simp only [Pi.div_apply, slope_def_field]
    rw [hx_eq z ⟨le_of_lt hz.1, le_of_lt hz.2⟩, hx_eq y ⟨le_of_lt hy.1, le_of_lt hy.2⟩]
    have h1 : z - y ≠ 0 := sub_ne_zero.mpr hzne
    have h2 : x_fn z - x_fn y ≠ 0 := sub_ne_zero.mpr hxne
    have h3 : (L2 z + Real.log c) - (L2 y + Real.log c) ≠ 0 := by
      intro h0
      have : L2 z = L2 y := by linarith
      exact hzne (hL2_mono.injOn (lt_trans hy₁ hz.1) (lt_trans hy₁ hy.1) this)
    field_simp [h1, h2, h3]
  -- Now define Q(y) = log(y + x_fn y) + log(g0 y) on [y₁, y₂]; show Q'(y) > 0 on (y₁, y₂)!
  let Q : ℝ → ℝ := fun y => Real.log (y + x_fn y) + L2 y
  have hQ_mono : StrictMonoOn Q (Icc y₁ y₂) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc y₁ y₂)
    · intro y hy
      have hsum_pos : 0 < y + x_fn y := add_pos (lt_of_lt_of_le hy₁ hy.1) (lt_of_lt_of_le hx₂ (hx_mem y hy).1)
      exact ((continuousWithinAt_id.add (hx_cont y hy)).log (ne_of_gt hsum_pos)).add
        (hL2_deriv y (lt_of_lt_of_le hy₁ hy.1)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy_p : 0 < y := lt_trans hy₁ hy.1
      have hx_p : 0 < x_fn y := lt_of_lt_of_le hx₂ (hx_mem y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).1
      have hsum_pos : 0 < y + x_fn y := add_pos hy_p hx_p
      have hQd : HasDerivAt Q ((1 + -phi0 y / (1 - phi0 (x_fn y))) / (y + x_fn y) + phi0 y) y :=
        (((hasDerivAt_id y).add (hx_deriv y hy)).log (ne_of_gt hsum_pos)).add (hL2_deriv y hy_p)
      rw [hQd.deriv]
      have hpy : 0 < phi0 y := phi0_pos hy_p
      have h1mpx : 0 < 1 - phi0 (x_fn y) := sub_pos.mpr (phi0_lt_one hx_p)
      have hkey1 := y_add_inv_phi0_gt_two hy_p
      have hkey2 := x_sub_inv_one_sub_phi0_gt_neg_two hx_p
      have hident : (1 + -phi0 y / (1 - phi0 (x_fn y))) / (y + x_fn y) + phi0 y =
          phi0 y / (y + x_fn y) * ((y + 1 / phi0 y) + (x_fn y - 1 / (1 - phi0 (x_fn y)))) := by
        field_simp [ne_of_gt hsum_pos, ne_of_gt hpy, ne_of_gt h1mpx]
        ring
      rw [hident]
      exact mul_pos (div_pos hpy hsum_pos) (by linarith)
  have hQ_lt : Q y₁ < Q y₂ := hQ_mono ⟨le_rfl, le_of_lt hy12⟩ ⟨le_of_lt hy12, le_rfl⟩ hy12
  dsimp only [Q, L2] at hQ_lt
  rw [hx_y1, hx_y2] at hQ_lt
  have hg1 : 0 < g0 y₁ := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy₁)) hy₁
  have hg2 : 0 < g0 y₂ := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy₂)) hy₂
  rw [← Real.log_mul (ne_of_gt (add_pos hy₁ hx₁)) (ne_of_gt hg1),
      ← Real.log_mul (ne_of_gt (add_pos hy₂ hx₂)) (ne_of_gt hg2)] at hQ_lt
  have hmul_lt : (y₁ + x₁) * g0 y₁ < (y₂ + x₂) * g0 y₂ :=
    (Real.log_lt_log_iff (mul_pos (add_pos hy₁ hx₁) hg1) (mul_pos (add_pos hy₂ hx₂) hg2)).mp hQ_lt
  -- Finally, c * (y_i + x_i) * g0(y_i) = (β_i + 1) * (1 - q_i)!
  have hP_eq : ∀ (β q x : ℝ), 0 < β → 0 < q → q < 1 → x = -Real.log q →
      S_beta β q * ((β * x + x) * g0 (β * x)) = (β + 1) * (1 - q) := by
    intro β q x hβ hq0 hq1 hx
    have hq_eq : q = Real.exp (-x) := by rw [hx, neg_neg, Real.exp_log hq0]
    have hq_rpow : q ^ (-β) = Real.exp (β * x) := by rw [hq_eq, ← Real.exp_mul]; ring_nf
    have hx_pos : 0 < x := by rw [hx]; exact neg_pos.mpr (Real.log_neg hq0 hq1)
    have hβx_pos : 0 < β * x := mul_pos hβ hx_pos
    have hex_ne : Real.exp (β * x) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hβx_pos))
    unfold S_beta g0
    rw [hq_rpow]
    field_simp [ne_of_gt hβ, ne_of_gt hx_pos, ne_of_gt hβx_pos, hex_ne]
  have hP1 := hP_eq β₁ q₁ x₁ hβ₁ hq₁0 hq₁1 rfl
  have hP2 := hP_eq β₂ q₂ x₂ hβ₂ hq₂0 hq₂1 rfl
  have hlt := mul_lt_mul_of_pos_left hmul_lt hc_pos
  dsimp only [c, y₁, y₂] at hlt
  rw [hP1] at hlt
  have hS' : S_beta β₁ q₁ = S_beta β₂ q₂ := hS
  rw [hS', hP2] at hlt
  exact hlt

/-- Theorem 4(a) (finite orders): Pointwise kernel dominance `F_{β₁}(q₁, t) ≤ F_{β₂}(q₂, t)`
for all `t ≥ 0`, with strict inequality for `t ∈ (0, ∞) \ {1}`. -/
theorem kernel_dominance_finite {β₁ β₂ q₁ q₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ12 : β₁ < β₂)
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hS : S_beta β₁ q₁ = S_beta β₂ q₂) :
    (∀ t ≥ 0, F_beta β₁ q₁ t ≤ F_beta β₂ q₂ t) ∧
    (∀ t > 0, t ≠ 1 → F_beta β₁ q₁ t < F_beta β₂ q₂ t) := by
  have hβ₂ : 0 < β₂ := lt_trans hβ₁ hβ12
  have hP_lt := slope_matched_P_strictMono hβ₁ hβ12 hq₁0 hq₁1 hq₂0 hq₂1 hS
  set H : ℝ → ℝ := fun t => F_beta β₂ q₂ t - F_beta β₁ q₁ t
  set ψ : ℝ → ℝ := fun t =>
    (β₂ + 1) * Real.log (q₂ + (1 - q₂) * t) - (β₁ + 1) * Real.log (q₁ + (1 - q₁) * t)
  have hH0 : H 0 = 0 := by
    dsimp only [H, F_beta]
    have h1 : q₁ ^ (-β₁) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by
      rw [Real.rpow_neg (le_of_lt hq₁0)]
      exact one_lt_inv₀ (Real.rpow_pos_of_pos hq₁0 _) |>.mpr (Real.rpow_lt_one (le_of_lt hq₁0) hq₁1 hβ₁)))
    have h2 : q₂ ^ (-β₂) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by
      rw [Real.rpow_neg (le_of_lt hq₂0)]
      exact one_lt_inv₀ (Real.rpow_pos_of_pos hq₂0 _) |>.mpr (Real.rpow_lt_one (le_of_lt hq₂0) hq₂1 hβ₂)))
    simp [div_self h1, div_self h2]
  have hH1 : H 1 = 0 := by dsimp only [H, F_beta]; ring_nf; simp
  have hψ1 : ψ 1 = 0 := by dsimp only [ψ]; ring_nf; simp
  have hq1_pos : ∀ t ≥ 0, 0 < q₁ + (1 - q₁) * t := fun t ht => by nlinarith
  have hq2_pos : ∀ t ≥ 0, 0 < q₂ + (1 - q₂) * t := fun t ht => by nlinarith
  have hS_pos : 0 < S_beta β₁ q₁ := by
    unfold S_beta
    have h1 : 0 < q₁ ^ (-β₁) - 1 := sub_pos.mpr (by
      rw [Real.rpow_neg (le_of_lt hq₁0)]
      exact (one_lt_inv₀ (Real.rpow_pos_of_pos hq₁0 _)).mpr (Real.rpow_lt_one (le_of_lt hq₁0) hq₁1 hβ₁))
    exact div_pos (mul_pos hβ₁ (by linarith)) h1
  -- Derivative of H(t) is S * ((q₁ + (1-q₁)t)^{-(β₁+1)} - (q₂ + (1-q₂)t)^{-(β₂+1)})
  have hH_deriv : ∀ t ≥ 0, HasDerivAt H
      (S_beta β₁ q₁ * ((q₁ + (1 - q₁) * t) ^ (-(β₁ + 1)) - (q₂ + (1 - q₂) * t) ^ (-(β₂ + 1)))) t := by
    intro t ht
    have hd_F : ∀ (β q : ℝ), 0 < β → 0 < q → q < 1 →
        HasDerivAt (fun x => F_beta β q x) (-S_beta β q * (q + (1 - q) * t) ^ (-(β + 1))) t := by
      intro β q hβ hq0 hq1
      have ha_pos : 0 < q + (1 - q) * t := by nlinarith
      have hlin : HasDerivAt (fun x : ℝ => q + (1 - q) * x) (0 + (1 - q) * 1) t :=
        (hasDerivAt_const t q).add ((hasDerivAt_id t).const_mul (1 - q))
      have hpow : HasDerivAt (fun x : ℝ => (q + (1 - q) * x) ^ (-β))
          ((0 + (1 - q) * 1) * (-β) * (q + (1 - q) * t) ^ (-β - 1)) t :=
        hlin.rpow_const (Or.inl (ne_of_gt ha_pos))
      have hsub : HasDerivAt (fun x => F_beta β q x)
          (((0 + (1 - q) * 1) * (-β) * (q + (1 - q) * t) ^ (-β - 1) - 0) / (q ^ (-β) - 1)) t :=
        (hpow.sub (hasDerivAt_const t (1 : ℝ))).div_const (q ^ (-β) - 1)
      convert hsub using 1
      unfold S_beta
      have hexp : -β - 1 = -(β + 1) := by ring
      rw [hexp]; ring
    have h1 := hd_F β₁ q₁ hβ₁ hq₁0 hq₁1
    have h2 := hd_F β₂ q₂ hβ₂ hq₂0 hq₂1
    convert h2.sub h1 using 1
    rw [hS]; ring
  -- Sign equivalence: H'(t) > 0 ↔ ψ(t) > 0, H'(t) < 0 ↔ ψ(t) < 0
  have hsign_pos : ∀ t ≥ 0, 0 < ψ t → 0 < (q₁ + (1 - q₁) * t) ^ (-(β₁ + 1)) - (q₂ + (1 - q₂) * t) ^ (-(β₂ + 1)) := by
    intro t ht hψ
    have h1 := hq1_pos t ht
    have h2 := hq2_pos t ht
    rw [sub_pos, Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h1, Real.exp_lt_exp]
    dsimp only [ψ] at hψ
    linarith
  have hsign_neg : ∀ t ≥ 0, ψ t < 0 → (q₁ + (1 - q₁) * t) ^ (-(β₁ + 1)) - (q₂ + (1 - q₂) * t) ^ (-(β₂ + 1)) < 0 := by
    intro t ht hψ
    have h1 := hq1_pos t ht
    have h2 := hq2_pos t ht
    rw [sub_neg, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, Real.exp_lt_exp]
    dsimp only [ψ] at hψ
    linarith
  -- Derivative of ψ(t): numerator is affine in t with positive slope (1-q₁)(1-q₂)(β₂-β₁) > 0 and value at 1 equal to (β₂+1)(1-q₂) - (β₁+1)(1-q₁) > 0!
  let A : ℝ → ℝ := fun t =>
    (β₂ + 1) * (1 - q₂) * (q₁ + (1 - q₁) * t) - (β₁ + 1) * (1 - q₁) * (q₂ + (1 - q₂) * t)
  have hA_eq : ∀ t : ℝ, A t = ((β₂ + 1) * (1 - q₂) - (β₁ + 1) * (1 - q₁)) +
      (1 - q₁) * (1 - q₂) * (β₂ - β₁) * (t - 1) := fun t => by dsimp only [A]; ring
  have hψ_deriv : ∀ t ≥ 0, HasDerivAt ψ (A t / ((q₂ + (1 - q₂) * t) * (q₁ + (1 - q₁) * t))) t := by
    intro t ht
    have h1 := hq1_pos t ht
    have h2 := hq2_pos t ht
    have hd1 : HasDerivAt (fun x : ℝ => (β₁ + 1) * Real.log (q₁ + (1 - q₁) * x))
        ((β₁ + 1) * ((0 + (1 - q₁) * 1) / (q₁ + (1 - q₁) * t))) t :=
      (((hasDerivAt_const t q₁).add ((hasDerivAt_id t).const_mul (1 - q₁))).log (ne_of_gt h1)).const_mul (β₁ + 1)
    have hd2 : HasDerivAt (fun x : ℝ => (β₂ + 1) * Real.log (q₂ + (1 - q₂) * x))
        ((β₂ + 1) * ((0 + (1 - q₂) * 1) / (q₂ + (1 - q₂) * t))) t :=
      (((hasDerivAt_const t q₂).add ((hasDerivAt_id t).const_mul (1 - q₂))).log (ne_of_gt h2)).const_mul (β₂ + 1)
    convert hd2.sub hd1 using 1
    dsimp only [A]
    field_simp [ne_of_gt h1, ne_of_gt h2]
    ring
  -- For t > 1: A(t) > 0, so ψ'(t) > 0, so ψ(t) > ψ(1) = 0, so H'(t) > 0, so H(t) > H(1) = 0!
  have hψ_pos_gt1 : ∀ t > 1, 0 < ψ t := by
    intro t ht
    have hmono : StrictMonoOn ψ (Icc 1 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 1 t)
      · exact fun x hx => (hψ_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hψ_deriv x (by linarith [hx.1])).deriv]
        have hA_p : 0 < A x := by
          rw [hA_eq]
          have : 0 < (1 - q₁) * (1 - q₂) * (β₂ - β₁) * (x - 1) :=
            mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith [hx.1])
          linarith
        exact div_pos hA_p (mul_pos (hq2_pos x (by linarith [hx.1])) (hq1_pos x (by linarith [hx.1])))
    have := hmono ⟨le_rfl, le_of_lt ht⟩ ⟨le_of_lt ht, le_rfl⟩ ht
    linarith
  have hH_pos_gt1 : ∀ t > 1, 0 < H t := by
    intro t ht
    have hmono : StrictMonoOn H (Icc 1 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 1 t)
      · exact fun x hx => (hH_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hH_deriv x (by linarith [hx.1])).deriv]
        exact mul_pos hS_pos (hsign_pos x (by linarith [hx.1]) (hψ_pos_gt1 x hx.1))
    have := hmono ⟨le_rfl, le_of_lt ht⟩ ⟨le_of_lt ht, le_rfl⟩ ht
    linarith
  -- For t ∈ (0, 1): A(t) is strictly increasing with A(1) > 0.
  -- First show ψ(0) > 0 (otherwise ψ < 0 on (0, 1), forcing H'(t) < 0 on (0, 1), contradicting H(0) = H(1) = 0).
  have hA_strictMono : StrictMono A := fun x y hxy => by
    rw [hA_eq x, hA_eq y]
    have hslope : 0 < (1 - q₁) * (1 - q₂) * (β₂ - β₁) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith
  have hψ_lt_max : ∀ a b t, 0 ≤ a → a < t → t < b → b ≤ 1 → ψ t < max (ψ a) (ψ b) := by
    intro a b t ha hat htb hb
    by_cases hAt : A t ≤ 0
    · -- A < 0 on [a, t), so ψ strictly decreases on [a, t], hence ψ t < ψ a
      have hanti : StrictAntiOn ψ (Icc a t) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc a t)
        · exact fun x hx => (hψ_deriv x (le_trans ha hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hψ_deriv x (le_trans ha (le_of_lt hx.1))).deriv]
          have hAx : A x < 0 := lt_of_lt_of_le (hA_strictMono hx.2) hAt
          exact div_neg_of_neg_of_pos hAx (mul_pos (hq2_pos x (le_trans ha (le_of_lt hx.1)))
            (hq1_pos x (le_trans ha (le_of_lt hx.1))))
      exact lt_of_lt_of_le (hanti ⟨le_rfl, le_of_lt hat⟩ ⟨le_of_lt hat, le_rfl⟩ hat) (le_max_left _ _)
    · push Not at hAt
      -- A > 0 on (t, b], so ψ strictly increases on [t, b], hence ψ t < ψ b
      have hmono : StrictMonoOn ψ (Icc t b) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc t b)
        · exact fun x hx => (hψ_deriv x (le_trans ha (le_trans (le_of_lt hat) hx.1))).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hψ_deriv x (le_trans ha (le_trans (le_of_lt hat) (le_of_lt hx.1)))).deriv]
          have hAx : 0 < A x := lt_trans hAt (hA_strictMono hx.1)
          exact div_pos hAx (mul_pos (hq2_pos x (le_trans ha (le_trans (le_of_lt hat) (le_of_lt hx.1))))
            (hq1_pos x (le_trans ha (le_trans (le_of_lt hat) (le_of_lt hx.1)))))
      exact lt_of_lt_of_le (hmono ⟨le_rfl, le_of_lt htb⟩ ⟨le_of_lt htb, le_rfl⟩ htb) (le_max_right _ _)
  have hψ0_pos : 0 < ψ 0 := by
    by_contra hle; push Not at hle
    have hψ_neg : ∀ t ∈ Ioo (0 : ℝ) 1, ψ t < 0 := fun t ht => by
      have := hψ_lt_max 0 1 t le_rfl ht.1 ht.2 le_rfl
      rw [hψ1] at this
      exact lt_of_lt_of_le this (max_le hle le_rfl)
    have hanti : StrictAntiOn H (Icc 0 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      · exact fun x hx => (hH_deriv x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hH_deriv x (le_of_lt hx.1)).deriv]
        exact mul_neg_of_pos_of_neg hS_pos (hsign_neg x (le_of_lt hx.1) (hψ_neg x hx))
    have := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    linarith
  -- Since A(1) > 0, ψ(1) = 0, and ψ'(1) > 0, there is t1 ∈ (0, 1) with ψ(t1) < 0; by IVT, ψ has a zero t0 ∈ (0, 1).
  have hψ_neg_near1 : ∃ t₁ ∈ Ioo (0 : ℝ) 1, ψ t₁ < 0 := by
    have hA1 : 0 < A 1 := by rw [hA_eq]; linarith
    have hd1 : 0 < A 1 / ((q₂ + (1 - q₂) * 1) * (q₁ + (1 - q₁) * 1)) :=
      div_pos hA1 (mul_pos (hq2_pos 1 zero_le_one) (hq1_pos 1 zero_le_one))
    have hsub : Iio (1 : ℝ) ⊆ ({1}ᶜ : Set ℝ) := fun x hx => ne_of_lt hx
    have hlim := (hasDerivAt_iff_tendsto_slope.mp (hψ_deriv 1 zero_le_one)).mono_left
      (nhdsWithin_mono (1 : ℝ) hsub)
    have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < slope ψ 1 x := hlim.eventually (Ioi_mem_nhds hd1)
    have hev2 : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨t₁, ht₁_slope, ht₁_mem⟩ := (hev.and hev2).exists
    rw [slope_def_field, hψ1, sub_zero] at ht₁_slope
    have hneg : t₁ - 1 < 0 := sub_neg.mpr ht₁_mem.2
    have hψt₁ : ψ t₁ < 0 := by
      by_contra hge; push Not at hge
      have : ψ t₁ / (t₁ - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge (le_of_lt hneg)
      linarith
    exact ⟨t₁, ht₁_mem, hψt₁⟩
  obtain ⟨t₁, ht₁_mem, ht₁_neg⟩ := hψ_neg_near1
  have hψ_cont : ContinuousOn ψ (Icc 0 t₁) :=
    fun x hx => (hψ_deriv x hx.1).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc' (le_of_lt ht₁_mem.1) hψ_cont
    ⟨le_of_lt ht₁_neg, le_of_lt hψ0_pos⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (by rintro rfl; linarith)
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt ht₀_mem.2 ht₁_mem.2
  -- Show ψ < 0 on (t₀, 1) and ψ > 0 on (0, t₀)
  have hψ_neg_right : ∀ t ∈ Ioo t₀ 1, ψ t < 0 := fun t ht => by
    have := hψ_lt_max t₀ 1 t (le_of_lt ht₀_pos) ht.1 ht.2 le_rfl
    rw [ht₀_zero, hψ1, max_self] at this
    exact this
  have hψ_pos_left : ∀ t ∈ Ioo 0 t₀, 0 < ψ t := fun t ht => by
    -- If ψ(t) ≤ 0, then since t < t₀ < 1 and ψ(t₀) = 0, we would have 0 = ψ(t₀) < max(ψ t, ψ 1) ≤ 0!
    by_contra hle; push Not at hle
    have := hψ_lt_max t 1 t₀ (le_of_lt ht.1) ht.2 ht₀_lt1 le_rfl
    rw [ht₀_zero, hψ1] at this
    have hmax : max (ψ t) 0 ≤ 0 := max_le hle le_rfl
    linarith
  -- Therefore H is strictly increasing on [0, t₀] and strictly decreasing on [t₀, 1], so H(t) > 0 on (0, 1)!
  have hH_inc : StrictMonoOn H (Icc 0 t₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t₀)
    · exact fun x hx => (hH_deriv x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hH_deriv x (le_of_lt hx.1)).deriv]
      exact mul_pos hS_pos (hsign_pos x (le_of_lt hx.1) (hψ_pos_left x hx))
  have hH_dec : StrictAntiOn H (Icc t₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc t₀ 1)
    · exact fun x hx => (hH_deriv x (le_trans (le_of_lt ht₀_pos) hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hH_deriv x (le_trans (le_of_lt ht₀_pos) (le_of_lt hx.1))).deriv]
      exact mul_neg_of_pos_of_neg hS_pos (hsign_neg x (le_trans (le_of_lt ht₀_pos) (le_of_lt hx.1)) (hψ_neg_right x hx))
  have hH_pos_lt1 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < H t := by
    intro t ht
    by_cases hle : t ≤ t₀
    · have := hH_inc ⟨le_rfl, le_of_lt ht₀_pos⟩ ⟨le_of_lt ht.1, hle⟩ ht.1
      linarith
    · push Not at hle
      have := hH_dec ⟨le_of_lt hle, le_of_lt ht.2⟩ ⟨le_of_lt ht₀_lt1, le_rfl⟩ ht.2
      linarith
  constructor
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · dsimp only [H] at hH0; linarith
    · rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · have := hH_pos_lt1 t ⟨ht_pos, hlt⟩; dsimp only [H] at this; linarith
      · dsimp only [H] at hH1; linarith
      · have := hH_pos_gt1 t hgt; dsimp only [H] at this; linarith
  · intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hH_pos_lt1 t ⟨ht, hlt⟩; dsimp only [H] at this; linarith
    · have := hH_pos_gt1 t hgt; dsimp only [H] at this; linarith

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.AlphaMonotonicity
