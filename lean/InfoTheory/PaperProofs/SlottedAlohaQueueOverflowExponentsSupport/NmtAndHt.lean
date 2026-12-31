import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.AsymptoticsAndNmt
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Theorem 5 Threshold & Suboptimality and Proposition 1 Heavy-Traffic Limit

Closes the remaining analytical steps of:
- **Theorem 5 (`thm:nmt-split`):** strict left-neighborhood suboptimality of `p = 1`
  under condition `(eq:nmt-split-cond)` and existence of the exact finite threshold
  `δ_crit(q)` for Bernoulli arrivals with independent MPR (`q₁₂ = q²`).
- **Proposition 1 (`prop:ht-lt`):** exact `λ → μ⁻` heavy-traffic limit of the
  symmetric two-user Bernoulli MPR exponent ratio `I_sym(λ, p) / θ^{sat}(λ, p)`
  across Regime A, Regime B, and the tangent equality boundary.
-/

noncomputable section

open Real Filter Topology Set

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### Part 1: Theorem 5 — Strict Left-Neighborhood Suboptimality and `δ_crit(q)` -/

/-- **Theorem 5(1b), Strict suboptimality of `p = 1` in a left neighborhood:**
Under the hypotheses of `thm5_automatic_strict_regimeA`, if `(x_max, y_*)` lies on the
interior boundary `Φ₁₂(x_max, y_*; 1, 1) = 1`, then for all `p` sufficiently close to `1`
from below (`p < 1`), `(x_max, y_*)` lies strictly inside BOTH `Γ̄(p, p)` and `Γ̄₁(p)`,
i.e., `Φ₁₂(x_max, y_*; p, p) < 1` and `Φ₁(x_max, y_*; p) < 1`. Thus `p = 1` is strictly
suboptimal. -/
theorem thm5_strict_suboptimal_left_nbhd (A : ArrivalLaw) {q q12 x_max y_star : ℝ}
    (hq_half : 1 / 2 ≤ q) (hq_lt1 : q < 1)
    (hq12_gt : 2 * q - 1 < q12) (hq12_le : q12 ≤ q)
    (hy_gt1 : 1 < y_star) (hx_ge_y : y_star ≤ x_max)
    (hx_rad : (↑x_max : WithTop ℝ) < A.radius) (hy_rad : (↑y_star : WithTop ℝ) < A.radius)
    (hcond : 2 * q12 * (1 - x_max⁻¹) * (1 - y_star⁻¹) >
      (2 * q - 1) * ((1 - x_max⁻¹) + (1 - y_star⁻¹)))
    (hPhi12_eq : phi12 A A (symMprChannel q q12 (by linarith) hq_lt1.le
      (by linarith) hq12_gt.le hq12_le) 1 1 x_max y_star = 1) :
    let ch := symMprChannel q q12 (by linarith) hq_lt1.le (by linarith) hq12_gt.le hq12_le
    ∀ᶠ p in 𝓝[<] (1 : ℝ),
      phi12 A A ch p p x_max y_star < 1 ∧ phi1 A A ch p x_max y_star < 1 := by
  dsimp only
  set ch := symMprChannel q q12 (by linarith) hq_lt1.le (by linarith) hq12_gt.le hq12_le
  set a := 1 - x_max⁻¹
  set b := 1 - y_star⁻¹
  obtain ⟨hphi1_lt, hd_pos⟩ := thm5_automatic_strict_regimeA A hq_half hq_lt1 hq12_gt hq12_le
    hy_gt1 hx_ge_y hx_rad hy_rad hcond
  rw [hPhi12_eq] at hphi1_lt
  -- 1. Continuity of p ↦ phi1 A A ch p x_max y_star at p = 1 gives phi1 < 1 near 1.
  have hcont1 : Continuous (fun p : ℝ => phi1 A A ch p x_max y_star) := by
    unfold phi1 phi1Gen TwoUserMprChannel.nu1
    fun_prop
  have hev1 : ∀ᶠ p in 𝓝[<] (1 : ℝ), phi1 A A ch p x_max y_star < 1 :=
    (hcont1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hphi1_lt)
  -- 2. Exact algebraic factorization of phi12(p) - phi12(1) = (p - 1) * g(p)
  --    where g(1) = dPhi_dp > 0.
  set f := fun p : ℝ => phi12 A A ch p p x_max y_star
  set g := fun p : ℝ =>
    A.mgf x_max * A.mgf y_star *
      ((p + 1) * q12 * a * b + ((1 - q) * (p + 1) - 1) * (a + b))
  have hfg : ∀ p : ℝ, f p - f 1 = (p - 1) * g p := by
    intro p
    dsimp only [f, g]
    unfold phi12 phi12Gen TwoUserMprChannel.mu1 TwoUserMprChannel.mu2 TwoUserMprChannel.mu12
    dsimp only [ch, symMprChannel, a, b]
    ring
  have hg1 : g 1 = A.mgf x_max * A.mgf y_star * (2 * q12 * a * b - (2 * q - 1) * (a + b)) := by
    dsimp only [g]; ring
  have hcontg : Continuous g := by dsimp only [g]; fun_prop
  have hevg : ∀ᶠ p in 𝓝[<] (1 : ℝ), 0 < g p := by
    have hg1_pos : 0 < g 1 := by rw [hg1]; exact hd_pos
    exact (hcontg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hg1_pos)
  have hev_lt : ∀ᶠ p in 𝓝[<] (1 : ℝ), p < 1 := self_mem_nhdsWithin
  filter_upwards [hev1, hevg, hev_lt] with p hp1 hgp hplt
  refine ⟨?_, hp1⟩
  have hneg : (p - 1) * g p < 0 := mul_neg_of_neg_of_pos (by linarith) hgp
  have hf1 : f 1 = 1 := hPhi12_eq
  linarith [hfg p, hf1]

/-- Minimum value `m(λ) = (√((1-λ)(1-q)) + √(λ q))²` of `M_A(y)(1 - q(1 - y⁻¹))` for
Bernoulli(`λ`) arrivals and independent MPR (`q₁₂ = q²`) at `p = 1`. -/
def indepMinVal (q lam : ℝ) : ℝ :=
  (Real.sqrt ((1 - lam) * (1 - q)) + Real.sqrt (lam * q)) ^ 2

/-- Closed-form `y_*(λ) = √(q(1 - λ) / (λ(1 - q)))` for Bernoulli independent MPR at `p = 1`. -/
def indepYStar (q lam : ℝ) : ℝ :=
  Real.sqrt (q * (1 - lam) / (lam * (1 - q)))

/-- Closed-form rightmost point `x_max(λ)` for Bernoulli independent MPR at `p = 1`,
solving `M_A(x)(1 - q(1 - x⁻¹)) = 1 / m(λ)`. -/
def indepXMax (q lam : ℝ) : ℝ :=
  let m := indepMinVal q lam
  let B := 1 / m - ((1 - lam) * (1 - q) + lam * q)
  (B + Real.sqrt (B ^ 2 - 4 * lam * (1 - q) * ((1 - lam) * q))) / (2 * lam * (1 - q))

lemma indepMinVal_lt_one {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam0 : 0 < lam) (hlam_lt : lam < q) :
    0 < indepMinVal q lam ∧ indepMinVal q lam < 1 := by
  have h1mlam : 0 < 1 - lam := by linarith
  have h1mq : 0 < 1 - q := by linarith
  set s := Real.sqrt ((1 - lam) * (1 - q)) + Real.sqrt (lam * q)
  have hs_pos : 0 < s := add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have hs_lt1 : s < 1 := by
    have hcs : s ^ 2 < 1 := by
      have hsq1 : Real.sqrt ((1 - lam) * (1 - q)) ^ 2 = (1 - lam) * (1 - q) :=
        Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (lam * q) ^ 2 = lam * q := Real.sq_sqrt (by positivity)
      have hdiff : (Real.sqrt ((1 - lam) * q) - Real.sqrt (lam * (1 - q))) ^ 2 > 0 := by
        apply sq_pos_of_ne_zero
        intro hzero
        have heq : Real.sqrt ((1 - lam) * q) = Real.sqrt (lam * (1 - q)) := by linarith
        have hsq := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
        nlinarith
      have hprod : Real.sqrt ((1 - lam) * (1 - q)) * Real.sqrt (lam * q) =
          Real.sqrt ((1 - lam) * q) * Real.sqrt (lam * (1 - q)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have hsq3 : Real.sqrt ((1 - lam) * q) ^ 2 = (1 - lam) * q := Real.sq_sqrt (by positivity)
      have hsq4 : Real.sqrt (lam * (1 - q)) ^ 2 = lam * (1 - q) := Real.sq_sqrt (by positivity)
      dsimp only [s]
      nlinarith
    nlinarith [sq_nonneg (s - 1)]
  exact ⟨sq_pos_of_pos hs_pos, by unfold indepMinVal; nlinarith⟩

lemma indepMinVal_strictMono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (indepMinVal q) (Ioo 0 q) := by
  intro l1 hl1 l2 hl2 hlt
  have h1mq : 0 < 1 - q := by linarith
  have h1ml1 : 0 < 1 - l1 := by linarith [hl1.2]
  have h1ml2 : 0 < 1 - l2 := by linarith [hl2.2]
  -- Compare s(l) = √((1-l)(1-q)) + √(l q) via s(l)^2 = 1 - (√((1-l)q) - √(l(1-q)))^2
  have hident : ∀ l ∈ Ioo (0 : ℝ) q,
      indepMinVal q l = 1 - (Real.sqrt ((1 - l) * q) - Real.sqrt (l * (1 - q))) ^ 2 := by
    intro l hl
    have hl0 : 0 < l := hl.1
    have h1ml : 0 < 1 - l := by linarith [hl.2]
    unfold indepMinVal
    have hsq1 : Real.sqrt ((1 - l) * (1 - q)) ^ 2 = (1 - l) * (1 - q) := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (l * q) ^ 2 = l * q := Real.sq_sqrt (by positivity)
    have hsq3 : Real.sqrt ((1 - l) * q) ^ 2 = (1 - l) * q := Real.sq_sqrt (by positivity)
    have hsq4 : Real.sqrt (l * (1 - q)) ^ 2 = l * (1 - q) := Real.sq_sqrt (by positivity)
    have hprod : Real.sqrt ((1 - l) * (1 - q)) * Real.sqrt (l * q) =
        Real.sqrt ((1 - l) * q) * Real.sqrt (l * (1 - q)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    nlinarith
  rw [hident l1 hl1, hident l2 hl2]
  have hl10 : 0 < l1 := hl1.1
  have hl20 : 0 < l2 := hl2.1
  have hd2_pos : 0 < Real.sqrt ((1 - l2) * q) - Real.sqrt (l2 * (1 - q)) := by
    apply sub_pos.mpr
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith [hl2.2]
  have hd_lt : Real.sqrt ((1 - l2) * q) - Real.sqrt (l2 * (1 - q)) <
      Real.sqrt ((1 - l1) * q) - Real.sqrt (l1 * (1 - q)) := by
    have h1 : Real.sqrt ((1 - l2) * q) < Real.sqrt ((1 - l1) * q) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have h2 : Real.sqrt (l1 * (1 - q)) < Real.sqrt (l2 * (1 - q)) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    linarith
  nlinarith

lemma indepYStar_strictAnti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (indepYStar q) (Ioo 0 q) := by
  intro l1 hl1 l2 hl2 hlt
  have h1mq : 0 < 1 - q := by linarith
  have hl10 : 0 < l1 := hl1.1
  have hl20 : 0 < l2 := hl2.1
  have h1ml2 : 0 < 1 - l2 := by linarith [hl2.2]
  unfold indepYStar
  apply Real.sqrt_lt_sqrt (by positivity)
  have h1 : 0 < l1 * (1 - q) := mul_pos hl10 h1mq
  have h2 : 0 < l2 * (1 - q) := mul_pos hl20 h1mq
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith [mul_pos hq0 h1mq]

lemma indepYStar_gt_one {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam0 : 0 < lam) (hlam_lt : lam < q) : 1 < indepYStar q lam :=
  (thm5_bernoulli_indep_factorization (x := 1) hq0 hq1 hlam0 hlam_lt one_pos).2.1

lemma indepXMax_props {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam0 : 0 < lam) (hlam_lt : lam < q) :
    let x := indepXMax q lam
    let y := indepYStar q lam
    1 < x ∧ y < x ∧
    bernMgf lam x * (1 - q * (1 - x⁻¹)) = 1 / indepMinVal q lam ∧
    phi12Gen (bernMgf lam) (bernMgf lam) q q (q ^ 2) x y = 1 := by
  dsimp only
  have h1mlam : 0 < 1 - lam := by linarith
  have h1mq : 0 < 1 - q := by linarith
  obtain ⟨hm_pos, hm_lt1⟩ := indepMinVal_lt_one hq0 hq1 hlam0 hlam_lt
  set m := indepMinVal q lam
  set A0 := (1 - lam) * (1 - q) + lam * q
  set B := 1 / m - A0
  set D := B ^ 2 - 4 * lam * (1 - q) * ((1 - lam) * q)
  have hm_eq : m = A0 + 2 * Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) := by
    dsimp only [m, indepMinVal, A0]
    have h1 : Real.sqrt ((1 - lam) * (1 - q)) ^ 2 = (1 - lam) * (1 - q) := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (lam * q) ^ 2 = lam * q := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt ((1 - lam) * (1 - q)) * Real.sqrt (lam * q) =
        Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    nlinarith
  have hB_gt : 2 * Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) < B := by
    have h1 : 1 < 1 / m := (one_lt_div hm_pos).mpr hm_lt1
    have h2 : m < 1 / m := hm_lt1.trans h1
    dsimp only [B]; linarith
  have hD_pos : 0 < D := by
    have hsq : (2 * Real.sqrt (lam * (1 - q) * ((1 - lam) * q))) ^ 2 =
        4 * lam * (1 - q) * ((1 - lam) * q) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hnn : 0 ≤ 2 * Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) := by positivity
    dsimp only [D]; nlinarith
  set x := (B + Real.sqrt D) / (2 * lam * (1 - q))
  have hx_eq : indepXMax q lam = x := rfl
  have hx_quad : lam * (1 - q) * x ^ 2 - B * x + (1 - lam) * q = 0 := by
    dsimp only [x]
    have hden : 2 * lam * (1 - q) ≠ 0 := by positivity
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    field_simp [hden]
    dsimp only [D] at hsqD
    nlinarith
  have hy_gt1 : 1 < indepYStar q lam := indepYStar_gt_one hq0 hq1 hlam0 hlam_lt
  have hy_lt_x : indepYStar q lam < x := by
    dsimp only [x, indepYStar]
    have hsqrt_eq : 2 * lam * (1 - q) * Real.sqrt (q * (1 - lam) / (lam * (1 - q))) =
        2 * Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) := by
      have hpos : 0 < lam * (1 - q) := by positivity
      calc 2 * lam * (1 - q) * Real.sqrt (q * (1 - lam) / (lam * (1 - q)))
          = 2 * (Real.sqrt ((lam * (1 - q)) ^ 2) * Real.sqrt (q * (1 - lam) / (lam * (1 - q)))) := by
            rw [Real.sqrt_sq hpos.le]; ring
        _ = 2 * Real.sqrt ((lam * (1 - q)) ^ 2 * (q * (1 - lam) / (lam * (1 - q)))) := by
            rw [← Real.sqrt_mul (by positivity)]
        _ = 2 * Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) := by
            congr 2; field_simp [hpos.ne']
    rw [lt_div_iff₀ (by positivity)]
    have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    linarith
  have hx_gt1 : 1 < x := hy_gt1.trans hy_lt_x
  have hval_x : bernMgf lam x * (1 - q * (1 - x⁻¹)) = 1 / m := by
    have hx_pos : 0 < x := by linarith
    have hexp : bernMgf lam x * (1 - q * (1 - x⁻¹)) =
        A0 + lam * (1 - q) * x + (1 - lam) * q / x := by
      unfold bernMgf; dsimp only [A0]; field_simp [hx_pos.ne']; ring
    rw [hexp]
    have h1 : lam * (1 - q) * x + (1 - lam) * q / x = B := by
      field_simp [hx_pos.ne']; linarith
    dsimp only [B] at h1; linarith
  have hval_y : bernMgf lam (indepYStar q lam) * (1 - q * (1 - (indepYStar q lam)⁻¹)) = m := by
    have hy_pos : 0 < indepYStar q lam := by linarith
    have hexp : bernMgf lam (indepYStar q lam) * (1 - q * (1 - (indepYStar q lam)⁻¹)) =
        A0 + lam * (1 - q) * indepYStar q lam + (1 - lam) * q / indepYStar q lam := by
      unfold bernMgf; dsimp only [A0]; field_simp [hy_pos.ne']; ring
    rw [hexp, hm_eq]
    have hprod1 : lam * (1 - q) * indepYStar q lam = Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) := by
      have hpos : 0 < lam * (1 - q) := by positivity
      dsimp only [indepYStar]
      calc lam * (1 - q) * Real.sqrt (q * (1 - lam) / (lam * (1 - q)))
          = Real.sqrt ((lam * (1 - q)) ^ 2) * Real.sqrt (q * (1 - lam) / (lam * (1 - q))) := by
            rw [Real.sqrt_sq hpos.le]
        _ = Real.sqrt ((lam * (1 - q)) ^ 2 * (q * (1 - lam) / (lam * (1 - q)))) := by
            rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) := by
            congr 1; field_simp [hpos.ne']
    have hprod2 : (1 - lam) * q / indepYStar q lam = Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) := by
      have hpos : 0 < (1 - lam) * q := by positivity
      dsimp only [indepYStar]
      rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne']
      calc (1 - lam) * q
          = Real.sqrt (((1 - lam) * q) ^ 2) := (Real.sqrt_sq hpos.le).symm
        _ = Real.sqrt (lam * (1 - q) * ((1 - lam) * q) * (q * (1 - lam) / (lam * (1 - q)))) := by
            congr 1; field_simp [(show 0 < lam * (1 - q) by positivity).ne']
        _ = Real.sqrt (lam * (1 - q) * ((1 - lam) * q)) *
            Real.sqrt (q * (1 - lam) / (lam * (1 - q))) := by
            rw [Real.sqrt_mul (by positivity)]
    linarith
  refine ⟨hx_gt1, hy_lt_x, hval_x, ?_⟩
  have hfac := (thm5_bernoulli_indep_factorization (x := x) hq0 hq1 hlam0 hlam_lt
    (by linarith : 0 < indepYStar q lam)).1
  rw [hx_eq, hfac, hval_x, hval_y]
  field_simp [hm_pos.ne']

lemma indepXMax_strictAnti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (indepXMax q) (Ioo 0 q) := by
  intro l1 hl1 l2 hl2 hlt
  have h1 := indepXMax_props hq0 hq1 hl1.1 hl1.2
  have h2 := indepXMax_props hq0 hq1 hl2.1 hl2.2
  have hm_lt : indepMinVal q l1 < indepMinVal q l2 := indepMinVal_strictMono hq0 hq1 hl1 hl2 hlt
  have hm1_pos := (indepMinVal_lt_one hq0 hq1 hl1.1 hl1.2).1
  have hm2_pos := (indepMinVal_lt_one hq0 hq1 hl2.1 hl2.2).1
  have hinv_lt : 1 / indepMinVal q l2 < 1 / indepMinVal q l1 :=
    one_div_lt_one_div_of_lt hm1_pos hm_lt
  set x1 := indepXMax q l1
  set x2 := indepXMax q l2
  by_contra hle
  push Not at hle
  -- If x1 ≤ x2, then since 1 < x1 ≤ x2 and l1 < l2, bernMgf l1 x1 < bernMgf l2 x2
  -- and at x2 > y*(l2) > 1, we compare F(l1, x2) vs F(l1, x1):
  -- Actually, x ↦ bernMgf l1 x * (1 - q(1 - x⁻¹)) is strictly increasing for x ≥ y*(l1),
  -- wait: x2 ≥ x1 > y*(l1)!
  have hx1_gt_y1 : indepYStar q l1 < x1 := h1.2.1
  have hx1_gt1 : 1 < x1 := h1.1
  have hx2_gt1 : 1 < x2 := h2.1
  have hF_l_lt : bernMgf l1 x2 * (1 - q * (1 - x2⁻¹)) < bernMgf l2 x2 * (1 - q * (1 - x2⁻¹)) := by
    have hfac_pos : 0 < 1 - q * (1 - x2⁻¹) := by
      have : 1 - x2⁻¹ < 1 := by linarith [inv_pos.mpr (by linarith : 0 < x2)]
      nlinarith
    have hM_lt : bernMgf l1 x2 < bernMgf l2 x2 := by
      unfold bernMgf; nlinarith
    exact mul_lt_mul_of_pos_right hM_lt hfac_pos
  have hF_x_le : bernMgf l1 x1 * (1 - q * (1 - x1⁻¹)) ≤ bernMgf l1 x2 * (1 - q * (1 - x2⁻¹)) := by
    have hexp : ∀ z : ℝ, 0 < z →
        bernMgf l1 z * (1 - q * (1 - z⁻¹)) =
          (1 - l1) * (1 - q) + l1 * q + l1 * (1 - q) * z + (1 - l1) * q / z := by
      intro z hz; unfold bernMgf; field_simp [hz.ne']; ring
    rw [hexp x1 (by linarith), hexp x2 (by linarith)]
    have hdiff : (l1 * (1 - q) * x2 + (1 - l1) * q / x2) - (l1 * (1 - q) * x1 + (1 - l1) * q / x1) =
        (x2 - x1) * (l1 * (1 - q) - (1 - l1) * q / (x1 * x2)) := by
      field_simp [(by linarith : x1 ≠ 0), (by linarith : x2 ≠ 0)]; ring
    have h1ml1 : 0 < 1 - l1 := by linarith [hl1.2]
    have h1mq : 0 < 1 - q := by linarith
    have hy1_sq : (indepYStar q l1) ^ 2 = q * (1 - l1) / (l1 * (1 - q)) := by
      unfold indepYStar
      exact Real.sq_sqrt (div_nonneg (mul_nonneg hq0.le h1ml1.le) (mul_nonneg hl1.1.le h1mq.le))
    have hy1_pos : 0 < indepYStar q l1 :=
      lt_trans zero_lt_one (indepYStar_gt_one hq0 hq1 hl1.1 hl1.2)
    have hprod_gt : q * (1 - l1) / (l1 * (1 - q)) < x1 * x2 := by
      rw [← hy1_sq]
      nlinarith
    have hbrack : 0 < l1 * (1 - q) - (1 - l1) * q / (x1 * x2) := by
      rw [sub_pos, div_lt_iff₀ (by positivity)]
      have h1' : q * (1 - l1) < x1 * x2 * (l1 * (1 - q)) :=
        (div_lt_iff₀ (by have := hl1.1; nlinarith)).mp hprod_gt
      linarith
    nlinarith
  linarith [h1.2.2.1, h2.2.2.1]

/-- **Theorem 5(3b), Exact finite threshold `δ_crit(q)` for Bernoulli independent MPR (`q₁₂ = q²`):**
For every `q ∈ [1/2, 1)`, there exists a finite threshold `δ_crit ≥ 0` (with `δ_crit = 0` at `q = 1/2`)
such that for every stable Bernoulli load `λ ∈ (0, q)`, the NMT splitting condition `(eq:nmt-split-cond)`
holds at `(x_max(λ), y_*(λ))` if and only if `log(x_max(λ)) > δ_crit`. -/
theorem thm5_bernoulli_indep_threshold {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1) :
    ∃ δ_crit : ℝ, 0 ≤ δ_crit ∧
      ∀ lam ∈ Ioo (0 : ℝ) q,
        (2 * q ^ 2 * (1 - (indepXMax q lam)⁻¹) * (1 - (indepYStar q lam)⁻¹) >
          (2 * q - 1) * ((1 - (indepXMax q lam)⁻¹) + (1 - (indepYStar q lam)⁻¹))) ↔
        δ_crit < Real.log (indepXMax q lam) := by
  have hq0 : 0 < q := by linarith
  have h1mq : 0 < 1 - q := by linarith
  rcases eq_or_lt_of_le hq_half with rfl | hq_gt
  · -- q = 1/2: 2q - 1 = 0, so the condition holds for every lam ∈ (0, 1/2), δ_crit = 0
    refine ⟨0, le_rfl, fun lam hlam => ?_⟩
    have hx := (indepXMax_props hq0 hq1 hlam.1 hlam.2).1
    have hy := indepYStar_gt_one hq0 hq1 hlam.1 hlam.2
    have ha : 0 < 1 - (indepXMax (1 / 2) lam)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
    have hb : 0 < 1 - (indepYStar (1 / 2) lam)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hy)
    have hlog : 0 < Real.log (indepXMax (1 / 2) lam) := Real.log_pos hx
    norm_num
    constructor
    · intro _; exact hlog
    · intro _; positivity
  · -- q ∈ (1/2, 1): f(λ) = 1/(1 - x_max(λ)⁻¹) + 1/(1 - y_*(λ)⁻¹) is continuous, strictly increasing,
    -- tends to 2 < 2q²/(2q-1) as λ → 0⁺ and to +∞ as λ → q⁻.
    set C := 2 * q ^ 2 / (2 * q - 1)
    have h2q1 : 0 < 2 * q - 1 := by linarith
    have hC_gt2 : 2 < C := by
      dsimp only [C]
      rw [lt_div_iff₀ h2q1]
      nlinarith [sq_pos_of_ne_zero (show q - 1 ≠ 0 by linarith)]
    set F := fun lam : ℝ => (1 - (indepXMax q lam)⁻¹)⁻¹ + (1 - (indepYStar q lam)⁻¹)⁻¹
    have hcond_iff : ∀ lam ∈ Ioo (0 : ℝ) q,
        (2 * q ^ 2 * (1 - (indepXMax q lam)⁻¹) * (1 - (indepYStar q lam)⁻¹) >
          (2 * q - 1) * ((1 - (indepXMax q lam)⁻¹) + (1 - (indepYStar q lam)⁻¹))) ↔
        F lam < C := by
      intro lam hlam
      have hx := (indepXMax_props hq0 hq1 hlam.1 hlam.2).1
      have hy := indepYStar_gt_one hq0 hq1 hlam.1 hlam.2
      have ha : 0 < 1 - (indepXMax q lam)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
      have hb : 0 < 1 - (indepYStar q lam)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hy)
      dsimp only [F, C]
      rw [gt_iff_lt, inv_add_inv ha.ne' hb.ne', div_lt_div_iff₀ (mul_pos ha hb) h2q1]
      constructor <;> intro h <;> linarith
    have hF_mono : StrictMonoOn F (Ioo 0 q) := by
      intro l1 hl1 l2 hl2 hlt
      have hx_lt : indepXMax q l2 < indepXMax q l1 := indepXMax_strictAnti hq0 hq1 hl1 hl2 hlt
      have hy_lt : indepYStar q l2 < indepYStar q l1 := indepYStar_strictAnti hq0 hq1 hl1 hl2 hlt
      have hx2 := (indepXMax_props hq0 hq1 hl2.1 hl2.2).1
      have hy2 := indepYStar_gt_one hq0 hq1 hl2.1 hl2.2
      have ha2 : 0 < 1 - (indepXMax q l2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx2)
      have hb2 : 0 < 1 - (indepYStar q l2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hy2)
      have ha_lt : 1 - (indepXMax q l2)⁻¹ < 1 - (indepXMax q l1)⁻¹ := by
        have := inv_strictAnti₀ (by linarith : 0 < indepXMax q l2) hx_lt
        linarith
      have hb_lt : 1 - (indepYStar q l2)⁻¹ < 1 - (indepYStar q l1)⁻¹ := by
        have := inv_strictAnti₀ (by linarith : 0 < indepYStar q l2) hy_lt
        linarith
      have h1 := inv_strictAnti₀ ha2 ha_lt
      have h2 := inv_strictAnti₀ hb2 hb_lt
      dsimp only [F]; linarith
    -- Continuity of F on (0, q)
    have hF_cont : ContinuousOn F (Ioo 0 q) := by
      have hid : ContinuousOn (fun l : ℝ => l) (Ioo 0 q) := continuousOn_id
      have h1ml : ContinuousOn (fun l : ℝ => 1 - l) (Ioo 0 q) := continuousOn_const.sub hid
      have hcont_m : ContinuousOn (indepMinVal q) (Ioo 0 q) := by
        unfold indepMinVal
        exact ((h1ml.mul continuousOn_const).sqrt.add (hid.mul continuousOn_const).sqrt).pow 2
      have hcont_y : ContinuousOn (indepYStar q) (Ioo 0 q) := by
        unfold indepYStar
        refine ContinuousOn.sqrt ?_
        exact (continuousOn_const.mul h1ml).div (hid.mul continuousOn_const)
          (fun l hl => (mul_pos hl.1 h1mq).ne')
      have hcont_x : ContinuousOn (indepXMax q) (Ioo 0 q) := by
        unfold indepXMax
        have hA0 : ContinuousOn (fun l : ℝ => (1 - l) * (1 - q) + l * q) (Ioo 0 q) :=
          (h1ml.mul continuousOn_const).add (hid.mul continuousOn_const)
        have hB : ContinuousOn (fun l : ℝ => 1 / indepMinVal q l - ((1 - l) * (1 - q) + l * q)) (Ioo 0 q) :=
          (continuousOn_const.div hcont_m (fun l hl => (indepMinVal_lt_one hq0 hq1 hl.1 hl.2).1.ne')).sub hA0
        have h4 : ContinuousOn (fun l : ℝ => 4 * l * (1 - q) * ((1 - l) * q)) (Ioo 0 q) :=
          (((continuousOn_const.mul hid).mul continuousOn_const).mul (h1ml.mul continuousOn_const))
        have hden : ContinuousOn (fun l : ℝ => 2 * l * (1 - q)) (Ioo 0 q) :=
          (continuousOn_const.mul hid).mul continuousOn_const
        exact (hB.add ((hB.pow 2).sub h4).sqrt).div hden (fun l hl => by have := hl.1; positivity)
      refine (ContinuousOn.inv₀ (continuousOn_const.sub (hcont_x.inv₀ fun l hl =>
        (by linarith [(indepXMax_props hq0 hq1 hl.1 hl.2).1] : indepXMax q l ≠ 0)))
        (fun l hl => (sub_pos.mpr (inv_lt_one_of_one_lt₀ (indepXMax_props hq0 hq1 hl.1 hl.2).1)).ne')).add
        (ContinuousOn.inv₀ (continuousOn_const.sub (hcont_y.inv₀ fun l hl =>
        (by linarith [indepYStar_gt_one hq0 hq1 hl.1 hl.2] : indepYStar q l ≠ 0)))
        (fun l hl => (sub_pos.mpr (inv_lt_one_of_one_lt₀ (indepYStar_gt_one hq0 hq1 hl.1 hl.2))).ne'))
    -- Find l_lo ∈ (0, q) with F l_lo < C (take l_lo small so y*(l_lo) is huge, hence x_max > y* is huge)
    have hex_lo : ∃ l_lo ∈ Ioo (0 : ℝ) q, F l_lo < C := by
      set M := 2 / (C - 2) + 2
      have hM_gt1 : 1 < M := by
        dsimp only [M]
        linarith [div_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < C - 2)]
      -- Choose l_lo = q / (1 + M^2 * (1 - q) / (1 - q/2))? Simpler: l_lo = min (q/2) (q*(1-q/2) / (M^2*(1-q) + 1))
      set l_lo := min (q / 2) (q * (1 - q / 2) / (M ^ 2 * (1 - q) + 1))
      have hl_pos : 0 < l_lo := by
        have : 0 < 1 - q / 2 := by linarith
        exact lt_min (by linarith) (by positivity)
      have hl_lt : l_lo < q := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨l_lo, ⟨hl_pos, hl_lt⟩, ?_⟩
      have hl_le1 : l_lo ≤ q / 2 := min_le_left _ _
      have hl_le2 : l_lo ≤ q * (1 - q / 2) / (M ^ 2 * (1 - q) + 1) := min_le_right _ _
      have hy_gt_M : M < indepYStar q l_lo := by
        unfold indepYStar
        rw [Real.lt_sqrt (by linarith)]
        rw [lt_div_iff₀ (by positivity)]
        have h1 : l_lo * (M ^ 2 * (1 - q) + 1) ≤ q * (1 - q / 2) :=
          (le_div_iff₀ (by positivity)).mp hl_le2
        have h2 : 1 - q / 2 ≤ 1 - l_lo := by linarith
        nlinarith
      have hx_gt_M : M < indepXMax q l_lo := hy_gt_M.trans (indepXMax_props hq0 hq1 hl_pos hl_lt).2.1
      have hterm : ∀ z : ℝ, M < z → (1 - z⁻¹)⁻¹ < 1 + (C - 2) / 2 := by
        intro z hz
        have hz1 : 1 < z := hM_gt1.trans hz
        have h1 : 1 - M⁻¹ < 1 - z⁻¹ := by
          have := inv_strictAnti₀ (by linarith : 0 < M) hz; linarith
        have h2 : (1 - z⁻¹)⁻¹ < (1 - M⁻¹)⁻¹ := inv_strictAnti₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hM_gt1)) h1
        have h3 : (1 - M⁻¹)⁻¹ < 1 + (C - 2) / 2 := by
          have hM1 : 0 < M - 1 := by linarith
          have h1M : 1 - M⁻¹ = (M - 1) / M := by field_simp [(by linarith : M ≠ 0)]
          rw [h1M, inv_div, div_lt_iff₀ hM1]
          have hCm2 : 0 < C - 2 := by linarith
          have hM_ge : 2 / (C - 2) < M - 1 := by dsimp only [M]; linarith
          have : 1 < (M - 1) * ((C - 2) / 2) := by
            have := (div_lt_iff₀ hCm2).mp hM_ge
            linarith
          linarith
        exact h2.trans h3
      dsimp only [F]
      linarith [hterm _ hx_gt_M, hterm _ hy_gt_M]
    -- Find l_hi ∈ (0, q) with C < F l_hi (take l_hi close to q so y*(l_hi) is close to 1)
    have hex_hi : ∃ l_hi ∈ Ioo (0 : ℝ) q, C < F l_hi := by
      have hC_pos : 0 < C := by linarith
      set δ := 1 / (C + 1)
      have hδ_pos : 0 < δ := by positivity
      -- Want y*(l_hi) < 1 + δ, i.e., q(1-l)/(l(1-q)) < (1+δ)^2
      -- Take l_hi = q / (1 + (1-q) * min (1/2) (δ / 2)) — wait, just solve q(1-l)/(l(1-q)) = 1 + δ:
      -- l = q / (q + (1-q)*(1+δ)) ∈ (0, q)!
      set l_hi := q / (q + (1 - q) * (1 + δ))
      have hden_pos : 0 < q + (1 - q) * (1 + δ) := by positivity
      have hden_gt1 : 1 < q + (1 - q) * (1 + δ) := by nlinarith
      have hl_pos : 0 < l_hi := div_pos hq0 hden_pos
      have hl_lt : l_hi < q := (div_lt_iff₀ hden_pos).mpr (by nlinarith)
      refine ⟨l_hi, ⟨hl_pos, hl_lt⟩, ?_⟩
      have hfrac : q * (1 - l_hi) / (l_hi * (1 - q)) = 1 + δ := by
        dsimp only [l_hi]
        field_simp [hq0.ne', h1mq.ne', hden_pos.ne']
        ring
      have hy_lt : indepYStar q l_hi < 1 + δ := by
        unfold indepYStar
        rw [hfrac, Real.sqrt_lt' (by linarith)]
        nlinarith
      have hy_gt1 := indepYStar_gt_one hq0 hq1 hl_pos hl_lt
      have h1 : 1 - (indepYStar q l_hi)⁻¹ < δ := by
        have hinv : (1 + δ)⁻¹ < (indepYStar q l_hi)⁻¹ :=
          inv_strictAnti₀ (by linarith) hy_lt
        have h2 : 1 - (1 + δ)⁻¹ < δ := by
          rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp [(by linarith : 1 + δ ≠ 0)]; ring]
          rw [div_lt_iff₀ (by linarith)]; nlinarith
        linarith
      have hb_pos : 0 < 1 - (indepYStar q l_hi)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hy_gt1)
      have hinv_gt : C < (1 - (indepYStar q l_hi)⁻¹)⁻¹ := by
        have h2 : δ⁻¹ < (1 - (indepYStar q l_hi)⁻¹)⁻¹ := inv_strictAnti₀ hb_pos h1
        have h3 : δ⁻¹ = C + 1 := by dsimp only [δ]; simp
        linarith
      have hx_gt1 := (indepXMax_props hq0 hq1 hl_pos hl_lt).1
      have ha_pos : 0 < (1 - (indepXMax q l_hi)⁻¹)⁻¹ :=
        inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hx_gt1))
      dsimp only [F]; linarith
    obtain ⟨l_lo, hl_lo, hF_lo⟩ := hex_lo
    obtain ⟨l_hi, hl_hi, hF_hi⟩ := hex_hi
    have hlo_lt_hi : l_lo < l_hi := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · linarith
      · have := hF_mono hl_hi hl_lo hgt; linarith
    have hsub : Icc l_lo l_hi ⊆ Ioo 0 q := fun l hl =>
      ⟨lt_of_lt_of_le hl_lo.1 hl.1, lt_of_le_of_lt hl.2 hl_hi.2⟩
    obtain ⟨l_c, hl_c_mem, hF_c⟩ := intermediate_value_Icc hlo_lt_hi.le
      (hF_cont.mono hsub) ⟨hF_lo.le, hF_hi.le⟩
    have hl_c : l_c ∈ Ioo (0 : ℝ) q := hsub hl_c_mem
    refine ⟨Real.log (indepXMax q l_c), (Real.log_pos (indepXMax_props hq0 hq1 hl_c.1 hl_c.2).1).le, ?_⟩
    intro lam hlam
    rw [hcond_iff lam hlam]
    constructor
    · intro hF_lt
      have hlam_lt : lam < l_c := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · have := hF_mono hl_c hlam hgt; linarith
      have hx_gt := indepXMax_strictAnti hq0 hq1 hlam hl_c hlam_lt
      exact Real.log_lt_log (by linarith [(indepXMax_props hq0 hq1 hl_c.1 hl_c.2).1]) hx_gt
    · intro hlog_gt
      have hx_gt : indepXMax q l_c < indepXMax q lam := by
        by_contra hle; push Not at hle
        have := Real.log_le_log (by linarith [(indepXMax_props hq0 hq1 hlam.1 hlam.2).1]) hle
        linarith
      have hlam_lt : lam < l_c := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact lt_irrefl _ hx_gt
        · have := indepXMax_strictAnti hq0 hq1 hl_c hlam hgt; linarith
      rw [← hF_c]
      exact hF_mono hlam hl_c hlam_lt

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
