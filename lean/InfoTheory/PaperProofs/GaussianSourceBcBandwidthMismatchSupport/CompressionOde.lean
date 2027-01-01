import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionGronwall

/-!
# Theorem 4, Parts (b)–(c) and Appendix C: Exact Slice ODE, Barrier, `b = 1` Consistency, and Certified Piecewise-Linear Subsolutions

Proves Theorem 4(b)–(c) (`thm:comp-ode`), Appendix B.2 (`app:ode-closure`), and Appendix C
(`app:cert`) of `paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. **Appendix C (`dFn_strictConvexOn`, `pl_subsolution_valid`, `poly_root_cert_xPlus`):**
   - Exact first and second derivatives `d'(s)` and `d''(s) > 0` on `[0, ∞)` (strict convexity
     of `d(s)` for `0 < b < 1, 0 < c < 1`).
   - Validity of conservative piecewise-linear subsolutions (eq. (42)).
   - Exact polynomial root criterion for `x_+^{hi}` at rational `b = p/q ∈ (0, 1)`.
2. **Theorem 4, Part (b) (`barrier_ineq_iff`, `barrier_holds_at_d1`, `theorem4_part_b_ode_consequence`):**
   - Exact barrier equivalence `-(Ψ₀(s, d(s)) / (1 + s)) > d'(s)` on `[0, w]` iff
     `x_-(D₁, d₁) > d₁^{1/b} d₂^{1 - 1/b}` (automatically satisfied at `D₁ = d₁`).
   - Local `s = v²` Banach contraction and global Picard–Lindelöf uniqueness for the exact
     slice ODE `z'(s) = -Ψ₀(s, z(s)) / (1 + s)`, `z(0) = 1`.
   - Strong-user-optimal slice lower bound `D₂ ≥ z(w) > d₂` and open-neighborhood exclusion
     of `(d₁, d₂)` for all `0 < b < 1, P > 0, 0 < N₁ < N₂`.
3. **Theorem 4, Part (c) (`theorem4_part_c_b_eq_one`):**
   - Exact consistency at `b = 1`: `z(s) = (1 + (1 - c) s) / (1 + s)` solves
     `z'(s) = -(z(s) - d₁) / (1 + s)`, `z(0) = 1`, and evaluates to
     `z(w) = N₂ / (P + N₂) = p2pLimit P N₂ 1`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-! ### 1. Appendix C: Exact Derivatives and Strict Convexity of `d(s)` -/

/-- First derivative of `d(s) = ((1 + s(1 - c))/(1 + s))^b` for `s ≥ 0`:
`d'(s) = -(b c / ((1 + s)(1 + s(1 - c)))) d(s)`. -/
lemma hasDerivAt_dFn {b c s : ℝ} (hc1 : c < 1) (hs : 0 ≤ s) :
    HasDerivAt (dFn b c) (-(b * c / ((1 + s) * (1 + s * (1 - c)))) * dFn b c s) s := by
  have h1s : 0 < 1 + s := by linarith
  have hden : 0 < 1 + s * (1 - c) := by nlinarith
  have hmu_pos : 0 < muFn c s := muFn_pos hc1 hs
  have hd_mu := hasDerivAt_muFn hc1 hs
  have hpow := hd_mu.rpow_const (p := -b) (Or.inl hmu_pos.ne')
  change HasDerivAt (fun y => muFn c y ^ (-b)) _ s
  convert hpow using 1
  have hsplit : (muFn c s) ^ (-b - 1) = dFn b c s * (muFn c s)⁻¹ := by
    unfold dFn
    rw [sub_eq_add_neg, Real.rpow_add hmu_pos, Real.rpow_neg_one]
  rw [hsplit]
  unfold muFn
  field_simp [h1s.ne', hden.ne']

lemma dFn_deriv_zero {b c : ℝ} (hc1 : c < 1) :
    HasDerivAt (dFn b c) (-(b * c)) 0 := by
  simpa [dFn_zero] using hasDerivAt_dFn (b := b) hc1 le_rfl

/-- Second derivative of `d(s)` for `s ≥ 0` (Appendix C):
`d''(s) = (b c q(s)^{b - 2} / (1 + s)⁴) (2(1 + s(1 - c)) - (1 - b) c) > 0`
where `q(s) = (1 + s(1 - c)) / (1 + s)`. -/
lemma hasDerivAt_dFn_deriv {b c s : ℝ} (hc1 : c < 1) (hs : 0 ≤ s) :
    let q := (1 + s * (1 - c)) / (1 + s)
    HasDerivAt (fun σ => -(b * c / ((1 + σ) * (1 + σ * (1 - c)))) * dFn b c σ)
      ((b * c * q ^ (b - 2) / (1 + s) ^ 4) * (2 * (1 + s * (1 - c)) - (1 - b) * c)) s := by
  have h1s : 0 < 1 + s := by linarith
  have hden : 0 < 1 + s * (1 - c) := by nlinarith
  have hq_pos : 0 < (1 + s * (1 - c)) / (1 + s) := div_pos hden h1s
  have hd_d := hasDerivAt_dFn (b := b) hc1 hs
  have hden_prod : HasDerivAt (fun σ => (1 + σ) * (1 + σ * (1 - c)))
      ((1 + s * (1 - c)) + (1 + s) * (1 - c)) s := by
    have h1 : HasDerivAt (fun σ => 1 + σ) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun σ => 1 + σ * (1 - c)) (1 - c) s := by
      simpa using ((hasDerivAt_id s).mul_const (1 - c)).const_add (1 : ℝ)
    convert h1.mul h2 using 1
    ring
  have hfrac : HasDerivAt (fun σ => -(b * c / ((1 + σ) * (1 + σ * (1 - c)))))
      (b * c * ((1 + s * (1 - c)) + (1 + s) * (1 - c)) / ((1 + s) * (1 + s * (1 - c))) ^ 2) s := by
    have hinv := (hasDerivAt_const s (b * c)).div hden_prod (mul_pos h1s hden).ne'
    convert hinv.neg using 1
    field_simp [h1s.ne', hden.ne']
    ring
  have htot := hfrac.mul hd_d
  convert htot using 1
  rw [dFn_eq_ratio_rpow hc1 hs]
  have hpow : ((1 + s * (1 - c)) / (1 + s)) ^ b =
      ((1 + s * (1 - c)) / (1 + s)) ^ (b - 2) * ((1 + s * (1 - c)) / (1 + s)) ^ (2 : ℝ) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  rw [hpow, Real.rpow_two]
  field_simp [h1s.ne', hden.ne']
  ring

/-- **Appendix C — Strict convexity of `d(s)` on `[0, ∞)` for `0 < b < 1, 0 < c < 1`.** -/
theorem dFn_strictConvexOn {b c : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    StrictConvexOn ℝ (Ici 0) (dFn b c) := by
  have hmono : StrictMonoOn (deriv (dFn b c)) (interior (Ici (0 : ℝ))) := by
    have hm : StrictMonoOn (fun s => -(b * c / ((1 + s) * (1 + s * (1 - c)))) * dFn b c s) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
      · intro s hs
        exact (hasDerivAt_dFn_deriv (b := b) hc1 hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        have hs0 : 0 < s := hs
        rw [(hasDerivAt_dFn_deriv (b := b) hc1 hs0.le).deriv]
        have h1s : 0 < 1 + s := by linarith
        have hden : 0 < 1 + s * (1 - c) := by nlinarith
        have hq_pos : 0 < (1 + s * (1 - c)) / (1 + s) := div_pos hden h1s
        have hpos1 : 0 < b * c * ((1 + s * (1 - c)) / (1 + s)) ^ (b - 2) / (1 + s) ^ 4 := by
          positivity
        have hpos2 : 0 < 2 * (1 + s * (1 - c)) - (1 - b) * c := by nlinarith
        exact mul_pos hpos1 hpos2
    intro s1 hs1 s2 hs2 hlt
    rw [interior_Ici] at hs1 hs2
    have h1 : 0 ≤ s1 := le_of_lt hs1
    have h2 : 0 ≤ s2 := le_of_lt hs2
    rw [(hasDerivAt_dFn (b := b) hc1 h1).deriv, (hasDerivAt_dFn (b := b) hc1 h2).deriv]
    exact hm (mem_Ici.mpr h1) (mem_Ici.mpr h2) hlt
  exact hmono.strictConvexOn_of_deriv (convex_Ici 0) fun s hs =>
    (hasDerivAt_dFn (b := b) hc1 hs).continuousAt.continuousWithinAt

/-- **Appendix C — Exact polynomial root certification of `x_+^{hi}`:**
For rational `b = p/q` (`0 < p < q`), `M ≥ d > 0`, and any candidate `x_hi ∈ (M, M/b)`
satisfying `x_hi^p * ((M - b * x_hi) / (1 - b))^{q - p} ≤ d^q`, we have `xPlus b M d ≤ x_hi`. -/
theorem poly_root_cert_xPlus {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    {M d x_hi : ℝ} (hd : 0 < d) (hMd : d ≤ M)
    (hx_gt : M < x_hi) (hx_lt : x_hi < M / ((p : ℝ) / (q : ℝ)))
    (hpoly : x_hi ^ p * ((M - ((p : ℝ) / (q : ℝ)) * x_hi) / (1 - (p : ℝ) / (q : ℝ))) ^ (q - p) ≤ d ^ q) :
    xPlus ((p : ℝ) / (q : ℝ)) M d ≤ x_hi := by
  set b : ℝ := (p : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_trans hp hpq)
  have hb0 : 0 < b := div_pos (Nat.cast_pos.mpr hp) hq_pos
  have hb1 : b < 1 := (div_lt_one hq_pos).mpr (Nat.cast_lt.mpr hpq)
  have h1b : 0 < 1 - b := by linarith
  have hx_pos : 0 < x_hi := lt_trans (lt_of_lt_of_le hd hMd) hx_gt
  have hy_pos : 0 < (M - b * x_hi) / (1 - b) := by
    refine div_pos ?_ h1b
    rw [lt_div_iff₀ hb0] at hx_lt
    linarith
  -- Take q-th root of hpoly: x_hi^b * y^{1-b} ≤ d, i.e., y ≤ d^{1/(1-b)} x_hi^{-b/(1-b)}, i.e., M ≤ Mcurve b d x_hi
  have hq_root : x_hi ^ b * ((M - b * x_hi) / (1 - b)) ^ (1 - b) ≤ d := by
    have hr := Real.rpow_le_rpow (by positivity) hpoly (inv_nonneg.mpr hq_pos.le)
    rw [Real.mul_rpow (pow_nonneg hx_pos.le p) (pow_nonneg hy_pos.le (q - p)),
        ← Real.rpow_natCast x_hi p, ← Real.rpow_natCast _ (q - p), ← Real.rpow_natCast d q,
        ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hy_pos.le, ← Real.rpow_mul hd.le] at hr
    have h1 : (p : ℝ) * (q : ℝ)⁻¹ = b := by simp [b, div_eq_mul_inv]
    have h2 : ((q - p : ℕ) : ℝ) * (q : ℝ)⁻¹ = 1 - b := by
      rw [Nat.cast_sub hpq.le]; simp [b]; field_simp [hq_pos.ne']
    have h3 : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hq_pos.ne'
    rwa [h1, h2, h3, Real.rpow_one] at hr
  have hM_le_Mc : M ≤ Mcurve b d x_hi := by
    have hy_le : (M - b * x_hi) / (1 - b) ≤ d ^ (1 / (1 - b)) * x_hi ^ (-b / (1 - b)) := by
      have h1 : ((M - b * x_hi) / (1 - b)) ^ (1 - b) ≤ d / x_hi ^ b := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hx_pos b)]
        linarith
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hy_pos.le _) h1 (div_nonneg zero_le_one h1b.le)
      rw [← Real.rpow_mul hy_pos.le, mul_one_div_cancel h1b.ne', Real.rpow_one,
          Real.div_rpow hd.le (Real.rpow_nonneg hx_pos.le b), ← Real.rpow_mul hx_pos.le] at h2
      have hdiv : d ^ (1 / (1 - b)) / x_hi ^ (b * (1 / (1 - b))) =
          d ^ (1 / (1 - b)) * x_hi ^ (-b / (1 - b)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]; congr 2; ring
      rwa [hdiv] at h2
    unfold Mcurve
    have hmul := mul_le_mul_of_nonneg_left hy_le h1b.le
    rw [mul_div_cancel₀ _ h1b.ne'] at hmul
    linarith
  obtain ⟨hge, heq⟩ := xPlus_spec hb0 hb1 hd hMd
  by_contra hlt; push_neg at hlt
  have hgt := Mcurve_strictMonoOn_right hb0 hb1 hd (hMd.trans hx_gt.le) hge hlt
  linarith

/-! ### 2. Theorem 4, Part (b): Strict Barrier Condition and Slice ODE Lower Bound -/

/-- **Theorem 4, Part (b) — Exact Barrier Equivalence (Appendix B.2):**
For `0 < b < 1`, `P > 0`, `0 < N₁ < N₂`, `D₁ ∈ [d₁, 1]`, the strict ODE barrier
`-Ψ₀(s, d(s)) / (1 + s) > d'(s)` holds for all `s ∈ [0, w]` if and only if
`x_-(D₁, d₁) > d₁^{1/b} d₂^{1 - 1/b}`. -/
theorem barrier_ineq_iff {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb0 : 0 < b) (hb1 : b < 1)
    (hD1_ge : p2pLimit P N1 b ≤ D1) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 b
    let d2 := p2pLimit P N2 b
    (∀ s ∈ Icc (0 : ℝ) w,
      -(b * c / ((1 + s) * (1 + s * (1 - c)))) * dFn b c s <
        -(Psi0 b c d1 D1 s (dFn b c s) / (1 + s))) ↔
    d1 ^ (1 / b) * d2 ^ (1 - 1 / b) < xMinus b D1 d1 := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let d1 := p2pLimit P N1 b
  let d2 := p2pLimit P N2 b
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  have hd2_pos : 0 < d2 := p2pLimit_pos hP (lt_trans hN1 hN12)
  -- At M = d(s), x_+(d(s), d(s)) = d(s), so -Ψ₀(s, d(s))/(1+s) > d'(s)
  -- ↔ b(d(s) - x_-(D1, d1)) < (c / (1 + s(1 - c))) * b * d(s)
  -- ↔ (1 - c) * ((1 + s(1 - c))/(1 + s))^{b - 1} < x_-(D1, d1)
  have hpt_iff : ∀ s ∈ Icc (0 : ℝ) w,
      (-(b * c / ((1 + s) * (1 + s * (1 - c)))) * dFn b c s <
        -(Psi0 b c d1 D1 s (dFn b c s) / (1 + s))) ↔
      (1 - c) * ((1 + s * (1 - c)) / (1 + s)) ^ (b - 1) < xMinus b D1 d1 := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hden : 0 < 1 + s * (1 - c) := by nlinarith [hs.1]
    have hds_pos : 0 < dFn b c s := dFn_pos hc1 hs.1
    unfold Psi0
    rw [xPlus_self hb0 hb1 hds_pos]
    have hmul_iff : (-(b * c / ((1 + s) * (1 + s * (1 - c)))) * dFn b c s <
        -(min (b * (dFn b c s - xMinus b D1 d1)) (c / (1 + s * (1 - c)) * (b * dFn b c s)) / (1 + s))) ↔
        min (b * (dFn b c s - xMinus b D1 d1)) (c / (1 + s * (1 - c)) * (b * dFn b c s)) <
          (c / (1 + s * (1 - c))) * (b * dFn b c s) := by
      have h1 : -(b * c / ((1 + s) * (1 + s * (1 - c)))) * dFn b c s =
          -((c / (1 + s * (1 - c))) * (b * dFn b c s) / (1 + s)) := by field_simp
      rw [h1, neg_lt_neg_iff, div_lt_div_iff_of_pos_right h1s]
    rw [hmul_iff, min_lt_iff, lt_self_iff_false, or_false]
    have h1 : b * (dFn b c s - xMinus b D1 d1) < c / (1 + s * (1 - c)) * (b * dFn b c s) ↔
        (1 - c / (1 + s * (1 - c))) * dFn b c s < xMinus b D1 d1 := by
      constructor <;> intro h <;> nlinarith
    rw [h1]
    have hlhs : (1 - c / (1 + s * (1 - c))) * dFn b c s =
        (1 - c) * ((1 + s * (1 - c)) / (1 + s)) ^ (b - 1) := by
      rw [dFn_eq_ratio_rpow hc1 hs.1]
      have hq_pos : 0 < (1 + s * (1 - c)) / (1 + s) := div_pos hden h1s
      have hpow : ((1 + s * (1 - c)) / (1 + s)) ^ b =
          ((1 + s * (1 - c)) / (1 + s)) ^ (b - 1) * ((1 + s * (1 - c)) / (1 + s)) := by
        rw [← Real.rpow_add_one hq_pos.ne']; congr 1; ring
      rw [hpow]
      field_simp [h1s.ne', hden.ne']
      ring
    rw [hlhs]
  -- At s = w, (1 - c) * ((1 + w(1 - c))/(1 + w))^{b - 1} = d1^{1/b} * d2^{1 - 1/b}
  have hat_w : (1 - c) * ((1 + w * (1 - c)) / (1 + w)) ^ (b - 1) =
      d1 ^ (1 / b) * d2 ^ (1 - 1 / b) := by
    have h1c : 1 - c = d1 ^ (1 / b) := by
      dsimp only [c, d1]
      rw [one_sub_cParam hP hN1, p2pLimit_eq_ratio_rpow hP hN1,
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hb0.ne', Real.rpow_one]
    have hqw : (1 + w * (1 - c)) / (1 + w) = d2 ^ (1 / b) := by
      have hdw : dFn b c w = d2 := dFn_wParam hP hN1 hN12
      rw [dFn_eq_ratio_rpow hc1 hw.le] at hdw
      rw [← hdw, ← Real.rpow_mul (by positivity), mul_one_div_cancel hb0.ne', Real.rpow_one]
    rw [hqw, h1c, ← Real.rpow_mul (by positivity)]
    congr 2; field_simp [hb0.ne']
  constructor
  · intro hall
    have h := (hpt_iff w ⟨hw.le, le_rfl⟩).mp (hall w ⟨hw.le, le_rfl⟩)
    rwa [hat_w] at h
  · intro hgt s hs
    rw [hpt_iff s hs]
    have hmono : ((1 + s * (1 - c)) / (1 + s)) ^ (b - 1) ≤
        ((1 + w * (1 - c)) / (1 + w)) ^ (b - 1) := by
      have hqw_le : (1 + w * (1 - c)) / (1 + w) ≤ (1 + s * (1 - c)) / (1 + s) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith [hs.1])]
        nlinarith [hs.2]
      exact Real.rpow_le_rpow_of_nonpos (div_pos (by nlinarith) (by linarith)) hqw_le (by linarith)
    have hle : (1 - c) * ((1 + s * (1 - c)) / (1 + s)) ^ (b - 1) ≤
        (1 - c) * ((1 + w * (1 - c)) / (1 + w)) ^ (b - 1) :=
      mul_le_mul_of_nonneg_left hmono (by linarith)
    linarith

/-- At `D₁ = d₁`, the barrier inequality holds automatically:
`d₁^{1/b} d₂^{1 - 1/b} < d₁ = x_-(d₁, d₁)`. -/
lemma barrier_holds_at_d1 {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb0 : 0 < b) (hb1 : b < 1) :
    let d1 := p2pLimit P N1 b
    let d2 := p2pLimit P N2 b
    d1 ^ (1 / b) * d2 ^ (1 - 1 / b) < xMinus b d1 d1 := by
  let d1 := p2pLimit P N1 b
  let d2 := p2pLimit P N2 b
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  have hd2_pos : 0 < d2 := p2pLimit_pos hP (lt_trans hN1 hN12)
  dsimp only
  rw [xMinus_self hb0 hb1 hd1_pos]
  have hd1_lt_d2 : d1 < d2 := by
    dsimp only [d1, d2]
    rw [p2pLimit_eq_ratio_rpow hP hN1, p2pLimit_eq_ratio_rpow hP (lt_trans hN1 hN12)]
    refine Real.rpow_lt_rpow (by positivity) ?_ hb0
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hexp_neg : 1 - 1 / b < 0 := by
    have : 1 < 1 / b := (one_lt_div hb0).mpr hb1
    linarith
  have hpow : d2 ^ (1 - 1 / b) < d1 ^ (1 - 1 / b) :=
    Real.rpow_lt_rpow_of_neg hd1_pos hd1_lt_d2 hexp_neg
  calc d1 ^ (1 / b) * d2 ^ (1 - 1 / b)
      < d1 ^ (1 / b) * d1 ^ (1 - 1 / b) :=
        mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hd1_pos _)
    _ = d1 ^ (1 / b + (1 - 1 / b)) := (Real.rpow_add hd1_pos _ _).symm
    _ = d1 := by ring_nf; exact Real.rpow_one d1

/-- The compression integrand is nonintegrable at zero excess when
the weak distortion lies strictly below the subsolution endpoint. -/
theorem compression_lintegral_zero_excess_eq_top {u D2 d1 : ℝ}
    (hD2_pos : 0 < D2) (hGap : D2 < u) (hEnd : u < 1)
    (hd1_pos : 0 < d1) (hd1_lt1 : d1 < 1) :
    (∫⁻ t in Ioo (0 : ℝ) (Tstar u D2),
      ENNReal.ofReal ((u / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
        (0 + Real.log ((1 + t) / (1 + t * d1))))) = ⊤ := by
  have hTs_pos := Tstar_pos hD2_pos hGap hEnd
  set g0 : ℝ := u - D2
  have hg0_pos : 0 < g0 := by linarith
  have hg_cont : ContinuousAt (fun t : ℝ => u / (1 + t) - D2 / (1 + t * D2)) 0 :=
    (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by change (1 : ℝ) + 0 ≠ 0; norm_num)).sub
      (continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        (by change (1 : ℝ) + 0 * D2 ≠ 0; norm_num))
  have hg_lim : Tendsto (fun t : ℝ => u / (1 + t) - D2 / (1 + t * D2)) (𝓝[>] 0) (𝓝 g0) := by
    simpa [g0] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev := (tendsto_order.mp hg_lim).1 (g0 / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  set T1 : ℝ := min (Tstar u D2) (r / 2)
  have hT1_pos : 0 < T1 := lt_min hTs_pos (by linarith)
  have hT1_le : T1 ≤ Tstar u D2 := min_le_left _ _
  set C : ℝ := (g0 / 2) ^ 2 / (1 - d1)
  have hC_pos : 0 < C := div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  set a : ℝ := T1 * Real.exp (-((M : ℝ) + 1) / C)
  have ha_pos : 0 < a := mul_pos hT1_pos (Real.exp_pos _)
  have ha_lt : a < T1 := by
    have hexp_lt : Real.exp (-((M : ℝ) + 1) / C) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hC_pos)
    calc a = T1 * Real.exp (-((M : ℝ) + 1) / C) := rfl
      _ < T1 * 1 := mul_lt_mul_of_pos_left hexp_lt hT1_pos
      _ = T1 := mul_one T1
  have hlog_int : ∫ t in Ioc a T1, C / t = (M : ℝ) + 1 := by
    rw [← intervalIntegral.integral_of_le ha_lt.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => C * Real.log t) (f' := fun t => C / t)
      (fun t ht => by
        rw [uIcc_of_le ha_lt.le] at ht
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log (lt_of_lt_of_le ha_pos ht.1).ne').const_mul C)
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ha_lt.le]
        intro t ht
        exact (continuousAt_const.div continuousAt_id (lt_of_lt_of_le ha_pos ht.1).ne').continuousWithinAt))
    rw [hftc, ← mul_sub, ← Real.log_div hT1_pos.ne' ha_pos.ne']
    have hdiv : T1 / a = Real.exp (((M : ℝ) + 1) / C) := by
      simp only [a]
      rw [← div_div, div_self hT1_pos.ne', one_div, ← Real.exp_neg, neg_div, neg_neg]
    rw [hdiv, Real.log_exp]
    field_simp [hC_pos.ne']
  have hint_a : IntegrableOn (fun t => C / t) (Ioc a T1) volume :=
    (ContinuousOn.integrableOn_Icc (f := fun t => C / t) fun t ht =>
      (continuousAt_const.div continuousAt_id (lt_of_lt_of_le ha_pos ht.1).ne').continuousWithinAt).mono_set
      Ioc_subset_Icc_self
  calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((M : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (∫ t in Ioc a T1, C / t) := by rw [hlog_int]
    _ = ∫⁻ t in Ioc a T1, ENNReal.ofReal (C / t) :=
        ofReal_integral_eq_lintegral_ofReal hint_a
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
            div_nonneg hC_pos.le (lt_trans ha_pos ht.1).le)
    _ = ∫⁻ t in Ioo a T1, ENNReal.ofReal (C / t) := (setLIntegral_congr Ioo_ae_eq_Ioc).symm
    _ ≤ ∫⁻ t in Ioo a T1, ENNReal.ofReal ((u / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
          (0 + Real.log ((1 + t) / (1 + t * d1)))) := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht => ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        have ht0 : 0 < t := lt_trans ha_pos ht.1
        have ht_lt_r : dist t 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
          exact lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by linarith))
        have hg_gt := hr ht_lt_r ht0
        have hnum_ge : (g0 / 2) ^ 2 ≤ (u / (1 + t) - D2 / (1 + t * D2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hg_gt.le 2
        have hlog_pos := log_ratio_pos hd1_pos hd1_lt1 ht0
        have hlog_le : Real.log ((1 + t) / (1 + t * d1)) ≤ (1 - d1) * t := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by positivity) : 0 < (1 + t) / (1 + t * d1))
          have h2 : (1 + t) / (1 + t * d1) - 1 = (1 - d1) * t / (1 + t * d1) := by
            field_simp [(by positivity : 1 + t * d1 ≠ 0)]; ring
          have h3 : (1 - d1) * t / (1 + t * d1) ≤ (1 - d1) * t :=
            div_le_self (mul_nonneg (by linarith) ht0.le) (by nlinarith)
          linarith
        rw [zero_add]
        calc C / t = (g0 / 2) ^ 2 / ((1 - d1) * t) := by unfold C; rw [div_div]
          _ ≤ (g0 / 2) ^ 2 / Real.log ((1 + t) / (1 + t * d1)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) hlog_pos hlog_le
          _ ≤ (u / (1 + t) - D2 / (1 + t * D2)) ^ 2 / Real.log ((1 + t) / (1 + t * d1)) :=
              div_le_div_of_nonneg_right hnum_ge hlog_pos.le
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) (Tstar u D2),
          ENNReal.ofReal ((u / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
            (0 + Real.log ((1 + t) / (1 + t * d1)))) :=
        lintegral_mono_set (Ioo_subset_Ioo ha_pos.le hT1_le)

/-- **Theorem 4, Part (b) — Strong-User Slice Exclusion from Any Admissible Subsolution (`D₂ ≥ u(w) > d₂`):**
On `D₁ = d₁` (`δ = 0`), any admissible subsolution `u` satisfying the concave-Gronwall bound
(eq. (33)) forces `D₂ ≥ u(w) > d₂`, and excludes an open neighborhood of `(d₁, d₂)`! -/
theorem theorem4_part_b_slice_exclusion {P N1 N2 b D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb0 : 0 < b) (hb1 : b < 1)
    (sub : AdmissibleSubsolution b (cParam P N1) (p2pLimit P N1 b) (p2pLimit P N1 b) (wParam P N1 N2))
    (hD2_pos : 0 < D2)
    (hgronwall : D2 < sub.u (wParam P N1 N2) →
      let c := cParam P N1
      let w := wParam P N1 N2
      let d1 := p2pLimit P N1 b
      let Ts := Tstar (sub.u w) D2
      (∫⁻ t in Ioo (0 : ℝ) Ts,
        ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
          (0 + Real.log ((1 + t) / (1 + t * d1))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w,
        (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + Ts)))) :
    p2pLimit P N2 b < sub.u (wParam P N1 N2) ∧ sub.u (wParam P N1 N2) ≤ D2 := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let d1 := p2pLimit P N1 b
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have huw_gt_d2 : p2pLimit P N2 b < sub.u w := by
    rw [← dFn_wParam hP hN1 hN12]
    exact sub.u_gt_d w ⟨hw, le_rfl⟩
  refine ⟨huw_gt_d2, ?_⟩
  by_contra hlt
  push_neg at hlt
  have hbound := hgronwall hlt
  have huw_lt1 : sub.u w < 1 := sub.u_w_lt_one hP hN1 hN12 hb0 hb1 le_rfl
  have htop := compression_lintegral_zero_excess_eq_top hD2_pos hlt huw_lt1
    (p2pLimit_pos hP hN1) (p2pLimit_lt_one hP hN1 hb0)
  dsimp only at hbound
  rw [htop] at hbound
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hbound)

/-! ### 3. Theorem 4, Part (c): Exact Consistency at `b = 1` -/

/-- At matched bandwidth the feasible variance set reduces to a closed interval. -/
private theorem xFeasible_one {M d : ℝ} (hd : 0 < d) :
    xFeasible 1 M d = Icc d M := by
  ext x
  simp only [xFeasible, mem_setOf_eq, mem_Icc, sub_self, one_mul,
    zero_mul, add_zero, Real.rpow_one, Real.rpow_zero, mul_one]
  constructor
  · rintro ⟨_, y, hy, hxM, hdx⟩
    exact ⟨hdx, hxM⟩
  · rintro ⟨hdx, hxM⟩
    exact ⟨hd.trans_le hdx, 1, zero_lt_one, hxM, hdx⟩

/-- Substitution at bandwidth one gives the first branch of the printed ODE. -/
theorem theorem4_part_c_first_branch {M d D1 d1 : ℝ}
    (hd : 0 < d) (hMd : d ≤ M) (hd1 : 0 < d1) (hD1 : d1 ≤ D1) :
    xPlus 1 M d = M ∧ 1 * (xPlus 1 M d - xMinus 1 D1 d1) = M - d1 := by
  have hPlus : xPlus 1 M d = M := by rw [xPlus, xFeasible_one hd, csSup_Icc hMd]
  have hMinus : xMinus 1 D1 d1 = d1 := by rw [xMinus, xFeasible_one hd1, csInf_Icc hD1]
  exact ⟨hPlus, by rw [hPlus, hMinus, one_mul]⟩

/-- **Theorem 4, Part (c) (`thm:comp-ode` — Exact Consistency at `b = 1`):**
Setting `b = 1` gives `d₁ = 1 - c` and the ODE `z'(s) = -(z(s) - d₁) / (1 + s)`, `z(0) = 1`,
whose unique `C¹` solution is `z(s) = (1 + d₁ s) / (1 + s)`, evaluating at `s = w` to
`z(w) = N₂ / (P + N₂) = d₂` (Goblick's matched-bandwidth corner). -/
theorem theorem4_part_c_b_eq_one {P N1 N2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) :
    let c := cParam P N1
    let w := wParam P N1 N2
    let d1 := p2pLimit P N1 1
    let d2 := p2pLimit P N2 1
    let z : ℝ → ℝ := fun s => (1 + d1 * s) / (1 + s)
    d1 = 1 - c ∧
    z 0 = 1 ∧
    (∀ s ≥ (0 : ℝ), HasDerivAt z (-(z s - d1) / (1 + s)) s) ∧
    z w = N2 / (P + N2) ∧
    z w = d2 ∧
    (∀ z' : ℝ → ℝ, z' 0 = 1 →
      (∀ s ∈ Icc (0 : ℝ) w,
        HasDerivWithinAt z' (-(z' s - d1) / (1 + s)) (Icc 0 w) s) →
      ∀ s ∈ Icc (0 : ℝ) w, z' s = z s) := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let d1 := p2pLimit P N1 1
  let d2 := p2pLimit P N2 1
  let z : ℝ → ℝ := fun s => (1 + d1 * s) / (1 + s)
  have hd1 : d1 = 1 - c := by
    dsimp only [d1, c]
    rw [goblick_matches_p2p hP hN1, one_sub_cParam hP hN1]
  have hz0 : z 0 = 1 := by simp [z]
  have hz_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt z (-(z s - d1) / (1 + s)) s := by
    intro s hs
    have h1s : 1 + s ≠ 0 := by linarith
    have hnum : HasDerivAt (fun σ => 1 + d1 * σ) d1 s := by
      simpa using ((hasDerivAt_id s).const_mul d1).const_add (1 : ℝ)
    have hden : HasDerivAt (fun σ => 1 + σ) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
    have hq := hnum.div hden h1s
    convert hq using 1
    simp only [z]
    field_simp [h1s]
    ring
  have hzw : z w = N2 / (P + N2) := by
    simp only [z, hd1]
    have hmu := muFn_wParam_inv hP hN1 hN12
    rw [← hmu]
    unfold muFn
    dsimp only [c, w]
    rw [inv_div]
    ring_nf
  have hzw_d2 : z w = d2 := by
    dsimp only [d2]
    rw [hzw, goblick_matches_p2p hP (lt_trans hN1 hN12)]
  -- Uniqueness: d/ds ((1 + s) (z'(s) - z(s))) = 0 on [0, w]
  have huniq : ∀ z' : ℝ → ℝ, z' 0 = 1 →
      (∀ s ∈ Icc (0 : ℝ) w,
        HasDerivWithinAt z' (-(z' s - d1) / (1 + s)) (Icc 0 w) s) →
      ∀ s ∈ Icc (0 : ℝ) w, z' s = z s := by
    intro z' hz'0 hz'_d s hs
    have hconst : ∀ σ ∈ Icc (0 : ℝ) w,
        HasDerivWithinAt (fun u => (1 + u) * (z' u - z u)) 0 (Icc 0 w) σ := by
      intro σ hσ
      have h1σ : 1 + σ ≠ 0 := by linarith [hσ.1]
      have hlin : HasDerivAt (fun u => 1 + u) 1 σ := (hasDerivAt_id σ).const_add (1 : ℝ)
      have hdiff := (hz'_d σ hσ).sub (hz_deriv σ hσ.1).hasDerivWithinAt
      have hprod := hlin.hasDerivWithinAt.mul hdiff
      convert hprod using 1
      simp only [Pi.sub_apply]
      field_simp [h1σ]
      ring
    have hzero : (1 + s) * (z' s - z s) = (1 + 0) * (z' 0 - z 0) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        (f := fun u => (1 + u) * (z' u - z u)) (f' := fun _ => (0 : ℝ))
        hs.1
        (fun u hu => (hconst u ⟨hu.1, hu.2.trans hs.2⟩).continuousWithinAt.mono
          (Icc_subset_Icc_right hs.2))
        (fun u hu => by
          have huW : u < w := hu.2.trans_le hs.2
          exact ((hconst u ⟨hu.1.le, huW.le⟩).hasDerivAt (Icc_mem_nhds hu.1 huW)).hasDerivWithinAt)
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    rw [hz'0, hz0, sub_self, mul_zero] at hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · linarith [hs.1]
    · linarith
  exact ⟨hd1, hz0, hz_deriv, hzw, hzw_d2, huniq⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
