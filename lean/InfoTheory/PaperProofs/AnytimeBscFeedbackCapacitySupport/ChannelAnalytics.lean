import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.Defs
import InfoTheory.PaperProofs.AnytimeCutGallagerTilt

/-!
# Channel Analytics, Root Ordering (Lemma 2), and Sharp Gallager-Tilt Dominance (Theorem 2(b))

This module establishes:
1. Exact hyperbolic/Gallager identities bridging `Defs.lean` to
   `BscFeedbackExactReliabilitySupport.Analytics`.
2. `D_bsc q / 2 < F3_bsc q` (the strict feedback separation in Theorem 1(ii)).
3. **Lemma 2** (`lem_root_order`): `B(ρ, s) > A(s)` for `ρ ∈ (0, 1)`, and
   `θ < D`, `λ₂(θ) < s`, `s + λ₂(θ) < 1` for `θ ∈ (0, E(ρ, s))`.
4. **Theorem 2(b)** (`thm_streaming_cut_b`): Strict Gallager-tilt dominance
   `A(ρ/(1+ρ)) < B(ρ, ρ/(1+ρ)) = 2^(-E₀(ρ))` for `q ∈ (0, 1/2)` and `ρ ∈ (0, 3]`,
   equality iff `q = 1/2`, and high-noise sharpness `lim_{q ↑ 1/2} ρ_x(q) = 3`.
5. Universal bounds `ρ*(q) > max(8, L/2 - 1)` and `R_tan(q) < R₃(q) < R_crit(q)`.
-/

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport

open Real
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Basic Channel Constant Identities -/

lemma L_bsc_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < L_bsc q := by
  unfold L_bsc
  exact Real.log_pos ((one_lt_div hq0).mpr (by linarith))

lemma ell_bsc_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < ell_bsc q := by
  unfold ell_bsc log2
  exact div_pos (L_bsc_pos hq0 hq1) log2_pos_denom

lemma L_bsc_eq_two_kappa (q : ℝ) : L_bsc q = 2 * kappa q := by
  unfold L_bsc kappa; ring

lemma ell_bsc_eq (q : ℝ) : ell_bsc q = L_bsc q / Real.log 2 := rfl

lemma kappa_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < kappa q := by
  have h := L_bsc_pos hq0 hq1
  rw [L_bsc_eq_two_kappa] at h
  linarith

lemma C_bsc_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < C_bsc q :=
  bscCapacity_pos hq0 hq1

lemma C_bsc_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : C_bsc q < 1 :=
  bscCapacity_lt_one hq0 hq1

lemma C1_bsc_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < C1_bsc q := by
  unfold C1_bsc
  exact mul_pos (by linarith) (ell_bsc_pos hq0 hq1)

lemma V_bsc_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < V_bsc q := by
  unfold V_bsc
  have hp : 0 < 1 - q := by linarith
  have hL : 0 < L_bsc q := L_bsc_pos hq0 hq1
  exact div_pos (mul_pos (mul_pos hp hq0) (sq_pos_of_pos hL)) log2_pos_denom

lemma exp_kappa {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Real.exp (kappa q) = Real.sqrt ((1 - q) / q) := by
  unfold kappa
  rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos (by linarith) hq0), Real.sqrt_eq_rpow]

lemma two_sqrt_pq_mul_cosh_kappa {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    2 * Real.sqrt ((1 - q) * q) * Real.cosh (kappa q) = 1 := by
  have hp : 0 < 1 - q := by linarith
  have h1 : Real.cosh (kappa q) =
      (Real.exp (kappa q) + (Real.exp (kappa q))⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  rw [h1, exp_kappa hq0 hq1]
  have hsq1 : Real.sqrt ((1 - q) * q) * Real.sqrt ((1 - q) / q) = 1 - q := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (1 - q) * q * ((1 - q) / q) = (1 - q) ^ 2 := by field_simp [hq0.ne']
    rw [this, Real.sqrt_sq hp.le]
  have hsq2 : Real.sqrt ((1 - q) * q) * (Real.sqrt ((1 - q) / q))⁻¹ = q := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have : (1 - q) * q * ((1 - q) / q)⁻¹ = q ^ 2 := by field_simp [hp.ne', hq0.ne']
    rw [this, Real.sqrt_sq hq0.le]
  calc 2 * Real.sqrt ((1 - q) * q) * ((Real.sqrt ((1 - q) / q) + (Real.sqrt ((1 - q) / q))⁻¹) / 2)
      = Real.sqrt ((1 - q) * q) * Real.sqrt ((1 - q) / q) +
        Real.sqrt ((1 - q) * q) * (Real.sqrt ((1 - q) / q))⁻¹ := by ring
    _ = (1 - q) + q := by rw [hsq1, hsq2]
    _ = 1 := by ring

lemma D_bsc_eq_logCosh {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    D_bsc q = logCosh (kappa q) / Real.log 2 := by
  have hprod := two_sqrt_pq_mul_cosh_kappa hq0 hq1
  have hch : 0 < Real.cosh (kappa q) := Real.cosh_pos _
  have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh (kappa q))⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod
  unfold D_bsc logCosh log2
  rw [h2sq, Real.log_inv, neg_div, neg_neg]

lemma D_bsc_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < D_bsc q := by
  rw [D_bsc_eq_logCosh hq0 (by linarith)]
  unfold logCosh
  exact div_pos (Real.log_pos (Real.one_lt_cosh.mpr (kappa_pos hq0 hq1).ne')) log2_pos_denom

lemma pq_rpow_pair {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hab : a + b = 1) :
    (1 - q) ^ a * q ^ b + q ^ a * (1 - q) ^ b =
      2 * Real.sqrt ((1 - q) * q) * Real.cosh ((a - b) * kappa q) := by
  have hp : 0 < 1 - q := by linarith
  have hpq : 0 < (1 - q) * q := mul_pos hp hq0
  have ha : a = 1 / 2 + (a - b) / 2 := by linarith
  have hb : b = 1 / 2 - (a - b) / 2 := by linarith
  have h1 : (1 - q) ^ a * q ^ b =
      Real.sqrt ((1 - q) * q) * Real.exp ((a - b) * kappa q) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hp.le hq0.le]
    unfold kappa
    have hexp : Real.exp ((a - b) * (1 / 2 * Real.log ((1 - q) / q))) =
        ((1 - q) / q) ^ ((a - b) / 2) := by
      rw [Real.rpow_def_of_pos (div_pos hp hq0)]
      congr 1; ring
    rw [hexp, Real.div_rpow hp.le hq0.le]
    have hdiv : (1 - q) ^ ((1 : ℝ) / 2) * q ^ ((1 : ℝ) / 2) *
        ((1 - q) ^ ((a - b) / 2) / q ^ ((a - b) / 2)) =
        ((1 - q) ^ ((1 : ℝ) / 2) * (1 - q) ^ ((a - b) / 2)) *
        (q ^ ((1 : ℝ) / 2) / q ^ ((a - b) / 2)) := by ring
    rw [hdiv, ← Real.rpow_add hp, ← Real.rpow_sub hq0, ← ha, ← hb]
  have h2 : q ^ a * (1 - q) ^ b =
      Real.sqrt ((1 - q) * q) * Real.exp (-((a - b) * kappa q)) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hp.le hq0.le]
    unfold kappa
    have hexp : Real.exp (-((a - b) * (1 / 2 * Real.log ((1 - q) / q)))) =
        ((1 - q) / q) ^ (-((a - b) / 2)) := by
      rw [Real.rpow_def_of_pos (div_pos hp hq0)]
      congr 1; ring
    rw [hexp, Real.div_rpow hp.le hq0.le]
    have hdiv : (1 - q) ^ ((1 : ℝ) / 2) * q ^ ((1 : ℝ) / 2) *
        ((1 - q) ^ (-((a - b) / 2)) / q ^ (-((a - b) / 2))) =
        (q ^ ((1 : ℝ) / 2) / q ^ (-((a - b) / 2))) *
        ((1 - q) ^ ((1 : ℝ) / 2) * (1 - q) ^ (-((a - b) / 2))) := by ring
    rw [hdiv, ← Real.rpow_sub hq0, ← Real.rpow_add hp]
    have h1' : (1 : ℝ) / 2 - -((a - b) / 2) = a := by linarith
    have h2' : (1 : ℝ) / 2 + -((a - b) / 2) = b := by linarith
    rw [h1', h2']
  rw [h1, h2, Real.cosh_eq]
  ring

lemma A_cut_eq_cosh {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (s : ℝ) :
    A_cut q s = 2 * Real.sqrt ((1 - q) * q) * Real.cosh ((s - 1 / 2) * L_bsc q) := by
  unfold A_cut
  rw [pq_rpow_pair hq0 hq1 (by ring : (1 - s) + s = 1), L_bsc_eq_two_kappa]
  have harg : (1 - s - s) * kappa q = -((s - 1 / 2) * (2 * kappa q)) := by ring
  rw [harg, Real.cosh_neg]

lemma A_cut_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (s : ℝ) : 0 < A_cut q s := by
  rw [A_cut_eq_cosh hq0 hq1 s]
  have hp : 0 < 1 - q := by linarith
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hp hq0))) (Real.cosh_pos _)

lemma A_cut_symm (q s : ℝ) : A_cut q (1 - s) = A_cut q s := by
  unfold A_cut
  have h : 1 - (1 - s) = s := by ring
  rw [h]; ring

lemma strictMonoOn_cosh_Ici : StrictMonoOn Real.cosh (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact Real.continuous_cosh.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [(Real.hasDerivAt_cosh x).deriv]
    exact Real.sinh_pos_iff.mpr hx

lemma A_cut_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : A_cut q 0 = 1 := by
  unfold A_cut
  simp

lemma A_cut_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : A_cut q 1 = 1 := by
  rw [← A_cut_symm]; simpa using A_cut_zero hq0 hq1

lemma A_cut_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : A_cut q (1 / 2) = (2 : ℝ) ^ (-D_bsc q) := by
  rw [A_cut_eq_cosh hq0 hq1 (1 / 2)]
  have hsub : (1 / 2 : ℝ) - 1 / 2 = 0 := by ring
  rw [hsub, zero_mul, Real.cosh_zero, mul_one]
  unfold D_bsc
  have hpos : 0 < 2 * Real.sqrt ((1 - q) * q) := by
    have hp : 0 < 1 - q := by linarith
    positivity
  rw [neg_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold log2
  rw [mul_div_cancel₀ _ (ne_of_gt log2_pos_denom), Real.exp_log hpos]

lemma A_cut_third {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    A_cut q (1 / 3) = (2 : ℝ) ^ (-F3_bsc q) := by
  unfold A_cut F3_bsc zeroRateExp
  have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [h1, neg_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpos : 0 < q ^ ((1 : ℝ) / 3) * (1 - q) ^ ((2 : ℝ) / 3) +
      q ^ ((2 : ℝ) / 3) * (1 - q) ^ ((1 : ℝ) / 3) := by
    have hp : 0 < 1 - q := by linarith
    positivity
  unfold log2
  rw [mul_div_cancel₀ _ (ne_of_gt log2_pos_denom), Real.exp_log hpos]
  ring

lemma A_cut_two_thirds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    A_cut q (2 / 3) = (2 : ℝ) ^ (-F3_bsc q) := by
  have h : (2 : ℝ) / 3 = 1 - 1 / 3 := by norm_num
  rw [h, A_cut_symm, A_cut_third hq0 hq1]

lemma F3_bsc_eq_logCosh {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    F3_bsc q = (logCosh (kappa q) - logCosh (kappa q / 3)) / Real.log 2 := by
  have h1 := A_cut_third hq0 hq1
  rw [A_cut_eq_cosh hq0 hq1 (1 / 3), L_bsc_eq_two_kappa] at h1
  have harg : ((1 : ℝ) / 3 - 1 / 2) * (2 * kappa q) = -(kappa q / 3) := by ring
  rw [harg, Real.cosh_neg] at h1
  have hprod := two_sqrt_pq_mul_cosh_kappa hq0 hq1
  have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh (kappa q))⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod
  rw [h2sq] at h1
  have hlog := congr_arg log2 h1
  rw [log2_two_rpow, log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne',
    log2_inv] at hlog
  unfold log2 at hlog
  unfold logCosh
  rw [sub_div]
  linarith

lemma F3_bsc_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < F3_bsc q := by
  rw [F3_bsc_eq_logCosh hq0 (by linarith)]
  apply div_pos _ log2_pos_denom
  unfold logCosh
  apply sub_pos.mpr
  apply Real.log_lt_log (Real.cosh_pos _)
  have hk := kappa_pos hq0 hq1
  exact strictMonoOn_cosh_Ici (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr hk.le) (by linarith)

lemma F3_bsc_lt_D_bsc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : F3_bsc q < D_bsc q := by
  rw [F3_bsc_eq_logCosh hq0 (by linarith), D_bsc_eq_logCosh hq0 (by linarith)]
  apply div_lt_div_of_pos_right _ log2_pos_denom
  have hk := kappa_pos hq0 hq1
  have hlc : 0 < logCosh (kappa q / 3) := by
    unfold logCosh
    exact Real.log_pos (Real.one_lt_cosh.mpr (by linarith))
  linarith

/-- Strict feedback separation at zero rate: `D(q) / 2 < F₃(q)` for all `q ∈ (0, 1/2)`. -/
theorem D_half_lt_F3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    D_bsc q / 2 < F3_bsc q := by
  rw [D_bsc_eq_logCosh hq0 (by linarith), F3_bsc_eq_logCosh hq0 (by linarith)]
  rw [div_div, mul_comm (Real.log 2) 2, ← div_div]
  have hlog2 := log2_pos_denom
  rw [div_lt_div_iff_of_pos_right hlog2]
  -- Need: logCosh(κ)/2 < logCosh(κ) - logCosh(κ/3) ↔ 2 * logCosh(κ/3) < logCosh(κ)
  -- ↔ cosh(κ/3)^2 < cosh(κ)
  have hk := kappa_pos hq0 hq1
  set u := Real.cosh (kappa q / 3)
  have hu : 1 < u := Real.one_lt_cosh.mpr (by linarith)
  have htriple : Real.cosh (kappa q) = 4 * u ^ 3 - 3 * u := by
    have h3 : kappa q = (kappa q / 3) + (kappa q / 3 + kappa q / 3) := by ring
    rw [h3, Real.cosh_add, Real.cosh_add, Real.sinh_add]
    have hsq : Real.sinh (kappa q / 3) ^ 2 = u ^ 2 - 1 := by
      have := Real.cosh_sq_sub_sinh_sq (kappa q / 3)
      linarith
    nlinarith [hsq]
  have hcosh_lt : u ^ 2 < Real.cosh (kappa q) := by
    rw [htriple]
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 4 * u + 3 by linarith)]
  have hlog : Real.log (u ^ 2) < Real.log (Real.cosh (kappa q)) :=
    Real.log_lt_log (by positivity) hcosh_lt
  rw [Real.log_pow] at hlog
  unfold logCosh
  push_cast at hlog
  linarith

/-! ### 2. Gallager Function `E₀` and Bridge to `B_func` -/

lemma sum_rpow_eq_cosh {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - q) ^ t + q ^ t =
      2 * ((1 - q) * q) ^ (t / 2) * Real.cosh (t * kappa q) := by
  have hp : 0 < 1 - q := by linarith
  have h1 : (1 - q) ^ t = ((1 - q) * q) ^ (t / 2) * Real.exp (t * kappa q) := by
    rw [Real.mul_rpow hp.le hq0.le]
    unfold kappa
    have hexp : Real.exp (t * (1 / 2 * Real.log ((1 - q) / q))) = ((1 - q) / q) ^ (t / 2) := by
      rw [Real.rpow_def_of_pos (div_pos hp hq0)]; congr 1; ring
    rw [hexp, Real.div_rpow hp.le hq0.le]
    have hqne : q ^ (t / 2) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    have hmul : (1 - q) ^ (t / 2) * q ^ (t / 2) * ((1 - q) ^ (t / 2) / q ^ (t / 2)) =
        (1 - q) ^ (t / 2) * (1 - q) ^ (t / 2) := by field_simp [hqne]
    rw [hmul, ← Real.rpow_add hp, add_halves]
  have h2 : q ^ t = ((1 - q) * q) ^ (t / 2) * Real.exp (-(t * kappa q)) := by
    rw [Real.mul_rpow hp.le hq0.le]
    unfold kappa
    have hexp : Real.exp (-(t * (1 / 2 * Real.log ((1 - q) / q)))) = ((1 - q) / q) ^ (-(t / 2)) := by
      rw [Real.rpow_def_of_pos (div_pos hp hq0)]; congr 1; ring
    rw [hexp, Real.div_rpow hp.le hq0.le, Real.rpow_neg hp.le, Real.rpow_neg hq0.le]
    have hpne : (1 - q) ^ (t / 2) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hmul : (1 - q) ^ (t / 2) * q ^ (t / 2) * (((1 - q) ^ (t / 2))⁻¹ / (q ^ (t / 2))⁻¹) =
        q ^ (t / 2) * q ^ (t / 2) := by field_simp [hpne]
    rw [hmul, ← Real.rpow_add hq0, add_halves]
  rw [h1, h2, Real.cosh_eq]; ring

lemma E0_bsc_eq_B_func {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ρ : ℝ} (hρ : -1 < ρ) :
    E0_bsc q ρ = B_func q (1 + ρ) := by
  have hp : 0 < 1 - q := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  have hsum := sum_rpow_eq_cosh hq0 hq1 (t := 1 / (1 + ρ))
  have hprod := two_sqrt_pq_mul_cosh_kappa hq0 hq1
  have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh (kappa q))⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod
  have hpq_rpow : ((1 - q) * q) ^ (1 / (1 + ρ) / 2) =
      (Real.sqrt ((1 - q) * q)) ^ (1 / (1 + ρ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hterm : (1 - q) ^ (1 / (1 + ρ)) + q ^ (1 / (1 + ρ)) =
      2 ^ (ρ / (1 + ρ)) * (Real.cosh (kappa q)) ^ (-(1 / (1 + ρ))) *
        Real.cosh (kappa q / (1 + ρ)) := by
    rw [hsum, hpq_rpow]
    have hsq : Real.sqrt ((1 - q) * q) = (2 * Real.cosh (kappa q))⁻¹ := by
      have : Real.sqrt ((1 - q) * q) * (2 * Real.cosh (kappa q)) = 1 := by linarith
      exact eq_inv_of_mul_eq_one_left this
    rw [hsq, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) (Real.cosh_pos _).le,
      mul_inv, ← Real.rpow_neg (Real.cosh_pos _).le]
    have h2pow : (2 : ℝ) * ((2 : ℝ) ^ (1 / (1 + ρ)))⁻¹ = (2 : ℝ) ^ (ρ / (1 + ρ)) := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      calc (2 : ℝ) * (2 : ℝ) ^ (-(1 / (1 + ρ)))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / (1 + ρ))) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + -(1 / (1 + ρ))) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ = (2 : ℝ) ^ (ρ / (1 + ρ)) := by congr 1; field_simp [h1ρ.ne']; ring
    have harg : 1 / (1 + ρ) * kappa q = kappa q / (1 + ρ) := by ring
    rw [harg]
    calc 2 * (((2 : ℝ) ^ (1 / (1 + ρ)))⁻¹ * (Real.cosh (kappa q)) ^ (-(1 / (1 + ρ)))) *
          Real.cosh (kappa q / (1 + ρ))
        = (2 * ((2 : ℝ) ^ (1 / (1 + ρ)))⁻¹) * (Real.cosh (kappa q)) ^ (-(1 / (1 + ρ))) *
          Real.cosh (kappa q / (1 + ρ)) := by ring
      _ = 2 ^ (ρ / (1 + ρ)) * (Real.cosh (kappa q)) ^ (-(1 / (1 + ρ))) *
          Real.cosh (kappa q / (1 + ρ)) := by rw [h2pow]
  unfold E0_bsc B_func logCosh
  rw [hterm]
  have h1 : (2 : ℝ) ^ (ρ / (1 + ρ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h2 : (Real.cosh (kappa q)) ^ (-(1 / (1 + ρ))) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne'
  have h3 : Real.cosh (kappa q / (1 + ρ)) ≠ 0 := (Real.cosh_pos _).ne'
  rw [log2_mul (mul_ne_zero h1 h2) h3, log2_mul h1 h2,
    log2_two_rpow, log2_rpow (Real.cosh_pos _)]
  unfold log2
  field_simp [h1ρ.ne', (ne_of_gt log2_pos_denom)]
  ring

lemma deltaRho_eq_zParam {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ρ : ℝ} (hρ : -1 < ρ) :
    deltaRho q ρ = zParam q (1 + ρ) := by
  have hp : 0 < 1 - q := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  unfold deltaRho zParam
  have hexp : Real.exp (2 * kappa q / (1 + ρ)) = ((1 - q) / q) ^ (1 / (1 + ρ)) := by
    unfold kappa
    rw [Real.rpow_def_of_pos (div_pos hp hq0)]
    congr 1; ring
  rw [hexp, Real.div_rpow hp.le hq0.le]
  have hqne : q ^ (1 / (1 + ρ)) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
  have hsum : (1 - q) ^ (1 / (1 + ρ)) + q ^ (1 / (1 + ρ)) ≠ 0 := by positivity
  field_simp [hqne, hsum]
  ring

lemma E0_deriv_eq_RParam {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ρ : ℝ} (hρ : -1 < ρ) :
    E0_deriv q ρ = RParam q (1 + ρ) := by
  unfold E0_deriv RParam
  rw [deltaRho_eq_zParam hq0 hq1 hρ]

lemma hasDerivAt_E0_bsc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ρ : ℝ} (hρ : -1 < ρ) :
    HasDerivAt (E0_bsc q) (E0_deriv q ρ) ρ := by
  have hB := hasDerivAt_B_func hq0 hq1 (show 0 < 1 + ρ by linarith)
  have hcomp : HasDerivAt (fun x => B_func q (1 + x)) (RParam q (1 + ρ)) ρ := by
    have h := hB.comp ρ ((hasDerivAt_id' ρ).const_add 1)
    simpa [Function.comp_def] using h
  rw [E0_deriv_eq_RParam hq0 (by linarith) hρ]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hρ] with x hx
  exact E0_bsc_eq_B_func hq0 (by linarith) hx

lemma E0_bsc_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : E0_bsc q 0 = 0 := by
  rw [E0_bsc_eq_B_func hq0 hq1 (by norm_num), add_zero, B_func_one]

lemma E0_bsc_strictMono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictMonoOn (E0_bsc q) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith),
      E0_bsc_eq_B_func hq0 (by linarith) (by linarith)]
  exact strictMonoOn_B_func hq0 hq1 (Set.mem_Ici.mpr (by linarith))
    (Set.mem_Ici.mpr (by linarith)) (by linarith)

lemma E0_bsc_lt_D_bsc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    E0_bsc q ρ < D_bsc q := by
  rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith), D_bsc_eq_logCosh hq0 (by linarith)]
  unfold B_func
  apply div_lt_div_of_pos_right _ log2_pos_denom
  have h1ρ : 0 < 1 + ρ := by linarith
  have hlc : 0 < logCosh (kappa q / (1 + ρ)) := by
    unfold logCosh
    exact Real.log_pos (Real.one_lt_cosh.mpr (div_pos (kappa_pos hq0 hq1) h1ρ).ne')
  nlinarith

lemma B_cut_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    0 < B_cut q ρ s := by
  have hp : 0 < 1 - q := by linarith
  unfold B_cut
  positivity

lemma B_cut_gallager_tilt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    B_cut q ρ (ρ / (1 + ρ)) = (2 : ℝ) ^ (-E0_bsc q ρ) := by
  have hp : 0 < 1 - q := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  have h1s : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by field_simp [h1ρ.ne']; ring
  have hsρ : (ρ / (1 + ρ)) / ρ = 1 / (1 + ρ) := by field_simp [hρ.ne', h1ρ.ne']
  unfold B_cut E0_bsc
  rw [h1s, hsρ]
  set S := (1 - q) ^ (1 / (1 + ρ)) + q ^ (1 / (1 + ρ))
  have hS : 0 < S := by positivity
  rw [Real.div_rpow hS.le (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc,
    ← Real.rpow_one_add' hS.le (by linarith : 1 + ρ ≠ 0)]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hS, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.exp_sub]
  congr 1
  unfold log2
  field_simp [(ne_of_gt log2_pos_denom)]
  ring

lemma B_cut_eq_cosh {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    B_cut q ρ s = 2 * Real.sqrt ((1 - q) * q) *
      Real.cosh ((1 - s) * L_bsc q / 2) * (Real.cosh (s * L_bsc q / (2 * ρ))) ^ ρ := by
  have hp : 0 < 1 - q := by linarith
  have hpq : 0 < (1 - q) * q := mul_pos hp hq0
  unfold B_cut
  rw [sum_rpow_eq_cosh hq0 hq1 (t := 1 - s), sum_rpow_eq_cosh hq0 hq1 (t := s / ρ)]
  have hdiv2 : 2 * ((1 - q) * q) ^ (s / ρ / 2) * Real.cosh (s / ρ * kappa q) / 2 =
      ((1 - q) * q) ^ (s / ρ / 2) * Real.cosh (s / ρ * kappa q) := by ring
  rw [hdiv2, Real.mul_rpow (by positivity) (Real.cosh_pos _).le,
    ← Real.rpow_mul hpq.le]
  have hexp : ((1 - q) * q) ^ ((1 - s) / 2) * ((1 - q) * q) ^ (s / ρ / 2 * ρ) =
      Real.sqrt ((1 - q) * q) := by
    rw [← Real.rpow_add hpq, Real.sqrt_eq_rpow]
    congr 1; field_simp [hρ.ne']; ring
  rw [L_bsc_eq_two_kappa]
  have h1 : (1 - s) * kappa q = (1 - s) * (2 * kappa q) / 2 := by ring
  have h2 : s / ρ * kappa q = s * (2 * kappa q) / (2 * ρ) := by field_simp [hρ.ne']
  rw [h1, h2]
  calc 2 * ((1 - q) * q) ^ ((1 - s) / 2) * Real.cosh ((1 - s) * (2 * kappa q) / 2) *
        (((1 - q) * q) ^ (s / ρ / 2 * ρ) * Real.cosh (s * (2 * kappa q) / (2 * ρ)) ^ ρ)
      = 2 * (((1 - q) * q) ^ ((1 - s) / 2) * ((1 - q) * q) ^ (s / ρ / 2 * ρ)) *
        Real.cosh ((1 - s) * (2 * kappa q) / 2) *
        Real.cosh (s * (2 * kappa q) / (2 * ρ)) ^ ρ := by ring
    _ = 2 * Real.sqrt ((1 - q) * q) * Real.cosh ((1 - s) * (2 * kappa q) / 2) *
        Real.cosh (s * (2 * kappa q) / (2 * ρ)) ^ ρ := by rw [hexp]

/-! ### 3. `λ₂(θ)` Characterization and Lemma 2 (`lem:root-order`) -/

lemma A_cut_strictAntiOn_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    StrictAntiOn (A_cut q) (Set.Icc 0 (1 / 2)) := by
  intro s₁ hs₁ s₂ hs₂ h12
  rw [A_cut_eq_cosh hq0 (by linarith) s₁, A_cut_eq_cosh hq0 (by linarith) s₂]
  have hpos : 0 < 2 * Real.sqrt ((1 - q) * q) := by
    have hp : 0 < 1 - q := by linarith
    positivity
  apply mul_lt_mul_of_pos_left _ hpos
  have hL := L_bsc_pos hq0 hq1
  rw [← Real.cosh_neg ((s₁ - 1 / 2) * L_bsc q), ← Real.cosh_neg ((s₂ - 1 / 2) * L_bsc q)]
  exact strictMonoOn_cosh_Ici (Set.mem_Ici.mpr (by nlinarith [hs₂.2]))
    (Set.mem_Ici.mpr (by nlinarith [hs₁.2])) (by nlinarith)

lemma A_cut_continuous {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : Continuous (A_cut q) := by
  have heq : A_cut q = fun s =>
      2 * Real.sqrt ((1 - q) * q) * Real.cosh ((s - 1 / 2) * L_bsc q) := by
    ext s; exact A_cut_eq_cosh hq0 hq1 s
  rw [heq]
  exact continuous_const.mul (Real.continuous_cosh.comp ((continuous_id.sub continuous_const).mul continuous_const))

lemma existsUnique_lambda2 {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hθ0 : 0 < θ) (hθD : θ < D_bsc q) :
    ∃! lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ A_cut q lam = (2 : ℝ) ^ (-θ) := by
  have hlt1 : (2 : ℝ) ^ (-θ) < A_cut q 0 := by
    rw [A_cut_zero hq0 (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgt2 : A_cut q (1 / 2) < (2 : ℝ) ^ (-θ) := by
    rw [A_cut_half hq0 (by linarith)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (A_cut_continuous hq0 (by linarith)).continuousOn
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := hivt ⟨hgt2.le, hlt1.le⟩
  have hlam0 : 0 < lam := by
    rcases eq_or_lt_of_le hlam_mem.1 with rfl | h
    · linarith
    · exact h
  have hlam1 : lam < 1 / 2 := by
    rcases eq_or_lt_of_le hlam_mem.2 with rfl | h
    · linarith
    · exact h
  refine ⟨lam, ⟨⟨hlam0, hlam1⟩, hlam_eq⟩, fun lam' ⟨hlam'_mem, hlam'_eq⟩ => ?_⟩
  have hinj := (A_cut_strictAntiOn_left hq0 hq1).injOn
  exact hinj ⟨hlam'_mem.1.le, hlam'_mem.2.le⟩ ⟨hlam0.le, hlam1.le⟩ (hlam'_eq.trans hlam_eq.symm)

lemma lambda2_spec {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hθ0 : 0 < θ) (hθD : θ < D_bsc q) :
    lambda2_bsc q θ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      A_cut q (lambda2_bsc q θ) = (2 : ℝ) ^ (-θ) := by
  obtain ⟨lam, ⟨hmem, heq⟩, _⟩ := existsUnique_lambda2 hq0 hq1 hθ0 hθD
  have hsup : lambda2_bsc q θ = lam := by
    unfold lambda2_bsc
    apply le_antisymm
    · apply csSup_le (show { lam : ℝ | 0 ≤ lam ∧ lam ≤ 1 / 2 ∧ (2 : ℝ) ^ (-θ) ≤ A_cut q lam }.Nonempty from
        ⟨lam, hmem.1.le, hmem.2.le, heq.ge⟩)
      rintro x ⟨hx0, hx1, hxle⟩
      by_contra hlt
      push_neg at hlt
      have := A_cut_strictAntiOn_left hq0 hq1 ⟨hmem.1.le, hmem.2.le⟩ ⟨hx0, hx1⟩ hlt
      linarith
    · exact le_csSup ⟨1 / 2, fun x hx => hx.2.1⟩ ⟨hmem.1.le, hmem.2.le, heq.ge⟩
  rw [hsup]
  exact ⟨hmem, heq⟩

/-- **Lemma 2(a)** (`lem:root-order`): For `ρ ∈ (0, 1)` and `s ∈ (0, 1)`, `B(ρ, s) > A(s)`
and `E(ρ, s) = -log₂(B(ρ, s))`. -/
theorem lem_root_order_a {q ρ s : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    A_cut q s < B_cut q ρ s ∧ E_cut q ρ s = -log2 (B_cut q ρ s) := by
  have hp : 0 < 1 - q := by linarith
  set η := s / ρ
  have hη : 0 < η := div_pos hs0 hρ0
  set a := (q / (1 - q)) ^ η
  have ha0 : 0 < a := Real.rpow_pos_of_pos (div_pos hq0 hp) _
  have ha1 : a < 1 := Real.rpow_lt_one (div_pos hq0 hp).le ((div_lt_one hp).mpr (by linarith)) hη
  -- Define g(h) = p * (1 - h + h * a)^ρ + q * (1 - h + h * a⁻¹)^ρ on [1/2, 1]
  let g : ℝ → ℝ := fun h =>
    (1 - q) * (1 - h + h * a) ^ ρ + q * (1 - h + h * a⁻¹) ^ ρ
  have hg_half : g (1 / 2) = B_cut q ρ s := by
    simp only [g]
    have h1 : (1 : ℝ) - 1 / 2 + 1 / 2 * a = (1 + a) / 2 := by ring
    have h2 : (1 : ℝ) - 1 / 2 + 1 / 2 * a⁻¹ = a⁻¹ * ((1 + a) / 2) := by
      field_simp [ha0.ne']; ring
    rw [h1, h2, Real.mul_rpow (inv_nonneg.mpr ha0.le) (by positivity)]
    have haρ : (a⁻¹) ^ ρ = ((1 - q) / q) ^ s := by
      rw [Real.inv_rpow ha0.le]
      simp only [a, η]
      rw [← Real.rpow_mul (div_pos hq0 hp).le, div_mul_cancel₀ _ hρ0.ne',
        ← Real.inv_rpow (div_pos hq0 hp).le, inv_div]
    have h1a : (1 + a) / 2 = ((1 - q) ^ η + q ^ η) / (2 * (1 - q) ^ η) := by
      simp only [a]
      rw [Real.div_rpow hq0.le hp.le]
      have hne : (1 - q) ^ η ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
      field_simp [hne]
    rw [haρ, h1a, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hp _).le,
      ← Real.rpow_mul hp.le]
    have hηρ : η * ρ = s := div_mul_cancel₀ s hρ0.ne'
    rw [hηρ]
    unfold B_cut
    have hfactor : ((1 - q) + q * ((1 - q) / q) ^ s) / (1 - q) ^ s =
        (1 - q) ^ (1 - s) + q ^ (1 - s) := by
      rw [Real.div_rpow hp.le hq0.le]
      have hpne : (1 - q) ^ s ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
      have hqne : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
      rw [Real.rpow_sub hp, Real.rpow_one, Real.rpow_sub hq0, Real.rpow_one]
      field_simp [hpne, hqne]
    have hdiv2 : (((1 - q) ^ (s / ρ) + q ^ (s / ρ)) / 2) ^ ρ =
        ((1 - q) ^ (s / ρ) + q ^ (s / ρ)) ^ ρ / (2 : ℝ) ^ ρ :=
      Real.div_rpow (by positivity) (by norm_num) ρ
    rw [hdiv2]
    have hpow_eta : ((1 - q) ^ η + q ^ η) ^ ρ = ((1 - q) ^ (s / ρ) + q ^ (s / ρ)) ^ ρ := rfl
    rw [hpow_eta]
    calc (1 - q) * (((1 - q) ^ (s / ρ) + q ^ (s / ρ)) ^ ρ / ((2 : ℝ) ^ ρ * (1 - q) ^ s)) +
          q * (((1 - q) / q) ^ s * (((1 - q) ^ (s / ρ) + q ^ (s / ρ)) ^ ρ / ((2 : ℝ) ^ ρ * (1 - q) ^ s)))
        = (((1 - q) + q * ((1 - q) / q) ^ s) / (1 - q) ^ s) *
          (((1 - q) ^ (s / ρ) + q ^ (s / ρ)) ^ ρ / (2 : ℝ) ^ ρ) := by ring
      _ = ((1 - q) ^ (1 - s) + q ^ (1 - s)) *
          (((1 - q) ^ (s / ρ) + q ^ (s / ρ)) ^ ρ / (2 : ℝ) ^ ρ) := by rw [hfactor]
  have hg_one : g 1 = A_cut q s := by
    simp only [g, a, η]
    have h1 : (1 : ℝ) - 1 + 1 * (q / (1 - q)) ^ (s / ρ) = (q / (1 - q)) ^ (s / ρ) := by ring
    have h2 : (1 : ℝ) - 1 + 1 * ((q / (1 - q)) ^ (s / ρ))⁻¹ =
        ((q / (1 - q)) ^ (s / ρ))⁻¹ := by ring
    rw [h1, h2, ← Real.rpow_mul (div_pos hq0 hp).le, div_mul_cancel₀ _ hρ0.ne',
      Real.inv_rpow (by positivity), ← Real.rpow_mul (div_pos hq0 hp).le,
      div_mul_cancel₀ _ hρ0.ne', Real.div_rpow hq0.le hp.le, inv_div]
    unfold A_cut
    rw [Real.rpow_sub hp, Real.rpow_one, Real.rpow_sub hq0, Real.rpow_one]
    have hpne : (1 - q) ^ s ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hqne : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    field_simp [hpne, hqne]
  -- Show g is strictly decreasing on [1/2, 1]: g'(h) < 0 for all h ∈ [1/2, 1]
  have hg_deriv : ∀ h ∈ Set.Icc (1 / 2 : ℝ) 1,
      HasDerivAt g
        ((1 - q) * (ρ * (1 - h + h * a) ^ (ρ - 1) * (a - 1)) +
         q * (ρ * (1 - h + h * a⁻¹) ^ (ρ - 1) * (a⁻¹ - 1))) h := by
    intro h hh
    have hpos1 : 0 < 1 - h + h * a := by nlinarith [hh.1, hh.2]
    have hpos2 : 0 < 1 - h + h * a⁻¹ := by
      have : 0 < a⁻¹ := inv_pos.mpr ha0
      nlinarith [hh.1, hh.2]
    have hd1 : HasDerivAt (fun t => 1 - t + t * a) (a - 1) h := by
      have := ((hasDerivAt_const h (1 : ℝ)).fun_sub (hasDerivAt_id' h)).fun_add
        ((hasDerivAt_id' h).mul_const a)
      exact this.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t => 1 - t + t * a⁻¹) (a⁻¹ - 1) h := by
      have := ((hasDerivAt_const h (1 : ℝ)).fun_sub (hasDerivAt_id' h)).fun_add
        ((hasDerivAt_id' h).mul_const a⁻¹)
      exact this.congr_deriv (by ring)
    exact (((hd1.rpow_const (Or.inl hpos1.ne')).const_mul (1 - q)).fun_add
      ((hd2.rpow_const (Or.inl hpos2.ne')).const_mul q)).congr_deriv (by ring)
  have hg'_neg : ∀ h ∈ Set.Icc (1 / 2 : ℝ) 1,
      (1 - q) * (ρ * (1 - h + h * a) ^ (ρ - 1) * (a - 1)) +
      q * (ρ * (1 - h + h * a⁻¹) ^ (ρ - 1) * (a⁻¹ - 1)) < 0 := by
    intro h hh
    -- Since ρ - 1 < 0 and 1 - h + h*a ≤ (1+a)/2 while 1 - h + h*a⁻¹ ≥ (1+a⁻¹)/2,
    -- we have g'(h) ≤ g'(1/2) < 0!
    have hpos1 : 0 < 1 - h + h * a := by nlinarith [hh.1, hh.2]
    have hpos_half1 : 0 < (1 + a) / 2 := by linarith
    have hle1 : 1 - h + h * a ≤ (1 + a) / 2 := by nlinarith [hh.1, ha1]
    have hpow1 : ((1 + a) / 2) ^ (ρ - 1) ≤ (1 - h + h * a) ^ (ρ - 1) :=
      Real.rpow_le_rpow_of_nonpos hpos1 hle1 (by linarith)
    have hpos_half2 : 0 < (1 + a⁻¹) / 2 := by
      have := inv_pos.mpr ha0; linarith
    have hle2 : (1 + a⁻¹) / 2 ≤ 1 - h + h * a⁻¹ := by
      have ha_inv_gt : 1 < a⁻¹ := one_lt_inv₀ ha0 |>.mpr ha1
      nlinarith [hh.1]
    have hpow2 : (1 - h + h * a⁻¹) ^ (ρ - 1) ≤ ((1 + a⁻¹) / 2) ^ (ρ - 1) :=
      Real.rpow_le_rpow_of_nonpos hpos_half2 hle2 (by linarith)
    have hterm1 : (1 - q) * (ρ * (1 - h + h * a) ^ (ρ - 1) * (a - 1)) ≤
        (1 - q) * (ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1)) := by
      have hneg : ρ * (a - 1) < 0 := mul_neg_of_pos_of_neg hρ0 (by linarith)
      nlinarith [mul_le_mul_of_nonpos_right hpow1 hneg.le]
    have hterm2 : q * (ρ * (1 - h + h * a⁻¹) ^ (ρ - 1) * (a⁻¹ - 1)) ≤
        q * (ρ * ((1 + a⁻¹) / 2) ^ (ρ - 1) * (a⁻¹ - 1)) := by
      have ha_inv_gt : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1
      have hpos_c : 0 < ρ * (a⁻¹ - 1) := mul_pos hρ0 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hpow2 hpos_c.le]
    -- Evaluate g'(1/2) < 0:
    have hhalf_eq :
        (1 - q) * (ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1)) +
        q * (ρ * ((1 + a⁻¹) / 2) ^ (ρ - 1) * (a⁻¹ - 1)) =
        ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1) * (1 - q) * (1 - (q / (1 - q)) ^ (1 - s)) := by
      have h2 : (1 + a⁻¹) / 2 = a⁻¹ * ((1 + a) / 2) := by field_simp [ha0.ne']; ring
      rw [h2, Real.mul_rpow (inv_nonneg.mpr ha0.le) hpos_half1.le, Real.inv_rpow ha0.le]
      have ha_inv_sub : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp [ha0.ne']; ring
      rw [ha_inv_sub]
      have ha_pow : (a ^ (ρ - 1))⁻¹ * a⁻¹ = ((1 - q) / q) ^ s := by
        rw [← mul_inv, ← Real.rpow_add_one ha0.ne', sub_add_cancel]
        simp only [a, η]
        rw [← Real.rpow_mul (div_pos hq0 hp).le, div_mul_cancel₀ _ hρ0.ne',
          ← Real.inv_rpow (div_pos hq0 hp).le, inv_div]
      have hqp : q * ((1 - q) / q) ^ s = (1 - q) * (q / (1 - q)) ^ (1 - s) := by
        rw [Real.div_rpow hp.le hq0.le, Real.div_rpow hq0.le hp.le,
          Real.rpow_sub hq0, Real.rpow_one, Real.rpow_sub hp, Real.rpow_one]
        have hpne : (1 - q) ^ s ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
        have hqne : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
        field_simp [hpne, hqne]
      calc (1 - q) * (ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1)) +
            q * (ρ * ((a ^ (ρ - 1))⁻¹ * ((1 + a) / 2) ^ (ρ - 1)) * (-(a - 1) * a⁻¹))
          = ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1) *
              ((1 - q) - q * ((a ^ (ρ - 1))⁻¹ * a⁻¹)) := by ring
        _ = ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1) *
              ((1 - q) - (1 - q) * (q / (1 - q)) ^ (1 - s)) := by rw [ha_pow, hqp]
        _ = ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1) * (1 - q) *
              (1 - (q / (1 - q)) ^ (1 - s)) := by ring
    have hhalf_neg : (1 - q) * (ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1)) +
        q * (ρ * ((1 + a⁻¹) / 2) ^ (ρ - 1) * (a⁻¹ - 1)) < 0 := by
      rw [hhalf_eq]
      have h1 : 0 < ρ * ((1 + a) / 2) ^ (ρ - 1) := mul_pos hρ0 (Real.rpow_pos_of_pos hpos_half1 _)
      have h2 : a - 1 < 0 := by linarith
      have h3 : 0 < 1 - (q / (1 - q)) ^ (1 - s) := by
        have := Real.rpow_lt_one (div_pos hq0 hp).le ((div_lt_one hp).mpr (by linarith)) (sub_pos.mpr hs1)
        linarith
      have hneg1 : ρ * ((1 + a) / 2) ^ (ρ - 1) * (a - 1) < 0 := mul_neg_of_pos_of_neg h1 h2
      have hpos2 : 0 < (1 - q) * (1 - (q / (1 - q)) ^ (1 - s)) := mul_pos hp h3
      have hmul := mul_neg_of_neg_of_pos hneg1 hpos2
      linarith
    linarith
  have hanti : StrictAntiOn g (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun h hh => (hg_deriv h hh).continuousAt.continuousWithinAt
    · intro h hh
      rw [interior_Icc] at hh
      rw [(hg_deriv h ⟨hh.1.le, hh.2.le⟩).deriv]
      exact hg'_neg h ⟨hh.1.le, hh.2.le⟩
  have hlt : A_cut q s < B_cut q ρ s := by
    rw [← hg_one, ← hg_half]
    exact hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  refine ⟨hlt, ?_⟩
  unfold E_cut
  rw [max_eq_right hlt.le]

/-- **Lemma 2(b)** (`lem:root-order`): For `θ ∈ (0, E(ρ, s))`, `θ < D`, `λ₂(θ) < s`,
and `s + λ₂(θ) < 1`. -/
theorem lem_root_order_b {q ρ s θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hs0 : 0 < s) (hs1 : s < 1)
    (hθ0 : 0 < θ) (hθE : θ < E_cut q ρ s) :
    θ < D_bsc q ∧ lambda2_bsc q θ < s ∧ s + lambda2_bsc q θ < 1 := by
  have hApos := A_cut_pos hq0 (by linarith) s
  have hBpos := B_cut_pos hq0 (by linarith) hρ0 s
  have hmaxpos : 0 < max (A_cut q s) (B_cut q ρ s) := lt_max_of_lt_left hApos
  have h2θ_gt : max (A_cut q s) (B_cut q ρ s) < (2 : ℝ) ^ (-θ) := by
    unfold E_cut at hθE
    have hlog : log2 (max (A_cut q s) (B_cut q ρ s)) < -θ := by linarith
    have hexp := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog
    have h2log : (2 : ℝ) ^ log2 (max (A_cut q s) (B_cut q ρ s)) =
        max (A_cut q s) (B_cut q ρ s) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      unfold log2
      rw [mul_div_cancel₀ _ (ne_of_gt log2_pos_denom), Real.exp_log hmaxpos]
    rwa [h2log] at hexp
  have hA_lt : A_cut q s < (2 : ℝ) ^ (-θ) := lt_of_le_of_lt (le_max_left _ _) h2θ_gt
  have hhalf_le : A_cut q (1 / 2) ≤ A_cut q s := by
    rw [A_cut_eq_cosh hq0 (by linarith) (1 / 2), A_cut_eq_cosh hq0 (by linarith) s]
    have hsub : (1 / 2 : ℝ) - 1 / 2 = 0 := by ring
    rw [hsub, zero_mul, Real.cosh_zero, mul_one]
    have hpos : 0 < 2 * Real.sqrt ((1 - q) * q) := by
      have hp : 0 < 1 - q := by linarith
      positivity
    exact le_mul_of_one_le_right hpos.le (Real.one_le_cosh _)
  have hθD : θ < D_bsc q := by
    have hlt : (2 : ℝ) ^ (-D_bsc q) < (2 : ℝ) ^ (-θ) := by
      rw [← A_cut_half hq0 (by linarith)]
      exact lt_of_le_of_lt hhalf_le hA_lt
    have hlog := log2_lt_log2 (Real.rpow_pos_of_pos (by norm_num) _) hlt
    rw [log2_two_rpow, log2_two_rpow] at hlog
    linarith
  obtain ⟨hlam_mem, hlam_eq⟩ := lambda2_spec hq0 hq1 hθ0 hθD
  set s' := min s (1 - s)
  have hs'_mem : s' ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    constructor
    · exact le_min hs0.le (by linarith)
    · rcases le_total s (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
  have hA_s' : A_cut q s' = A_cut q s := by
    simp only [s']
    rcases le_total s (1 - s) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, A_cut_symm]
  have hlam_lt_s' : lambda2_bsc q θ < s' := by
    by_contra hge
    push_neg at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq, hA_s'] at hlam_eq; linarith
    · have := A_cut_strictAntiOn_left hq0 hq1 hs'_mem ⟨hlam_mem.1.le, hlam_mem.2.le⟩ hlt
      rw [hA_s', hlam_eq] at this
      linarith
  exact ⟨hθD, lt_of_lt_of_le hlam_lt_s' (min_le_left _ _), by
    have := lt_of_lt_of_le hlam_lt_s' (min_le_right _ _); linarith⟩

/-! ### 4. Theorem 2(b): Strict Gallager-Tilt Dominance and Sharpness at `ρ = 3` -/

lemma isolated_lt_balanced_strict (ρ : ℝ) (hρ0 : 0 < ρ) (hρ3 : ρ ≤ 3)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    (2 : ℝ) ^ ρ * (x * y ^ ρ + y * x ^ ρ) < (x + y) ^ (1 + ρ) := by
  rcases le_total ρ 1 with hρ1 | hρ1
  · set S := x + y with hS
    have hSpos : 0 < S := by positivity
    have hconc := (Real.concaveOn_rpow hρ0.le hρ1).2 (Set.mem_Ici.2 hy.le) (Set.mem_Ici.2 hx.le)
      (div_nonneg hx.le hSpos.le) (div_nonneg hy.le hSpos.le)
      (by rw [← add_div, ← hS, div_self hSpos.ne'])
    simp only [smul_eq_mul] at hconc
    have hmid : x / S * y + y / S * x = 2 * x * y / S := by field_simp; ring
    rw [hmid] at hconc
    have h1 : x * y ^ ρ + y * x ^ ρ = S * (x / S * y ^ ρ + y / S * x ^ ρ) := by field_simp
    have h4 : 4 * x * y / S < S := by
      rw [div_lt_iff₀ hSpos]
      have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
      nlinarith
    have hpow : (4 * x * y / S) ^ ρ < S ^ ρ :=
      Real.rpow_lt_rpow (by positivity) h4 hρ0
    have h2 : (2 : ℝ) ^ ρ * (2 * x * y / S) ^ ρ = (4 * x * y / S) ^ ρ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]; ring_nf
    calc (2 : ℝ) ^ ρ * (x * y ^ ρ + y * x ^ ρ)
        = S * ((2 : ℝ) ^ ρ * (x / S * y ^ ρ + y / S * x ^ ρ)) := by rw [h1]; ring
      _ ≤ S * ((2 : ℝ) ^ ρ * (2 * x * y / S) ^ ρ) := by
          apply mul_le_mul_of_nonneg_left _ hSpos.le
          exact mul_le_mul_of_nonneg_left hconc (by positivity)
      _ = S * (4 * x * y / S) ^ ρ := by rw [h2]
      _ < S * S ^ ρ := mul_lt_mul_of_pos_left hpow hSpos
      _ = S ^ (1 + ρ) := by rw [Real.rpow_add hSpos, Real.rpow_one]
  · set k := (ρ - 1) / 2 with hk
    have hk0 : 0 ≤ k := by rw [hk]; linarith
    have hk1 : k ≤ 1 := by rw [hk]; linarith
    have hρk : ρ = 2 * k + 1 := by rw [hk]; ring
    have hconc := (Real.concaveOn_rpow hk0 hk1).2 (Set.mem_Ici.2 (sq_nonneg x))
      (Set.mem_Ici.2 (sq_nonneg y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    have hxk : (x ^ 2) ^ k = x ^ (2 * k) := by rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
    have hyk : (y ^ 2) ^ k = y ^ (2 * k) := by rw [← Real.rpow_two, ← Real.rpow_mul hy.le]
    rw [hxk, hyk] at hconc
    have hxρ : x ^ ρ = x * x ^ (2 * k) := by rw [hρk, Real.rpow_add hx, Real.rpow_one]; ring
    have hyρ : y ^ ρ = y * y ^ (2 * k) := by rw [hρk, Real.rpow_add hy, Real.rpow_one]; ring
    set a := 2 * x * y with ha
    set b := x ^ 2 + y ^ 2 with hb
    have hapos : 0 < a := by positivity
    have hab : a < b := by
      have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
      rw [ha, hb]; nlinarith
    have hbpos : 0 < b := lt_trans hapos hab
    set m := (a + b) / 2 with hm
    have hmpos : 0 < m := by positivity
    have hmb : m ≤ b := by rw [hm]; linarith
    have hsq_strict : a * b < m ^ (2 : ℝ) := by
      rw [Real.rpow_two, hm]
      have : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne')
      nlinarith
    have hneg : b ^ (k - 1) ≤ m ^ (k - 1) :=
      Real.rpow_le_rpow_of_nonpos hmpos hmb (by linarith)
    have hsplit : m ^ (k + 1) = m ^ (2 : ℝ) * m ^ (k - 1) := by
      rw [← Real.rpow_add hmpos]; ring_nf
    have hbk : b ^ k = b * b ^ (k - 1) := by
      rw [Real.rpow_sub_one hbpos.ne']; field_simp
    have key : a * b ^ k < m ^ (k + 1) := by
      rw [hsplit, hbk]
      calc a * (b * b ^ (k - 1)) = (a * b) * b ^ (k - 1) := by ring
        _ < m ^ (2 : ℝ) * b ^ (k - 1) :=
            mul_lt_mul_of_pos_right hsq_strict (Real.rpow_pos_of_pos hbpos _)
        _ ≤ m ^ (2 : ℝ) * m ^ (k - 1) :=
            mul_le_mul_of_nonneg_left hneg (by positivity)
    have hsum : x * y ^ ρ + y * x ^ ρ = a * (1 / 2 * x ^ (2 * k) + 1 / 2 * y ^ (2 * k)) := by
      rw [hxρ, hyρ, ha]; ring
    have hmid : 1 / 2 * x ^ 2 + 1 / 2 * y ^ 2 = b / 2 := by rw [hb]; ring
    rw [hmid] at hconc
    have hS : (x + y) ^ (1 + ρ) = (a + b) ^ (k + 1) := by
      have : (x + y) ^ (1 + ρ) = ((x + y) ^ (2 : ℝ)) ^ (k + 1) := by
        rw [← Real.rpow_mul (by positivity)]; congr 1; rw [hρk]; ring
      rw [this, Real.rpow_two]; congr 1; rw [ha, hb]; ring
    have h2 : (2 : ℝ) ^ ρ * (b / 2) ^ k = (2 : ℝ) ^ (k + 1) * b ^ k := by
      rw [Real.div_rpow (by positivity) (by norm_num), hρk]
      rw [show 2 * k + 1 = k + (k + 1) by ring, Real.rpow_add (by norm_num)]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      field_simp [h2pos.ne']
    have hab2 : a + b = 2 * m := by rw [hm]; ring
    calc (2 : ℝ) ^ ρ * (x * y ^ ρ + y * x ^ ρ)
        = a * ((2 : ℝ) ^ ρ * (1 / 2 * x ^ (2 * k) + 1 / 2 * y ^ (2 * k))) := by rw [hsum]; ring
      _ ≤ a * ((2 : ℝ) ^ ρ * (b / 2) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ hapos.le
          exact mul_le_mul_of_nonneg_left hconc (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * (a * b ^ k) := by rw [h2]; ring
      _ < (2 : ℝ) ^ (k + 1) * m ^ (k + 1) := mul_lt_mul_of_pos_left key (by positivity)
      _ = (a + b) ^ (k + 1) := by rw [hab2, Real.mul_rpow (by norm_num) hmpos.le]
      _ = (x + y) ^ (1 + ρ) := hS.symm

/-- **Theorem 2(b), strict dominance part**: For `q ∈ (0, 1/2)` and `ρ ∈ (0, 3]`,
`A(ρ/(1+ρ)) < B(ρ, ρ/(1+ρ)) = 2^(-E₀(ρ))`, hence `E(ρ, ρ/(1+ρ)) = E₀(ρ)`. -/
theorem gallager_tilt_strict_lt {q ρ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hρ0 : 0 < ρ) (hρ3 : ρ ≤ 3) :
    A_cut q (ρ / (1 + ρ)) < B_cut q ρ (ρ / (1 + ρ)) ∧
      B_cut q ρ (ρ / (1 + ρ)) = (2 : ℝ) ^ (-E0_bsc q ρ) ∧
      E_cut q ρ (ρ / (1 + ρ)) = E0_bsc q ρ := by
  have hp : 0 < 1 - q := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  set x := (1 - q) ^ (1 / (1 + ρ))
  set y := q ^ (1 / (1 + ρ))
  have hx : 0 < x := Real.rpow_pos_of_pos hp _
  have hy : 0 < y := Real.rpow_pos_of_pos hq0 _
  have hxy : y < x := Real.rpow_lt_rpow hq0.le (by linarith) (div_pos one_pos h1ρ)
  have hstrict := isolated_lt_balanced_strict ρ hρ0 hρ3 x y hx hy hxy.ne'
  have hxρ : x ^ ρ = (1 - q) ^ (ρ / (1 + ρ)) := by
    rw [← Real.rpow_mul hp.le]; congr 1; ring
  have hyρ : y ^ ρ = q ^ (ρ / (1 + ρ)) := by
    rw [← Real.rpow_mul hq0.le]; congr 1; ring
  have hA : A_cut q (ρ / (1 + ρ)) = x * y ^ ρ + y * x ^ ρ := by
    unfold A_cut
    have h1s : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by field_simp [h1ρ.ne']; ring
    rw [h1s, hxρ, hyρ]
  have hB : B_cut q ρ (ρ / (1 + ρ)) = (x + y) ^ (1 + ρ) / (2 : ℝ) ^ ρ := by
    unfold B_cut
    have h1s : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by field_simp [h1ρ.ne']; ring
    have hsρ : ρ / (1 + ρ) / ρ = 1 / (1 + ρ) := by field_simp [hρ0.ne', h1ρ.ne']
    rw [h1s, hsρ, Real.div_rpow (by positivity) (by norm_num), ← mul_div_assoc,
      ← Real.rpow_one_add' (by positivity) h1ρ.ne']
  have hAB : A_cut q (ρ / (1 + ρ)) < B_cut q ρ (ρ / (1 + ρ)) := by
    rw [hA, hB, lt_div_iff₀ (by positivity)]
    linarith
  have hBE0 := B_cut_gallager_tilt hq0 (by linarith) hρ0
  have hE : E_cut q ρ (ρ / (1 + ρ)) = E0_bsc q ρ := by
    unfold E_cut
    rw [max_eq_right hAB.le, hBE0, log2_two_rpow, neg_neg]
  exact ⟨hAB, hBE0, hE⟩

/-- Equality in `A(ρ/(1+ρ)) ≤ B(ρ, ρ/(1+ρ))` on `(0, 1/2]` holds iff `q = 1/2`. -/
theorem gallager_tilt_eq_iff {q ρ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hρ0 : 0 < ρ) (hρ3 : ρ ≤ 3) :
    A_cut q (ρ / (1 + ρ)) = B_cut q ρ (ρ / (1 + ρ)) ↔ q = 1 / 2 := by
  constructor
  · intro heq
    by_contra hne
    have hlt : q < 1 / 2 := lt_of_le_of_ne hq1 hne
    exact (gallager_tilt_strict_lt hq0 hlt hρ0 hρ3).1.ne heq
  · rintro rfl
    have h1ρ : 0 < 1 + ρ := by linarith
    have h1s : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by field_simp [h1ρ.ne']; ring
    have hsρ : ρ / (1 + ρ) / ρ = 1 / (1 + ρ) := by field_simp [hρ0.ne', h1ρ.ne']
    unfold A_cut B_cut
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, h1s, hsρ]
    have hsum1 : (1 / 2 : ℝ) ^ (1 / (1 + ρ)) * (1 / 2 : ℝ) ^ (ρ / (1 + ρ)) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
        show 1 / (1 + ρ) + ρ / (1 + ρ) = 1 by field_simp [h1ρ.ne'], Real.rpow_one]
    have hpow : ((1 / 2 : ℝ) ^ (1 / (1 + ρ)) + (1 / 2 : ℝ) ^ (1 / (1 + ρ))) =
        2 * (1 / 2 : ℝ) ^ (1 / (1 + ρ)) := by ring
    rw [hsum1, hpow, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hmul : 2 * (1 / 2 : ℝ) ^ (1 / (1 + ρ)) * (1 / 2 : ℝ) ^ (1 / (1 + ρ) * ρ) =
        2 * (1 / 2 : ℝ) ^ (1 / (1 + ρ) + 1 / (1 + ρ) * ρ) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hmul, show 1 / (1 + ρ) + 1 / (1 + ρ) * ρ = 1 by field_simp [h1ρ.ne'],
      Real.rpow_one]
    norm_num

/-- **Theorem 2(b), sharpness part**: For every fixed `ρ > 3`, `A(ρ/(1+ρ)) > B(ρ, ρ/(1+ρ))`
for all `q` sufficiently close to `1/2`, and `lim_{q ↑ 1/2} ρ_x(q) = 3`. -/
theorem gallager_tilt_sharp_gt3 {ρ : ℝ} (hρ3 : 3 < ρ) :
    ∃ δ > 0, ∀ q : ℝ, 1 / 2 - δ < q → q < 1 / 2 →
      B_cut q ρ (ρ / (1 + ρ)) < A_cut q (ρ / (1 + ρ)) := by
  have hρ0 : 0 < ρ := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  -- Consider f(t) = (1 + t)(1 - t)^ρ + (1 - t)(1 + t)^ρ - 2 on (-1, 1).
  -- f(0) = 0, f'(0) = 0, f''(0) = 2 * ρ * (ρ - 3) > 0, so f(t) > 0 for small t > 0!
  let f : ℝ → ℝ := fun t => (1 + t) * (1 - t) ^ ρ + (1 - t) * (1 + t) ^ ρ - 2
  let f' : ℝ → ℝ := fun t =>
    (1 - t) ^ ρ - ρ * (1 + t) * (1 - t) ^ (ρ - 1) -
    (1 + t) ^ ρ + ρ * (1 - t) * (1 + t) ^ (ρ - 1)
  let f'' : ℝ → ℝ := fun t =>
    -2 * ρ * (1 - t) ^ (ρ - 1) + ρ * (ρ - 1) * (1 + t) * (1 - t) ^ (ρ - 2) -
    2 * ρ * (1 + t) ^ (ρ - 1) + ρ * (ρ - 1) * (1 - t) * (1 + t) ^ (ρ - 2)
  have hf_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun u => 1 + u) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
    have hd2 : HasDerivAt (fun u => 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have hterm1 : HasDerivAt (fun u => (1 + u) * (1 - u) ^ ρ)
        (1 * (1 - t) ^ ρ + (1 + t) * ((-1) * ρ * (1 - t) ^ (ρ - 1))) t :=
      hd1.fun_mul (hd2.rpow_const (Or.inl h1m.ne'))
    have hterm2 : HasDerivAt (fun u => (1 - u) * (1 + u) ^ ρ)
        ((-1) * (1 + t) ^ ρ + (1 - t) * (1 * ρ * (1 + t) ^ (ρ - 1))) t :=
      hd2.fun_mul (hd1.rpow_const (Or.inl h1p.ne'))
    exact ((hterm1.fun_add hterm2).sub_const 2).congr_deriv (by simp only [f']; ring)
  have hf'_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f' (f'' t) t := by
    intro t ht
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun u => 1 + u) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
    have hd2 : HasDerivAt (fun u => 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have ha : HasDerivAt (fun u => (1 - u) ^ ρ) ((-1) * ρ * (1 - t) ^ (ρ - 1)) t :=
      hd2.rpow_const (Or.inl h1m.ne')
    have hb : HasDerivAt (fun u => ρ * (1 + u) * (1 - u) ^ (ρ - 1))
        ((ρ * 1) * (1 - t) ^ (ρ - 1) +
          (ρ * (1 + t)) * ((-1) * (ρ - 1) * (1 - t) ^ (ρ - 1 - 1))) t :=
      (hd1.const_mul ρ).fun_mul (hd2.rpow_const (Or.inl h1m.ne'))
    have hc : HasDerivAt (fun u => (1 + u) ^ ρ) (1 * ρ * (1 + t) ^ (ρ - 1)) t :=
      hd1.rpow_const (Or.inl h1p.ne')
    have hd : HasDerivAt (fun u => ρ * (1 - u) * (1 + u) ^ (ρ - 1))
        ((ρ * (-1)) * (1 + t) ^ (ρ - 1) +
          (ρ * (1 - t)) * (1 * (ρ - 1) * (1 + t) ^ (ρ - 1 - 1))) t :=
      (hd2.const_mul ρ).fun_mul (hd1.rpow_const (Or.inl h1p.ne'))
    exact (((ha.fun_sub hb).fun_sub hc).fun_add hd).congr_deriv (by
      simp only [f'']
      have hsub : ρ - 1 - 1 = ρ - 2 := by ring
      rw [hsub]; ring)
  have hf''0 : 0 < f'' 0 := by
    simp only [f'', sub_zero, add_zero, Real.one_rpow]
    nlinarith
  have hf''_cont : ContinuousAt f'' 0 := by
    have h1m : ContinuousAt (fun t : ℝ => (1 - t)) 0 := continuous_const.sub continuous_id |>.continuousAt
    have h1p : ContinuousAt (fun t : ℝ => (1 + t)) 0 := continuous_const.add continuous_id |>.continuousAt
    have h1m_ne : (1 - (0 : ℝ)) ≠ 0 := by norm_num
    have h1p_ne : (1 + (0 : ℝ)) ≠ 0 := by norm_num
    have ha : ContinuousAt (fun t : ℝ => -2 * ρ * (1 - t) ^ (ρ - 1)) 0 :=
      (h1m.rpow_const (Or.inl h1m_ne)).const_mul (-2 * ρ)
    have hb : ContinuousAt (fun t : ℝ => ρ * (ρ - 1) * (1 + t) * (1 - t) ^ (ρ - 2)) 0 :=
      (h1p.const_mul (ρ * (ρ - 1))).mul (h1m.rpow_const (Or.inl h1m_ne))
    have hc : ContinuousAt (fun t : ℝ => 2 * ρ * (1 + t) ^ (ρ - 1)) 0 :=
      (h1p.rpow_const (Or.inl h1p_ne)).const_mul (2 * ρ)
    have hd : ContinuousAt (fun t : ℝ => ρ * (ρ - 1) * (1 - t) * (1 + t) ^ (ρ - 2)) 0 :=
      (h1m.const_mul (ρ * (ρ - 1))).mul (h1p.rpow_const (Or.inl h1p_ne))
    exact ((ha.add hb).sub hc).add hd
  obtain ⟨ε, hε0, hε_pos⟩ := Metric.continuousAt_iff.mp hf''_cont (f'' 0 / 2) (half_pos hf''0)
  set η := min (ε / 2) (1 / 2)
  have hη0 : 0 < η := lt_min (half_pos hε0) (by norm_num)
  have hf_pos : ∀ t : ℝ, 0 < t → t < η → 0 < f t := by
    intro t ht0 htη
    have hf''_gt : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 < f'' u := by
      intro u hu
      have hdist : dist u 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        have : η ≤ ε / 2 := min_le_left _ _
        linarith [hu.2]
      have h := hε_pos hdist
      rw [Real.dist_eq, abs_lt] at h
      linarith
    have hf'_mono : StrictMonoOn f' (Set.Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · exact fun u hu => (hf'_deriv u ⟨by linarith [hu.1], by
          have : η ≤ 1 / 2 := min_le_right _ _
          linarith [hu.2]⟩).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_ioo : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by
          have : η ≤ 1 / 2 := min_le_right _ _
          linarith [hu.2]⟩
        rw [(hf'_deriv u hu_ioo).deriv]
        exact hf''_gt u ⟨hu.1.le, hu.2.le⟩
    have hf'0 : f' 0 = 0 := by simp [f']
    have hf_mono : StrictMonoOn f (Set.Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · exact fun u hu => (hf_deriv u ⟨by linarith [hu.1], by
          have : η ≤ 1 / 2 := min_le_right _ _
          linarith [hu.2]⟩).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_ioo : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by
          have : η ≤ 1 / 2 := min_le_right _ _
          linarith [hu.2]⟩
        rw [(hf_deriv u hu_ioo).deriv]
        rw [← hf'0]
        exact hf'_mono ⟨le_rfl, ht0.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    have hf0 : f 0 = 0 := by simp [f]; norm_num
    rw [← hf0]
    exact hf_mono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  -- Now map q → t(q) = (p^(1/(1+ρ)) - q^(1/(1+ρ))) / (p^(1/(1+ρ)) + q^(1/(1+ρ))) → 0 as q → 1/2
  let tOf : ℝ → ℝ := fun q =>
    ((1 - q) ^ (1 / (1 + ρ)) - q ^ (1 / (1 + ρ))) /
      ((1 - q) ^ (1 / (1 + ρ)) + q ^ (1 / (1 + ρ)))
  have htOf_cont : ContinuousAt tOf (1 / 2) := by
    have h1 : ContinuousAt (fun q : ℝ => (1 - q) ^ (1 / (1 + ρ))) (1 / 2) :=
      (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0))
    have h2 : ContinuousAt (fun q : ℝ => q ^ (1 / (1 + ρ))) (1 / 2) :=
      continuous_id.continuousAt.rpow_const (Or.inl (by norm_num : (1 / 2 : ℝ) ≠ 0))
    refine (h1.sub h2).div (h1.add h2) ?_
    have : 0 < (1 - (1 / 2 : ℝ)) ^ (1 / (1 + ρ)) + (1 / 2 : ℝ) ^ (1 / (1 + ρ)) := by positivity
    exact this.ne'
  have htOf_half : tOf (1 / 2) = 0 := by simp [tOf]; norm_num
  obtain ⟨δ', hδ'0, hδ'⟩ := Metric.continuousAt_iff.mp htOf_cont η hη0
  refine ⟨min δ' (1 / 4), lt_min hδ'0 (by norm_num), fun q hqlo hqhi => ?_⟩
  have hq0 : 0 < q := by linarith [min_le_right δ' (1 / 4)]
  have hp : 0 < 1 - q := by linarith
  set x := (1 - q) ^ (1 / (1 + ρ))
  set y := q ^ (1 / (1 + ρ))
  have hx : 0 < x := Real.rpow_pos_of_pos hp _
  have hy : 0 < y := Real.rpow_pos_of_pos hq0 _
  have hyx : y < x := Real.rpow_lt_rpow hq0.le (by linarith) (div_pos one_pos h1ρ)
  have ht0 : 0 < tOf q := div_pos (sub_pos.mpr hyx) (add_pos hx hy)
  have ht_lt : tOf q < η := by
    have hdist : dist q (1 / 2) < δ' := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ' (1 / 4)]
    have h := hδ' hdist
    rw [htOf_half, Real.dist_eq, sub_zero, abs_of_pos ht0] at h
    exact h
  have hft := hf_pos (tOf q) ht0 ht_lt
  -- Connect f(tOf q) > 0 to B_cut < A_cut
  set m := (x + y) / 2
  have hm : 0 < m := by positivity
  have hx_eq : x = m * (1 + tOf q) := by
    simp only [m, tOf, x, y]; field_simp [(add_pos hx hy).ne']; ring
  have hy_eq : y = m * (1 - tOf q) := by
    simp only [m, tOf, x, y]; field_simp [(add_pos hx hy).ne']; ring
  have hxy_gt : (x + y) ^ (1 + ρ) < (2 : ℝ) ^ ρ * (x * y ^ ρ + y * x ^ ρ) := by
    have h1mt : 0 ≤ 1 - tOf q := by
      have : η ≤ 1 / 2 := min_le_right _ _; linarith
    have h1pt : 0 ≤ 1 + tOf q := by linarith
    have hlhs : (x + y) ^ (1 + ρ) = (2 : ℝ) ^ (1 + ρ) * m ^ (1 + ρ) := by
      rw [show x + y = 2 * m by simp only [m]; ring, Real.mul_rpow (by norm_num) hm.le]
    have hrhs : x * y ^ ρ + y * x ^ ρ =
        m ^ (1 + ρ) * ((1 + tOf q) * (1 - tOf q) ^ ρ + (1 - tOf q) * (1 + tOf q) ^ ρ) := by
      rw [hx_eq, hy_eq, Real.mul_rpow hm.le h1mt, Real.mul_rpow hm.le h1pt,
        Real.rpow_add hm, Real.rpow_one]
      ring
    rw [hlhs, hrhs, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have h2m : 0 < (2 : ℝ) ^ ρ * m ^ (1 + ρ) := by positivity
    simp only [f] at hft
    nlinarith
  have hxρ : x ^ ρ = (1 - q) ^ (ρ / (1 + ρ)) := by
    rw [← Real.rpow_mul hp.le]; congr 1; ring
  have hyρ : y ^ ρ = q ^ (ρ / (1 + ρ)) := by
    rw [← Real.rpow_mul hq0.le]; congr 1; ring
  have hA : A_cut q (ρ / (1 + ρ)) = x * y ^ ρ + y * x ^ ρ := by
    unfold A_cut
    have h1s : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by field_simp [h1ρ.ne']; ring
    rw [h1s, hxρ, hyρ]
  have hB : B_cut q ρ (ρ / (1 + ρ)) = (x + y) ^ (1 + ρ) / (2 : ℝ) ^ ρ := by
    unfold B_cut
    have h1s : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by field_simp [h1ρ.ne']; ring
    have hsρ : ρ / (1 + ρ) / ρ = 1 / (1 + ρ) := by field_simp [hρ0.ne', h1ρ.ne']
    rw [h1s, hsρ, Real.div_rpow (by positivity) (by norm_num), ← mul_div_assoc,
      ← Real.rpow_one_add' (by positivity) h1ρ.ne']
  rw [hA, hB, div_lt_iff₀ (by positivity)]
  linarith

/-- High-noise limit `lim_{q ↑ 1/2} ρ_x(q) = 3` (Theorem 2(b)). -/
theorem tendsto_rho_x_at_half :
    Filter.Tendsto rho_x_bsc (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 3) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := gallager_tilt_sharp_gt3 (ρ := 3 + ε / 2) (by linarith)
  refine ⟨min δ (1 / 4), lt_min hδ0 (by norm_num), fun q hq_lt hq_dist => ?_⟩
  have hq_lo : 1 / 2 - δ < q := by
    rw [Real.dist_eq, abs_lt] at hq_dist
    linarith [min_le_left δ (1 / 4)]
  have hq0 : 0 < q := by
    rw [Real.dist_eq, abs_lt] at hq_dist
    linarith [min_le_right δ (1 / 4)]
  have hmem : 3 + ε / 2 ∈ { ρ : ℝ | 0 < ρ ∧ B_cut q ρ (ρ / (1 + ρ)) < A_cut q (ρ / (1 + ρ)) } :=
    ⟨by linarith, hδ q hq_lo hq_lt⟩
  have hlb : ∀ ρ ∈ { ρ : ℝ | 0 < ρ ∧ B_cut q ρ (ρ / (1 + ρ)) < A_cut q (ρ / (1 + ρ)) }, 3 ≤ ρ := by
    intro ρ ⟨hρ0, hBA⟩
    by_contra hlt
    push_neg at hlt
    exact not_lt_of_gt (gallager_tilt_strict_lt hq0 hq_lt hρ0 hlt.le).1 hBA
  have hge3 : 3 ≤ rho_x_bsc q := le_csInf ⟨3 + ε / 2, hmem⟩ hlb
  have hle : rho_x_bsc q ≤ 3 + ε / 2 := csInf_le ⟨3, hlb⟩ hmem
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### 5. `ρ₀(θ)`, `ρ*(q)`, Universal Lower Bounds, and Rate Ordering -/

lemma rho0_spec {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hθ0 : 0 < θ) (hθD : θ < D_bsc q) :
    0 < rho0_bsc q θ ∧ E0_bsc q (rho0_bsc q θ) = θ := by
  have hlim : Filter.Tendsto (fun ρ => E0_bsc q ρ) Filter.atTop (nhds (D_bsc q)) := by
    have h1 := tendsto_B_func_atTop (p := q)
    have h2 : Filter.Tendsto (fun ρ : ℝ => 1 + ρ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id
    have h3 := h1.comp h2
    rw [D_bsc_eq_logCosh hq0 (by linarith)]
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (E0_bsc_eq_B_func hq0 (by linarith) (by linarith)).symm
  obtain ⟨R_hi, hR_gt, hR_pos⟩ :=
    ((hlim.eventually (eventually_gt_nhds hθD)).and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  have hcont : ContinuousOn (E0_bsc q) (Set.Icc 0 R_hi) := by
    intro ρ hρ
    exact (hasDerivAt_E0_bsc hq0 hq1 (by linarith [hρ.1])).continuousAt.continuousWithinAt
  have hivt := intermediate_value_Icc hR_pos.le hcont
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ := hivt ⟨by rw [E0_bsc_zero hq0 (by linarith)]; exact hθ0.le, hR_gt.le⟩
  have hρ₀_pos : 0 < ρ₀ := by
    rcases eq_or_lt_of_le hρ₀_mem.1 with rfl | h
    · rw [E0_bsc_zero hq0 (by linarith)] at hρ₀_eq; linarith
    · exact h
  have hsup : rho0_bsc q θ = ρ₀ := by
    unfold rho0_bsc
    apply le_antisymm
    · apply csSup_le (show { ρ : ℝ | 0 ≤ ρ ∧ E0_bsc q ρ ≤ θ }.Nonempty from
        ⟨ρ₀, hρ₀_pos.le, hρ₀_eq.le⟩)
      rintro x ⟨hx0, hxle⟩
      by_contra hlt
      push_neg at hlt
      have := E0_bsc_strictMono hq0 hq1 hρ₀_pos.le hx0 hlt
      linarith
    · exact le_csSup ⟨ρ₀, fun x ⟨hx0, hxle⟩ => by
        by_contra hlt; push_neg at hlt
        have := E0_bsc_strictMono hq0 hq1 hρ₀_pos.le hx0 hlt
        linarith⟩ ⟨hρ₀_pos.le, hρ₀_eq.le⟩
  rw [hsup]
  exact ⟨hρ₀_pos, hρ₀_eq⟩

lemma rhoStar_spec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    0 < rhoStar_bsc q ∧ E0_bsc q (rhoStar_bsc q) = F3_bsc q :=
  rho0_spec hq0 hq1 (F3_bsc_pos hq0 hq1) (F3_bsc_lt_D_bsc hq0 hq1)

lemma hasDerivAt_logCosh (x : ℝ) : HasDerivAt logCosh (Real.tanh x) x := by
  unfold logCosh
  simpa [Real.tanh_eq_sinh_div_cosh] using
    (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'

lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hfn : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [hfn] at h
  refine h.congr_deriv ?_
  have hsq := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']
  linarith

/-- Auxiliary: `u ↦ logCosh u / u` is strictly increasing on `(0, ∞)`. -/
lemma strictMonoOn_logCosh_div : StrictMonoOn (fun u => logCosh u / u) (Set.Ioi 0) := by
  have hg : StrictMonoOn (fun x => Real.tanh x * x - logCosh x) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x _
      exact (((hasDerivAt_tanh x).fun_mul (hasDerivAt_id' x)).fun_sub
        (hasDerivAt_logCosh x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd' := ((hasDerivAt_tanh x).fun_mul (hasDerivAt_id' x)).fun_sub (hasDerivAt_logCosh x)
      rw [hd'.deriv]
      have hsimp : (Real.cosh x ^ 2)⁻¹ * x + Real.tanh x * 1 - Real.tanh x =
          x / Real.cosh x ^ 2 := by ring
      rw [hsimp]
      exact div_pos hx (sq_pos_of_pos (Real.cosh_pos x))
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro u hu
    have hu0 : 0 < u := hu
    exact ((hasDerivAt_logCosh u).fun_div (hasDerivAt_id' u) hu0.ne').continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hu0 : 0 < u := hu
    have hd := (hasDerivAt_logCosh u).fun_div (hasDerivAt_id' u) hu0.ne'
    rw [hd.deriv]
    have hsimp : (Real.tanh u * u - logCosh u * 1) / u ^ 2 =
        (Real.tanh u * u - logCosh u) / u ^ 2 := by ring
    rw [hsimp]
    apply div_pos _ (sq_pos_of_pos hu0)
    have h0 : Real.tanh 0 * 0 - logCosh 0 = 0 := by simp [logCosh]
    rw [← h0]
    exact hg (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu0.le) hu0

/-- Auxiliary: `x ↦ logCosh x / x^2` is strictly decreasing on `(0, ∞)`. -/
lemma strictAntiOn_logCosh_div_sq : StrictAntiOn (fun x => logCosh x / x ^ 2) (Set.Ioi 0) := by
  have hh_anti : StrictAntiOn (fun x => x * Real.tanh x - 2 * logCosh x) (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · intro x _
      exact (((hasDerivAt_id' x).fun_mul (hasDerivAt_tanh x)).fun_sub
        ((hasDerivAt_logCosh x).const_mul 2)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd := ((hasDerivAt_id' x).fun_mul (hasDerivAt_tanh x)).fun_sub
        ((hasDerivAt_logCosh x).const_mul 2)
      rw [hd.deriv]
      have hsimp : 1 * Real.tanh x + x * (Real.cosh x ^ 2)⁻¹ - 2 * Real.tanh x =
          (x - Real.sinh x * Real.cosh x) / Real.cosh x ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [(Real.cosh_pos x).ne']; ring
      rw [hsimp]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (Real.cosh_pos x))
      have hsc : StrictMonoOn (fun y => Real.sinh y * Real.cosh y - y) (Set.Ici 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici 0)
        · intro y _
          exact (((Real.hasDerivAt_sinh y).fun_mul (Real.hasDerivAt_cosh y)).fun_sub
            (hasDerivAt_id' y)).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Ici] at hy
          have hdy := ((Real.hasDerivAt_sinh y).fun_mul (Real.hasDerivAt_cosh y)).fun_sub
            (hasDerivAt_id' y)
          rw [hdy.deriv]
          have hsq := Real.cosh_sq_sub_sinh_sq y
          have hsh : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
          nlinarith [sq_pos_of_pos hsh]
      have h0 : Real.sinh 0 * Real.cosh 0 - 0 = 0 := by simp
      have hgt := hsc (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le) (Set.mem_Ioi.mp hx)
      linarith
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    have hx0 : 0 < x := hx
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact ((hasDerivAt_logCosh x).fun_div h2 (sq_pos_of_pos hx0).ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hd := (hasDerivAt_logCosh x).fun_div h2 (sq_pos_of_pos hx0).ne'
    rw [hd.deriv]
    have hsimp : (Real.tanh x * x ^ 2 - logCosh x * (2 * x)) / (x ^ 2) ^ 2 =
        (x * Real.tanh x - 2 * logCosh x) / x ^ 3 := by
      field_simp [hx0.ne']
    rw [hsimp]
    apply div_neg_of_neg_of_pos _ (pow_pos hx0 3)
    have h0 : 0 * Real.tanh 0 - 2 * logCosh 0 = 0 := by simp [logCosh]
    have hlt := hh_anti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx0.le) hx0
    linarith

/-- Universal lower bounds on `ρ*(q)`: `ρ*(q) > 8` and `ρ*(q) > L/2 - 1` (Theorem 6(b), part 1). -/
theorem rhoStar_gt_max {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    8 < rhoStar_bsc q ∧ L_bsc q / 2 - 1 < rhoStar_bsc q := by
  obtain ⟨hρpos, hρeq⟩ := rhoStar_spec hq0 hq1
  have hk := kappa_pos hq0 hq1
  set t := 1 + rhoStar_bsc q
  have ht0 : 0 < t := by linarith
  have ht_eq : t * logCosh (kappa q / t) = logCosh (kappa q / 3) := by
    rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith),
        F3_bsc_eq_logCosh hq0 (by linarith)] at hρeq
    unfold B_func at hρeq
    have hlog2 := log2_pos_denom
    have h := (div_left_inj' hlog2.ne').mp hρeq
    linarith
  have ht9 : 9 < t := by
    have hlt : logCosh (kappa q / 3) / (kappa q / 3) ^ 2 <
        logCosh (kappa q / 9) / (kappa q / 9) ^ 2 :=
      strictAntiOn_logCosh_div_sq (Set.mem_Ioi.mpr (div_pos hk (by norm_num)))
        (Set.mem_Ioi.mpr (div_pos hk (by norm_num))) (by linarith)
    have h9 : logCosh (kappa q / 3) < 9 * logCosh (kappa q / 9) := by
      have hk2 : 0 < (kappa q) ^ 2 := sq_pos_of_pos hk
      have h1 : logCosh (kappa q / 3) / (kappa q / 3) ^ 2 =
          9 * logCosh (kappa q / 3) / (kappa q) ^ 2 := by field_simp [hk.ne']; ring
      have h2 : logCosh (kappa q / 9) / (kappa q / 9) ^ 2 =
          81 * logCosh (kappa q / 9) / (kappa q) ^ 2 := by field_simp [hk.ne']; ring
      rw [h1, h2, div_lt_div_iff_of_pos_right hk2] at hlt
      linarith
    by_contra hle
    push_neg at hle
    have hanti : 9 * logCosh (kappa q / 9) ≤ t * logCosh (kappa q / t) := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq]
      · have hmono := strictMonoOn_logCosh_div
          (Set.mem_Ioi.mpr (div_pos hk (by norm_num)))
          (Set.mem_Ioi.mpr (div_pos hk ht0))
          (div_lt_div_of_pos_left hk ht0 hlt')
        have h1 : logCosh (kappa q / 9) / (kappa q / 9) = 9 * logCosh (kappa q / 9) / kappa q := by
          field_simp [hk.ne']
        have h2 : logCosh (kappa q / t) / (kappa q / t) = t * logCosh (kappa q / t) / kappa q := by
          field_simp [hk.ne', ht0.ne']
        dsimp only at hmono
        rw [h1, h2, div_lt_div_iff_of_pos_right hk] at hmono
        exact hmono.le
    linarith
  have ht_kappa : kappa q < t := by
    set u := kappa q / t
    have hu0 : 0 < u := div_pos hk ht0
    have hratio : logCosh u / u = logCosh (kappa q / 3) / kappa q := by
      rw [← ht_eq]
      have hu_def : u = kappa q / t := rfl
      rw [hu_def]
      field_simp [hk.ne', ht0.ne']
    have hlt_third : logCosh u / u < 1 / 3 := by
      rw [hratio, div_lt_iff₀ hk]
      have hcosh_lt : Real.cosh (kappa q / 3) < Real.exp (kappa q / 3) := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (-(kappa q / 3)) < Real.exp (kappa q / 3) :=
          Real.exp_lt_exp.mpr (by linarith)
        linarith
      have hlog : logCosh (kappa q / 3) < kappa q / 3 := by
        unfold logCosh
        calc Real.log (Real.cosh (kappa q / 3)) < Real.log (Real.exp (kappa q / 3)) :=
              Real.log_lt_log (Real.cosh_pos _) hcosh_lt
          _ = kappa q / 3 := Real.log_exp _
      linarith
    have h1_gt : (1 : ℝ) / 3 < logCosh 1 / 1 := by
      rw [div_one]
      unfold logCosh
      rw [lt_log_iff_exp_lt (Real.cosh_pos 1)]
      have he_lo : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have he_hi : Real.exp 1 < 2.72 := by
        have := Real.exp_one_lt_d9; linarith
      have hcosh1 : (1.5 : ℝ) < Real.cosh 1 := by
        rw [Real.cosh_eq, Real.exp_neg]
        have hinv : (2.72 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
          inv_strictAnti₀ (by positivity) he_hi
        nlinarith
      have hexp_third : Real.exp (1 / 3 : ℝ) < 1.5 := by
        have hcube : (Real.exp (1 / 3 : ℝ)) ^ 3 < (1.5 : ℝ) ^ 3 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith
        nlinarith [Real.exp_pos (1 / 3 : ℝ), sq_nonneg (Real.exp (1 / 3 : ℝ))]
      linarith
    have hu_lt_1 : u < 1 := by
      by_contra hge
      push_neg at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [← heq] at hlt_third; linarith
      · have := strictMonoOn_logCosh_div (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hu0) hlt
        linarith
    rw [div_lt_one ht0] at hu_lt_1
    exact hu_lt_1
  rw [L_bsc_eq_two_kappa]
  constructor <;> linarith

/-- Rate threshold ordering: `R_tan(q) < R₃(q) < R_crit(q)` for all `q ∈ (0, 1/2)`. -/
theorem rate_thresholds_ordered {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    R_tan_bsc q < R_3 q ∧ R_3 q < R_crit q := by
  have hρ8 := (rhoStar_gt_max hq0 hq1).1
  unfold R_tan_bsc R_3 R_crit
  rw [E0_deriv_eq_RParam hq0 (by linarith) (by linarith),
      E0_deriv_eq_RParam hq0 (by linarith) (by norm_num),
      E0_deriv_eq_RParam hq0 (by linarith) (by norm_num)]
  constructor
  · exact strictAntiOn_RParam hq0 hq1 (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 1 + 3))
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
  · exact strictAntiOn_RParam hq0 hq1 (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 1 + 1))
      (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 1 + 3)) (by norm_num)

end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
