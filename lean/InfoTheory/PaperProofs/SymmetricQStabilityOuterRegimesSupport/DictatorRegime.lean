import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.GaussianPhase

/-!
# Lemma 2 (`lem:dictator-leading`) and Theorem 5 (`thm:dictator-finite-q`)

Exact finite-`q` dictator optimality on the outer band `0 < q ρ ≤ 3 / 2`:
- Lemma 2 (`lem_dictator_leading`): Leading-order dictator stability
  `log cosh c - ∑ log cosh(c a_i) ≥ min(2 δ(f)^2 sech^4(3/2), 6 × 10^{-4}) c^2`
  for all `0 < c ≤ 3 / 2`, and `V(c) = log cosh c`.
- Theorem 5 (`thm_dictator_finite_q`): Uniform finite-`q` dictator optimality
  `S_q(g, ρ) ≤ ((1+ρ)/2)^q + ((1-ρ)/2)^q` for all `q ≥ q_0`, `0 < ρ ≤ 3/(2q)`,
  with equality iff `g` is a dictator or anti-dictator.
-/

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

open scoped BigOperators

/-! ### 1. Certified `CF` and `log cosh` Rational Bounds -/

private lemma exp_quad_lower' {y : ℝ} (hy : 0 ≤ y) :
    (∑ k ∈ Finset.range 11, y ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp y :=
  exp_lower_taylor hy 11

private lemma Kpi_lt_hi : Kpi < 0.05759 := by
  unfold Kpi
  have hpi_lo := pi_gt_lo
  have hpi_hi := pi_lt_hi
  have hpi2_lo : (3.14159265 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (3.14159266 : ℝ) ^ 2 := by nlinarith
  have hpi4_lo : (3.14159265 : ℝ) ^ 4 < Real.pi ^ 4 := by nlinarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Certified bound `CF (47 / 100) < 0.386`. -/
lemma CF_47_100_lt : CF (47 / 100) < 0.386 := by
  unfold CF
  have hmu_hi := mu_lt_hi
  have hpi_lo := pi_gt_lo
  have hpi_hi := pi_lt_hi
  have hKpi_hi := Kpi_lt_hi
  have ht1 : mu / (12 * (1 - (47 / 100 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) < 0.0967 := by
    have hpow : (0.6876 : ℝ) ≤ (1 - (47 / 100 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
      have hsq : (0.6876 : ℝ) ^ 2 ≤ (1 - (47 / 100 : ℝ) ^ 2) ^ 3 := by norm_num
      have hpos : (0 : ℝ) ≤ 1 - (47 / 100 : ℝ) ^ 2 := by norm_num
      have hr : ((1 - (47 / 100 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = (1 - (47 / 100 : ℝ) ^ 2) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]; norm_num
      nlinarith [Real.rpow_nonneg hpos ((3 : ℝ) / 2)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have ht2 : 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * (47 / 100 : ℝ))) *
      Real.exp (-((Real.pi / (2 * (47 / 100 : ℝ))) ^ 2) / 2) < 0.0027 := by
    set t0 : ℝ := Real.pi / (2 * (47 / 100 : ℝ))
    have ht0_lo : 3.3421 < t0 := by dsimp [t0]; rw [lt_div_iff₀ (by norm_num)]; linarith
    have ht0_hi : t0 < 3.3422 := by dsimp [t0]; rw [div_lt_iff₀ (by norm_num)]; linarith
    have hexp_lo : (260 : ℝ) < Real.exp (t0 ^ 2 / 2) := by
      have h1 := exp_lower_taylor (x := 5.584) (by norm_num) 15
      have hsum : (260 : ℝ) < ∑ k ∈ Finset.range 15, (5.584 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
      have hlt : (5.584 : ℝ) < t0 ^ 2 / 2 := by nlinarith
      linarith [Real.exp_lt_exp.mpr hlt]
    have hexp_inv : Real.exp (-(t0 ^ 2) / 2) < (260 : ℝ)⁻¹ := by
      rw [show -(t0 ^ 2) / 2 = -(t0 ^ 2 / 2) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp_lo
    have hpow5 : (2 / Real.pi) ^ 5 < (2 / 3.14159265 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo) (by positivity) (by norm_num)
    have hcoeff : 2 * (2 / Real.pi) ^ 5 * t0 < 2 * (2 / 3.14159265 : ℝ) ^ 5 * 3.3422 := by
      have : 0 < 2 * (2 / Real.pi) ^ 5 := by positivity
      nlinarith
    have hnum : 2 * (2 / 3.14159265 : ℝ) ^ 5 * 3.3422 * (260 : ℝ)⁻¹ < 0.0027 := by norm_num
    nlinarith [Real.exp_pos (-(t0 ^ 2) / 2)]
  have ht3 : 2 * mu * (1 / 6 + Kpi * (47 / 100 : ℝ) ^ 2) < 0.2865 := by
    have hmu_nn : 0 ≤ mu := Real.sqrt_nonneg _
    have hKpi_nn : 0 ≤ Kpi := Kpi_pos.le
    nlinarith
  linarith

/-- Certified bound `CF (1 / 2) < 0.396042`. -/
lemma CF_half_lt : CF (1 / 2) < 0.396042 := by
  unfold CF
  have hmu_hi := mu_lt_hi
  have hpi_lo := pi_gt_lo
  have hpi_hi := pi_lt_hi
  have hKpi_hi := Kpi_lt_hi
  have ht1 : mu / (12 * (1 - (1 / 2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) < 0.10237 := by
    have hpow : (0.649519 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
      have hsq : (0.649519 : ℝ) ^ 2 ≤ (1 - (1 / 2 : ℝ) ^ 2) ^ 3 := by norm_num
      have hpos : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
      have hr : ((1 - (1 / 2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = (1 - (1 / 2 : ℝ) ^ 2) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]; norm_num
      nlinarith [Real.rpow_nonneg hpos ((3 : ℝ) / 2)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have ht2 : 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * (1 / 2 : ℝ))) *
      Real.exp (-((Real.pi / (2 * (1 / 2 : ℝ))) ^ 2) / 2) < 0.004726 := by
    set t0 : ℝ := Real.pi / (2 * (1 / 2 : ℝ))
    have ht0_eq : t0 = Real.pi := by dsimp [t0]; ring
    rw [ht0_eq]
    have hexp_lo : (139.04 : ℝ) < Real.exp (Real.pi ^ 2 / 2) := by
      have h1 := exp_lower_taylor (x := 4.9348) (by norm_num) 17
      have hsum : (139.04 : ℝ) < ∑ k ∈ Finset.range 17, (4.9348 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
      have hlt : (4.9348 : ℝ) < Real.pi ^ 2 / 2 := by nlinarith
      linarith [Real.exp_lt_exp.mpr hlt]
    have hexp_inv : Real.exp (-(Real.pi ^ 2) / 2) < (139.04 : ℝ)⁻¹ := by
      rw [show -(Real.pi ^ 2) / 2 = -(Real.pi ^ 2 / 2) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp_lo
    have hpow4 : (2 / Real.pi) ^ 4 < (2 / 3.14159265 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo) (by positivity) (by norm_num)
    have hrew : 2 * (2 / Real.pi) ^ 5 * Real.pi = 4 * (2 / Real.pi) ^ 4 := by
      field_simp [Real.pi_pos.ne']; ring
    rw [hrew]
    have hnum : 4 * (2 / 3.14159265 : ℝ) ^ 4 * (139.04 : ℝ)⁻¹ < 0.004726 := by norm_num
    nlinarith [Real.exp_pos (-(Real.pi ^ 2) / 2)]
  have ht3 : 2 * mu * (1 / 6 + Kpi * (1 / 2 : ℝ) ^ 2) < 0.288945 := by
    have hmu_nn : 0 ≤ mu := Real.sqrt_nonneg _
    have hKpi_nn : 0 ≤ Kpi := Kpi_pos.le
    nlinarith
  linarith

/-- Helper: certify `a < log (cosh c)` via `exp a < (L + U⁻¹) / 2 ≤ cosh c` from 10-term Taylor bounds. -/
private lemma log_cosh_gt_of_taylor {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ha11 : a < 12) (hc11 : c < 12)
    (hcmp : (∑ k ∈ Finset.range 11, a ^ k / (Nat.factorial k : ℝ)) +
        a ^ 11 / (Nat.factorial 11 : ℝ) / (1 - a / 12) <
      ((∑ k ∈ Finset.range 11, c ^ k / (Nat.factorial k : ℝ)) +
        ((∑ k ∈ Finset.range 11, c ^ k / (Nat.factorial k : ℝ)) +
          c ^ 11 / (Nat.factorial 11 : ℝ) / (1 - c / 12))⁻¹) / 2) :
    a < Real.log (Real.cosh c) := by
  rw [Real.lt_log_iff_exp_lt (Real.cosh_pos c), Real.cosh_eq, Real.exp_neg]
  have h11 : ((11 : ℕ) : ℝ) + 1 = 12 := by norm_num
  have h1 := exp_upper_taylor ha 11 (by rw [h11]; linarith)
  have h2 := exp_lower_taylor hc 11
  have h3 := exp_upper_taylor hc 11 (by rw [h11]; linarith)
  rw [h11] at h1 h3
  have hinv : ((∑ k ∈ Finset.range 11, c ^ k / (Nat.factorial k : ℝ)) +
      c ^ 11 / (Nat.factorial 11 : ℝ) / (1 - c / 12))⁻¹ ≤ (Real.exp c)⁻¹ :=
    inv_anti₀ (Real.exp_pos c) h3
  linarith

private lemma log_cosh_27_20_gt : (0.7218 : ℝ) < Real.log (Real.cosh (27 / 20)) :=
  log_cosh_gt_of_taylor (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero])

private lemma log_cosh_28_20_gt : (0.7658 : ℝ) < Real.log (Real.cosh (28 / 20)) :=
  log_cosh_gt_of_taylor (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero])

private lemma log_cosh_29_20_gt : (0.8104 : ℝ) < Real.log (Real.cosh (29 / 20)) :=
  log_cosh_gt_of_taylor (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero])

private lemma log_cosh_3_2_gt : (0.855438 : ℝ) < Real.log (Real.cosh (3 / 2)) :=
  log_cosh_gt_of_taylor (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero])

/-- `c ↦ log(cosh c) / c^2` is antitone on `(0, ∞)`. -/
lemma log_cosh_div_sq_antitone :
    AntitoneOn (fun c : ℝ => Real.log (Real.cosh c) / c ^ 2) (Set.Ioi 0) := by
  have hsinh_ge : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
    have hd : ∀ s : ℝ, HasDerivAt (fun x => Real.sinh x - x) (Real.cosh s - 1) s := fun s =>
      (Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id' s)
    have hmono : MonotoneOn (fun x => Real.sinh x - x) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s _ => by rw [(hd s).deriv]; nlinarith [Real.cosh_sq_sub_sinh_sq s, sq_nonneg (Real.sinh s), Real.cosh_pos s])
    have h0 : Real.sinh 0 - 0 ≤ Real.sinh t - t :=
      hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    rw [Real.sinh_zero, sub_zero] at h0; linarith
  have hnum_nonpos : ∀ c : ℝ, 0 ≤ c → c * Real.tanh c - 2 * Real.log (Real.cosh c) ≤ 0 := fun c hc => by
    have hd_tanh : ∀ s : ℝ, HasDerivAt Real.tanh (1 / Real.cosh s ^ 2) s := fun s => by
      have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
      have heq : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
      rw [heq] at h; convert h using 1
      field_simp [(Real.cosh_pos s).ne']; nlinarith [Real.cosh_sq_sub_sinh_sq s]
    have hd : ∀ s : ℝ, HasDerivAt (fun x => x * Real.tanh x - 2 * Real.log (Real.cosh x))
        (s / Real.cosh s ^ 2 - Real.tanh s) s := fun s => by
      have h1 := (hasDerivAt_id' s).fun_mul (hd_tanh s)
      have h2 : HasDerivAt (fun x => 2 * Real.log (Real.cosh x)) (2 * Real.tanh s) s := by
        convert ((Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne').const_mul 2 using 1
        rw [Real.tanh_eq_sinh_div_cosh]
      convert h1.fun_sub h2 using 1; ring
    have hanti : AntitoneOn (fun x => x * Real.tanh x - 2 * Real.log (Real.cosh x)) (Set.Icc 0 c) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 c)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hd s).deriv]
          have hs0 : 0 ≤ s := (interior_subset hs).1
          have h2s := hsinh_ge (2 * s) (by linarith)
          have hdbl : Real.sinh (2 * s) = 2 * Real.sinh s * Real.cosh s := by rw [two_mul, Real.sinh_add]; ring
          rw [Real.tanh_eq_sinh_div_cosh, sub_nonpos, div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos s)) (Real.cosh_pos s)]
          nlinarith [Real.cosh_pos s, hdbl])
    have h0 : c * Real.tanh c - 2 * Real.log (Real.cosh c) ≤ 0 * Real.tanh 0 - 2 * Real.log (Real.cosh 0) :=
      hanti (Set.left_mem_Icc.mpr hc) (Set.right_mem_Icc.mpr hc) hc
    simp at h0; linarith
  have hd : ∀ c ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x => Real.log (Real.cosh x) / x ^ 2)
      ((c * Real.tanh c - 2 * Real.log (Real.cosh c)) / c ^ 3) c := fun c hc => by
    have hc_pos : 0 < c := Set.mem_Ioi.mp hc
    have h1 : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh c) c := by
      convert (Real.hasDerivAt_cosh c).log (Real.cosh_pos c).ne' using 1
      rw [Real.tanh_eq_sinh_div_cosh]
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * c) c := by
      convert hasDerivAt_pow 2 c using 1; ring
    convert h1.fun_div h2 (pow_ne_zero 2 hc_pos.ne') using 1
    field_simp [hc_pos.ne']
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun c hc => (hd c hc).continuousAt.continuousWithinAt)
    (fun c hc => (hd c (interior_subset hc)).differentiableAt.differentiableWithinAt)
    (fun c hc => by
      rw [interior_Ioi] at hc; rw [(hd c hc).deriv]
      have hc_pos : 0 < c := Set.mem_Ioi.mp hc
      exact div_nonpos_of_nonpos_of_nonneg (hnum_nonpos c hc_pos.le) (pow_nonneg hc_pos.le 3))

/-! ### 2. Lemma 2 (`lem:dictator-leading`): Leading-Order Dictator Stability -/

/-- For `c > 0` and `s ∈ (-1, 1)`, `log cosh c - (c s - I(s)) ≥ (1/2) (tanh c - s)^2`. -/
private lemma log_cosh_sub_legendre_ge {c s : ℝ} (hs : |s| < 1) :
    (Real.tanh c - s) ^ 2 / 2 ≤ Real.log (Real.cosh c) - (c * s - binEntI s) := by
  set t0 : ℝ := Real.tanh c
  have ht0_abs : |t0| < 1 := abs_tanh_lt_one c
  have hI_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt binEntI (Real.log ((1 + u) / (1 - u)) / 2) u := fun u hu => by
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have hda : HasDerivAt (fun x => ((1 + x) / 2) * Real.log (1 + x))
        ((1 / 2) * Real.log (1 + u) + 1 / 2) u := by
      have ha : HasDerivAt (fun x => (1 + x) / 2) (1 / 2) u := by
        convert ((hasDerivAt_id' u).const_add 1).div_const 2 using 1
      have hb : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u := by
        convert ((hasDerivAt_id' u).const_add 1).log h1p.ne' using 1
      convert ha.fun_mul hb using 1; field_simp [h1p.ne']
    have hdb : HasDerivAt (fun x => ((1 - x) / 2) * Real.log (1 - x))
        (-(1 / 2) * Real.log (1 - u) - 1 / 2) u := by
      have ha : HasDerivAt (fun x => (1 - x) / 2) (-(1 / 2)) u := by
        convert ((hasDerivAt_id' u).const_sub 1).div_const 2 using 1; ring
      have hb : HasDerivAt (fun x => Real.log (1 - x)) (-(1 / (1 - u))) u := by
        convert ((hasDerivAt_id' u).const_sub 1).log h1m.ne' using 1; ring
      convert ha.fun_mul hb using 1; field_simp [h1m.ne']; ring
    have hsum := hda.fun_add hdb
    have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
      Real.log_div h1p.ne' h1m.ne'
    have hdef : binEntI = fun x => ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) := rfl
    rw [hdef]; convert hsum using 1; rw [hlog]; ring
  -- Define `φ(u) = (c u - I(u)) + (u - t0)^2 / 2` on `(-1, 1)`; `φ(t0) = log cosh c` and `φ'(u) = (c - atanh u) + (u - t0)`
  -- Since `(atanh u - u)' = 1/(1 - u^2) - 1 ≥ 0`, `atanh u - u` is increasing, so `φ'(u) ≥ 0` for `u ≤ t0` and `φ'(u) ≤ 0` for `u ≥ t0`!
  have hatanh_t0 : Real.log ((1 + t0) / (1 - t0)) / 2 = c := by
    have h1 : (1 + t0) / (1 - t0) = Real.exp (2 * c) := by
      dsimp [t0]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : 0 < Real.exp c + Real.exp (-c) := by positivity
      have hpos2 : 0 < Real.exp (-c) := Real.exp_pos _
      rw [show (2 : ℝ) * c = c + c by ring, Real.exp_add]
      field_simp [hpos.ne', hpos2.ne']
      have hmul : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    rw [h1, Real.log_exp]; ring
  have hmono_at : MonotoneOn (fun u => Real.log ((1 + u) / (1 - u)) / 2 - u) (Set.Ioo (-1 : ℝ) 1) := by
    have hd : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)) / 2 - x) (u ^ 2 / (1 - u ^ 2)) u := fun u hu => by
      have h1p : 0 < 1 + u := by linarith [hu.1]
      have h1m : 0 < 1 - u := by linarith [hu.2]
      have hdiv : HasDerivAt (fun x => (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u := by
        convert ((hasDerivAt_id' u).const_add 1).fun_div ((hasDerivAt_id' u).const_sub 1) h1m.ne' using 1
        field_simp [h1m.ne']; ring
      have hlog := (hdiv.log (div_pos h1p h1m).ne').div_const 2
      convert hlog.fun_sub (hasDerivAt_id' u) using 1
      field_simp [h1p.ne', h1m.ne', (show 1 - u ^ 2 ≠ 0 by nlinarith [hu.1, hu.2])]; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ioo] at hu; rw [(hd u hu).deriv]
        exact div_nonneg (sq_nonneg u) (by nlinarith [hu.1, hu.2]))
  -- Show `φ(s) ≤ φ(t0) = log cosh c`
  let φ : ℝ → ℝ := fun u => c * u - binEntI u + (u - t0) ^ 2 / 2
  have hφ_t0 : φ t0 = Real.log (Real.cosh c) := by
    dsimp [φ]; rw [sub_self, zero_pow two_ne_zero, zero_div, add_zero]
    have hleg := (legendre_log_cosh c).2.2
    dsimp [t0]; linarith
  have hφ_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt φ ((c - t0) - (Real.log ((1 + u) / (1 - u)) / 2 - u)) u := fun u hu => by
    dsimp [φ]
    have h1 := ((hasDerivAt_id' u).const_mul c).fun_sub (hI_deriv u hu)
    have h2 : HasDerivAt (fun x => (x - t0) ^ 2 / 2) (u - t0) u := by
      convert (((hasDerivAt_id' u).sub_const t0).pow 2).div_const 2 using 1; ring
    convert h1.fun_add h2 using 1; ring
  have hs_mem : s ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hs
  have ht0_mem : t0 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp ht0_abs
  have hle : φ s ≤ φ t0 := by
    rcases le_or_gt s t0 with hst | hts
    · have hmono : MonotoneOn φ (Set.Icc s t0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc s t0)
          (fun u hu => (hφ_deriv u ⟨by linarith [hu.1, hs_mem.1], by linarith [hu.2, ht0_mem.2]⟩).continuousAt.continuousWithinAt)
          (fun u hu => (hφ_deriv u ⟨by linarith [(interior_subset hu).1, hs_mem.1],
            by linarith [(interior_subset hu).2, ht0_mem.2]⟩).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hum : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(interior_subset hu).1, hs_mem.1],
              by linarith [(interior_subset hu).2, ht0_mem.2]⟩
            rw [(hφ_deriv u hum).deriv]
            have hle_at := hmono_at hum ht0_mem (interior_subset hu).2
            dsimp at hle_at; rw [hatanh_t0] at hle_at; linarith)
      exact hmono (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
    · have hanti : AntitoneOn φ (Set.Icc t0 s) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t0 s)
          (fun u hu => (hφ_deriv u ⟨by linarith [hu.1, ht0_mem.1], by linarith [hu.2, hs_mem.2]⟩).continuousAt.continuousWithinAt)
          (fun u hu => (hφ_deriv u ⟨by linarith [(interior_subset hu).1, ht0_mem.1],
            by linarith [(interior_subset hu).2, hs_mem.2]⟩).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hum : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(interior_subset hu).1, ht0_mem.1],
              by linarith [(interior_subset hu).2, hs_mem.2]⟩
            rw [(hφ_deriv u hum).deriv]
            have hle_at := hmono_at ht0_mem hum (interior_subset hu).1
            dsimp at hle_at; rw [hatanh_t0] at hle_at; linarith)
      exact hanti (Set.left_mem_Icc.mpr hts.le) (Set.right_mem_Icc.mpr hts.le) hts.le
  rw [hφ_t0] at hle; dsimp [φ] at hle
  linarith [show (t0 - s) ^ 2 = (s - t0) ^ 2 by ring]

set_option maxHeartbeats 400000 in
/-- Legendre dual upper bound `∑ log cosh(c a_i) ≤ c E|∑ tanh(c |a_i|) X_i| - ∑ I(tanh(c |a_i|))`. -/
private lemma legendre_abs_bound {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f) {c : ℝ} (hc0 : 0 < c) :
    let s : Fin n → ℝ := fun i => Real.tanh (c * |deg1Coeff f i|)
    ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤
      c * expect (fun x : BoolCube n => |∑ i : Fin n, s i * bitSign (x i)|) -
      ∑ i : Fin n, binEntI (s i) := by
  intro s
  set s' : Fin n → ℝ := fun i => Real.tanh (c * deg1Coeff f i)
  have hleg : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤
      c * expect (fun x : BoolCube n => |∑ i : Fin n, s' i * bitSign (x i)|) -
      ∑ i : Fin n, binEntI (s' i) := by
    have h1 : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) =
        c * expect (fun x : BoolCube n => f x * ∑ i : Fin n, s' i * bitSign (x i)) -
        ∑ i : Fin n, binEntI (s' i) := by
      have hsum : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) =
          ∑ i : Fin n, (s' i * (c * deg1Coeff f i) - binEntI (s' i)) :=
        Finset.sum_congr rfl fun i _ => (legendre_log_cosh _).2.2.symm
      rw [hsum, Finset.sum_sub_distrib]; congr 1
      have hexp : expect (fun x : BoolCube n => f x * ∑ i : Fin n, s' i * bitSign (x i)) =
          ∑ i : Fin n, s' i * deg1Coeff f i := by
        have hrew : (fun x : BoolCube n => f x * ∑ i : Fin n, s' i * bitSign (x i)) =
            fun x => ∑ i : Fin n, s' i * (f x * bitSign (x i)) := by
          ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew, expect_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [expect_mul_left]; congr 1; unfold deg1Coeff fourierCoeff chi; simp
      rw [hexp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; gcongr
    refine expect_mono fun x => ?_
    have hfx := abs_eq_one_of_isBalancedSign hf x
    calc f x * ∑ i : Fin n, s' i * bitSign (x i)
        ≤ |f x * ∑ i : Fin n, s' i * bitSign (x i)| := le_abs_self _
      _ = |∑ i : Fin n, s' i * bitSign (x i)| := by rw [abs_mul, hfx, one_mul]
  have hI_eq : ∑ i : Fin n, binEntI (s' i) = ∑ i : Fin n, binEntI (s i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_or_gt 0 (deg1Coeff f i) with h | h
    · dsimp [s', s]; rw [abs_of_nonneg h]
    · dsimp [s', s]; rw [abs_of_neg h, mul_neg]
      have hneg : Real.tanh (-(c * deg1Coeff f i)) = -Real.tanh (c * deg1Coeff f i) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]; ring
      rw [hneg]; unfold binEntI; ring_nf
  have hE_eq : expect (fun x : BoolCube n => |∑ i : Fin n, s' i * bitSign (x i)|) =
      expect (fun x : BoolCube n => |∑ i : Fin n, s i * bitSign (x i)|) := by
    let flip : BoolCube n ≃ BoolCube n :=
      { toFun := fun x i => if 0 ≤ deg1Coeff f i then x i else !x i
        invFun := fun x i => if 0 ≤ deg1Coeff f i then x i else !x i
        left_inv := fun x => by ext i; dsimp; split_ifs <;> simp
        right_inv := fun x => by ext i; dsimp; split_ifs <;> simp }
    unfold expect; apply congr_arg (((2 : ℝ) ^ n)⁻¹ * ·)
    rw [← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun x _ => ?_
    apply congr_arg abs
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ deg1Coeff f i
    · have hfl : flip x i = x i := by dsimp [flip]; exact if_pos h
      rw [hfl]; dsimp [s', s]; rw [abs_of_nonneg h]
    · have hfl : flip x i = !x i := by dsimp [flip]; exact if_neg h
      rw [hfl]; push Not at h
      have hneg : Real.tanh (c * |deg1Coeff f i|) = -Real.tanh (c * deg1Coeff f i) := by
        rw [abs_of_neg h, mul_neg, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]; ring
      rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;> simp [s', s, hneg, hx, bitSign]
  rw [← hI_eq, ← hE_eq]; linarith

set_option maxHeartbeats 1200000 in
/-- **Lemma 2 (`lem:dictator-leading`)**: Leading-order dictator stability for all `0 < c ≤ 3 / 2`,
    and `V(c) = log cosh c` on `(0, 3 / 2]`. -/
theorem lem_dictator_leading {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 3 / 2) :
    (∀ (n : ℕ) (hn : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
      min (2 * (deltaDist hn f) ^ 2 / (Real.cosh (3 / 2)) ^ 4) (6 / 10000 : ℝ) * c ^ 2 ≤
        Real.log (Real.cosh c) - ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))) ∧
    V c = Real.log (Real.cosh c) := by
  have hpart1 : ∀ (n : ℕ) (hn : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
      min (2 * (deltaDist hn f) ^ 2 / (Real.cosh (3 / 2)) ^ 4) (6 / 10000 : ℝ) * c ^ 2 ≤
        Real.log (Real.cosh c) - ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) := by
    intro n hn f hf
    set δ := deltaDist hn f
    set s : Fin n → ℝ := fun i => Real.tanh (c * |deg1Coeff f i|)
    have hs_nn : ∀ i : Fin n, 0 ≤ s i := fun i => by
      dsimp [s]; rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hc0.le (abs_nonneg _))) (Real.cosh_pos _).le
    have hs_lt1 : ∀ i : Fin n, s i < 1 := fun i => (abs_lt.mp (abs_tanh_lt_one _)).2
    have hH_le_D : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤
        c * expect (fun x : BoolCube n => |∑ i : Fin n, s i * bitSign (x i)|) -
        ∑ i : Fin n, binEntI (s i) := legendre_abs_bound hf hc0
    -- Pick `i0 : Fin n` maximizing `|deg1Coeff f i|` (and hence `s i`)
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn⟩⟩
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |deg1Coeff f i|) hne
    have hsup_eq : Finset.univ.sup' hne (fun i => |deg1Coeff f i|) = |deg1Coeff f i0| :=
      le_antisymm (Finset.sup'_le _ _ fun i hi => hi0_max i hi) (Finset.le_sup' (fun i => |deg1Coeff f i|) (Finset.mem_univ i0))
    have ha0_eq : |deg1Coeff f i0| = 1 - 2 * δ := by
      dsimp [δ]; unfold deltaDist; rw [hsup_eq]; ring
    have hs_max : ∀ i : Fin n, s i ≤ s i0 := fun i => by
      dsimp [s]
      have hmono_tanh : Monotone Real.tanh := by
        intro a b hab
        have hd : ∀ u : ℝ, HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := fun u => by
          have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
          have heq : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
          rw [heq] at h; convert h using 1; field_simp [(Real.cosh_pos u).ne']; nlinarith [Real.cosh_sq_sub_sinh_sq u]
        exact monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt) (fun u => by rw [(hd u).deriv]; positivity) hab
      exact hmono_tanh (mul_le_mul_of_nonneg_left (hi0_max i (Finset.mem_univ i)) hc0.le)
    -- Trivial case `s i0 = 0`
    by_cases hs0 : s i0 = 0
    · have hall0 : ∀ i : Fin n, s i = 0 := fun i => le_antisymm (hs0 ▸ hs_max i) (hs_nn i)
      have hH0 : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤ 0 := by
        have hI0 : ∑ i : Fin n, binEntI (s i) = 0 := Finset.sum_eq_zero fun i _ => by rw [hall0 i]; simp [binEntI]
        have hE0 : expect (fun x : BoolCube n => |∑ i : Fin n, s i * bitSign (x i)|) = 0 := by
          simp [hall0, expect_const]
        rw [hE0, hI0, mul_zero, sub_zero] at hH_le_D; exact hH_le_D
      have hlc_ge : (0.855438 : ℝ) / (3 / 2 : ℝ) ^ 2 ≤ Real.log (Real.cosh c) / c ^ 2 := by
        have hanti := log_cosh_div_sq_antitone (Set.mem_Ioi.mpr hc0) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3 / 2)) hc1
        have h32 := log_cosh_3_2_gt
        have : (0.855438 : ℝ) / (3 / 2 : ℝ) ^ 2 < Real.log (Real.cosh (3 / 2)) / (3 / 2 : ℝ) ^ 2 :=
          div_lt_div_of_pos_right h32 (by norm_num)
        linarith
      have hlc_c2 : (6 / 10000 : ℝ) * c ^ 2 ≤ Real.log (Real.cosh c) := by
        have h1 : (6 / 10000 : ℝ) ≤ Real.log (Real.cosh c) / c ^ 2 := by linarith
        exact (le_div_iff₀ (sq_pos_of_pos hc0)).mp h1
      have hmin : min (2 * δ ^ 2 / Real.cosh (3 / 2) ^ 4) (6 / 10000 : ℝ) ≤ 6 / 10000 := min_le_right _ _
      nlinarith [sq_nonneg c]
    have hs1_pos : 0 < s i0 := lt_of_le_of_ne (hs_nn i0) (Ne.symm hs0)
    -- `y^2 = ∑_{i ≠ i0} s_i^2`, `r = √(s_{i0}^2 + y^2) > 0`, `b_i = s_i / r`
    set y2 : ℝ := ∑ i ∈ Finset.univ.erase i0, s i ^ 2
    have hy2_nn : 0 ≤ y2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_sq : ∑ i : Fin n, s i ^ 2 = s i0 ^ 2 + y2 := (Finset.add_sum_erase Finset.univ (fun i => s i ^ 2) (Finset.mem_univ i0)).symm
    set r : ℝ := Real.sqrt (∑ i : Fin n, s i ^ 2)
    have hr2 : r ^ 2 = s i0 ^ 2 + y2 := by rw [Real.sq_sqrt (by rw [hsum_sq]; positivity), hsum_sq]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by rw [hsum_sq]; positivity)
    set b : Fin n → ℝ := fun i => s i / r
    have hb_unit : ∑ i : Fin n, b i ^ 2 = 1 := by
      dsimp [b]; simp_rw [div_pow, ← Finset.sum_div]
      rw [hr2, ← hsum_sq]; exact div_self (by rw [hsum_sq]; positivity)
    have hE_scale : expect (fun x : BoolCube n => |∑ i : Fin n, s i * bitSign (x i)|) =
        r * expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) := by
      rw [← expect_mul_left]; congr 1; ext x
      rw [← abs_of_pos hr_pos, ← abs_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by dsimp [b]; field_simp [hr_pos.ne']
    -- Large-`b_*` bound `E|∑ s_i X_i| ≤ s_{i0} + y^2 / (4 s_{i0})`
    have hE_large : expect (fun x : BoolCube n => |∑ i : Fin n, s i * bitSign (x i)|) ≤
        s i0 + y2 / (4 * s i0) := by
      have hb0_pos : 0 < b i0 := div_pos hs1_pos hr_pos
      have hrad := rademacher_large_bstar b hb_unit i0 (by rwa [abs_of_pos hb0_pos])
      rw [abs_of_pos hb0_pos] at hrad
      rw [hE_scale]
      have hmul := mul_le_mul_of_nonneg_left hrad hr_pos.le
      have hEq : r * ((3 / 4 : ℝ) * b i0 + 1 / (4 * b i0)) = s i0 + y2 / (4 * s i0) := by
        dsimp [b]; field_simp [hr_pos.ne', hs1_pos.ne']; nlinarith [hr2]
      linarith
    -- **Case A**: `s i0 ≥ c / 2`
    by_cases hcaseA : c / 2 ≤ s i0
    · have hI_rest : y2 / 2 ≤ ∑ i ∈ Finset.univ.erase i0, binEntI (s i) := by
        dsimp [y2]; rw [Finset.sum_div]
        exact Finset.sum_le_sum fun i _ => binEntI_ge_half_sq ⟨by linarith [hs_nn i], (hs_lt1 i).le⟩
      have hI_split : ∑ i : Fin n, binEntI (s i) = binEntI (s i0) + ∑ i ∈ Finset.univ.erase i0, binEntI (s i) :=
        (Finset.add_sum_erase Finset.univ (fun i => binEntI (s i)) (Finset.mem_univ i0)).symm
      have hD_le : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤ c * s i0 - binEntI (s i0) := by
        have h1 : c * (y2 / (4 * s i0)) ≤ y2 / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
        have h2 := mul_le_mul_of_nonneg_left hE_large hc0.le
        linarith
      have hleg_gap := log_cosh_sub_legendre_ge (c := c) (s := s i0) (abs_lt.mpr ⟨by linarith [hs_nn i0], hs_lt1 i0⟩)
      -- `tanh c - tanh(c(1 - 2δ)) ≥ 2 c δ / cosh(3/2)^2` by MVT
      have hδ_nn : 0 ≤ δ := by
        have ha_le1 : |deg1Coeff f i0| ≤ 1 := by
          have hsq : deg1Coeff f i0 ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (f := fun j => deg1Coeff f j ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i0)) (W1_le_one hf)
          nlinarith [sq_abs (deg1Coeff f i0), abs_nonneg (deg1Coeff f i0)]
        linarith
      have hdiff_tanh : 2 * c * δ / Real.cosh (3 / 2) ^ 2 ≤ Real.tanh c - s i0 := by
        dsimp [s]; rw [ha0_eq]
        rcases eq_or_lt_of_le hδ_nn with h0 | hpos
        · rw [← h0]; simp
        · have hlt : c * (1 - 2 * δ) < c := by nlinarith
          have hd_tanh : ∀ u : ℝ, HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := fun u => by
            have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
            have heq : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
            rw [heq] at h; convert h using 1; field_simp [(Real.cosh_pos u).ne']; nlinarith [Real.cosh_sq_sub_sinh_sq u]
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun u => 1 / Real.cosh u ^ 2) hlt
            (fun u _ => (hd_tanh u).continuousAt.continuousWithinAt) (fun u _ => hd_tanh u)
          rw [eq_div_iff (by linarith)] at hslope
          have hξ_nn : 0 ≤ ξ := by
            have : 0 ≤ 1 - 2 * δ := by linarith [abs_nonneg (deg1Coeff f i0)]
            nlinarith [hξ.1]
          have hcosh_le : Real.cosh ξ ≤ Real.cosh (3 / 2) := by
            have hmono_c : MonotoneOn Real.cosh (Set.Ici 0) :=
              monotoneOn_of_deriv_nonneg (convex_Ici 0)
                (fun u _ => (Real.hasDerivAt_cosh u).continuousAt.continuousWithinAt)
                (fun u _ => (Real.hasDerivAt_cosh u).differentiableAt.differentiableWithinAt)
                (fun u hu => by rw [(Real.hasDerivAt_cosh u).deriv]; exact Real.sinh_nonneg_iff.mpr (interior_subset hu))
            exact hmono_c hξ_nn (by norm_num) (by linarith [hξ.2])
          have hsech : 1 / Real.cosh (3 / 2) ^ 2 ≤ 1 / Real.cosh ξ ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (Real.cosh_pos ξ))
              (pow_le_pow_left₀ (Real.cosh_pos ξ).le hcosh_le 2)
          have hlen : c - c * (1 - 2 * δ) = 2 * c * δ := by ring
          rw [hlen] at hslope
          have hmul := mul_le_mul_of_nonneg_right hsech (by positivity : 0 ≤ 2 * c * δ)
          linarith [show 1 / Real.cosh (3 / 2) ^ 2 * (2 * c * δ) = 2 * c * δ / Real.cosh (3 / 2) ^ 2 by ring]
      have hsq_gap : 2 * δ ^ 2 / Real.cosh (3 / 2) ^ 4 * c ^ 2 ≤ (Real.tanh c - s i0) ^ 2 / 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hdiff_tanh 2
        have hEq : (2 * c * δ / Real.cosh (3 / 2) ^ 2) ^ 2 / 2 = 2 * δ ^ 2 / Real.cosh (3 / 2) ^ 4 * c ^ 2 := by ring
        linarith
      have hmin := min_le_left (2 * δ ^ 2 / Real.cosh (3 / 2) ^ 4) (6 / 10000 : ℝ)
      nlinarith [sq_nonneg c]
    -- **Case B**: `s i0 < c / 2`
    push Not at hcaseA
    suffices hB : (6 / 10000 : ℝ) * c ^ 2 ≤
        Real.log (Real.cosh c) - ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) by
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg c)) hB
    -- Subrange 1: `0 < c ≤ 27 / 20` (cutoff `b_1 = 47 / 100`)
    by_cases hc_sub1 : c ≤ 27 / 20
    · have hlc_lo : (0.396049 : ℝ) ≤ Real.log (Real.cosh c) / c ^ 2 := by
        have hanti := log_cosh_div_sq_antitone (Set.mem_Ioi.mpr hc0) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 27 / 20)) hc_sub1
        have h27 := log_cosh_27_20_gt
        have : (0.396049 : ℝ) < Real.log (Real.cosh (27 / 20)) / (27 / 20 : ℝ) ^ 2 := by
          rw [lt_div_iff₀ (by norm_num)]; linarith
        linarith
      have hI_quad : r ^ 2 / 2 ≤ ∑ i : Fin n, binEntI (s i) := by
        rw [hr2, ← hsum_sq, Finset.sum_div]
        exact Finset.sum_le_sum fun i _ => binEntI_ge_half_sq ⟨by linarith [hs_nn i], (hs_lt1 i).le⟩
      -- Either `b i0 ≤ 47/100` or `b i0 > 47/100`
      have hD_le : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤ (0.3911 : ℝ) * c ^ 2 := by
        by_cases hb1 : b i0 ≤ 47 / 100
        · have hb_all : ∀ i : Fin n, |b i| ≤ 47 / 100 := fun i => by
            rw [abs_of_nonneg (div_nonneg (hs_nn i) hr_pos.le)]
            exact le_trans (div_le_div_of_nonneg_right (hs_max i) hr_pos.le) hb1
          have had := thm_rademacher_adaptive b hb_unit (b0 := 47 / 100) (by norm_num) (by norm_num) hb_all
          have hQb_le : ∑ i : Fin n, b i ^ 4 ≤ (47 / 100 : ℝ) ^ 2 := by
            calc ∑ i : Fin n, b i ^ 4
                ≤ ∑ i : Fin n, (47 / 100 : ℝ) ^ 2 * b i ^ 2 := Finset.sum_le_sum fun i _ => by
                  have h2 := pow_le_pow_left₀ (abs_nonneg (b i)) (hb_all i) 2
                  rw [sq_abs] at h2; nlinarith [sq_nonneg (b i)]
              _ = (47 / 100 : ℝ) ^ 2 * ∑ i : Fin n, b i ^ 2 := (Finset.mul_sum _ _ _).symm
              _ = (47 / 100 : ℝ) ^ 2 := by rw [hb_unit, mul_one]
          have hCF := CF_47_100_lt
          have hmu := mu_lt_hi
          have hE_bd : expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) ≤ 0.8832 := by
            have h1 : CF (47 / 100) * ∑ i : Fin n, b i ^ 4 ≤ 0.386 * (47 / 100 : ℝ) ^ 2 :=
              mul_le_mul hCF.le hQb_le (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
            nlinarith
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_bd hr_pos.le) hc0.le
          rw [← hE_scale] at h2
          nlinarith [sq_nonneg (r - 0.8832 * c)]
        · push Not at hb1
          -- `y2 ≤ k1 * s i0^2` with `k1 = (100/47)^2 - 1`
          set k1 : ℝ := (100 / 47 : ℝ) ^ 2 - 1
          have hy2_le : y2 ≤ k1 * s i0 ^ 2 := by
            have h1 : (47 / 100 : ℝ) ^ 2 * r ^ 2 < s i0 ^ 2 := by
              have := pow_lt_pow_left₀ hb1 (by norm_num) (by norm_num : 2 ≠ 0)
              dsimp [b] at this; rw [div_pow, div_pow, lt_div_iff₀ (sq_pos_of_pos hr_pos)] at this; linarith
            dsimp [k1]; nlinarith [hr2]
          have hD1 : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤
              c * s i0 + y2 * (c / (4 * s i0) - 1 / 2) - s i0 ^ 2 / 2 := by
            have hmul := mul_le_mul_of_nonneg_left hE_large hc0.le
            have h1 : c * (s i0 + y2 / (4 * s i0)) = c * s i0 + y2 * (c / (4 * s i0)) := by ring
            linarith [hr2]
          have hcoef_pos : 0 < c / (4 * s i0) - 1 / 2 := by
            rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
          have hD2 : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤
              c * s i0 * (1 + k1 / 4) - (1 + k1) / 2 * s i0 ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right hy2_le hcoef_pos.le
            have hEq : k1 * s i0 ^ 2 * (c / (4 * s i0) - 1 / 2) = c * s i0 * (k1 / 4) - k1 / 2 * s i0 ^ 2 := by
              field_simp [hs1_pos.ne']
            linarith
          have hk1_pos : (0 : ℝ) < (1 + k1) / 2 := by dsimp [k1]; norm_num
          have hcomp : c * s i0 * (1 + k1 / 4) - (1 + k1) / 2 * s i0 ^ 2 ≤
              (1 + k1 / 4) ^ 2 / (2 * (1 + k1)) * c ^ 2 := by
            have hexp : ((1 + k1) / 2) * (s i0 - c * (1 + k1 / 4) / (1 + k1)) ^ 2 ≥ 0 := by positivity
            have hid : (1 + k1 / 4) ^ 2 / (2 * (1 + k1)) * c ^ 2 - (c * s i0 * (1 + k1 / 4) - (1 + k1) / 2 * s i0 ^ 2) =
                ((1 + k1) / 2) * (s i0 - c * (1 + k1 / 4) / (1 + k1)) ^ 2 := by
              have hne : (1 + k1 : ℝ) ≠ 0 := by dsimp [k1]; norm_num
              field_simp [hne]; ring
            linarith
          have hnum : (1 + k1 / 4) ^ 2 / (2 * (1 + k1)) ≤ (0.3911 : ℝ) := by dsimp [k1]; norm_num
          nlinarith [sq_nonneg c]
      have hlc_c2 : (0.396049 : ℝ) * c ^ 2 ≤ Real.log (Real.cosh c) := (le_div_iff₀ (sq_pos_of_pos hc0)).mp hlc_lo
      nlinarith [sq_nonneg c]
    -- Subrange 2: `27 / 20 ≤ c ≤ 3 / 2` (cutoff `b_2 = 1 / 2`, 3 subintervals `[ca, cb]`)
    push Not at hc_sub1
    -- Helper: given `[ca, cb]` with `ca ≤ c ≤ cb` and `target ≤ log(cosh cb) / cb^2` and tangent points `t0, u0`,
    -- prove `D(s) ≤ (target - 6/10000) * c^2` via 1-line SOS `x^4 ≥ x0^4 + 4 x0^3 (x - x0)`!
    have hsub_cert : ∀ (ca cb t0 u0 target : ℝ),
        ca ≤ c → c ≤ cb → 0 < ca → 0 < cb →
        target ≤ Real.log (Real.cosh cb) / cb ^ 2 →
        1 / Real.pi ≤ target - 6 / 10000 →
        ((0.7978846 + 0.396042 / 4) - 4 * (ca ^ 2 / 48) * t0 ^ 3) ^ 2 / 2 + 3 * (ca ^ 2 / 48) * t0 ^ 4 ≤
          target - 6 / 10000 →
        (7 / 4 - 4 * (ca ^ 2 / 12) * u0 ^ 3) ^ 2 / 8 + 3 * (ca ^ 2 / 12) * u0 ^ 4 ≤
          target - 6 / 10000 →
        (6 / 10000 : ℝ) * c ^ 2 ≤
          Real.log (Real.cosh c) - ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) := by
      intro ca cb t0 u0 target hca hcb hca_pos hcb_pos htar hbr0 hbr2a hbr2b
      have hlc_lo : target ≤ Real.log (Real.cosh c) / c ^ 2 :=
        le_trans htar (log_cosh_div_sq_antitone (Set.mem_Ioi.mpr hc0) (Set.mem_Ioi.mpr hcb_pos) hcb)
      have hlc_c2 : target * c ^ 2 ≤ Real.log (Real.cosh c) := (le_div_iff₀ (sq_pos_of_pos hc0)).mp hlc_lo
      -- Elementary SOS quartic tangent: `x^4 ≥ x0^4 + 4 x0^3 (x - x0)` for ALL `x, x0 ∈ ℝ`
      have hquart_tan : ∀ x x0 : ℝ, x0 ^ 4 + 4 * x0 ^ 3 * (x - x0) ≤ x ^ 4 := fun x x0 => by
        have h : x ^ 4 - (x0 ^ 4 + 4 * x0 ^ 3 * (x - x0)) = (x - x0) ^ 2 * ((x + x0) ^ 2 + 2 * x0 ^ 2) := by ring
        nlinarith [sq_nonneg (x - x0), sq_nonneg (x + x0), sq_nonneg x0]
      have hD_le : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤ (target - 6 / 10000) * c ^ 2 := by
        by_cases hb2 : b i0 ≤ 1 / 2
        · have hb_all : ∀ i : Fin n, |b i| ≤ 1 / 2 := fun i => by
            rw [abs_of_nonneg (div_nonneg (hs_nn i) hr_pos.le)]
            exact le_trans (div_le_div_of_nonneg_right (hs_max i) hr_pos.le) hb2
          have had := thm_rademacher_adaptive b hb_unit (b0 := 1 / 2) (by norm_num) (by norm_num) hb_all
          set Qb := ∑ i : Fin n, b i ^ 4
          have hQb_nn : 0 ≤ Qb := Finset.sum_nonneg fun _ _ => by positivity
          have hQb_le : Qb ≤ 1 / 4 := by
            calc Qb ≤ ∑ i : Fin n, (1 / 2 : ℝ) ^ 2 * b i ^ 2 := Finset.sum_le_sum fun i _ => by
                  have h2 := pow_le_pow_left₀ (abs_nonneg (b i)) (hb_all i) 2
                  rw [sq_abs] at h2; nlinarith [sq_nonneg (b i)]
              _ = (1 / 4 : ℝ) * ∑ i : Fin n, b i ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
              _ = 1 / 4 := by rw [hb_unit, mul_one]
          have hI_quart : r ^ 2 / 2 + r ^ 4 * Qb / 12 ≤ ∑ i : Fin n, binEntI (s i) := by
            have hQ_eq : ∑ i : Fin n, s i ^ 4 = r ^ 4 * Qb := by
              dsimp [Qb, b]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              field_simp [hr_pos.ne']
            rw [← hQ_eq, hr2, ← hsum_sq, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun i _ => binEntI_ge_quad_quartic ⟨by linarith [hs_nn i], (hs_lt1 i).le⟩
          set t : ℝ := r / c
          have ht_nn : 0 ≤ t := div_nonneg hr_pos.le hc0.le
          have hr_eq : r = c * t := by dsimp [t]; field_simp [hc0.ne']
          have hD_t : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤
              c ^ 2 * (mu * t - t ^ 2 / 2 + Qb * (CF (1 / 2) * t - ca ^ 2 * t ^ 4 / 12)) := by
            have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left had hr_pos.le) hc0.le
            rw [← hE_scale] at h1
            have hca2 : ca ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hca_pos.le hca 2
            have h2 : c ^ 2 * (Qb * (ca ^ 2 * t ^ 4 / 12)) ≤ r ^ 4 * Qb / 12 := by
              rw [hr_eq]
              have hEq : (c * t) ^ 4 * Qb / 12 = c ^ 2 * (Qb * (c ^ 2 * t ^ 4 / 12)) := by ring
              rw [hEq]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hca2 (pow_nonneg ht_nn 4)) (by norm_num)) hQb_nn) (sq_nonneg c)
            have h3 : c * (r * (mu + CF (1 / 2) * Qb)) = c ^ 2 * (mu * t + Qb * (CF (1 / 2) * t)) := by
              rw [hr_eq]; ring
            have h4 : r ^ 2 / 2 = c ^ 2 * (t ^ 2 / 2) := by rw [hr_eq]; ring
            have h5 : c ^ 2 * (mu * t - t ^ 2 / 2 + Qb * (CF (1 / 2) * t - ca ^ 2 * t ^ 4 / 12)) =
                c ^ 2 * (mu * t + Qb * (CF (1 / 2) * t)) - c ^ 2 * (t ^ 2 / 2) - c ^ 2 * (Qb * (ca ^ 2 * t ^ 4 / 12)) := by ring
            linarith only [hH_le_D, hI_quart, h1, h2, h3, h4, h5]
          -- Split on sign of `CF (1/2) * t - ca^2 * t^4 / 12`
          rcases le_or_gt (CF (1 / 2) * t - ca ^ 2 * t ^ 4 / 12) 0 with hneg | hpos
          · have hbr1 : mu * t - t ^ 2 / 2 + Qb * (CF (1 / 2) * t - ca ^ 2 * t ^ 4 / 12) ≤ 1 / Real.pi := by
              have hmu2 : mu ^ 2 / 2 = 1 / Real.pi := by unfold mu; rw [Real.sq_sqrt (by positivity)]; ring
              have hsq := sq_nonneg (t - mu)
              have hnp := mul_nonpos_of_nonneg_of_nonpos hQb_nn hneg
              linarith only [hmu2, hsq, hnp, show (t - mu) ^ 2 / 2 = t ^ 2 / 2 - mu * t + mu ^ 2 / 2 by ring]
            have hmul := mul_le_mul_of_nonneg_left (le_trans hbr1 hbr0) (sq_nonneg c)
            linarith only [hD_t, hmul]
          · have h1 : Qb * (CF (1 / 2) * t - ca ^ 2 * t ^ 4 / 12) ≤ (1 / 4) * (CF (1 / 2) * t - ca ^ 2 * t ^ 4 / 12) :=
              mul_le_mul_of_nonneg_right hQb_le hpos.le
            have hCF := CF_half_lt
            have hmu := mu_lt_hi
            have htan := hquart_tan t t0
            set A : ℝ := 0.7978846 + 0.396042 / 4
            set B : ℝ := ca ^ 2 / 48
            have hB_nn : 0 ≤ B := by dsimp [B]; positivity
            have hlin : mu * t - t ^ 2 / 2 + (1 / 4) * (CF (1 / 2) * t - ca ^ 2 * t ^ 4 / 12) ≤
                (A - 4 * B * t0 ^ 3) ^ 2 / 2 + 3 * B * t0 ^ 4 := by
              have hA : mu * t + (1 / 4) * (CF (1 / 2) * t) ≤ A * t := by
                have := mul_le_mul_of_nonneg_right (show mu + (1 / 4 : ℝ) * CF (1 / 2) ≤ A by dsimp [A]; linarith only [hmu, hCF]) ht_nn
                linarith only [this]
              have hB : B * (t0 ^ 4 + 4 * t0 ^ 3 * (t - t0)) ≤ (1 / 4) * (ca ^ 2 * t ^ 4 / 12) := by
                have h1 := mul_le_mul_of_nonneg_left htan hB_nn
                have h2 : B * t ^ 4 = (1 / 4) * (ca ^ 2 * t ^ 4 / 12) := by dsimp [B]; ring
                linarith only [h1, h2]
              have hcs : (A - 4 * B * t0 ^ 3) * t - t ^ 2 / 2 ≤ (A - 4 * B * t0 ^ 3) ^ 2 / 2 := by
                have hsq : 0 ≤ (t - (A - 4 * B * t0 ^ 3)) ^ 2 / 2 := by positivity
                linarith only [hsq, show (t - (A - 4 * B * t0 ^ 3)) ^ 2 / 2 = t ^ 2 / 2 - (A - 4 * B * t0 ^ 3) * t + (A - 4 * B * t0 ^ 3) ^ 2 / 2 by ring]
              linarith only [hA, hB, hcs, show A * t - t ^ 2 / 2 - B * (t0 ^ 4 + 4 * t0 ^ 3 * (t - t0)) =
                (A - 4 * B * t0 ^ 3) * t - t ^ 2 / 2 + 3 * B * t0 ^ 4 by ring]
            have htot : mu * t - t ^ 2 / 2 + Qb * (CF (1 / 2) * t - ca ^ 2 * t ^ 4 / 12) ≤ target - 6 / 10000 := by
              linarith only [h1, hlin, hbr2a]
            have hmul := mul_le_mul_of_nonneg_left htot (sq_nonneg c)
            linarith only [hD_t, hmul]
        · push Not at hb2
          -- `y2 ≤ 3 * s i0^2`, `u = s i0 / c ∈ [0, 1/2]`
          have hy2_le : y2 ≤ 3 * s i0 ^ 2 := by
            have h1 : (1 / 2 : ℝ) ^ 2 * r ^ 2 < s i0 ^ 2 := by
              have := pow_lt_pow_left₀ hb2 (by norm_num) (by norm_num : 2 ≠ 0)
              dsimp [b] at this; rw [div_pow, div_pow, lt_div_iff₀ (sq_pos_of_pos hr_pos)] at this; linarith
            nlinarith [hr2]
          have hI_split : ∑ i : Fin n, binEntI (s i) = binEntI (s i0) + ∑ i ∈ Finset.univ.erase i0, binEntI (s i) :=
            (Finset.add_sum_erase Finset.univ (fun i => binEntI (s i)) (Finset.mem_univ i0)).symm
          have hI_rest : y2 / 2 ≤ ∑ i ∈ Finset.univ.erase i0, binEntI (s i) := by
            dsimp [y2]; rw [Finset.sum_div]
            exact Finset.sum_le_sum fun i _ => binEntI_ge_half_sq ⟨by linarith [hs_nn i], (hs_lt1 i).le⟩
          have hI_i0 := binEntI_ge_quad_quartic ⟨by linarith [hs_nn i0], (hs_lt1 i0).le⟩
          have hcoef_pos : 0 < c / (4 * s i0) - 1 / 2 := by
            rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
          set u : ℝ := s i0 / c
          have hu_nn : 0 ≤ u := div_nonneg hs1_pos.le hc0.le
          have hs_eq : s i0 = c * u := by dsimp [u]; field_simp [hc0.ne']
          have hD_u : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤
              c ^ 2 * ((7 / 4 : ℝ) * u - 2 * u ^ 2 - (ca ^ 2 / 12) * u ^ 4) := by
            have h1 := mul_le_mul_of_nonneg_left hE_large hc0.le
            have h2 := mul_le_mul_of_nonneg_right hy2_le hcoef_pos.le
            have h3 : c * (s i0 + y2 / (4 * s i0)) = c * s i0 + y2 * (c / (4 * s i0)) := by ring
            have h4 : 3 * s i0 ^ 2 * (c / (4 * s i0) - 1 / 2) = (3 / 4 : ℝ) * c * s i0 - (3 / 2 : ℝ) * s i0 ^ 2 := by
              field_simp [hs1_pos.ne']
            have hca2 : ca ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hca_pos.le hca 2
            have h5 : c ^ 2 * ((ca ^ 2 / 12) * u ^ 4) ≤ s i0 ^ 4 / 12 := by
              rw [hs_eq]
              have hEq : (c * u) ^ 4 / 12 = c ^ 2 * ((c ^ 2 / 12) * u ^ 4) := by ring
              rw [hEq]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hca2 (by norm_num)) (pow_nonneg hu_nn 4)) (sq_nonneg c)
            have h6 : c * s i0 + (3 / 4 : ℝ) * c * s i0 - (3 / 2 : ℝ) * s i0 ^ 2 - s i0 ^ 2 / 2 =
                c ^ 2 * ((7 / 4 : ℝ) * u - 2 * u ^ 2) := by rw [hs_eq]; ring
            linarith only [hH_le_D, hI_split, hI_rest, hI_i0, h1, h2, h3, h4, h5, h6,
              show c ^ 2 * ((7 / 4 : ℝ) * u - 2 * u ^ 2 - (ca ^ 2 / 12) * u ^ 4) =
                c ^ 2 * ((7 / 4 : ℝ) * u - 2 * u ^ 2) - c ^ 2 * ((ca ^ 2 / 12) * u ^ 4) by ring]
          have htan := hquart_tan u u0
          set B2 : ℝ := ca ^ 2 / 12
          have hB2_nn : 0 ≤ B2 := by dsimp [B2]; positivity
          have hlin : (7 / 4 : ℝ) * u - 2 * u ^ 2 - B2 * u ^ 4 ≤
              (7 / 4 - 4 * B2 * u0 ^ 3) ^ 2 / 8 + 3 * B2 * u0 ^ 4 := by
            have hB := mul_le_mul_of_nonneg_left htan hB2_nn
            have hcs : (7 / 4 - 4 * B2 * u0 ^ 3) * u - 2 * u ^ 2 ≤ (7 / 4 - 4 * B2 * u0 ^ 3) ^ 2 / 8 := by
              have hsq := sq_nonneg (2 * u - (7 / 4 - 4 * B2 * u0 ^ 3) / 2)
              linarith only [hsq, show (2 * u - (7 / 4 - 4 * B2 * u0 ^ 3) / 2) ^ 2 / 2 =
                2 * u ^ 2 - (7 / 4 - 4 * B2 * u0 ^ 3) * u + (7 / 4 - 4 * B2 * u0 ^ 3) ^ 2 / 8 by ring]
            linarith only [hB, hcs, show (7 / 4 : ℝ) * u - 2 * u ^ 2 - B2 * (u0 ^ 4 + 4 * u0 ^ 3 * (u - u0)) =
              (7 / 4 - 4 * B2 * u0 ^ 3) * u - 2 * u ^ 2 + 3 * B2 * u0 ^ 4 by ring]
          have hmul := mul_le_mul_of_nonneg_left (le_trans hlin hbr2b) (sq_nonneg c)
          linarith only [hD_u, hmul]
      nlinarith
    -- Dispatch to the three subintervals `[27/20, 28/20]`, `[28/20, 29/20]`, `[29/20, 3/2]`
    have hpi_lo := pi_gt_lo
    have hinv_pi : 1 / Real.pi < 0.31831 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
    by_cases hc_sub2 : c ≤ 28 / 20
    · exact hsub_cert (27 / 20) (28 / 20) 0.815 0.426 (0.7658 / (28 / 20 : ℝ) ^ 2)
        hc_sub1.le hc_sub2 (by norm_num) (by norm_num)
        (div_le_div_of_nonneg_right log_cosh_28_20_gt.le (by norm_num))
        (by linarith) (by norm_num) (by norm_num)
    · push Not at hc_sub2
      by_cases hc_sub3 : c ≤ 29 / 20
      · exact hsub_cert (28 / 20) (29 / 20) 0.810 0.425 (0.8104 / (29 / 20 : ℝ) ^ 2)
          hc_sub2.le hc_sub3 (by norm_num) (by norm_num)
          (div_le_div_of_nonneg_right log_cosh_29_20_gt.le (by norm_num))
          (by linarith) (by norm_num) (by norm_num)
      · push Not at hc_sub3
        exact hsub_cert (29 / 20) (3 / 2) 0.805 0.424 (0.855438 / (3 / 2 : ℝ) ^ 2)
          hc_sub3.le hc1 (by norm_num) (by norm_num)
          (div_le_div_of_nonneg_right log_cosh_3_2_gt.le (by norm_num))
          (by linarith) (by norm_num) (by norm_num)
  -- Deduce `V c = log cosh c`
  refine ⟨hpart1, ?_⟩
  have hdict : ∑ i : Fin 1, Real.log (Real.cosh (c * deg1Coeff (dictatorSign (0 : Fin 1) true) i)) =
      Real.log (Real.cosh c) := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hd1 : deg1Coeff (dictatorSign (0 : Fin 1) true) 0 = 1 := by
      unfold deg1Coeff fourierCoeff dictatorSign chi
      have hrew : (fun x : BoolCube 1 => bitSign true * bitSign (x 0) * ∏ j ∈ ({0} : Finset (Fin 1)), bitSign (x j)) =
          fun _ => (1 : ℝ) := by
        ext x; simp [bitSign]; cases x 0 <;> simp [bitSign]
      rw [hrew, expect_const]
    rw [hd1, mul_one]
  unfold V
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨Real.log (Real.cosh c), 1, Nat.zero_lt_one, dictatorSign (0 : Fin 1) true,
      isBalancedSign_dictatorSign 0 true, hdict.symm⟩ ?_
    rintro w ⟨n, hn, f, hf, rfl⟩
    have hgap := hpart1 n hn f hf
    have hmin_nn : 0 ≤ min (2 * deltaDist hn f ^ 2 / Real.cosh (3 / 2) ^ 4) (6 / 10000 : ℝ) :=
      le_min (by positivity) (by norm_num)
    nlinarith [sq_nonneg c]
  · refine le_csSup ⟨Real.log (Real.cosh c), ?_⟩
      ⟨1, Nat.zero_lt_one, dictatorSign (0 : Fin 1) true, isBalancedSign_dictatorSign 0 true, hdict.symm⟩
    rintro w ⟨n, hn, f, hf, rfl⟩
    have hgap := hpart1 n hn f hf
    have hmin_nn : 0 ≤ min (2 * deltaDist hn f ^ 2 / Real.cosh (3 / 2) ^ 4) (6 / 10000 : ℝ) :=
      le_min (by positivity) (by norm_num)
    nlinarith [sq_nonneg c]

/-! ### 3. Derivatives and Taylor Bounds for `PhiQ` (`q ≥ 4`) -/

/-- First derivative `PhiQ' q u = ((1 + u/q)^{q-1} - (1 - u/q)^{q-1}) / 2`. -/
private noncomputable def PhiQ' (q u : ℝ) : ℝ :=
  ((1 + u / q) ^ (q - 1) - (1 - u / q) ^ (q - 1)) / 2

/-- Second derivative `PhiQ'' q u = (q-1)/(2q) * ((1 + u/q)^{q-2} + (1 - u/q)^{q-2})`. -/
private noncomputable def PhiQ'' (q u : ℝ) : ℝ :=
  (q - 1) / (2 * q) * ((1 + u / q) ^ (q - 2) + (1 - u / q) ^ (q - 2))

/-- Third derivative `PhiQ''' q u = (q-1)(q-2)/(2 q^2) * ((1 + u/q)^{q-3} - (1 - u/q)^{q-3})`. -/
private noncomputable def PhiQ''' (q u : ℝ) : ℝ :=
  (q - 1) * (q - 2) / (2 * q ^ 2) * ((1 + u / q) ^ (q - 3) - (1 - u / q) ^ (q - 3))

/-- Fourth derivative `PhiQ'''' q u = (q-1)(q-2)(q-3)/(2 q^3) * ((1 + u/q)^{q-4} + (1 - u/q)^{q-4})`. -/
private noncomputable def PhiQ'''' (q u : ℝ) : ℝ :=
  (q - 1) * (q - 2) * (q - 3) / (2 * q ^ 3) * ((1 + u / q) ^ (q - 4) + (1 - u / q) ^ (q - 4))

private lemma hasDerivAt_PhiQ_chain {q : ℝ} (hq : 4 ≤ q) {u : ℝ} (hu : |u| < q) :
    HasDerivAt (PhiQ q) (PhiQ' q u) u ∧
    HasDerivAt (PhiQ' q) (PhiQ'' q u) u ∧
    HasDerivAt (PhiQ'' q) (PhiQ''' q u) u ∧
    HasDerivAt (PhiQ''' q) (PhiQ'''' q u) u := by
  have hq0 : 0 < q := by linarith
  have h1p : 0 < 1 + u / q := by
    have : -1 < u / q := by rw [lt_div_iff₀ hq0]; linarith [(abs_lt.mp hu).1]
    linarith
  have h1m : 0 < 1 - u / q := by
    have : u / q < 1 := by rw [div_lt_iff₀ hq0]; linarith [(abs_lt.mp hu).2]
    linarith
  have hp : ∀ p : ℝ, HasDerivAt (fun x => (1 + x / q) ^ p) (p / q * (1 + u / q) ^ (p - 1)) u := fun p => by
    have h1 : HasDerivAt (fun x => 1 + x / q) (1 / q) u := by
      convert ((hasDerivAt_id' u).div_const q).const_add 1 using 1
    convert h1.rpow_const (Or.inl h1p.ne') using 1; ring
  have hm : ∀ p : ℝ, HasDerivAt (fun x => (1 - x / q) ^ p) (-(p / q) * (1 - u / q) ^ (p - 1)) u := fun p => by
    have h1 : HasDerivAt (fun x => 1 - x / q) (-(1 / q)) u := by
      convert (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).div_const q) using 1; ring
    convert h1.rpow_const (Or.inl h1m.ne') using 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PhiQ PhiQ'
    have hadd := ((hp q).fun_add (hm q)).div_const 2
    convert hadd using 1
    field_simp [hq0.ne']; ring
  · unfold PhiQ' PhiQ''
    convert ((hp (q - 1)).fun_sub (hm (q - 1))).div_const 2 using 1
    have : q - 1 - 1 = q - 2 := by ring
    rw [this]; ring
  · unfold PhiQ'' PhiQ'''
    convert (((hp (q - 2)).fun_add (hm (q - 2))).const_mul ((q - 1) / (2 * q))) using 1
    have : q - 2 - 1 = q - 3 := by ring
    rw [this]; ring
  · unfold PhiQ''' PhiQ''''
    convert (((hp (q - 3)).fun_sub (hm (q - 3))).const_mul ((q - 1) * (q - 2) / (2 * q ^ 2))) using 1
    have : q - 3 - 1 = q - 4 := by ring
    rw [this]; ring

/-- Bounds on `PhiQ'`, `PhiQ''`, `PhiQ''''` for `q ≥ 4`, `|u| < q`. -/
private lemma PhiQ_deriv_bounds {q : ℝ} (hq : 4 ≤ q) :
    (∀ u : ℝ, |u| < q → 0 ≤ PhiQ'' q u ∧ PhiQ'' q u ≤ Real.exp |u|) ∧
    (∀ u : ℝ, |u| < q → 0 ≤ PhiQ'''' q u ∧ PhiQ'''' q u ≤ Real.exp |u|) ∧
    (∀ c : ℝ, 0 ≤ c → c < q → (3 / 4 : ℝ) * c ≤ PhiQ' q c) := by
  have hq0 : 0 < q := by linarith
  have hrpow_le_exp : ∀ (a p : ℝ), -q ≤ a → 0 ≤ p → p ≤ q → (1 + a / q) ^ p ≤ Real.exp (|a|) := fun a p ha hp0 hpq => by
    have h1 : 0 ≤ 1 + a / q := by
      have : -1 ≤ a / q := by rw [le_div_iff₀ hq0]; linarith
      linarith
    have h2 : 1 + a / q ≤ Real.exp (|a| / q) :=
      le_trans (by linarith [div_le_div_of_nonneg_right (le_abs_self a) hq0.le]) (Real.add_one_le_exp (|a| / q))
    calc (1 + a / q) ^ p
        ≤ (Real.exp (|a| / q)) ^ p := Real.rpow_le_rpow h1 h2 hp0
      _ = Real.exp (p * (|a| / q)) := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ Real.exp |a| := Real.exp_le_exp.mpr (by
          rw [mul_div_assoc', div_le_iff₀ hq0]
          have := mul_le_mul_of_nonneg_right hpq (abs_nonneg a); linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have h1 : (1 + u / q) ^ (q - 2) ≤ Real.exp |u| := hrpow_le_exp u (q - 2) (by linarith [(abs_lt.mp hu).1]) (by linarith) (by linarith)
    have h2 : (1 - u / q) ^ (q - 2) ≤ Real.exp |u| := by
      have := hrpow_le_exp (-u) (q - 2) (by linarith [(abs_lt.mp hu).2]) (by linarith) (by linarith)
      rwa [abs_neg, neg_div, ← sub_eq_add_neg] at this
    unfold PhiQ''
    have h1p : 0 ≤ 1 + u / q := by
      have : -1 ≤ u / q := by rw [le_div_iff₀ hq0]; linarith [(abs_lt.mp hu).1]
      linarith
    have h1m : 0 ≤ 1 - u / q := by
      have : u / q ≤ 1 := by rw [div_le_iff₀ hq0]; linarith [(abs_lt.mp hu).2]
      linarith
    have hcoef_nn : 0 ≤ (q - 1) / (2 * q) := div_nonneg (by linarith) (by positivity)
    refine ⟨mul_nonneg hcoef_nn (add_nonneg (Real.rpow_nonneg h1p _) (Real.rpow_nonneg h1m _)), ?_⟩
    have hq1 : (q - 1) / (2 * q) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    nlinarith [Real.exp_pos |u|]
  · intro u hu
    have h1 : (1 + u / q) ^ (q - 4) ≤ Real.exp |u| := hrpow_le_exp u (q - 4) (by linarith [(abs_lt.mp hu).1]) (by linarith) (by linarith)
    have h2 : (1 - u / q) ^ (q - 4) ≤ Real.exp |u| := by
      have := hrpow_le_exp (-u) (q - 4) (by linarith [(abs_lt.mp hu).2]) (by linarith) (by linarith)
      rwa [abs_neg, neg_div, ← sub_eq_add_neg] at this
    unfold PhiQ''''
    have h1p : 0 ≤ 1 + u / q := by
      have : -1 ≤ u / q := by rw [le_div_iff₀ hq0]; linarith [(abs_lt.mp hu).1]
      linarith
    have h1m : 0 ≤ 1 - u / q := by
      have : u / q ≤ 1 := by rw [div_le_iff₀ hq0]; linarith [(abs_lt.mp hu).2]
      linarith
    have hcoef_nn : 0 ≤ (q - 1) * (q - 2) * (q - 3) / (2 * q ^ 3) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
    refine ⟨mul_nonneg hcoef_nn (add_nonneg (Real.rpow_nonneg h1p _) (Real.rpow_nonneg h1m _)), ?_⟩
    have hq1 : (q - 1) * (q - 2) * (q - 3) / (2 * q ^ 3) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    nlinarith [Real.exp_pos |u|]
  · intro c hc0 hcq
    -- `PhiQ'' q t ≥ (q - 1) / q ≥ 3 / 4` for `t ∈ [0, c]` since `((1+x)^p + (1-x)^p)/2 ≥ 1` for `p = q - 2 ≥ 2`
    have hbern : ∀ y : ℝ, 0 ≤ y → 1 + (q - 2) * (y - 1) ≤ y ^ (q - 2) := fun y hy => by
      rcases le_or_gt 1 y with h | h
      · rcases eq_or_lt_of_le h with rfl | hlt
        · simp
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => x ^ (q - 2))
            (fun x => (q - 2) * x ^ (q - 3)) hlt
            (fun x hx => (Real.continuousAt_rpow_const x (q - 2) (Or.inl (by linarith [hx.1]))).continuousWithinAt)
            (fun x hx => by
              have h1 := (hasDerivAt_id' x).rpow_const (p := q - 2) (Or.inl (by linarith [hx.1] : x ≠ 0))
              have hq3 : q - 2 - 1 = q - 3 := by ring
              rw [hq3] at h1; simpa using h1)
          rw [Real.one_rpow, eq_div_iff (by linarith)] at hslope
          have hξ1 : 1 ≤ ξ ^ (q - 3) := Real.one_le_rpow hξ.1.le (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hξ1 (show 0 ≤ (q - 2) * (y - 1) by nlinarith)
          nlinarith
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => x ^ (q - 2))
          (fun x => (q - 2) * x ^ (q - 3)) h
          (fun x hx => (Real.continuousAt_rpow_const x (q - 2) (Or.inr (by linarith))).continuousWithinAt)
          (fun x hx => by
            have h1 := (hasDerivAt_id' x).rpow_const (p := q - 2) (Or.inl (by linarith [hx.1, hy] : x ≠ 0))
            have hq3 : q - 2 - 1 = q - 3 := by ring
            rw [hq3] at h1; simpa using h1)
        rw [Real.one_rpow, eq_div_iff (by linarith)] at hslope
        have hξ1 : ξ ^ (q - 3) ≤ 1 := Real.rpow_le_one (le_trans hy hξ.1.le) hξ.2.le (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hξ1 (show 0 ≤ (q - 2) * (1 - y) by nlinarith)
        nlinarith
    have hge : ∀ t ∈ Set.Icc 0 c, (3 / 4 : ℝ) ≤ PhiQ'' q t := fun t ht => by
      have hconv : (2 : ℝ) ≤ (1 + t / q) ^ (q - 2) + (1 - t / q) ^ (q - 2) := by
        have h1p : 0 ≤ 1 + t / q := add_nonneg zero_le_one (div_nonneg ht.1 hq0.le)
        have h1m : 0 ≤ 1 - t / q := by rw [sub_nonneg, div_le_one hq0]; linarith [ht.2]
        have ha := hbern (1 + t / q) h1p
        have hb := hbern (1 - t / q) h1m
        linarith
      unfold PhiQ''
      have hq34 : (3 / 4 : ℝ) ≤ (q - 1) / q := by rw [div_le_div_iff₀ (by norm_num) hq0]; linarith
      have hcoef_nn : 0 ≤ (q - 1) / (2 * q) := div_nonneg (by linarith) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hconv hcoef_nn
      have heq : (q - 1) / (2 * q) * 2 = (q - 1) / q := by ring
      linarith
    have hmono : MonotoneOn (fun x => PhiQ' q x - (3 / 4 : ℝ) * x) (Set.Icc 0 c) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
        (fun t ht => ((hasDerivAt_PhiQ_chain hq (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.1.fun_sub
          ((hasDerivAt_id' t).const_mul (3 / 4))).continuousAt.continuousWithinAt)
        (fun t ht => ((hasDerivAt_PhiQ_chain hq (abs_lt.mpr ⟨by linarith [(interior_subset ht).1],
          by linarith [(interior_subset ht).2]⟩)).2.1.fun_sub
          ((hasDerivAt_id' t).const_mul (3 / 4))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have htm := interior_subset ht
          have hd := (hasDerivAt_PhiQ_chain hq (abs_lt.mpr ⟨by linarith [htm.1], by linarith [htm.2]⟩)).2.1.fun_sub
            ((hasDerivAt_id' t).const_mul (3 / 4))
          rw [hd.deriv]; linarith [hge t htm])
    have h0 := hmono (Set.left_mem_Icc.mpr hc0) (Set.right_mem_Icc.mpr hc0) hc0
    have hp0 : PhiQ' q 0 = 0 := by unfold PhiQ'; simp
    dsimp at h0; rw [hp0] at h0; linarith

/-- Second-order Taylor upper bound for `PhiQ q` at `a` with `|a|, |b| < q`:
    `PhiQ q b - PhiQ q a - PhiQ' q a * (b - a) ≤ (1 / 2) * (exp |a| + exp |b|) * (b - a)^2`. -/
private lemma PhiQ_taylor2_upper {q a b : ℝ} (hq : 4 ≤ q) (ha : |a| < q) (hb : |b| < q) :
    PhiQ q b - PhiQ q a - PhiQ' q a * (b - a) ≤
      (1 / 2 : ℝ) * (Real.exp |a| + Real.exp |b|) * (b - a) ^ 2 := by
  set M : ℝ := Real.exp |a| + Real.exp |b|
  have hbound : ∀ x ∈ Set.Icc (min a b) (max a b), PhiQ'' q x ≤ M := fun x hx => by
    have hx_abs : |x| ≤ max |a| |b| := by
      have hmin_le : -max |a| |b| ≤ min a b := le_min
        (by linarith [neg_abs_le a, le_max_left |a| |b|])
        (by linarith [neg_abs_le b, le_max_right |a| |b|])
      have hmax_le : max a b ≤ max |a| |b| := max_le
        (le_trans (le_abs_self a) (le_max_left |a| |b|))
        (le_trans (le_abs_self b) (le_max_right |a| |b|))
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxq : |x| < q := lt_of_le_of_lt hx_abs (max_lt ha hb)
    have h1 := ((PhiQ_deriv_bounds hq).1 x hxq).2
    have h2 : Real.exp |x| ≤ max (Real.exp |a|) (Real.exp |b|) := by
      rcases le_max_iff.mp hx_abs with h | h
      · exact le_trans (Real.exp_le_exp.mpr h) (le_max_left _ _)
      · exact le_trans (Real.exp_le_exp.mpr h) (le_max_right _ _)
    have h3 : max (Real.exp |a|) (Real.exp |b|) ≤ M :=
      max_le (by linarith [Real.exp_pos |b|]) (by linarith [Real.exp_pos |a|])
    linarith
  -- Let `g(x) = M/2 * (x - a)^2 - (PhiQ q x - PhiQ q a - PhiQ' q a * (x - a))`
  let g : ℝ → ℝ := fun x => M / 2 * (x - a) ^ 2 - (PhiQ q x - PhiQ q a - PhiQ' q a * (x - a))
  let g' : ℝ → ℝ := fun x => M * (x - a) - (PhiQ' q x - PhiQ' q a)
  have hdg : ∀ x ∈ Set.Icc (min a b) (max a b), HasDerivAt g (g' x) x := fun x hx => by
    have hxq : |x| < q := by
      have hmin_gt : -q < min a b := lt_min (abs_lt.mp ha).1 (abs_lt.mp hb).1
      have hmax_lt : max a b < q := max_lt (abs_lt.mp ha).2 (abs_lt.mp hb).2
      exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : HasDerivAt (fun t => M / 2 * (t - a) ^ 2) (M * (x - a)) x := by
      convert (((hasDerivAt_id' x).sub_const a).pow 2).const_mul (M / 2) using 1; ring
    have h2 : HasDerivAt (fun t => PhiQ q t - PhiQ q a - PhiQ' q a * (t - a)) (PhiQ' q x - PhiQ' q a) x := by
      convert (((hasDerivAt_PhiQ_chain hq hxq).1.sub_const (PhiQ q a)).fun_sub
        (((hasDerivAt_id' x).sub_const a).const_mul (PhiQ' q a))) using 1; ring
    exact h1.fun_sub h2
  have hdg' : ∀ x ∈ Set.Icc (min a b) (max a b), HasDerivAt g' (M - PhiQ'' q x) x := fun x hx => by
    have hxq : |x| < q := by
      have hmin_gt : -q < min a b := lt_min (abs_lt.mp ha).1 (abs_lt.mp hb).1
      have hmax_lt : max a b < q := max_lt (abs_lt.mp ha).2 (abs_lt.mp hb).2
      exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : HasDerivAt (fun t => M * (t - a)) M x := by
      convert ((hasDerivAt_id' x).sub_const a).const_mul M using 1; ring
    have h2 : HasDerivAt (fun t => PhiQ' q t - PhiQ' q a) (PhiQ'' q x) x :=
      (hasDerivAt_PhiQ_chain hq hxq).2.1.sub_const (PhiQ' q a)
    exact h1.fun_sub h2
  have hmono_g' : MonotoneOn g' (Set.Icc (min a b) (max a b)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hdg' x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdg' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdg' x (interior_subset hx)).deriv]; linarith [hbound x (interior_subset hx)])
  have hg'a : g' a = 0 := by dsimp [g']; simp
  have hga : g a = 0 := by dsimp [g]; simp
  have hgb_nn : 0 ≤ g b := by
    rcases le_or_gt a b with hab | hba
    · have hmono : MonotoneOn g (Set.Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun x hx => (hdg x ⟨le_trans (min_le_left a b) hx.1, le_trans hx.2 (le_max_right a b)⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hdg x ⟨le_trans (min_le_left a b) (interior_subset hx).1,
            le_trans (interior_subset hx).2 (le_max_right a b)⟩).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hxm : x ∈ Set.Icc (min a b) (max a b) :=
              ⟨le_trans (min_le_left a b) (interior_subset hx).1, le_trans (interior_subset hx).2 (le_max_right a b)⟩
            rw [(hdg x hxm).deriv, ← hg'a]
            exact hmono_g' ⟨min_le_left a b, le_max_left a b⟩ hxm (interior_subset hx).1)
      have := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
      linarith
    · have hanti : AntitoneOn g (Set.Icc b a) :=
        antitoneOn_of_deriv_nonpos (convex_Icc b a)
          (fun x hx => (hdg x ⟨le_trans (min_le_right a b) hx.1, le_trans hx.2 (le_max_left a b)⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hdg x ⟨le_trans (min_le_right a b) (interior_subset hx).1,
            le_trans (interior_subset hx).2 (le_max_left a b)⟩).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hxm : x ∈ Set.Icc (min a b) (max a b) :=
              ⟨le_trans (min_le_right a b) (interior_subset hx).1, le_trans (interior_subset hx).2 (le_max_left a b)⟩
            rw [(hdg x hxm).deriv, ← hg'a]
            exact hmono_g' hxm ⟨min_le_left a b, le_max_left a b⟩ (interior_subset hx).2)
      have := hanti (Set.left_mem_Icc.mpr hba.le) (Set.right_mem_Icc.mpr hba.le) hba.le
      linarith
  dsimp [g, M] at hgb_nn; linarith

/-- Fourth-order Taylor bounds for `PhiQ q u` around `0` (`q ≥ 4`, `|u| < q`):
    `1 + (q-1)/(2q) u^2 ≤ PhiQ q u ≤ 1 + (q-1)/(2q) u^2 + (1/24) exp |u| u^4`. -/
private lemma PhiQ_taylor4_bounds {q u : ℝ} (hq : 4 ≤ q) (hu : |u| < q) :
    1 + (q - 1) / (2 * q) * u ^ 2 ≤ PhiQ q u ∧
    PhiQ q u ≤ 1 + (q - 1) / (2 * q) * u ^ 2 + (1 / 24 : ℝ) * Real.exp |u| * u ^ 4 := by
  -- Since `PhiQ q (-u) = PhiQ q u`, WLOG `0 ≤ u`
  suffices hpos : ∀ v : ℝ, 0 ≤ v → v < q →
      1 + (q - 1) / (2 * q) * v ^ 2 ≤ PhiQ q v ∧
      PhiQ q v ≤ 1 + (q - 1) / (2 * q) * v ^ 2 + (1 / 24 : ℝ) * Real.exp v * v ^ 4 by
    have heven : PhiQ q |u| = PhiQ q u := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; unfold PhiQ; rw [neg_div]; ring_nf
    have := hpos |u| (abs_nonneg u) hu
    rw [heven, sq_abs, show |u| ^ 4 = u ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at this
    exact this
  intro v hv0 hvq
  -- Helper: if `f^(4) ≥ 0` on `[0, v]` and `f(0) = f'(0) = f''(0) = f'''(0) = 0`, then `f(v) ≥ 0`
  have hfour : ∀ (f0 f1 f2 f3 f4 : ℝ → ℝ),
      (∀ x ∈ Set.Icc 0 v, HasDerivAt f0 (f1 x) x ∧ HasDerivAt f1 (f2 x) x ∧
        HasDerivAt f2 (f3 x) x ∧ HasDerivAt f3 (f4 x) x ∧ 0 ≤ f4 x) →
      f0 0 = 0 → f1 0 = 0 → f2 0 = 0 → f3 0 = 0 → 0 ≤ f0 v := fun f0 f1 f2 f3 f4 hd h0 h1 h2 h3 => by
    have hm3 : ∀ x ∈ Set.Icc 0 v, 0 ≤ f3 x := fun x hx => by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
        (fun t ht => (hd t ht).2.2.2.1.continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).2.2.2.1.differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd t (interior_subset ht)).2.2.2.1.deriv]; exact (hd t (interior_subset ht)).2.2.2.2)
      linarith [hm (Set.left_mem_Icc.mpr hv0) hx hx.1]
    have hm2 : ∀ x ∈ Set.Icc 0 v, 0 ≤ f2 x := fun x hx => by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
        (fun t ht => (hd t ht).2.2.1.continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).2.2.1.differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd t (interior_subset ht)).2.2.1.deriv]; exact hm3 t (interior_subset ht))
      linarith [hm (Set.left_mem_Icc.mpr hv0) hx hx.1]
    have hm1 : ∀ x ∈ Set.Icc 0 v, 0 ≤ f1 x := fun x hx => by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
        (fun t ht => (hd t ht).2.1.continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).2.1.differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd t (interior_subset ht)).2.1.deriv]; exact hm2 t (interior_subset ht))
      linarith [hm (Set.left_mem_Icc.mpr hv0) hx hx.1]
    have hm0 := monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
      (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).1.deriv]; exact hm1 t (interior_subset ht))
    linarith [hm0 (Set.left_mem_Icc.mpr hv0) (Set.right_mem_Icc.mpr hv0) hv0]
  have hPhi0 : PhiQ q 0 = 1 := by unfold PhiQ; simp
  have hPhi'0 : PhiQ' q 0 = 0 := by unfold PhiQ'; simp
  have hPhi''0 : PhiQ'' q 0 = (q - 1) / q := by unfold PhiQ''; simp; ring
  have hPhi'''0 : PhiQ''' q 0 = 0 := by unfold PhiQ'''; simp
  constructor
  · have hlo := hfour
      (fun x => PhiQ q x - 1 - (q - 1) / (2 * q) * x ^ 2)
      (fun x => PhiQ' q x - (q - 1) / q * x)
      (fun x => PhiQ'' q x - (q - 1) / q)
      (fun x => PhiQ''' q x)
      (fun x => PhiQ'''' q x)
      (fun x hx => by
        have hxq : |x| < q := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hc := hasDerivAt_PhiQ_chain hq hxq
        refine ⟨?_, ?_, ?_, hc.2.2.2, ((PhiQ_deriv_bounds hq).2.1 x hxq).1⟩
        · convert (hc.1.sub_const 1).fun_sub ((hasDerivAt_pow 2 x).const_mul ((q - 1) / (2 * q))) using 1; ring
        · convert hc.2.1.fun_sub ((hasDerivAt_id' x).const_mul ((q - 1) / q)) using 1; ring
        · exact hc.2.2.1.sub_const ((q - 1) / q))
      (by simp [hPhi0]) (by simp [hPhi'0]) (by simp [hPhi''0]) hPhi'''0
    linarith
  · set M := Real.exp v
    have hhi := hfour
      (fun x => 1 + (q - 1) / (2 * q) * x ^ 2 + M / 24 * x ^ 4 - PhiQ q x)
      (fun x => (q - 1) / q * x + M / 6 * x ^ 3 - PhiQ' q x)
      (fun x => (q - 1) / q + M / 2 * x ^ 2 - PhiQ'' q x)
      (fun x => M * x - PhiQ''' q x)
      (fun x => M - PhiQ'''' q x)
      (fun x hx => by
        have hxq : |x| < q := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hc := hasDerivAt_PhiQ_chain hq hxq
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · convert ((((hasDerivAt_pow 2 x).const_mul ((q - 1) / (2 * q))).const_add 1).fun_add
            ((hasDerivAt_pow 4 x).const_mul (M / 24))).fun_sub hc.1 using 1; ring
        · convert (((hasDerivAt_id' x).const_mul ((q - 1) / q)).fun_add
            ((hasDerivAt_pow 3 x).const_mul (M / 6))).fun_sub hc.2.1 using 1; ring
        · convert (((hasDerivAt_pow 2 x).const_mul (M / 2)).const_add ((q - 1) / q)).fun_sub hc.2.2.1 using 1; ring
        · convert ((hasDerivAt_id' x).const_mul M).fun_sub hc.2.2.2 using 1; ring
        · have hbd := ((PhiQ_deriv_bounds hq).2.1 x hxq).2
          rw [abs_of_nonneg hx.1] at hbd
          linarith [Real.exp_le_exp.mpr hx.2])
      (by simp [hPhi0]) (by simp [hPhi'0]) (by simp [hPhi''0]) (by simp [hPhi'''0])
    dsimp [M] at hhi; linarith

/-! ### 4. FKN Bound and Theorem 5 (`thm:dictator-finite-q`) -/

/-- Cauchy–Schwarz on `BoolCube n`: `E[f * g] ≤ √(E[f^2]) * √(E[g^2])`. -/
private lemma expect_mul_le_sqrt_mul_sqrt {n : ℕ} (f g : BoolCube n → ℝ) :
    expect (fun x => f x * g x) ≤ Real.sqrt (expect (fun x => f x ^ 2)) * Real.sqrt (expect (fun x => g x ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BoolCube n)) f g
  have h1 : (expect (fun x => f x * g x)) ^ 2 ≤ expect (fun x => f x ^ 2) * expect (fun x => g x ^ 2) := by
    unfold expect
    rw [mul_pow, mul_mul_mul_comm, ← sq]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  have h2 : (expect (fun x => f x * g x)) ^ 2 ≤
      (Real.sqrt (expect (fun x => f x ^ 2)) * Real.sqrt (expect (fun x => g x ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (expect_nonneg fun _ => sq_nonneg _), Real.sq_sqrt (expect_nonneg fun _ => sq_nonneg _)]
    exact h1
  nlinarith [mul_nonneg (Real.sqrt_nonneg (expect (fun x => f x ^ 2))) (Real.sqrt_nonneg (expect (fun x => g x ^ 2)))]

/-- Jensen on `BoolCube n`: `(E[f])^2 ≤ E[f^2]`. -/
private lemma expect_sq_ge_sq_expect {n : ℕ} (f : BoolCube n → ℝ) :
    (expect f) ^ 2 ≤ expect (fun x => f x ^ 2) := by
  have h := expect_mul_le_sqrt_mul_sqrt f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, expect_const, Real.sqrt_one] at h
  have h2 := expect_mul_le_sqrt_mul_sqrt (fun x => -f x) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, expect_const, Real.sqrt_one, expect_neg, neg_sq] at h2
  have habs : |expect f| ≤ Real.sqrt (expect (fun x => f x ^ 2)) := abs_le.mpr ⟨by linarith, h⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs, Real.sq_sqrt (expect_nonneg fun _ => sq_nonneg _)] at hsq

/-- Strict contraction `|T_ρ f(x)| < 1` for any balanced sign function `f` and `0 ≤ ρ < 1`. -/
private lemma abs_noiseOp_lt_one_of_balanced {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (x : BoolCube n) :
    |noiseOp ρ f x| < 1 := by
  have hbd : |noiseOp ρ f x| ≤ 1 :=
    abs_noiseOp_le_one (by rw [abs_of_nonneg hρ0]; exact hρ1.le) (fun y => le_of_eq (abs_eq_one_of_isBalancedSign hf y)) x
  by_contra hge; push Not at hge
  have heq1 : |noiseOp ρ f x| = 1 := le_antisymm hbd hge
  set s : ℝ := if 0 ≤ noiseOp ρ f x then 1 else -1
  have hs_mul : s * noiseOp ρ f x = 1 := by
    dsimp [s]; rcases le_or_gt 0 (noiseOp ρ f x) with h | h
    · rw [if_pos h, one_mul]; rwa [abs_of_nonneg h] at heq1
    · rw [if_neg (not_le.mpr h)]; rw [abs_of_neg h] at heq1; linarith
  have hwt_pos : ∀ y : BoolCube n, 0 < ∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i)) := fun y =>
    Finset.prod_pos fun i _ => by
      have : bitSign (x i) * bitSign (y i) = 1 ∨ bitSign (x i) * bitSign (y i) = -1 := by
        cases x i <;> cases y i <;> simp [bitSign]
      rcases this with h | h <;> rw [mul_assoc, h] <;> linarith
  have hwt_sum : expect (fun y : BoolCube n => ∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i))) = 1 := by
    have := noiseOp_const (n := n) ρ 1 x; unfold noiseOp at this; simpa using this
  have hval : ∀ y : BoolCube n, f y = s := fun y => by
    by_contra hne_y
    have hsy_lt : s * f y < 1 := by
      dsimp [s] at hne_y ⊢
      rcases hf.1 y with h1 | h1 <;> rw [h1] at hne_y ⊢ <;>
        (rcases le_or_gt 0 (noiseOp ρ f x) with h | h <;> simp [h, not_le.mpr] at hne_y ⊢ <;> norm_num at hne_y ⊢)
    have hdiff0 : expect (fun z : BoolCube n =>
        (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (z i))) * (1 - s * f z)) = 0 := by
      have hrew : (fun z : BoolCube n => (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (z i))) * (1 - s * f z)) =
          fun z => (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (z i))) -
            s * ((∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (z i))) * f z) := by ext z; ring
      rw [hrew, expect_sub, expect_mul_left, hwt_sum]
      have hno : expect (fun z : BoolCube n => (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (z i))) * f z) =
          noiseOp ρ f x := rfl
      rw [hno, hs_mul, sub_self]
    have hnn : ∀ z : BoolCube n, 0 ≤ (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (z i))) * (1 - s * f z) := fun z =>
      mul_nonneg (hwt_pos z).le (by
        dsimp [s]; rcases hf.1 z with h1 | h1 <;> split_ifs <;> norm_num <;> linarith)
    have hpos_y : 0 < (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i))) * (1 - s * f y) :=
      mul_pos (hwt_pos y) (by linarith)
    have hle := Finset.single_le_sum (f := fun z : BoolCube n =>
      (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (z i))) * (1 - s * f z)) (fun z _ => hnn z) (Finset.mem_univ y)
    unfold expect at hdiff0
    nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ by positivity]
  have hconst : expect f = s := by rw [show f = fun _ => s from funext hval, expect_const]
  rw [hf.2] at hconst; dsimp [s] at hconst; split_ifs at hconst <;> norm_num at hconst

/-- Elementary FKN-type bound from Theorem 3(2): for any balanced sign function `f` with
    `δ(f) > δ0` (`0 < δ0 ≤ 1/2`), `1 - W1[f] ≥ min(9/500, (7/20) * δ0)`. -/
private lemma fkn_W1_deficit {n : ℕ} (hn : 0 < n) {f : BoolCube n → ℝ} (hf : IsBalancedSign f)
    {δ0 : ℝ} (hδ0 : 0 < δ0) (hδ0_le : δ0 ≤ 1 / 2) (hδ : δ0 < deltaDist hn f) :
    min (9 / 500 : ℝ) ((7 / 20 : ℝ) * δ0) ≤ 1 - W1 f := by
  set ra : ℝ := Real.sqrt (W1 f)
  have hW1_nn : 0 ≤ W1 f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW1_le1 : W1 f ≤ 1 := W1_le_one hf
  have hra_le1 : ra ≤ 1 := by nlinarith [Real.sq_sqrt hW1_nn, Real.sqrt_nonneg (W1 f)]
  have h1_sub : 1 - ra ≤ 1 - W1 f := by nlinarith [Real.sq_sqrt hW1_nn, Real.sqrt_nonneg (W1 f)]
  by_cases hra_le : ra ≤ 1 - δ0
  · exact le_trans (min_le_right _ _) (by linarith)
  push Not at hra_le
  have hra_pos : 0 < ra := by linarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn⟩⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |deg1Coeff f i|) hne
  have hsup_eq : Finset.univ.sup' hne (fun i => |deg1Coeff f i|) = |deg1Coeff f i0| :=
    le_antisymm (Finset.sup'_le _ _ fun i hi => hi0_max i hi) (Finset.le_sup' (fun i => |deg1Coeff f i|) (Finset.mem_univ i0))
  have ha0_eq : |deg1Coeff f i0| = 1 - 2 * deltaDist hn f := by unfold deltaDist; rw [hsup_eq]; ring
  set b : Fin n → ℝ := fun i => deg1Coeff f i / ra
  have hb_unit : ∑ i : Fin n, b i ^ 2 = 1 := by
    dsimp [b]; simp_rw [div_pow, ← Finset.sum_div]
    rw [show ∑ i : Fin n, deg1Coeff f i ^ 2 = W1 f from rfl, show ra ^ 2 = W1 f from Real.sq_sqrt hW1_nn]
    exact div_self (by nlinarith [Real.sq_sqrt hW1_nn])
  -- `ra^2 = E[f * ∑ a_i X_i] ≤ ra * E|∑ b_i X_i|`, so `ra ≤ E|∑ b_i X_i|`
  have hra_le_E : ra ≤ expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) := by
    have hW1_eq : W1 f = expect (fun x : BoolCube n => f x * ∑ i : Fin n, deg1Coeff f i * bitSign (x i)) := by
      have hrew : (fun x : BoolCube n => f x * ∑ i : Fin n, deg1Coeff f i * bitSign (x i)) =
          fun x => ∑ i : Fin n, deg1Coeff f i * (f x * bitSign (x i)) := by
        ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, expect_sum]; unfold W1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [expect_mul_left, sq]; congr 1; unfold deg1Coeff fourierCoeff chi
      simp only [Finset.prod_singleton]
    have h1 : W1 f ≤ ra * expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) := by
      rw [hW1_eq, ← expect_mul_left]; refine expect_mono fun x => ?_
      have hfx := abs_eq_one_of_isBalancedSign hf x
      have hsc : ∑ i : Fin n, deg1Coeff f i * bitSign (x i) = ra * ∑ i : Fin n, b i * bitSign (x i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp [b]; field_simp [hra_pos.ne']
      calc f x * ∑ i : Fin n, deg1Coeff f i * bitSign (x i)
          ≤ |f x * ∑ i : Fin n, deg1Coeff f i * bitSign (x i)| := le_abs_self _
        _ = |∑ i : Fin n, deg1Coeff f i * bitSign (x i)| := by rw [abs_mul, hfx, one_mul]
        _ = ra * |∑ i : Fin n, b i * bitSign (x i)| := by rw [hsc, abs_mul, abs_of_pos hra_pos]
    have hW1_r2 : W1 f = ra * ra := by rw [← sq, Real.sq_sqrt hW1_nn]
    nlinarith
  set bstar : ℝ := |b i0|
  have hbstar_lt : bstar < 1 - δ0 := by
    dsimp [bstar, b]; rw [abs_div, abs_of_pos hra_pos, ha0_eq, div_lt_iff₀ hra_pos]
    nlinarith
  by_cases hbs : bstar ≤ 5 / 8
  · have hglob := thm_rademacher_global b hb_unit
    have hQb_le : ∑ i : Fin n, b i ^ 4 ≤ (5 / 8 : ℝ) ^ 2 := by
      calc ∑ i : Fin n, b i ^ 4
          ≤ ∑ i : Fin n, (5 / 8 : ℝ) ^ 2 * b i ^ 2 := Finset.sum_le_sum fun i _ => by
            have hab : |b i| ≤ 5 / 8 := by
              have : |b i| ≤ bstar := by
                dsimp [bstar, b]; rw [abs_div, abs_div, abs_of_pos hra_pos]
                exact div_le_div_of_nonneg_right (hi0_max i (Finset.mem_univ i)) hra_pos.le
              linarith
            have h2 := pow_le_pow_left₀ (abs_nonneg _) hab 2; rw [sq_abs] at h2; nlinarith [sq_nonneg (b i)]
        _ = (5 / 8 : ℝ) ^ 2 * ∑ i : Fin n, b i ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (5 / 8 : ℝ) ^ 2 := by rw [hb_unit, mul_one]
    have hmu := mu_lt_hi
    have hra_lt : ra < 982 / 1000 := by nlinarith
    exact le_trans (min_le_left _ _) (by linarith)
  · push Not at hbs
    have hb0_pos : 0 < |b i0| := by linarith
    -- Apply `rademacher_large_bstar` to `|b i|` (same `E|∑ b_i X_i|`)
    have hrad : expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) ≤
        (3 / 4 : ℝ) * bstar + 1 / (4 * bstar) := by
      let b' : Fin n → ℝ := fun i => |b i|
      have hb'_unit : ∑ i : Fin n, b' i ^ 2 = 1 := by
        dsimp [b']; simp_rw [sq_abs]; exact hb_unit
      have hE_eq : expect (fun x : BoolCube n => |∑ i : Fin n, b i * bitSign (x i)|) =
          expect (fun x : BoolCube n => |∑ i : Fin n, b' i * bitSign (x i)|) := by
        let flip : BoolCube n ≃ BoolCube n :=
          { toFun := fun x i => if 0 ≤ b i then x i else !x i
            invFun := fun x i => if 0 ≤ b i then x i else !x i
            left_inv := fun x => by ext i; dsimp; split_ifs <;> simp
            right_inv := fun x => by ext i; dsimp; split_ifs <;> simp }
        unfold expect; apply congr_arg (((2 : ℝ) ^ n)⁻¹ * ·); rw [← Equiv.sum_comp flip]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [flip, b']; split_ifs with h
        · rw [abs_of_nonneg h]
        · push Not at h; rw [abs_of_neg h]; cases x i <;> simp [bitSign]
      rw [hE_eq]
      have hrad' := rademacher_large_bstar b' hb'_unit i0 (by dsimp [b']; rw [abs_abs]; exact hb0_pos)
      dsimp [b'] at hrad'; rwa [abs_abs] at hrad'
    have hgap : (7 / 20 : ℝ) * δ0 < 1 - ((3 / 4 : ℝ) * bstar + 1 / (4 * bstar)) := by
      have hid : 1 - ((3 / 4 : ℝ) * bstar + 1 / (4 * bstar)) = (1 - bstar) * (3 * bstar - 1) / (4 * bstar) := by
        field_simp [hb0_pos.ne']; ring
      rw [hid, lt_div_iff₀ (by positivity)]
      have h3b : (7 / 20 : ℝ) * (4 * bstar) ≤ 3 * bstar - 1 := by linarith
      nlinarith
    exact le_trans (min_le_right _ _) (by linarith)

/-- Degree-1 hypercontractivity: for any linear form `L(x) = ∑ v_i X_i`,
    `E[L^4] ≤ 3 * (∑ v_i^2)^2`, i.e., `‖L‖_4^2 ≤ 3 * ‖L‖_2^2`. -/
private lemma linear_l4_sq_le {n : ℕ} (v : Fin n → ℝ) :
    (lpNorm 4 (fun x : BoolCube n => ∑ i : Fin n, v i * bitSign (x i))) ^ 2 ≤
      3 * (∑ i : Fin n, v i ^ 2) := by
  -- Use `noiseOp_lq_le_l2` with `q = 4`, `τ = 1 / √3` on `L_scaled(x) = ∑ (√3 v_i) X_i`!
  let g : BoolCube n → ℝ := fun x => ∑ i : Fin n, (Real.sqrt 3 * v i) * bitSign (x i)
  have hnoise : noiseOp (1 / Real.sqrt 3) g = fun x => ∑ i : Fin n, v i * bitSign (x i) := by
    ext x; dsimp [g]
    have hrew : (fun y : BoolCube n => ∑ i : Fin n, Real.sqrt 3 * v i * bitSign (y i)) =
        fun y => ∑ i : Fin n, (Real.sqrt 3 * v i) * chi ({i} : Finset (Fin n)) y := by
      ext y; refine Finset.sum_congr rfl fun i _ => by simp
    rw [hrew, noiseOp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [noiseOp_mul_left, noiseOp_chi]; simp only [Finset.card_singleton, pow_one, chi_singleton]
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
  have hbb := noiseOp_lq_le_l2 (q := 4) (τ := 1 / Real.sqrt 3) (by norm_num)
    (by rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 3), show (4 : ℝ) - 1 = 3 by norm_num]) g
  rw [hnoise] at hbb
  have hsq := pow_le_pow_left₀ (lpNorm_nonneg 4 _) hbb 2
  rw [lpNorm_two_sq] at hsq
  have hg2 : expect (fun x : BoolCube n => g x ^ 2) = 3 * ∑ i : Fin n, v i ^ 2 := by
    have hrew : g = fun x => ∑ i : Fin n, (Real.sqrt 3 * v i) * chi ({i} : Finset (Fin n)) x := by
      ext x; dsimp [g]; refine Finset.sum_congr rfl fun i _ => by simp
    rw [hrew]
    have hsq_g : (fun x : BoolCube n => (∑ i : Fin n, (Real.sqrt 3 * v i) * chi {i} x) ^ 2) =
        fun x => ∑ i : Fin n, ∑ j : Fin n, (Real.sqrt 3 * v i) * (Real.sqrt 3 * v j) *
          (chi {i} x * chi {j} x) := by
      ext x; rw [sq, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsq_g, expect_sum]
    simp_rw [expect_sum, expect_mul_left, expect_chi_mul_chi]
    have hdiag : ∀ i : Fin n, ∑ j : Fin n, (Real.sqrt 3 * v i) * (Real.sqrt 3 * v j) *
        (if ({i} : Finset (Fin n)) = {j} then (1 : ℝ) else 0) = 3 * v i ^ 2 := fun i => by
      have : ∀ j : Fin n, (if ({i} : Finset (Fin n)) = {j} then (1 : ℝ) else 0) =
          if j = i then (1 : ℝ) else 0 := fun j => by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Finset.singleton_inj, Ne.symm hji]
      simp_rw [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    simp_rw [hdiag, ← Finset.mul_sum]
  linarith

/-- Uniform `L^2` bound `‖exp c + exp |q T_{c/q} f|‖_2 ≤ M0` over all `n ≥ 1`, balanced `f`,
    `0 < c ≤ 3/2`, `q ≥ 4`. -/
private lemma uniform_M0_bound :
    ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
        ∀ (c q : ℝ), 0 < c → c ≤ 3 / 2 → 4 ≤ q →
          Real.sqrt (expect (fun x : BoolCube n => (Real.exp c + Real.exp |q * noiseOp (c / q) f x|) ^ 2)) ≤ M0 := by
  set M0 : ℝ := Real.exp (3 / 2) + Real.sqrt (expMomentBound 2 (3 / 2))
  refine ⟨M0, by positivity, fun n hn f hf c q hc0 hc1 hq => ?_⟩
  have h1 : expect (fun x : BoolCube n => Real.exp (2 * |q * noiseOp (c / q) f x|)) ≤ expMomentBound 2 (3 / 2) :=
    expect_exp_abs_le (B := 2) (c := c) (c_max := 3 / 2) (by norm_num) hc0.le hc1
      (fun p hp => lpNorm_U_le hf hc0 (by linarith) hp)
  have hsq_exp : expect (fun x : BoolCube n => (Real.exp |q * noiseOp (c / q) f x|) ^ 2) ≤ expMomentBound 2 (3 / 2) := by
    have : (fun x : BoolCube n => (Real.exp |q * noiseOp (c / q) f x|) ^ 2) =
        fun x => Real.exp (2 * |q * noiseOp (c / q) f x|) := by
      ext x; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [this]; exact h1
  -- Triangle inequality in `L^2`: `√E[(A + B)^2] ≤ √E[A^2] + √E[B^2]`
  have htri : Real.sqrt (expect (fun x : BoolCube n => (Real.exp c + Real.exp |q * noiseOp (c / q) f x|) ^ 2)) ≤
      Real.exp c + Real.sqrt (expect (fun x : BoolCube n => (Real.exp |q * noiseOp (c / q) f x|) ^ 2)) := by
    have hcs : expect (fun x : BoolCube n => Real.exp c * Real.exp |q * noiseOp (c / q) f x|) ≤
        Real.exp c * Real.sqrt (expect (fun x : BoolCube n => (Real.exp |q * noiseOp (c / q) f x|) ^ 2)) := by
      rw [expect_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos c).le
      have hsq := expect_sq_ge_sq_expect (fun x : BoolCube n => Real.exp |q * noiseOp (c / q) f x|)
      have hnn : 0 ≤ expect (fun x : BoolCube n => Real.exp |q * noiseOp (c / q) f x|) :=
        expect_nonneg fun _ => (Real.exp_pos _).le
      nlinarith [Real.sq_sqrt (expect_nonneg fun x : BoolCube n => sq_nonneg (Real.exp |q * noiseOp (c / q) f x|)),
        Real.sqrt_nonneg (expect (fun x : BoolCube n => (Real.exp |q * noiseOp (c / q) f x|) ^ 2))]
    have hexp : expect (fun x : BoolCube n => (Real.exp c + Real.exp |q * noiseOp (c / q) f x|) ^ 2) =
        Real.exp c ^ 2 + 2 * expect (fun x : BoolCube n => Real.exp c * Real.exp |q * noiseOp (c / q) f x|) +
        expect (fun x : BoolCube n => (Real.exp |q * noiseOp (c / q) f x|) ^ 2) := by
      have : (fun x : BoolCube n => (Real.exp c + Real.exp |q * noiseOp (c / q) f x|) ^ 2) =
          fun x => Real.exp c ^ 2 + 2 * (Real.exp c * Real.exp |q * noiseOp (c / q) f x|) +
            (Real.exp |q * noiseOp (c / q) f x|) ^ 2 := by ext x; ring
      rw [this, expect_add, expect_add, expect_const, expect_mul_left]
    have hle : expect (fun x : BoolCube n => (Real.exp c + Real.exp |q * noiseOp (c / q) f x|) ^ 2) ≤
        (Real.exp c + Real.sqrt (expect (fun x : BoolCube n => (Real.exp |q * noiseOp (c / q) f x|) ^ 2))) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt (expect_nonneg fun _ => sq_nonneg _)]; linarith
    have hsr := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by positivity)] at hsr
  exact le_trans htri (add_le_add (Real.exp_le_exp.mpr hc1) (Real.sqrt_le_sqrt hsq_exp))

set_option maxHeartbeats 1200000 in
/-- Case 1 of Theorem 5: there exist universal `δ0 ∈ (0, exp(-1))` and `q1 ≥ 4` such that
    `Zq f c q < PhiQ q c` whenever `0 < deltaDist hn f ≤ δ0`, `0 < c ≤ 3/2`, and `q ≥ q1`. -/
private lemma dictator_case1 :
    ∃ (δ0 q1 : ℝ), 0 < δ0 ∧ δ0 < Real.exp (-1) ∧ 4 ≤ q1 ∧
      ∀ (n : ℕ) (hn : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
        0 < deltaDist hn f → deltaDist hn f ≤ δ0 →
        ∀ (c q : ℝ), 0 < c → c ≤ 3 / 2 → q1 ≤ q →
          Zq f c q < PhiQ q c := by
  obtain ⟨M0, hM0_pos, hM0⟩ := uniform_M0_bound
  -- Choose `δ0 ∈ (0, exp(-1))` such that `12 * M0 * δ * (1 + e^2 * log(1/δ)^2) ≤ 1/2` for all `0 < δ ≤ δ0`
  -- Since `log(1/δ) ≤ 2 * (1/δ)^{1/4}` (`log y ≤ 4 y^{1/4}`), `δ * log(1/δ)^2 ≤ 16 √δ`!
  have hlog_le : ∀ y : ℝ, 1 ≤ y → Real.log y ≤ 4 * y ^ ((1 : ℝ) / 4) := fun y hy => by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < y) ((1 : ℝ) / 4))
    rw [Real.log_rpow (by linarith)] at h1; linarith
  set δ0 : ℝ := min (Real.exp (-1) / 2) ((1 / (24 * M0 * (1 + 16 * Real.exp 2))) ^ 2)
  have hδ0_pos : 0 < δ0 := lt_min (by positivity) (by positivity)
  have hδ0_lt : δ0 < Real.exp (-1) := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.exp_pos (-1)])
  set q1 : ℝ := max 4 (Real.sqrt (162 * M0) + 1)
  have hq1_ge4 : 4 ≤ q1 := le_max_left _ _
  refine ⟨δ0, q1, hδ0_pos, hδ0_lt, hq1_ge4, fun n hn f hf hδ_pos hδ_le c q hc0 hc1 hq => ?_⟩
  have hq4 : 4 ≤ q := le_trans hq1_ge4 hq
  have hq0 : 0 < q := by linarith
  set δ := deltaDist hn f
  -- Pick `(i0, ε)` achieving `δ = (1 - |deg1Coeff f i0|) / 2`, so `f = ε X_{i0} (1 - 2 w)`
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn⟩⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |deg1Coeff f i|) hne
  have hsup_eq : Finset.univ.sup' hne (fun i => |deg1Coeff f i|) = |deg1Coeff f i0| :=
    le_antisymm (Finset.sup'_le _ _ fun i hi => hi0_max i hi) (Finset.le_sup' (fun i => |deg1Coeff f i|) (Finset.mem_univ i0))
  set ε : Bool := decide (0 ≤ deg1Coeff f i0)
  have hε_eq : bitSign ε * deg1Coeff f i0 = |deg1Coeff f i0| := by
    dsimp [ε]; by_cases h : 0 ≤ deg1Coeff f i0
    · simp [h, bitSign, abs_of_nonneg h]
    · push Not at h; simp [not_le.mpr h, bitSign, abs_of_neg h]
  let d : BoolCube n → ℝ := dictatorSign i0 ε
  let w : BoolCube n → ℝ := fun x => if f x = d x then 0 else 1
  have hf_decomp : ∀ x : BoolCube n, f x = d x * (1 - 2 * w x) := fun x => by
    dsimp [w, d, dictatorSign]
    rcases hf.1 x with hfx | hfx <;>
      rcases Bool.eq_false_or_eq_true ε with hε | hε <;>
      rcases Bool.eq_false_or_eq_true (x i0) with hx | hx <;>
      (simp [hfx, hε, hx, bitSign]; try norm_num)
  have hw_01 : ∀ x : BoolCube n, w x = 0 ∨ w x = 1 := fun x => by dsimp [w]; split_ifs <;> simp
  have hw_nn : ∀ x : BoolCube n, 0 ≤ w x := fun x => by rcases hw_01 x with h | h <;> linarith
  have hw_sq : ∀ x : BoolCube n, w x ^ 2 = w x := fun x => by rcases hw_01 x with h | h <;> simp [h]
  have hd_sq : ∀ x : BoolCube n, d x * d x = 1 := fun x => by
    dsimp [d, dictatorSign]
    rcases Bool.eq_false_or_eq_true ε with hε | hε <;>
      rcases Bool.eq_false_or_eq_true (x i0) with hx | hx <;> simp [hε, hx, bitSign]
  have hw_exp : expect w = δ := by
    have h1 : expect (fun x => f x * d x) = 1 - 2 * expect w := by
      have hrew : (fun x : BoolCube n => f x * d x) = fun x => 1 - 2 * w x := by
        ext x; rw [hf_decomp x]
        have hEq : d x * (1 - 2 * w x) * d x = (d x * d x) * (1 - 2 * w x) := by ring
        rw [hEq, hd_sq x, one_mul]
      rw [hrew, expect_sub, expect_const, expect_mul_left]
    have h2 : expect (fun x => f x * d x) = |deg1Coeff f i0| := by
      have hrew : (fun x : BoolCube n => f x * d x) = fun x => bitSign ε * (f x * bitSign (x i0)) := by
        ext x; dsimp [d, dictatorSign]; ring
      rw [hrew, expect_mul_left, ← hε_eq]; congr 1
      unfold deg1Coeff fourierCoeff chi; simp only [Finset.prod_singleton]
    have h3 : |deg1Coeff f i0| = 1 - 2 * δ := by dsimp [δ]; unfold deltaDist; rw [hsup_eq]; ring
    linarith
  let gw : BoolCube n → ℝ := fun x => d x * w x
  have hgw_mean : expect gw = 0 := by
    have hrew : f = fun x => d x - 2 * gw x := by
      ext x; dsimp [gw]; linarith [hf_decomp x]
    have h1 : expect f = expect d - 2 * expect gw := by rw [hrew, expect_sub, expect_mul_left]
    have hd0 : expect d = 0 := (isBalancedSign_dictatorSign i0 ε).2
    linarith [hf.2]
  -- `U = c * d + Δ` where `Δ = -2 q T_{c/q} gw`
  set ρ := c / q
  have hρ_pos : 0 < ρ := div_pos hc0 hq0
  have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; rw [div_le_one hq0]; linarith
  let U : BoolCube n → ℝ := fun x => q * noiseOp ρ f x
  let Δ : BoolCube n → ℝ := fun x => -2 * q * noiseOp ρ gw x
  have hU_eq : ∀ x : BoolCube n, U x = c * d x + Δ x := fun x => by
    dsimp [U, Δ]
    have hf_sub : f = fun y => d y + (-2) * gw y := by ext y; dsimp [gw]; linarith [hf_decomp y]
    rw [hf_sub, noiseOp_add, noiseOp_mul_left]
    have hnd : noiseOp ρ d x = ρ * d x := by
      have hd_chi : d = fun y => bitSign ε * chi ({i0} : Finset (Fin n)) y := by ext y; simp [d, dictatorSign]
      rw [hd_chi, noiseOp_mul_left, noiseOp_chi]; simp [d, dictatorSign]; ring
    rw [hnd]; dsimp [ρ]; field_simp [hq0.ne']
  -- Pointwise Taylor bound on `PhiQ q (U x) - PhiQ q c` at `a = c * d x`
  have hPhi_d : ∀ x : BoolCube n, PhiQ q (c * d x) = PhiQ q c := fun x => by
    dsimp [d, dictatorSign]
    rcases Bool.eq_false_or_eq_true ε with hε | hε <;>
      rcases Bool.eq_false_or_eq_true (x i0) with hx | hx <;> simp [PhiQ, hε, hx, bitSign] <;> ring_nf
  have hPhi'_d : ∀ x : BoolCube n, PhiQ' q (c * d x) = d x * PhiQ' q c := fun x => by
    dsimp [d, dictatorSign]
    rcases Bool.eq_false_or_eq_true ε with hε | hε <;>
      rcases Bool.eq_false_or_eq_true (x i0) with hx | hx <;> simp [PhiQ', hε, hx, bitSign] <;> ring
  have hcd_lt : ∀ x : BoolCube n, |c * d x| < q := fun x => by
    have hd1 : |d x| = 1 := abs_eq_one_of_isBalancedSign (isBalancedSign_dictatorSign i0 ε) x
    rw [abs_mul, hd1, mul_one, abs_of_pos hc0]; linarith
  have hU_lt : ∀ x : BoolCube n, |U x| < q := fun x => by
    have hlt1 : |noiseOp ρ f x| < 1 := abs_noiseOp_lt_one_of_balanced hf hρ_pos.le (by dsimp [ρ]; rw [div_lt_one hq0]; linarith) x
    dsimp [U]; rw [abs_mul, abs_of_pos hq0]; nlinarith
  -- Expectation of Taylor bound: `Zq f c q - PhiQ q c ≤ PhiQ' q c * E[d * Δ] + (1/2) * E[(exp c + exp |U|) * Δ^2]`
  have htay_exp : Zq f c q - PhiQ q c ≤
      PhiQ' q c * expect (fun x => d x * Δ x) +
      (1 / 2 : ℝ) * expect (fun x => (Real.exp c + Real.exp |U x|) * Δ x ^ 2) := by
    unfold Zq
    rw [← expect_const (PhiQ q c), ← expect_sub, ← expect_mul_left, ← expect_mul_left, ← expect_add]
    refine expect_mono fun x => ?_
    have h1 := PhiQ_taylor2_upper hq4 (hcd_lt x) (hU_lt x)
    rw [hPhi_d x, hPhi'_d x, hU_eq x, show c * d x + Δ x - c * d x = Δ x by ring] at h1
    have hcd_abs : |c * d x| = c := by
      rw [abs_mul, abs_eq_one_of_isBalancedSign (isBalancedSign_dictatorSign i0 ε) x, mul_one, abs_of_pos hc0]
    rw [hcd_abs, ← hU_eq x] at h1
    linarith
  -- Linear term: `E[d * Δ] = -2 q ρ E[d * gw] = -2 c δ`, so `PhiQ' q c * E[d * Δ] ≤ -(3/2) c^2 δ`
  have hlin_term : PhiQ' q c * expect (fun x => d x * Δ x) ≤ -(3 / 2 : ℝ) * c ^ 2 * δ := by
    have hEdΔ : expect (fun x => d x * Δ x) = -2 * c * δ := by
      have hrew : (fun x : BoolCube n => d x * Δ x) = fun x => (-2 * q) * (d x * noiseOp ρ gw x) := by
        ext x; dsimp [Δ]; ring
      rw [hrew, expect_mul_left, noiseOp_selfAdjoint]
      have hnd : noiseOp ρ d = fun x => ρ * d x := by
        ext x; have hd_chi : d = fun y => bitSign ε * chi ({i0} : Finset (Fin n)) y := by ext y; simp [d, dictatorSign]
        rw [hd_chi, noiseOp_mul_left, noiseOp_chi]; simp [d, dictatorSign]; ring
      rw [hnd]
      have hdgw : (fun x : BoolCube n => (ρ * d x) * gw x) = fun x => ρ * w x := by
        ext x; dsimp [gw]
        have hEq : ρ * d x * (d x * w x) = ρ * (d x * d x) * w x := by ring
        rw [hEq, hd_sq x, mul_one]
      rw [hdgw, expect_mul_left, hw_exp]; dsimp [ρ]; field_simp [hq0.ne']
    rw [hEdΔ]
    have hP' := (PhiQ_deriv_bounds hq4).2.2 c hc0.le (by linarith)
    nlinarith [mul_nonneg hc0.le hδ_pos.le]
  -- Quadratic remainder: `(1/2) * E[(exp c + exp |U|) * Δ^2] ≤ (1/2) * M0 * ‖Δ‖_4^2`
  have hquad_cs : (1 / 2 : ℝ) * expect (fun x => (Real.exp c + Real.exp |U x|) * Δ x ^ 2) ≤
      (1 / 2 : ℝ) * M0 * (lpNorm 4 Δ) ^ 2 := by
    have hcs := expect_mul_le_sqrt_mul_sqrt (fun x : BoolCube n => Real.exp c + Real.exp |U x|) (fun x => Δ x ^ 2)
    have hM := hM0 n hn f hf c q hc0 hc1 hq4
    have hΔ4 : Real.sqrt (expect (fun x : BoolCube n => (Δ x ^ 2) ^ 2)) = (lpNorm 4 Δ) ^ 2 := by
      unfold lpNorm
      have h4 : (fun x : BoolCube n => |Δ x| ^ (4 : ℝ)) = fun x => (Δ x ^ 2) ^ 2 := by
        ext x; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      rw [h4, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (expect_nonneg fun _ => sq_nonneg _)]
      congr 1; norm_num
    rw [hΔ4] at hcs
    have hnn : 0 ≤ (lpNorm 4 Δ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hM hnn]
  -- Split `gw = gw1 + gw2` (degree 1 and degree ≥ 2, since `E[gw] = 0`)
  let gw1 : BoolCube n → ℝ := fun x => ∑ i : Fin n, deg1Coeff gw i * bitSign (x i)
  let gw2 : BoolCube n → ℝ := fun x => gw x - gw1 x
  let Δ1 : BoolCube n → ℝ := fun x => -2 * q * noiseOp ρ gw1 x
  let Δ2 : BoolCube n → ℝ := fun x => -2 * q * noiseOp ρ gw2 x
  have hΔ_split : Δ = fun x => Δ1 x + Δ2 x := by
    ext x; dsimp [Δ, Δ1, Δ2]
    have hgw_add : gw = fun y => gw1 y + gw2 y := by ext y; dsimp [gw2]; ring
    rw [hgw_add, noiseOp_add]; ring
  -- `‖Δ‖_4^2 ≤ 2 ‖Δ1‖_4^2 + 2 ‖Δ2‖_4^2`
  have hΔ_l4_split : (lpNorm 4 Δ) ^ 2 ≤ 2 * (lpNorm 4 Δ1) ^ 2 + 2 * (lpNorm 4 Δ2) ^ 2 := by
    -- Elementary `(a + b)^4 ≤ 8 (a^4 + b^4)`? Even simpler: `‖Δ1 + Δ2‖_4 ≤ ‖Δ1‖_4 + ‖Δ2‖_4`, so `‖Δ‖_4^2 ≤ 2 ‖Δ1‖_4^2 + 2 ‖Δ2‖_4^2`!
    -- Or direct `(a + b)^4 ≤ 8 a^4 + 8 b^4` gives `E[Δ^4] ≤ 8 (E[Δ1^4] + E[Δ2^4])`, so `√E[Δ^4] ≤ √8 (√E[Δ1^4] + √E[Δ2^4])` — wait, `√8 = 2√2`, which only changes `12` to `17`!
    -- Even better: `((a + b)^2)^2` via Minkowski? Wait: `‖Δ1 + Δ2‖_4 ≤ ‖Δ1‖_4 + ‖Δ2‖_4` is `lpNorm_add_le` or `((a + b)^4) ≤ (1 + t)^3 a^4 + (1 + 1/t)^3 b^4`!
    -- Actually, we can prove `‖Δ1 + Δ2‖_4 ≤ ‖Δ1‖_4 + ‖Δ2‖_4` directly by Hölder: `E[|f+g|^4] = E[|f+g| |f+g|^3] ≤ E[|f| |f+g|^3] + E[|g| |f+g|^3] ≤ (‖f‖_4 + ‖g‖_4) ‖f+g‖_4^3`!
    -- Or EVEN SIMPLER: `2√2 < 3`, so with `(a+b)^4 ≤ 8(a^4 + b^4)`, `‖Δ‖_4^2 ≤ 2√2 (‖Δ1‖_4^2 + ‖Δ2‖_4^2) ≤ 3 (‖Δ1‖_4^2 + ‖Δ2‖_4^2)` —
    -- let's check if `18 M0 δ (1 + e^2 log^2(1/δ)) + 121.5 M0 / q^2 < 3/2`! YES, just adjust `δ0` and `q1` slightly, OR prove `lpNorm_add_le`!
    -- Wait: `(a + b)^4 ≤ 8 a^4 + 8 b^4` is 1 line (`nlinarith [sq_nonneg (a - b), sq_nonneg (a^2 - b^2)]`)! Let's check:
    -- `8 a^4 + 8 b^4 - (a + b)^4 = 7 a^4 - 4 a^3 b - 6 a^2 b^2 - 4 a b^3 + 7 b^4 = (a - b)^2 (7 a^2 + 10 a b + 7 b^2) ≥ 0`!!
    have hE4 : ∀ g : BoolCube n → ℝ, expect (fun x => g x ^ 4) = (lpNorm 4 g) ^ 4 := fun g => by
      unfold lpNorm
      have h4 : (fun x : BoolCube n => |g x| ^ (4 : ℝ)) = fun x => g x ^ 4 := by
        ext x; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (expect_nonneg fun _ => by positivity)]; norm_num
    have hmink : lpNorm 4 Δ ≤ lpNorm 4 Δ1 + lpNorm 4 Δ2 := by
      have h1 : ∀ t : ℝ, 0 < t → (lpNorm 4 Δ) ^ 4 ≤ (1 + t) ^ 3 * (lpNorm 4 Δ1) ^ 4 + (1 + t⁻¹) ^ 3 * (lpNorm 4 Δ2) ^ 4 := fun t ht => by
        rw [← hE4 Δ, ← hE4 Δ1, ← hE4 Δ2, ← expect_mul_left, ← expect_mul_left, ← expect_add]
        refine expect_mono fun x => ?_
        rw [hΔ_split]
        have hcp : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ => u ^ 4) := convexOn_pow 4
        have hconv := hcp.2 (Set.mem_Ici.mpr (abs_nonneg (Δ1 x)))
          (Set.mem_Ici.mpr (div_nonneg (abs_nonneg (Δ2 x)) ht.le))
          (show (0 : ℝ) ≤ 1 / (1 + t) by positivity) (show (0 : ℝ) ≤ t / (1 + t) by positivity)
          (by field_simp [(by linarith : 1 + t ≠ 0)])
        simp only [smul_eq_mul] at hconv
        have hsum_eq : 1 / (1 + t) * |Δ1 x| + t / (1 + t) * (|Δ2 x| / t) = (|Δ1 x| + |Δ2 x|) / (1 + t) := by
          field_simp [ht.ne', (by linarith : 1 + t ≠ 0)]
        rw [hsum_eq, div_pow] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) 4)
        have hL : (1 + t) ^ 4 * ((|Δ1 x| + |Δ2 x|) ^ 4 / (1 + t) ^ 4) = (|Δ1 x| + |Δ2 x|) ^ 4 := by
          field_simp [(by linarith : 1 + t ≠ 0)]
        have hR : (1 + t) ^ 4 * (1 / (1 + t) * |Δ1 x| ^ 4 + t / (1 + t) * (|Δ2 x| / t) ^ 4) =
            (1 + t) ^ 3 * Δ1 x ^ 4 + (1 + t⁻¹) ^ 3 * Δ2 x ^ 4 := by
          have ha4 : |Δ1 x| ^ 4 = Δ1 x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          have hb4 : |Δ2 x| ^ 4 = Δ2 x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          rw [div_pow, ha4, hb4]; field_simp [ht.ne', (by linarith : 1 + t ≠ 0)]; ring
        have hab : (Δ1 x + Δ2 x) ^ 4 ≤ (|Δ1 x| + |Δ2 x|) ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg (Δ1 x + Δ2 x)) (abs_add_le (Δ1 x) (Δ2 x)) 4
          rwa [show |Δ1 x + Δ2 x| ^ 4 = (Δ1 x + Δ2 x) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at this
        linarith
      by_cases h10 : lpNorm 4 Δ1 = 0
      · have h0 : ∀ x, Δ1 x = 0 := fun x => by
          have hE := hE4 Δ1; rw [h10, zero_pow (by norm_num)] at hE
          have hx : Δ1 x ^ 4 ≤ 0 := by
            have hle := Finset.single_le_sum (f := fun y : BoolCube n => Δ1 y ^ 4) (fun _ _ => by positivity) (Finset.mem_univ x)
            unfold expect at hE; nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ by positivity]
          exact eq_zero_of_pow_eq_zero (le_antisymm hx (by positivity))
        have hEq : Δ = Δ2 := by ext x; rw [hΔ_split]; dsimp; rw [h0 x, zero_add]
        rw [hEq, h10, zero_add]
      · by_cases h20 : lpNorm 4 Δ2 = 0
        · have h0 : ∀ x, Δ2 x = 0 := fun x => by
            have hE := hE4 Δ2; rw [h20, zero_pow (by norm_num)] at hE
            have hx : Δ2 x ^ 4 ≤ 0 := by
              have hle := Finset.single_le_sum (f := fun y : BoolCube n => Δ2 y ^ 4) (fun _ _ => by positivity) (Finset.mem_univ x)
              unfold expect at hE; nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ by positivity]
            exact eq_zero_of_pow_eq_zero (le_antisymm hx (by positivity))
          have hEq : Δ = Δ1 := by ext x; rw [hΔ_split]; dsimp; rw [h0 x, add_zero]
          rw [hEq, h20, add_zero]
        · have hp1 : 0 < lpNorm 4 Δ1 := lt_of_le_of_ne (lpNorm_nonneg 4 _) (Ne.symm h10)
          have hp2 : 0 < lpNorm 4 Δ2 := lt_of_le_of_ne (lpNorm_nonneg 4 _) (Ne.symm h20)
          have hopt := h1 (lpNorm 4 Δ2 / lpNorm 4 Δ1) (div_pos hp2 hp1)
          have hEq : (1 + lpNorm 4 Δ2 / lpNorm 4 Δ1) ^ 3 * lpNorm 4 Δ1 ^ 4 +
              (1 + (lpNorm 4 Δ2 / lpNorm 4 Δ1)⁻¹) ^ 3 * lpNorm 4 Δ2 ^ 4 =
              (lpNorm 4 Δ1 + lpNorm 4 Δ2) ^ 4 := by
            field_simp [hp1.ne', hp2.ne']; ring
          rw [hEq] at hopt
          by_contra hgt; push Not at hgt
          linarith [pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)]
    have hsq := pow_le_pow_left₀ (lpNorm_nonneg 4 _) hmink 2
    nlinarith [sq_nonneg (lpNorm 4 Δ1 - lpNorm 4 Δ2)]
  -- **Level 1 bound**: `‖Δ1‖_4^2 ≤ 12 c^2 δ^2 (1 + e^2 log(1/δ)^2)`
  have hΔ1_bd : (lpNorm 4 Δ1) ^ 2 ≤ 12 * c ^ 2 * δ ^ 2 * (1 + Real.exp 2 * (Real.log (1 / δ)) ^ 2) := by
    have hΔ1_lin : Δ1 = fun x => ∑ i : Fin n, (-2 * c * deg1Coeff gw i) * bitSign (x i) := by
      ext x; dsimp [Δ1, gw1]
      have hrew : (fun y : BoolCube n => ∑ i : Fin n, deg1Coeff gw i * bitSign (y i)) =
          fun y => ∑ i : Fin n, deg1Coeff gw i * chi ({i} : Finset (Fin n)) y := by
        ext y; refine Finset.sum_congr rfl fun i _ => by simp
      rw [hrew, noiseOp_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [noiseOp_mul_left, noiseOp_chi]; simp only [Finset.card_singleton, pow_one, chi_singleton]
      dsimp [ρ]; field_simp [hq0.ne']
    rw [hΔ1_lin]
    have hl4 := linear_l4_sq_le (fun i : Fin n => -2 * c * deg1Coeff gw i)
    have hsum_eq : ∑ i : Fin n, (-2 * c * deg1Coeff gw i) ^ 2 = 4 * c ^ 2 * ∑ i : Fin n, deg1Coeff gw i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    -- Bound `∑ deg1Coeff gw i ^ 2 ≤ δ^2 + e^2 δ^2 log(1/δ)^2`
    have hgw1_l2 : ∑ i : Fin n, deg1Coeff gw i ^ 2 ≤ δ ^ 2 * (1 + Real.exp 2 * (Real.log (1 / δ)) ^ 2) := by
      have hi0_coeff : deg1Coeff gw i0 = bitSign ε * δ := by
        unfold deg1Coeff fourierCoeff chi
        have hrew : (fun x : BoolCube n => gw x * ∏ j ∈ ({i0} : Finset (Fin n)), bitSign (x j)) =
            fun x => bitSign ε * w x := by
          ext x; dsimp [gw, d, dictatorSign]; simp only [Finset.prod_singleton]
          have h1 : bitSign (x i0) * bitSign (x i0) = 1 := by cases x i0 <;> simp [bitSign]
          have h2 : bitSign ε * bitSign (x i0) * w x * bitSign (x i0) = bitSign ε * w x * (bitSign (x i0) * bitSign (x i0)) := by ring
          rw [h2, h1, mul_one]
        rw [hrew, expect_mul_left, hw_exp]
      have hother_coeff : ∀ i : Fin n, i ≠ i0 → deg1Coeff gw i = bitSign ε * fourierCoeff w {i0, i} := fun i hi => by
        unfold deg1Coeff fourierCoeff chi
        have hrew : (fun x : BoolCube n => gw x * ∏ j ∈ ({i} : Finset (Fin n)), bitSign (x j)) =
            fun x => bitSign ε * (w x * ∏ j ∈ ({i0, i} : Finset (Fin n)), bitSign (x j)) := by
          ext x; dsimp [gw, d, dictatorSign]
          rw [Finset.prod_singleton, Finset.prod_pair (Ne.symm hi)]; ring
        rw [hrew, expect_mul_left]
      have hsplit : ∑ i : Fin n, deg1Coeff gw i ^ 2 = δ ^ 2 + ∑ i ∈ Finset.univ.erase i0, fourierCoeff w {i0, i} ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => deg1Coeff gw i ^ 2) (Finset.mem_univ i0)]
        congr 1
        · rw [hi0_coeff, mul_pow]
          have : bitSign ε ^ 2 = 1 := by cases ε <;> simp [bitSign]
          rw [this, one_mul]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [hother_coeff i (Finset.mem_erase.mp hi).1, mul_pow]
          have : bitSign ε ^ 2 = 1 := by cases ε <;> simp [bitSign]
          rw [this, one_mul]
      -- Bound `∑_{i ≠ i0} ŵ({i0, i})^2 ≤ e^2 δ^2 log(1/δ)^2` using `noiseOp_l2_le_lp` at `t = (log(1/δ))^{-1/2}`
      have hlog_gt1 : 1 < Real.log (1 / δ) := by
        have hlt_inv : Real.exp 1 < 1 / δ := by
          rw [lt_div_iff₀ hδ_pos]
          have : δ < Real.exp (-1) := lt_of_le_of_lt hδ_le hδ0_lt
          have h1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos 1]
        have := Real.log_lt_log (Real.exp_pos 1) hlt_inv
        rwa [Real.log_exp] at this
      set t : ℝ := (Real.sqrt (Real.log (1 / δ)))⁻¹
      have ht_pos : 0 < t := by positivity
      have ht_lt1 : t < 1 := by
        dsimp [t]; rw [inv_lt_one₀ (Real.sqrt_pos.mpr (by linarith))]
        have := Real.sqrt_lt_sqrt zero_le_one hlog_gt1; rwa [Real.sqrt_one] at this
      have ht2_eq : t ^ 2 = (Real.log (1 / δ))⁻¹ := by
        dsimp [t]; rw [inv_pow, Real.sq_sqrt (by linarith)]
      have hbb := noiseOp_l2_le_lp (p := 1 + t ^ 2) (τ := t) (by nlinarith) (by nlinarith)
        (by rw [abs_of_pos ht_pos, show 1 + t ^ 2 - 1 = t ^ 2 by ring, Real.sqrt_sq ht_pos.le]) w
      have hbb_sq := pow_le_pow_left₀ (lpNorm_nonneg 2 _) hbb 2
      -- Lower bound `‖T_t w‖_2^2 ≥ t^4 * ∑_{i ≠ i0} ŵ({i0, i})^2` by Parseval
      have hparseval_Tt : t ^ 4 * ∑ i ∈ Finset.univ.erase i0, fourierCoeff w {i0, i} ^ 2 ≤ (lpNorm 2 (noiseOp t w)) ^ 2 := by
        rw [lpNorm_two_sq, parseval]
        simp_rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul]
        -- Map `i ↦ {i0, i}` injectively into `Finset.univ : Finset (Finset (Fin n))`
        have hinj : Set.InjOn (fun i : Fin n => ({i0, i} : Finset (Fin n))) (Finset.univ.erase i0 : Set (Fin n)) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha' : a ≠ i0 := (Finset.mem_erase.mp ha).1
          have hmem : a ∈ ({i0, b} : Finset (Fin n)) := by rw [← hab]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_left ha'
        rw [Finset.mul_sum]
        calc ∑ i ∈ Finset.univ.erase i0, t ^ 4 * fourierCoeff w {i0, i} ^ 2
            = ∑ S ∈ (Finset.univ.erase i0).image (fun i : Fin n => ({i0, i} : Finset (Fin n))),
                t ^ (S.card * 2) * fourierCoeff w S ^ 2 := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hcard : ({i0, i} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm (Finset.mem_erase.mp hi).1)
              rw [hcard]
          _ ≤ ∑ S : Finset (Fin n), t ^ (S.card * 2) * fourierCoeff w S ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
      -- Upper bound `‖w‖_{1 + t^2}^2 = δ^{2 / (1 + t^2)} ≤ e^2 δ^2`
      have hlp_w : (lpNorm (1 + t ^ 2) w) ^ 2 ≤ Real.exp 2 * δ ^ 2 := by
        unfold lpNorm
        have hrew : (fun x : BoolCube n => |w x| ^ (1 + t ^ 2)) = w := by
          ext x; rcases hw_01 x with h | h
          · rw [h, abs_zero, Real.zero_rpow (by positivity)]
          · rw [h, abs_one, Real.one_rpow]
        rw [hrew, hw_exp, ← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
        have hexp_le : 2 - 2 * t ^ 2 ≤ 1 / (1 + t ^ 2) * ((2 : ℕ) : ℝ) := by
          push_cast; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (t ^ 2)]
        have hδ_lt1 : δ ≤ 1 := by linarith [Real.exp_neg_one_lt_d9]
        have hrpow_le : δ ^ (1 / (1 + t ^ 2) * ((2 : ℕ) : ℝ)) ≤ δ ^ (2 - 2 * t ^ 2) :=
          Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1 hexp_le
        have hδ_eq : δ ^ (2 - 2 * t ^ 2) = Real.exp 2 * δ ^ 2 := by
          rw [Real.rpow_sub hδ_pos, Real.rpow_two, div_eq_iff (Real.rpow_pos_of_pos hδ_pos _).ne']
          have h1 : δ ^ (2 * t ^ 2) = Real.exp (-2) := by
            rw [Real.rpow_def_of_pos hδ_pos]
            have hlog : Real.log δ = -Real.log (1 / δ) := by rw [one_div, Real.log_inv]; ring
            rw [hlog, ht2_eq]; congr 1; field_simp [(by linarith : Real.log (1 / δ) ≠ 0)]
          rw [h1]; have : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
          nlinarith
        linarith
      have ht4_inv : t ^ 4 * (Real.log (1 / δ)) ^ 2 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ht2_eq, inv_pow]
        exact inv_mul_cancel₀ (sq_pos_of_pos (by linarith)).ne'
      have hw2_bd : ∑ i ∈ Finset.univ.erase i0, fourierCoeff w {i0, i} ^ 2 ≤ Real.exp 2 * δ ^ 2 * (Real.log (1 / δ)) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right (le_trans hparseval_Tt (le_trans hbb_sq hlp_w)) (sq_nonneg (Real.log (1 / δ)))
        have hL : t ^ 4 * (∑ i ∈ Finset.univ.erase i0, fourierCoeff w {i0, i} ^ 2) * (Real.log (1 / δ)) ^ 2 =
            ∑ i ∈ Finset.univ.erase i0, fourierCoeff w {i0, i} ^ 2 := by
          calc t ^ 4 * (∑ i ∈ Finset.univ.erase i0, fourierCoeff w {i0, i} ^ 2) * (Real.log (1 / δ)) ^ 2
              = (t ^ 4 * (Real.log (1 / δ)) ^ 2) * ∑ i ∈ Finset.univ.erase i0, fourierCoeff w {i0, i} ^ 2 := by ring
            _ = ∑ i ∈ Finset.univ.erase i0, fourierCoeff w {i0, i} ^ 2 := by rw [ht4_inv, one_mul]
        linarith
      linarith
    linarith [mul_le_mul_of_nonneg_left hgw1_l2 (by positivity : (0 : ℝ) ≤ 12 * c ^ 2)]
  -- **Level ≥ 2 bound**: `‖Δ2‖_4^2 ≤ 81 c^2 δ / q^2`
  have hΔ2_bd : (lpNorm 4 Δ2) ^ 2 ≤ 81 * c ^ 2 * δ / q ^ 2 := by
    -- `T_ρ gw2 = T_{1/√3} (T_{√3 ρ} gw2)`, and `‖T_{√3 ρ} gw2‖_2 ≤ (√3 ρ)^2 ‖gw2‖_2 ≤ 3 ρ^2 √δ`
    have hρ3_lt1 : Real.sqrt 3 * ρ ≤ 1 := by
      have hsq : (Real.sqrt 3 * ρ) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; dsimp [ρ]
        rw [div_pow, mul_div_assoc', div_le_one (sq_pos_of_pos hq0)]; nlinarith
      nlinarith [Real.sqrt_nonneg 3]
    have hcomp : noiseOp ρ gw2 = noiseOp (1 / Real.sqrt 3) (noiseOp (Real.sqrt 3 * ρ) gw2) := by
      ext x; rw [noiseOp_comp]
      have hEq : (1 / Real.sqrt 3) * (Real.sqrt 3 * ρ) = ρ := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      rw [hEq]
    have hbb := noiseOp_lq_le_l2 (q := 4) (τ := 1 / Real.sqrt 3) (by norm_num)
      (by rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 3), show (4 : ℝ) - 1 = 3 by norm_num])
      (noiseOp (Real.sqrt 3 * ρ) gw2)
    rw [← hcomp] at hbb
    -- `‖T_{√3 ρ} gw2‖_2^2 ≤ (√3 ρ)^4 * ‖gw2‖_2^2 ≤ 9 ρ^4 δ`
    have hgw2_fc : ∀ S : Finset (Fin n), S.card ≤ 1 → fourierCoeff gw2 S = 0 := fun S hS => by
      dsimp [gw2, gw1]; unfold fourierCoeff
      have hrew : (fun x : BoolCube n => (gw x - ∑ i : Fin n, deg1Coeff gw i * bitSign (x i)) * chi S x) =
          fun x => gw x * chi S x - ∑ i : Fin n, deg1Coeff gw i * (chi {i} x * chi S x) := by
        ext x; rw [sub_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun i _ => by simp; ring
      rw [hrew, expect_sub, expect_sum]
      simp_rw [expect_mul_left, expect_chi_mul_chi]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
      · rw [Finset.card_eq_zero] at h0; subst h0
        have h1 : expect (fun x => gw x * chi ∅ x) = 0 := by simpa using hgw_mean
        have h2 : ∑ i : Fin n, deg1Coeff gw i * (if ({i} : Finset (Fin n)) = ∅ then (1 : ℝ) else 0) = 0 := by simp
        linarith
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
        have h2 : ∑ i : Fin n, deg1Coeff gw i * (if ({i} : Finset (Fin n)) = {j} then (1 : ℝ) else 0) = deg1Coeff gw j := by
          have : ∀ i : Fin n, (if ({i} : Finset (Fin n)) = {j} then (1 : ℝ) else 0) = if i = j then 1 else 0 := fun i => by
            by_cases h : i = j <;> simp [h, Finset.singleton_inj]
          simp_rw [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [h2]; unfold deg1Coeff fourierCoeff; ring
    have hT_l2 : (lpNorm 2 (noiseOp (Real.sqrt 3 * ρ) gw2)) ^ 2 ≤ 9 * ρ ^ 4 * δ := by
      rw [lpNorm_two_sq, parseval]
      have hrew_fc : ∀ S : Finset (Fin n), ((Real.sqrt 3 * ρ) ^ S.card * fourierCoeff gw2 S) ^ 2 =
          ((Real.sqrt 3 * ρ) ^ S.card) ^ 2 * fourierCoeff gw2 S ^ 2 := fun S => mul_pow _ _ 2
      simp_rw [fourierCoeff_noiseOp, hrew_fc]
      have hle_sum : ∑ S : Finset (Fin n), ((Real.sqrt 3 * ρ) ^ S.card) ^ 2 * fourierCoeff gw2 S ^ 2 ≤
          9 * ρ ^ 4 * ∑ S : Finset (Fin n), fourierCoeff gw2 S ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : S.card ≤ 1
        · rw [hgw2_fc S hS]; simp
        · push Not at hS
          have hpow : ((Real.sqrt 3 * ρ) ^ S.card) ^ 2 ≤ ((Real.sqrt 3 * ρ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by positivity) hρ3_lt1 hS) 2
          have h9 : ((Real.sqrt 3 * ρ) ^ 2) ^ 2 = 9 * ρ ^ 4 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
          rw [h9] at hpow
          exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      -- `∑ fourierCoeff gw2 S ^ 2 ≤ ∑ fourierCoeff gw S ^ 2 = E[gw^2] = δ`
      have hgw2_le : ∑ S : Finset (Fin n), fourierCoeff gw2 S ^ 2 ≤ δ := by
        have hle : ∑ S : Finset (Fin n), fourierCoeff gw2 S ^ 2 ≤ ∑ S : Finset (Fin n), fourierCoeff gw S ^ 2 := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hS : S.card ≤ 1
          · rw [hgw2_fc S hS]; simp; exact sq_nonneg _
          · push Not at hS
            have heq : fourierCoeff gw2 S = fourierCoeff gw S := by
              dsimp [gw2, gw1]; unfold fourierCoeff
              have hrew : (fun x : BoolCube n => (gw x - ∑ i : Fin n, deg1Coeff gw i * bitSign (x i)) * chi S x) =
                  fun x => gw x * chi S x - ∑ i : Fin n, deg1Coeff gw i * (chi {i} x * chi S x) := by
                ext x; rw [sub_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun i _ => by simp; ring
              rw [hrew, expect_sub, expect_sum]; simp_rw [expect_mul_left, expect_chi_mul_chi]
              have h0 : ∑ i : Fin n, deg1Coeff gw i * (if ({i} : Finset (Fin n)) = S then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun i _ => by
                  have hne : ({i} : Finset (Fin n)) ≠ S := fun h => by rw [← h, Finset.card_singleton] at hS; omega
                  simp [hne]
              linarith
            rw [heq]
        have hgw_sq : expect (fun x => gw x ^ 2) = δ := by
          have hrew : (fun x : BoolCube n => gw x ^ 2) = w := by
            ext x; dsimp [gw]
            have hd2 : d x ^ 2 = 1 := by rw [sq]; exact hd_sq x
            rw [mul_pow, hd2, one_mul, hw_sq x]
          rw [hrew, hw_exp]
        calc ∑ S : Finset (Fin n), fourierCoeff gw2 S ^ 2
            ≤ ∑ S : Finset (Fin n), fourierCoeff gw S ^ 2 := hle
          _ = expect (fun x => gw x ^ 2) := (parseval gw).symm
          _ = δ := hgw_sq
      exact le_trans hle_sum (mul_le_mul_of_nonneg_left hgw2_le (by positivity))
    -- Scale `Δ2 = -2 q * noiseOp ρ gw2`
    have hΔ2_scale : (lpNorm 4 Δ2) ^ 2 = 4 * q ^ 2 * (lpNorm 4 (noiseOp ρ gw2)) ^ 2 := by
      unfold lpNorm; dsimp [Δ2]
      have hrew : (fun x : BoolCube n => |-2 * q * noiseOp ρ gw2 x| ^ (4 : ℝ)) =
          fun x => (2 * q) ^ (4 : ℝ) * |noiseOp ρ gw2 x| ^ (4 : ℝ) := by
        ext x; rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hq0,
          Real.mul_rpow (by positivity) (abs_nonneg _)]
      rw [hrew, expect_mul_left, Real.mul_rpow (by positivity) (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
        mul_pow, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 * q) ^ _), ← Real.rpow_mul (by positivity)]
      congr 1
      have hexp2 : (4 : ℝ) * (1 / 4) * ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hexp2, Real.rpow_two]; ring
    rw [hΔ2_scale]
    have hbb_sq := pow_le_pow_left₀ (lpNorm_nonneg 4 _) hbb 2
    have h1 : 4 * q ^ 2 * (lpNorm 4 (noiseOp ρ gw2)) ^ 2 ≤ 36 * c ^ 4 * δ / q ^ 2 := by
      have := mul_le_mul_of_nonneg_left (le_trans hbb_sq hT_l2) (by positivity : (0 : ℝ) ≤ 4 * q ^ 2)
      have hEq : 4 * q ^ 2 * (9 * ρ ^ 4 * δ) = 36 * c ^ 4 * δ / q ^ 2 := by
        dsimp [ρ]; field_simp [hq0.ne']; ring
      linarith
    have hc2_le : 36 * c ^ 4 * δ / q ^ 2 ≤ 81 * c ^ 2 * δ / q ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg q)
      have : c ^ 2 ≤ 9 / 4 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg c) hδ_pos.le]
    linarith
  -- Combine linear + quadratic terms and verify bracket `< 0`!
  have hterm1 : 12 * M0 * δ * (1 + Real.exp 2 * (Real.log (1 / δ)) ^ 2) ≤ 1 / 2 := by
    have hδ_lt1 : δ ≤ 1 := by linarith [hδ_le, hδ0_lt, Real.exp_neg_one_lt_d9]
    have h1_le : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have hl := hlog_le (1 / δ) h1_le
    have hlog_sq : (Real.log (1 / δ)) ^ 2 ≤ 16 / Real.sqrt δ := by
      have hsq := pow_le_pow_left₀ (Real.log_nonneg h1_le) hl 2
      have hr : ((1 / δ) ^ ((1 : ℝ) / 4)) ^ 2 = 1 / Real.sqrt δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow hδ_pos.le,
          Real.sqrt_eq_rpow]; norm_num
      rw [mul_pow, hr] at hsq; linarith [show (4 : ℝ) ^ 2 * (1 / Real.sqrt δ) = 16 / Real.sqrt δ by ring]
    have hδ_le_sq : δ ≤ (1 / (24 * M0 * (1 + 16 * Real.exp 2))) ^ 2 := le_trans hδ_le (min_le_right _ _)
    have hsqrt_δ : Real.sqrt δ ≤ 1 / (24 * M0 * (1 + 16 * Real.exp 2)) := by
      have := Real.sqrt_le_sqrt hδ_le_sq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
      nlinarith [Real.sq_sqrt hδ_pos.le, Real.sqrt_nonneg δ]
    have hprod : δ * (1 + Real.exp 2 * (Real.log (1 / δ)) ^ 2) ≤ Real.sqrt δ * (1 + 16 * Real.exp 2) := by
      have h1 : δ * (Real.log (1 / δ)) ^ 2 ≤ 16 * Real.sqrt δ := by
        have := mul_le_mul_of_nonneg_left hlog_sq hδ_pos.le
        have heq : δ * (16 / Real.sqrt δ) = 16 * Real.sqrt δ := by
          have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
          field_simp [hne]; rw [Real.sq_sqrt hδ_pos.le]
        linarith
      nlinarith [Real.exp_pos 2]
    have hmul := mul_le_mul_of_nonneg_left (le_trans hprod (mul_le_mul_of_nonneg_right hsqrt_δ (by positivity)))
      (by positivity : (0 : ℝ) ≤ 12 * M0)
    have heq : 12 * M0 * (1 / (24 * M0 * (1 + 16 * Real.exp 2)) * (1 + 16 * Real.exp 2)) = 1 / 2 := by
      field_simp [hM0_pos.ne', (by positivity : (0 : ℝ) < 1 + 16 * Real.exp 2).ne']; ring
    linarith
  have hterm2 : 81 * M0 / q ^ 2 < 1 / 2 := by
    have hq_gt : Real.sqrt (162 * M0) < q := by
      have := le_trans (le_max_right 4 (Real.sqrt (162 * M0) + 1)) hq; linarith
    have hq2 : 162 * M0 < q ^ 2 := by
      have := pow_lt_pow_left₀ hq_gt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_lt_iff₀ (sq_pos_of_pos hq0)]; linarith
  have hquad_tot : (1 / 2 : ℝ) * M0 * (lpNorm 4 Δ) ^ 2 ≤
      c ^ 2 * δ * (12 * M0 * δ * (1 + Real.exp 2 * (Real.log (1 / δ)) ^ 2) + 81 * M0 / q ^ 2) := by
    have h1 : (lpNorm 4 Δ) ^ 2 ≤ 2 * (12 * c ^ 2 * δ ^ 2 * (1 + Real.exp 2 * (Real.log (1 / δ)) ^ 2)) +
        2 * (81 * c ^ 2 * δ / q ^ 2) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * M0)
    have hEq : (1 / 2 : ℝ) * M0 * (2 * (12 * c ^ 2 * δ ^ 2 * (1 + Real.exp 2 * (Real.log (1 / δ)) ^ 2)) +
        2 * (81 * c ^ 2 * δ / q ^ 2)) =
        c ^ 2 * δ * (12 * M0 * δ * (1 + Real.exp 2 * (Real.log (1 / δ)) ^ 2) + 81 * M0 / q ^ 2) := by ring
    linarith
  have hneg : c ^ 2 * δ * (-(3 / 2 : ℝ) + (12 * M0 * δ * (1 + Real.exp 2 * (Real.log (1 / δ)) ^ 2) + 81 * M0 / q ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

set_option maxHeartbeats 1200000 in
/-- **Theorem 5 (`thm:dictator-finite-q`)**: Exact finite-`q` dictator optimality on `0 < q ρ ≤ 3 / 2`
    with equality iff `g` is a dictator or anti-dictator. -/
theorem thm_dictator_finite_q :
    ∃ q0 : ℝ, 4 ≤ q0 ∧
      ∀ (q : ℝ), q0 ≤ q → ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 3 / (2 * q) →
        ∀ (n : ℕ) (_ : 0 < n) (g : BoolCube n → ℝ), IsBalancedIndicator g →
          symQStab g ρ q ≤ ((1 + ρ) / 2) ^ q + ((1 - ρ) / 2) ^ q ∧
          (symQStab g ρ q = ((1 + ρ) / 2) ^ q + ((1 - ρ) / 2) ^ q ↔ IsDictatorOrAntiIndicator g) := by
  obtain ⟨M0, hM0_pos, hM0⟩ := uniform_M0_bound
  obtain ⟨δ0, q1, hδ0_pos, hδ0_lt, hq1_ge4, hCase1⟩ := dictator_case1
  have hδ0_le_half : δ0 ≤ 1 / 2 := by linarith [Real.exp_neg_one_lt_d9]
  -- Case 2a threshold `c0 ∈ (0, 3/2]`
  set η : ℝ := min (9 / 500 : ℝ) ((7 / 20 : ℝ) * δ0)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  set c0 : ℝ := min (3 / 2 : ℝ) (Real.sqrt ((3 / 8 : ℝ) * η / (1 / 32 + 49 * M0 / 24)) / 2)
  have hc0_pos : 0 < c0 := lt_min (by norm_num) (by positivity)
  have hc0_le : c0 ≤ 3 / 2 := min_le_left _ _
  -- Case 2b threshold `q2 ≥ 4` from Theorem 1 (`thm_expansion`) + Lemma 2 (`lem_dictator_leading`)
  obtain ⟨C_exp, hC_exp_pos, hExp⟩ := thm_expansion (3 / 2) (by norm_num)
  -- Uniform bound `J(f, c) ≤ C_J_unif` for `0 < c ≤ 3/2`: use `exp((3/2)^2 / 2) * ((3/2)^2 + (3/2)^4)`
  set C_J_unif : ℝ := Real.exp ((3 / 2 : ℝ) ^ 2 / 2) * ((3 / 2 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 4)
  have hCJ_nn : 0 ≤ C_J_unif := by positivity
  set C1 : ℝ := C_J_unif + 2 * C_exp + 1
  have hC1_pos : 0 < C1 := by positivity
  set η1 : ℝ := min (2 * δ0 ^ 2 / Real.cosh (3 / 2) ^ 4) (6 / 10000 : ℝ) * c0 ^ 2
  have hη1_pos : 0 < η1 := mul_pos (lt_min (by positivity) (by norm_num)) (sq_pos_of_pos hc0_pos)
  set q2 : ℝ := max 4 (C1 / η1 + 1)
  set q0 : ℝ := max q1 q2
  have hq0_ge4 : 4 ≤ q0 := le_trans hq1_ge4 (le_max_left _ _)
  refine ⟨q0, hq0_ge4, fun q hq ρ hρ0 hρ1 n hn g hg => ?_⟩
  have hq1 : q1 ≤ q := le_trans (le_max_left _ _) hq
  have hq2 : q2 ≤ q := le_trans (le_max_right _ _) hq
  have hq4 : 4 ≤ q := le_trans hq0_ge4 hq
  have hq0_pos : 0 < q := by linarith
  set c := q * ρ
  have hc0 : 0 < c := mul_pos hq0_pos hρ0
  have hc1 : c ≤ 3 / 2 := by
    dsimp [c]; have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mp hρ1; linarith
  have hρ_eq : ρ = c / q := by dsimp [c]; field_simp [hq0_pos.ne']
  have hcq_le1 : |c / q| ≤ 1 := by rw [abs_of_pos (div_pos hc0 hq0_pos), div_le_one hq0_pos]; linarith
  set f := signOfIndicator g
  have hf : IsBalancedSign f := isBalancedSign_of_indicator hg
  -- Translate between `symQStab g ρ q` and `Zq f c q`
  have htrans : (2 : ℝ) ^ (q - 1) * symQStab g ρ q = Zq f c q := by
    rw [hρ_eq]; exact two_rpow_mul_symQStab_eq_Zq hg hq0_pos hcq_le1
  have hdict_val : (2 : ℝ) ^ (q - 1) * (((1 + ρ) / 2) ^ q + ((1 - ρ) / 2) ^ q) = PhiQ q c := by
    have h1p : 0 ≤ 1 + ρ := by linarith
    have h1m : 0 ≤ 1 - ρ := by rw [hρ_eq]; linarith [div_le_one hq0_pos |>.mpr (by linarith : c ≤ q)]
    rw [Real.div_rpow h1p (by positivity), Real.div_rpow h1m (by positivity),
      Real.rpow_sub (by positivity : (0 : ℝ) < 2), Real.rpow_one]
    unfold PhiQ; rw [← hρ_eq]
    have h2q : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by positivity) q).ne'
    field_simp [h2q]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos (by positivity) _
  -- Show `deltaDist hn f = 0 ↔ IsDictatorOrAnti f`
  have hδ0_iff : deltaDist hn f = 0 ↔ IsDictatorOrAnti f := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn⟩⟩
    constructor
    · intro h0
      obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |deg1Coeff f i|) hne
      have hsup_eq : Finset.univ.sup' hne (fun i => |deg1Coeff f i|) = |deg1Coeff f i0| :=
        le_antisymm (Finset.sup'_le _ _ fun i hi => hi0_max i hi) (Finset.le_sup' (fun i => |deg1Coeff f i|) (Finset.mem_univ i0))
      have ha1 : |deg1Coeff f i0| = 1 := by unfold deltaDist at h0; rw [hsup_eq] at h0; linarith
      set ε : Bool := decide (0 ≤ deg1Coeff f i0)
      have hε : bitSign ε * deg1Coeff f i0 = 1 := by
        dsimp [ε]; by_cases h : 0 ≤ deg1Coeff f i0
        · simp [h, bitSign]; rwa [abs_of_nonneg h] at ha1
        · push Not at h; simp [not_le.mpr h, bitSign]; rw [abs_of_neg h] at ha1; linarith
      refine ⟨i0, ε, funext fun x => ?_⟩
      -- `E[(f - dictatorSign i0 ε)^2] = E[f^2] - 2 E[f * d] + E[d^2] = 1 - 2 + 1 = 0`
      have hsq0 : expect (fun y : BoolCube n => (f y - dictatorSign i0 ε y) ^ 2) = 0 := by
        have hrew : (fun y : BoolCube n => (f y - dictatorSign i0 ε y) ^ 2) =
            fun y => 2 - 2 * (bitSign ε * (f y * bitSign (y i0))) := by
          ext y
          have hf2 : f y ^ 2 = 1 := by rcases hf.1 y with h | h <;> simp [h]
          have hd2 : dictatorSign i0 ε y ^ 2 = 1 := by
            dsimp [dictatorSign]; cases ε <;> cases y i0 <;> simp [bitSign]
          dsimp [dictatorSign] at hd2 ⊢; nlinarith
        rw [hrew, expect_sub, expect_const, expect_mul_left, expect_mul_left]
        have : expect (fun y : BoolCube n => f y * bitSign (y i0)) = deg1Coeff f i0 := by
          unfold deg1Coeff fourierCoeff chi; simp
        rw [this]; linarith
      have hx_le : (f x - dictatorSign i0 ε x) ^ 2 ≤ 0 := by
        have hle := Finset.single_le_sum (f := fun y : BoolCube n => (f y - dictatorSign i0 ε y) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
        unfold expect at hsq0; nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ by positivity]
      have hx0 : f x - dictatorSign i0 ε x = 0 := eq_zero_of_pow_eq_zero (le_antisymm hx_le (sq_nonneg _))
      linarith
    · rintro ⟨i0, ε, hfeq⟩
      rw [hfeq]
      have hdeg_i0 : |deg1Coeff (dictatorSign i0 ε) i0| = 1 := by
        have h1 : deg1Coeff (dictatorSign i0 ε) i0 = bitSign ε := by
          unfold deg1Coeff fourierCoeff dictatorSign chi
          have hrew : (fun x : BoolCube n => bitSign ε * bitSign (x i0) * ∏ j ∈ ({i0} : Finset (Fin n)), bitSign (x j)) =
              fun _ => bitSign ε := by
            ext x; simp only [Finset.prod_singleton]; cases x i0 <;> simp [bitSign]
          rw [hrew, expect_const]
        rw [h1]; cases ε <;> simp [bitSign]
      have hsup1 : Finset.univ.sup' hne (fun i => |deg1Coeff (dictatorSign i0 ε) i|) = 1 := by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_)
          (hdeg_i0 ▸ Finset.le_sup' (fun i => |deg1Coeff (dictatorSign i0 ε) i|) (Finset.mem_univ i0))
        have hsq : deg1Coeff (dictatorSign i0 ε) i ^ 2 ≤ 1 :=
          le_trans (Finset.single_le_sum (f := fun j => deg1Coeff (dictatorSign i0 ε) j ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (W1_le_one (isBalancedSign_dictatorSign i0 ε))
        nlinarith [sq_abs (deg1Coeff (dictatorSign i0 ε) i), abs_nonneg (deg1Coeff (dictatorSign i0 ε) i)]
      unfold deltaDist; rw [hsup1]; norm_num
  -- Prove strict inequality `Zq f c q < PhiQ q c` whenever `δ(f) > 0`
  have hstrict_pos : 0 < deltaDist hn f → Zq f c q < PhiQ q c := fun hδ_pos => by
    by_cases hδ_small : deltaDist hn f ≤ δ0
    · -- **Case 1**: `0 < δ ≤ δ0`
      exact hCase1 n hn f hf hδ_pos hδ_small c q hc0 hc1 hq1
    · push Not at hδ_small
      by_cases hc_tiny : c ≤ c0
      · -- **Case 2a**: `δ > δ0` and `0 < c ≤ c0`
        have hFKN := fkn_W1_deficit hn hf hδ0_pos hδ0_le_half hδ_small
        -- Fourth-order Taylor bound on `Zq f c q` vs `PhiQ q c`
        have hPhi_lo := (PhiQ_taylor4_bounds (u := c) hq4 (abs_lt.mpr ⟨by linarith, by linarith⟩)).1
        have hU_lt : ∀ x : BoolCube n, |q * noiseOp (c / q) f x| < q := fun x => by
          have hlt1 : |noiseOp (c / q) f x| < 1 :=
            abs_noiseOp_lt_one_of_balanced hf (div_nonneg hc0.le hq0_pos.le) (by rw [div_lt_one hq0_pos]; linarith) x
          rw [abs_mul, abs_of_pos hq0_pos]; nlinarith
        set U : BoolCube n → ℝ := fun x => q * noiseOp (c / q) f x
        have hZ_up : Zq f c q ≤ 1 + (q - 1) / (2 * q) * expect (fun x => U x ^ 2) +
            (1 / 24 : ℝ) * expect (fun x => Real.exp |U x| * U x ^ 4) := by
          unfold Zq
          have hrew : 1 + (q - 1) / (2 * q) * expect (fun x => U x ^ 2) +
              (1 / 24 : ℝ) * expect (fun x => Real.exp |U x| * U x ^ 4) =
              expect (fun x => 1 + (q - 1) / (2 * q) * U x ^ 2 + (1 / 24 : ℝ) * Real.exp |U x| * U x ^ 4) := by
            simp_rw [mul_assoc, expect_add, expect_const, expect_mul_left]
          rw [hrew]; refine expect_mono fun x => (PhiQ_taylor4_bounds hq4 (hU_lt x)).2
        -- `E[U^2] ≤ c^2 W1 f + c^4 / q^2` by Parseval
        have hEU2 : expect (fun x => U x ^ 2) ≤ c ^ 2 * W1 f + c ^ 4 / q ^ 2 := by
          have hU_sq : expect (fun x => U x ^ 2) = q ^ 2 * expect (fun x => noiseOp (c / q) f x ^ 2) := by
            dsimp [U]; simp_rw [mul_pow]; rw [expect_mul_left]
          rw [hU_sq, parseval]
          simp_rw [fourierCoeff_noiseOp, mul_pow]
          have hsum_le : ∑ S : Finset (Fin n), ((c / q) ^ S.card) ^ 2 * fourierCoeff f S ^ 2 ≤
              (c / q) ^ 2 * W1 f + (c / q) ^ 4 * 1 := by
            have hf0 : fourierCoeff f ∅ = 0 := by unfold fourierCoeff; simpa using hf.2
            have hW1_eq : W1 f = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), fourierCoeff f S ^ 2 := by
              unfold W1
              have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) =
                  Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
                ext S; simp [Finset.card_eq_one, eq_comm]
              rw [hfilt, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
              rfl
            have hsum_f2 : ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 = 1 := by
              rw [← parseval]
              have : (fun x : BoolCube n => f x ^ 2) = fun _ => 1 := by ext x; rcases hf.1 x with h | h <;> simp [h]
              rw [this, expect_const]
            have hsplit : ∑ S : Finset (Fin n), ((c / q) ^ S.card) ^ 2 * fourierCoeff f S ^ 2 =
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), ((c / q) ^ S.card) ^ 2 * fourierCoeff f S ^ 2 +
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card = 1), ((c / q) ^ S.card) ^ 2 * fourierCoeff f S ^ 2 :=
              (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
            rw [hsplit]
            have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), ((c / q) ^ S.card) ^ 2 * fourierCoeff f S ^ 2 =
                (c / q) ^ 2 * W1 f := by
              rw [hW1_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2, pow_one]
            have h2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card = 1), ((c / q) ^ S.card) ^ 2 * fourierCoeff f S ^ 2 ≤
                (c / q) ^ 4 * 1 := by
              calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card = 1), ((c / q) ^ S.card) ^ 2 * fourierCoeff f S ^ 2
                  ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card = 1), (c / q) ^ 4 * fourierCoeff f S ^ 2 := by
                    refine Finset.sum_le_sum fun S hS => ?_
                    have hne1 : S.card ≠ 1 := (Finset.mem_filter.mp hS).2
                    by_cases h0 : S.card = 0
                    · rw [Finset.card_eq_zero.mp h0, hf0]; simp
                    · have hge2 : 2 ≤ S.card := by omega
                      have hpow : ((c / q) ^ S.card) ^ 2 ≤ ((c / q) ^ 2) ^ 2 :=
                        pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by positivity)
                          (by rw [div_le_one hq0_pos]; linarith) hge2) 2
                      have h4 : ((c / q) ^ 2) ^ 2 = (c / q) ^ 4 := by ring
                      rw [h4] at hpow; exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
                _ ≤ ∑ S : Finset (Fin n), (c / q) ^ 4 * fourierCoeff f S ^ 2 :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
                _ = (c / q) ^ 4 * 1 := by rw [← Finset.mul_sum, hsum_f2]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg q)
          have hEq : q ^ 2 * ((c / q) ^ 2 * W1 f + (c / q) ^ 4 * 1) = c ^ 2 * W1 f + c ^ 4 / q ^ 2 := by
            field_simp [hq0_pos.ne']
          linarith
        -- `E[exp |U| * U^4] ≤ M0 * ‖U‖_8^4 ≤ 49 M0 c^4`
        have hEU4 : expect (fun x => Real.exp |U x| * U x ^ 4) ≤ 49 * M0 * c ^ 4 := by
          have hcs := expect_mul_le_sqrt_mul_sqrt (fun x : BoolCube n => Real.exp |U x|) (fun x => U x ^ 4)
          have hM1 : Real.sqrt (expect (fun x : BoolCube n => Real.exp |U x| ^ 2)) ≤ M0 := by
            have hle : expect (fun x : BoolCube n => Real.exp |U x| ^ 2) ≤
                expect (fun x : BoolCube n => (Real.exp c + Real.exp |U x|) ^ 2) :=
              expect_mono fun x => pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_pos c]) 2
            exact le_trans (Real.sqrt_le_sqrt hle) (hM0 n hn f hf c q hc0 hc1 hq4)
          have hU8 : Real.sqrt (expect (fun x : BoolCube n => (U x ^ 4) ^ 2)) ≤ 49 * c ^ 4 := by
            have hlp8 := lpNorm_U_le (p := 8) hf hc0 (by linarith : c ≤ q) (by norm_num)
            have hpow4 := pow_le_pow_left₀ (lpNorm_nonneg 8 _) hlp8 4
            have hL : (lpNorm 8 U) ^ 4 = Real.sqrt (expect (fun x : BoolCube n => (U x ^ 4) ^ 2)) := by
              unfold lpNorm
              have h8 : (fun x : BoolCube n => |U x| ^ (8 : ℝ)) = fun x => (U x ^ 4) ^ 2 := by
                ext x; rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                  show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs]; ring
              rw [h8, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (expect_nonneg fun _ => sq_nonneg _)]
              congr 1; norm_num
            have hR : (c * Real.sqrt (8 - 1)) ^ 4 = 49 * c ^ 4 := by
              have h7 : Real.sqrt (8 - 1) ^ 4 = 49 := by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
              rw [mul_pow, h7]; ring
            rw [← hL, ← hR]; exact hpow4
          have hmul := mul_le_mul hM1 hU8 (Real.sqrt_nonneg _) hM0_pos.le
          linarith [show M0 * (49 * c ^ 4) = 49 * M0 * c ^ 4 by ring]
        -- Combine: `Zq - PhiQ ≤ c^2 * (-(3/8) η + (1/32 + 49 M0 / 24) c^2) < 0`
        have hq38 : (3 / 8 : ℝ) ≤ (q - 1) / (2 * q) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hq12 : (q - 1) / (2 * q) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hq16 : (q - 1) / (2 * q) * (c ^ 4 / q ^ 2) ≤ (1 / 32 : ℝ) * c ^ 4 := by
          have h1 : c ^ 4 / q ^ 2 ≤ c ^ 4 / 16 := div_le_div_of_nonneg_left (pow_nonneg hc0.le 4) (by norm_num) (by nlinarith)
          nlinarith [pow_nonneg hc0.le 4]
        have hdiff_le : Zq f c q - PhiQ q c ≤ c ^ 2 * (-(3 / 8 : ℝ) * η + (1 / 32 + 49 * M0 / 24) * c ^ 2) := by
          have h1 : (q - 1) / (2 * q) * (c ^ 2 * W1 f - c ^ 2) ≤ -(3 / 8 : ℝ) * η * c ^ 2 := by
            have hW_neg : W1 f - 1 ≤ -η := by linarith only [hFKN]
            have h1a : (q - 1) / (2 * q) * (c ^ 2 * (W1 f - 1)) ≤ (q - 1) / (2 * q) * (c ^ 2 * (-η)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_neg (sq_nonneg c)) (by linarith only [hq38])
            have h1b : (q - 1) / (2 * q) * (c ^ 2 * (-η)) ≤ -(3 / 8 : ℝ) * η * c ^ 2 := by
              nlinarith [mul_nonneg hη_pos.le (sq_nonneg c)]
            have : c ^ 2 * W1 f - c ^ 2 = c ^ 2 * (W1 f - 1) := by ring
            rw [this]; exact le_trans h1a h1b
          have hEU2_mul := mul_le_mul_of_nonneg_left hEU2 (by linarith only [hq38] : (0 : ℝ) ≤ (q - 1) / (2 * q))
          linarith only [hZ_up, hPhi_lo, hEU2_mul, hEU4, hq16, h1,
            show (q - 1) / (2 * q) * (c ^ 2 * W1 f + c ^ 4 / q ^ 2) - (q - 1) / (2 * q) * c ^ 2 =
              (q - 1) / (2 * q) * (c ^ 2 * W1 f - c ^ 2) + (q - 1) / (2 * q) * (c ^ 4 / q ^ 2) by ring,
            show c ^ 2 * (-(3 / 8 : ℝ) * η + (1 / 32 + 49 * M0 / 24) * c ^ 2) =
              -(3 / 8 : ℝ) * η * c ^ 2 + (1 / 32 : ℝ) * c ^ 4 + (1 / 24 : ℝ) * (49 * M0 * c ^ 4) by ring]
        have hc2_lt : (1 / 32 + 49 * M0 / 24) * c ^ 2 < (3 / 8 : ℝ) * η := by
          have hc_lt : c < Real.sqrt ((3 / 8 : ℝ) * η / (1 / 32 + 49 * M0 / 24)) := by
            have h1 : c0 ≤ Real.sqrt ((3 / 8 : ℝ) * η / (1 / 32 + 49 * M0 / 24)) / 2 := min_le_right _ _
            have hpos : 0 < Real.sqrt ((3 / 8 : ℝ) * η / (1 / 32 + 49 * M0 / 24)) := Real.sqrt_pos.mpr (by positivity)
            linarith
          have hsq := pow_lt_pow_left₀ hc_lt hc0.le (by norm_num : 2 ≠ 0)
          rw [Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity)] at hsq; linarith
        nlinarith [sq_pos_of_pos hc0]
      · -- **Case 2b**: `δ > δ0` and `c0 ≤ c ≤ 3/2`
        push Not at hc_tiny
        have hL2 := (lem_dictator_leading hc0 hc1).1 n hn f hf
        set H := ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))
        have hgap_H : η1 ≤ Real.log (Real.cosh c) - H := by
          have hmin_le : min (2 * δ0 ^ 2 / Real.cosh (3 / 2) ^ 4) (6 / 10000 : ℝ) ≤
              min (2 * deltaDist hn f ^ 2 / Real.cosh (3 / 2) ^ 4) (6 / 10000 : ℝ) :=
            min_le_min (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hδ0_pos.le hδ_small.le 2) (by norm_num)) (by positivity)) le_rfl
          have hc2_le : c0 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc0_pos.le hc_tiny.le 2
          exact le_trans (mul_le_mul hmin_le hc2_le (sq_nonneg c0) (le_min (by positivity) (by norm_num))) hL2
        have hgap_exp : η1 ≤ Real.cosh c - Real.exp H := by
          have hH_nn : 0 ≤ H := sum_log_cosh_nonneg f c
          have h1 : 1 + (Real.log (Real.cosh c) - H) ≤ Real.exp (Real.log (Real.cosh c) - H) := by
            linarith [Real.add_one_le_exp (Real.log (Real.cosh c) - H)]
          have h2 : 1 ≤ Real.exp H := Real.one_le_exp hH_nn
          have h3 : Real.cosh c = Real.exp H * Real.exp (Real.log (Real.cosh c) - H) := by
            rw [← Real.exp_add, add_sub_cancel, Real.exp_log (Real.cosh_pos c)]
          nlinarith
        -- Apply Theorem 1 (`thm_expansion`) to `f` and `dictatorSign 0 true`
        have hq_exp : max 2 (2 * (3 / 2 : ℝ)) ≤ q := max_le (by linarith) (by linarith)
        have hEf := hExp n hn f hf c q hc0 hc1 hq_exp
        have hEd := hExp 1 Nat.zero_lt_one (dictatorSign (0 : Fin 1) true) (isBalancedSign_dictatorSign 0 true) c q hc0 hc1 hq_exp
        have hprod_f : expect (fun x => Real.cosh (linPart f c x)) = Real.exp H := by
          rw [hEf.2]; dsimp [H]; rw [Real.exp_sum]
          exact Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos _)).symm
        have hprod_d : expect (fun x => Real.cosh (linPart (dictatorSign (0 : Fin 1) true) c x)) = Real.cosh c := by
          rw [hEd.2]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
          have hd1 : deg1Coeff (dictatorSign (0 : Fin 1) true) 0 = 1 := by
            unfold deg1Coeff fourierCoeff dictatorSign chi
            have hrew : (fun x : BoolCube 1 => bitSign true * bitSign (x 0) * ∏ j ∈ ({0} : Finset (Fin 1)), bitSign (x j)) =
                fun _ => (1 : ℝ) := by ext x; simp [bitSign]; cases x 0 <;> simp [bitSign]
            rw [hrew, expect_const]
          rw [hd1, mul_one]
        have hJd_le : expect (fun x => linPart (dictatorSign (0 : Fin 1) true) c x ^ 2 *
            Real.cosh (linPart (dictatorSign (0 : Fin 1) true) c x)) ≤ C_J_unif := by
          have hlin : ∀ x : BoolCube 1, linPart (dictatorSign (0 : Fin 1) true) c x = c * bitSign (x 0) := fun x => by
            unfold linPart; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
            have hd1 : deg1Coeff (dictatorSign (0 : Fin 1) true) 0 = 1 := by
              unfold deg1Coeff fourierCoeff dictatorSign chi
              have hrew : (fun y : BoolCube 1 => bitSign true * bitSign (y 0) * ∏ j ∈ ({0} : Finset (Fin 1)), bitSign (y j)) =
                  fun _ => (1 : ℝ) := by ext y; simp [bitSign]; cases y 0 <;> simp [bitSign]
              rw [hrew, expect_const]
            rw [hd1, one_mul]
          have hrew : (fun x : BoolCube 1 => linPart (dictatorSign (0 : Fin 1) true) c x ^ 2 *
              Real.cosh (linPart (dictatorSign (0 : Fin 1) true) c x)) = fun _ => c ^ 2 * Real.cosh c := by
            ext x; rw [hlin x]; cases x 0 <;> simp [bitSign, Real.cosh_neg]
          rw [hrew, expect_const]
          have hcosh_le : Real.cosh c ≤ Real.exp ((3 / 2 : ℝ) ^ 2 / 2) := by
            have h1 : Real.log (Real.cosh c) ≤ c ^ 2 / 2 := by
              have := sum_log_cosh_le_half_sq (isBalancedSign_dictatorSign (0 : Fin 1) true) c
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at this
              have hd1 : deg1Coeff (dictatorSign (0 : Fin 1) true) 0 = 1 := by
                unfold deg1Coeff fourierCoeff dictatorSign chi
                have hrew' : (fun y : BoolCube 1 => bitSign true * bitSign (y 0) * ∏ j ∈ ({0} : Finset (Fin 1)), bitSign (y j)) =
                    fun _ => (1 : ℝ) := by ext y; simp [bitSign]; cases y 0 <;> simp [bitSign]
                rw [hrew', expect_const]
              rwa [hd1, mul_one] at this
            rw [← Real.exp_log (Real.cosh_pos c)]; exact Real.exp_le_exp.mpr (by nlinarith)
          have hc2_le : c ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hc0.le hc1 2
          have hmul := mul_le_mul hc2_le hcosh_le (Real.cosh_pos c).le (by norm_num)
          dsimp [C_J_unif]; nlinarith [Real.exp_pos ((3 / 2 : ℝ) ^ 2 / 2)]
        have hJf_nn : 0 ≤ expect (fun x => linPart f c x ^ 2 * Real.cosh (linPart f c x)) :=
          expect_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le
        have hZd_eq : Zq (dictatorSign (0 : Fin 1) true) c q = PhiQ q c := Zq_dictatorSign 0 true c q hq0_pos.ne'
        have hdiff_le : Zq f c q - PhiQ q c ≤ (Real.exp H - Real.cosh c) + C1 / q := by
          have h1 := (abs_le.mp hEf.1).2
          have h2 := (abs_le.mp hEd.1).1
          rw [hprod_f] at h1; rw [hprod_d, hZd_eq] at h2
          have hq_inv : C_exp / q ^ 2 ≤ C_exp / q := div_le_div_of_nonneg_left hC_exp_pos.le hq0_pos (by nlinarith)
          have hJ_div : (1 / (2 * q)) * expect (fun x => linPart (dictatorSign (0 : Fin 1) true) c x ^ 2 *
              Real.cosh (linPart (dictatorSign (0 : Fin 1) true) c x)) ≤ C_J_unif / q := by
            have := mul_le_mul_of_nonneg_left hJd_le (by positivity : (0 : ℝ) ≤ 1 / (2 * q))
            have hle2 : 1 / (2 * q) * C_J_unif ≤ C_J_unif / q := by
              rw [show 1 / (2 * q) * C_J_unif = C_J_unif / (2 * q) by ring]
              exact div_le_div_of_nonneg_left hCJ_nn hq0_pos (by linarith)
            linarith
          have hJf_div : 0 ≤ (1 / (2 * q)) * expect (fun x => linPart f c x ^ 2 * Real.cosh (linPart f c x)) := by positivity
          have hC1_eq : (C_J_unif + 2 * C_exp + 1) / q = C_J_unif / q + 2 * (C_exp / q) + 1 / q := by ring
          have h1q : 0 < 1 / q := by positivity
          dsimp [C1]; linarith
        have hC1_lt : C1 / q < η1 := by
          have hq_gt : C1 / η1 < q := by have := le_trans (le_max_right 4 (C1 / η1 + 1)) hq2; linarith
          have h1 := (div_lt_iff₀ hη1_pos).mp hq_gt
          rw [div_lt_iff₀ hq0_pos]; linarith
        linarith
  -- Assemble inequality and equality characterization
  have hδ_nn : 0 ≤ deltaDist hn f := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn⟩⟩
    have hsup_le1 : Finset.univ.sup' hne (fun i => |deg1Coeff f i|) ≤ 1 := Finset.sup'_le _ _ fun i _ => by
      have hsq : deg1Coeff f i ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (f := fun j => deg1Coeff f j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (W1_le_one hf)
      nlinarith [sq_abs (deg1Coeff f i), abs_nonneg (deg1Coeff f i)]
    unfold deltaDist; linarith
  have hZ_le : Zq f c q ≤ PhiQ q c := by
    rcases eq_or_lt_of_le hδ_nn with h0 | hpos
    · obtain ⟨i0, ε, hfeq⟩ := hδ0_iff.mp h0.symm
      rw [hfeq, Zq_dictatorSign i0 ε c q hq0_pos.ne']
    · exact (hstrict_pos hpos).le
  constructor
  · exact le_of_mul_le_mul_left (by rw [htrans, hdict_val]; exact hZ_le) h2pos
  · constructor
    · intro heq
      have hZeq : Zq f c q = PhiQ q c := by rw [← htrans, ← hdict_val, heq]
      have hδ0' : deltaDist hn f = 0 := by
        by_contra hne0
        exact ne_of_lt (hstrict_pos (lt_of_le_of_ne hδ_nn (Ne.symm hne0))) hZeq
      exact hδ0_iff.mp hδ0'
    · intro hdict
      obtain ⟨i0, ε, hfeq⟩ := hdict
      have hZeq : Zq f c q = PhiQ q c := by dsimp [f]; rw [hfeq, Zq_dictatorSign i0 ε c q hq0_pos.ne']
      exact mul_left_cancel₀ h2pos.ne' (by rw [htrans, hdict_val, hZeq])

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
