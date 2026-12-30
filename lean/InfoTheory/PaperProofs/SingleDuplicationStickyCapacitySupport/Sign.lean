import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Root
import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Inverse
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sign of the formal inverse and the phase transition at `ρ = ρ₀`

`B_r = E[β_r(ρT)]` where `T` has the moment law of Lemma 1.  With `A = q²/(4p)`, `m = r + 1`,

`A^m β_r(y) = J D^m - (1-t) S_m(t) (-1/4)^m`,  `t Cat_{m-1} ≤ S_m(t) ≤ Cat_m`.

If `D(b₀) ≥ 1` (`b₀ = qρ/(2p)`, i.e. `ρ ≥ ρ₀ = 2(1+√2)p/q`) every `B_r` is positive and the
capacity equals the dual value `U`; if `D(b₀) < 1` some `B_r` is negative and `c(p) < U`.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

/-! ### Catalan estimates -/

lemma cb_sq (m : ℕ) : (Nat.centralBinom m) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have hpoly : (2 * m + 1) ^ 2 * (3 * m + 4) ≤ 4 * (m + 1) ^ 2 * (3 * m + 1) := by
      ring_nf; nlinarith
    have key : (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (3 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (3 * (m + 1) + 1))
          = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (3 * m + 4) := by ring
        _ = 4 * ((2 * m + 1) ^ 2 * (3 * m + 4)) * Nat.centralBinom m ^ 2 := by rw [h]; ring
        _ ≤ 4 * (4 * (m + 1) ^ 2 * (3 * m + 1)) * Nat.centralBinom m ^ 2 := by gcongr
        _ = 16 * (m + 1) ^ 2 * (Nat.centralBinom m ^ 2 * (3 * m + 1)) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := by gcongr
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- `Cat_m (2m+1) < 4^m` for `m ≥ 1`. -/
lemma cat_upper {m : ℕ} (hm : 1 ≤ m) : (catalan m : ℝ) * (2 * m + 1) < 4 ^ m := by
  have h1 := succ_mul_catalan_eq_centralBinom m
  have h2 := cb_sq m
  have hc : (0 : ℝ) < catalan m := by
    have := Nat.centralBinom_pos m
    rw [← h1] at this
    exact_mod_cast Nat.pos_of_mul_pos_left this
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : ((catalan m : ℝ) * (m + 1)) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
    have : (((m + 1) * catalan m : ℕ) : ℝ) ^ 2 * (3 * m + 1) ≤ ((16 ^ m : ℕ) : ℝ) := by
      rw [h1]; exact_mod_cast h2
    push_cast at this; linarith
  have h4 : ((catalan m : ℝ) * (2 * m + 1)) ^ 2 < (4 ^ m) ^ 2 := by
    rw [← pow_mul, show m * 2 = 2 * m by ring, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num]
    have h5 : (2 * (m : ℝ) + 1) ^ 2 < (m + 1) ^ 2 * (3 * m + 1) := by nlinarith
    calc ((catalan m : ℝ) * (2 * m + 1)) ^ 2 = (catalan m : ℝ) ^ 2 * (2 * m + 1) ^ 2 := by ring
      _ < (catalan m : ℝ) ^ 2 * ((m + 1) ^ 2 * (3 * m + 1)) :=
          mul_lt_mul_of_pos_left h5 (by positivity)
      _ = ((catalan m : ℝ) * (m + 1)) ^ 2 * (3 * m + 1) := by ring
      _ ≤ 16 ^ m := h3
  by_contra hcon
  push_neg at hcon
  have := pow_le_pow_left₀ (by positivity) hcon 2
  linarith

/-- `4^(n+1) ≤ 4 (n+1)(2n+1) Cat_n`. -/
lemma cat_lower (n : ℕ) : (4 : ℝ) ^ (n + 1) ≤ 4 * (n + 1) * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  rw [← h1] at h2
  have h3 : ((4 ^ n : ℕ) : ℝ) ≤ (((2 * n + 1) * ((n + 1) * catalan n) : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h3
  rw [pow_succ]; nlinarith

/-! ### Elementary bounds on `J, D, t` for `b ≥ 0` -/

lemma Jc_ge {b : ℝ} (hb : 0 ≤ b) : 1 ≤ Jc b := by
  unfold Jc; rw [le_div_iff₀ (by linarith)]; linarith

lemma Jc_le {b : ℝ} (hb : 0 ≤ b) : Jc b ≤ 2 := by
  unfold Jc; rw [div_le_iff₀ (by linarith)]; linarith

lemma Dc_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ Dc b := by unfold Dc; positivity

lemma tc_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ tc b := by unfold tc; positivity

lemma tc_le {b : ℝ} (hb : 0 ≤ b) : tc b ≤ 1 := by
  unfold tc; rw [div_le_iff₀ (by linarith)]; linarith

lemma Dc_scale {b x : ℝ} (hb : 0 ≤ b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Dc b * x ^ 2 ≤ Dc (b * x) := by
  unfold Dc
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by nlinarith)]
  have : 0 ≤ b ^ 2 * x ^ 2 := by positivity
  nlinarith [mul_nonneg (mul_nonneg this hb) (sub_nonneg.2 hx1)]

lemma Dc_mono {b x : ℝ} (hb : 0 ≤ b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Dc (b * x) ≤ Dc b := by
  unfold Dc
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  have h1 : b * x ≤ b := by nlinarith
  have h2 : 0 ≤ b * x := by positivity
  nlinarith [mul_nonneg (mul_nonneg h2 hb) (sub_nonneg.2 h1), mul_le_mul h1 h1 h2 hb]

lemma ttc_ge {b x : ℝ} (hb : 0 ≤ b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * b / (1 + 2 * b) ^ 2 * x ≤ (1 - tc (b * x)) * tc (b * x) := by
  have e : (1 - tc (b * x)) * tc (b * x) = 2 * (b * x) / (1 + 2 * (b * x)) ^ 2 := by
    unfold tc; field_simp; ring
  rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : b * x ≤ b := by nlinarith
  have h2 : (1 + 2 * (b * x)) ^ 2 ≤ (1 + 2 * b) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  have h3 : 0 ≤ 2 * b * x := by positivity
  calc 2 * b * x * (1 + 2 * (b * x)) ^ 2 ≤ 2 * b * x * (1 + 2 * b) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = 2 * (b * x) * (1 + 2 * b) ^ 2 := by ring

/-! ### The normalized inverse coefficient -/

/-- `A = q²/(4p)`. -/
noncomputable def Ac (p : ℝ) : ℝ := (1 - p) ^ 2 / (4 * p)

lemma beta_scaled (h0 : 0 < p) (h1 : p < 1) (y : ℝ) (r : ℕ) :
    Ac p ^ (r + 1) * beta p y r = Jc (bb p y) * Dc (bb p y) ^ (r + 1) -
      (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1) * (-1 / 4) ^ (r + 1) := by
  have hq : (1 - p) ≠ 0 := by linarith
  have hp : p ≠ 0 := h0.ne'
  have hA : Ac p * (-(p / (1 - p) ^ 2)) = -1 / 4 := by unfold Ac; field_simp
  have e : Ac p ^ (r + 1) * beta p y r =
      (Jc (bb p y) * (-4 * Dc (bb p y)) ^ (r + 1) -
        (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1)) * (Ac p * (-(p / (1 - p) ^ 2))) ^ (r + 1) := by
    rw [beta, mul_pow]; ring
  rw [e, hA, sub_mul, mul_assoc (Jc _), ← mul_pow, show -4 * Dc (bb p y) * (-1 / 4) = Dc (bb p y) by ring]

lemma bb_nonneg (h1 : p < 1) (h0 : 0 < p) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ bb p y := by
  unfold bb; exact div_nonneg (mul_nonneg (by linarith) hy) (by linarith)

/-- Pointwise lower bound: `A^m β ≥ D(b)^m - Cat_m / 4^m`. -/
lemma beta_lower (h0 : 0 < p) (h1 : p < 1) {y : ℝ} (hy : 0 ≤ y) (r : ℕ) :
    Dc (bb p y) ^ (r + 1) - catalan (r + 1) / 4 ^ (r + 1) ≤ Ac p ^ (r + 1) * beta p y r := by
  have hb : 0 ≤ bb p y := bb_nonneg h1 h0 hy
  rw [beta_scaled h0 h1]
  have hJ := Jc_ge hb
  have hD := pow_nonneg (Dc_nonneg hb) (r + 1)
  have ht0 := tc_nonneg hb
  have ht1 := tc_le hb
  have hS := Ssum_le ht0 ht1 (r + 1)
  have hS0 : 0 ≤ Ssum (tc (bb p y)) (r + 1) := by
    unfold Ssum
    exact sum_nonneg fun d _ => mul_nonneg (pow_nonneg ht0 d) (coeff_uS_pow_nonneg d _)
  have hq : 0 ≤ (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1) := mul_nonneg (by linarith) hS0
  have hq2 : (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1) ≤ catalan (r + 1) := by
    nlinarith
  have hpow : |((-1 : ℝ) / 4) ^ (r + 1)| = 1 / 4 ^ (r + 1) := by
    rw [abs_pow, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_pow,
      one_pow]
  have h4 : (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1) * ((-1) / 4) ^ (r + 1) ≤
      catalan (r + 1) / 4 ^ (r + 1) := by
    calc (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1) * ((-1) / 4) ^ (r + 1)
        ≤ |(1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1) * ((-1) / 4) ^ (r + 1)| := le_abs_self _
      _ = (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1) * (1 / 4 ^ (r + 1)) := by
          rw [abs_mul, abs_of_nonneg hq, hpow]
      _ ≤ catalan (r + 1) * (1 / 4 ^ (r + 1)) :=
          mul_le_mul_of_nonneg_right hq2 (by positivity)
      _ = _ := by ring
  have h5 : Dc (bb p y) ^ (r + 1) ≤ Jc (bb p y) * Dc (bb p y) ^ (r + 1) := by nlinarith
  linarith

/-- Pointwise upper bound for even `m = r + 1`. -/
lemma beta_upper_even (h0 : 0 < p) (h1 : p < 1) {y : ℝ} (hy : 0 ≤ y) {r : ℕ} (hr : Even (r + 1)) :
    Ac p ^ (r + 1) * beta p y r ≤ 2 * Dc (bb p y) ^ (r + 1) -
      (1 - tc (bb p y)) * tc (bb p y) * catalan r / 4 ^ (r + 1) := by
  have hb : 0 ≤ bb p y := bb_nonneg h1 h0 hy
  rw [beta_scaled h0 h1, div_pow, hr.neg_one_pow]
  have hJ := Jc_le hb
  have hD := pow_nonneg (Dc_nonneg hb) (r + 1)
  have ht0 := tc_nonneg hb
  have ht1 := tc_le hb
  have hS := Ssum_ge ht0 r
  have h4 : (1 - tc (bb p y)) * tc (bb p y) * catalan r ≤
      (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS (by linarith)
  have h5 : Jc (bb p y) * Dc (bb p y) ^ (r + 1) ≤ 2 * Dc (bb p y) ^ (r + 1) :=
    mul_le_mul_of_nonneg_right hJ hD
  have h6 : (1 - tc (bb p y)) * tc (bb p y) * catalan r / 4 ^ (r + 1) ≤
      (1 - tc (bb p y)) * Ssum (tc (bb p y)) (r + 1) * (1 / 4 ^ (r + 1)) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right h4 (by positivity)
  linarith

/-! ### The inverse as a mixture -/

lemma Binv_geo_cont (ρ : ℝ) (r : ℕ) :
    Continuous fun x : ℝ => Binv p (fun s => (ρ * x) ^ (s + 1)) r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have e : (fun x : ℝ => Binv p (fun s => (ρ * x) ^ (s + 1)) r) = fun x =>
        ((ρ * x) ^ (r + 1) - ∑ i ∈ range r, Binv p (fun s => (ρ * x) ^ (s + 1)) i * W p i r) /
          W p r r := funext fun x => Binv_eq p _ r
    rw [e]
    exact (((continuous_const.mul continuous_id).pow _).sub (continuous_finsetSum _
      fun i hi => (ih i (mem_range.1 hi)).mul continuous_const)).div_const _

lemma integrable_of_cont {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hsupp.mono fun x hx => hC x hx)

/-- The formal inverse is the `μ`-mixture of the geometric inverses. -/
lemma Binv_mix (h1 : p < 1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (hmom : ∀ L : ℕ, ∫ x, x ^ L ∂μ = Real.exp (bL p L))
    (ρ : ℝ) (r : ℕ) :
    Binv p (Qd p ρ) r = ∫ x, Binv p (fun s => (ρ * x) ^ (s + 1)) r ∂μ := by
  have h := Binv_unique (p := p) h1 (Q := Qd p ρ)
    (B := fun r => ∫ x, Binv p (fun s => (ρ * x) ^ (s + 1)) r ∂μ) (fun s => ?_)
  · exact (congrFun h r).symm
  · simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun i _ =>
      (integrable_of_cont hsupp (Binv_geo_cont ρ i)).mul_const _]
    simp_rw [Binv_out h1]
    simp_rw [mul_pow]
    rw [integral_const_mul, hmom, Qd]; ring

/-- On `[0,1]` the geometric inverse is the closed form `β`. -/
lemma Binv_geo_eq (h0 : 0 < p) (h1 : p < 1) {y : ℝ} (hy : 0 ≤ y) :
    Binv p (fun s => y ^ (s + 1)) = beta p y := by
  have hb : 1 + 2 * bb p y ≠ 0 := by
    have : 0 ≤ bb p y := bb_nonneg h1 h0 hy
    linarith
  exact (Binv_unique h1 fun s => beta_out h0 h1 hb s).symm

/-! ### The phase transition -/

lemma Ac_pos (h0 : 0 < p) (h1 : p < 1) : 0 < Ac p := by
  unfold Ac; have : 0 < 1 - p := by linarith
  positivity

lemma bb_mul (p ρ x : ℝ) : bb p (ρ * x) = bb p ρ * x := by unfold bb; ring

/-- If `D(b₀) ≥ 1` every coefficient of the formal inverse is positive. -/
theorem Binv_pos (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hD : 1 ≤ Dc (bb p ρ)) (r : ℕ) :
    0 < Binv p (Qd p ρ) r := by
  obtain ⟨μ, hμ, hsupp, hmom⟩ := moment_rep h0 h1
  have hb0 : 0 ≤ bb p ρ := bb_nonneg h1 h0 hρ0.le
  rw [Binv_mix h1 hsupp hmom]
  have hA := pow_pos (Ac_pos h0 h1) (r + 1)
  rw [← mul_lt_mul_iff_of_pos_left hA, mul_zero, ← integral_const_mul]
  have hlow : ∀ᵐ x ∂μ, x ^ (2 * (r + 1)) - (catalan (r + 1) : ℝ) / 4 ^ (r + 1) ≤
      Ac p ^ (r + 1) * Binv p (fun s => (ρ * x) ^ (s + 1)) r := by
    filter_upwards [hsupp] with x hx
    have hy : 0 ≤ ρ * x := mul_nonneg hρ0.le hx.1
    rw [Binv_geo_eq h0 h1 hy]
    refine le_trans ?_ (beta_lower h0 h1 hy r)
    rw [bb_mul]
    have h2 := Dc_scale hb0 hx.1 hx.2
    have h3 : x ^ (2 * (r + 1)) ≤ (Dc (bb p ρ) * x ^ 2) ^ (r + 1) := by
      rw [mul_pow, pow_mul]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD)
    have h4 := pow_le_pow_left₀ (by positivity) h2 (r + 1)
    linarith
  have hI1 : Integrable (fun x : ℝ => x ^ (2 * (r + 1)) - (catalan (r + 1) : ℝ) / 4 ^ (r + 1)) μ :=
    (integrable_of_cont hsupp (continuous_pow _)).sub (integrable_const _)
  have hint := integral_mono_ae hI1
    ((integrable_of_cont hsupp (Binv_geo_cont ρ r)).const_mul _) hlow
  rw [integral_sub (integrable_of_cont hsupp (continuous_pow _)) (integrable_const _), hmom,
    integral_const, probReal_univ, one_smul] at hint
  have h5 := exp_bL_ge h0 h1 (2 * r + 1)
  rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring] at h5
  have h6 := cat_upper (m := r + 1) (by omega)
  have h7 : (catalan (r + 1) : ℝ) / 4 ^ (r + 1) < 1 / ((2 * r + 1 + 2 : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast at h6 ⊢; linarith
  linarith

/-- If `D(b₀) < 1`, every sufficiently late coefficient `B_r` with `r + 1` even is negative. -/
theorem Binv_neg (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hD : Dc (bb p ρ) < 1) :
    ∃ N : ℕ, ∀ r, N ≤ r → Even (r + 1) → Binv p (Qd p ρ) r < 0 := by
  obtain ⟨μ, hμ, hsupp, hmom⟩ := moment_rep h0 h1
  have hq : 0 < 1 - p := by linarith
  have hb0 : 0 < bb p ρ := by unfold bb; exact div_pos (mul_pos hq hρ0) (by linarith)
  set D0 := Dc (bb p ρ) with hD0
  have hD0nn : 0 ≤ D0 := Dc_nonneg hb0.le
  set κ := 2 * bb p ρ / (1 + 2 * bb p ρ) ^ 2 * Real.exp (bL p 1) with hκ
  have hκ0 : 0 < κ := by positivity
  -- choose an even `m` with `8 m (2m-1) D0^m < κ`
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (show |D0| < 1 by rw [abs_of_nonneg hD0nn]; exact hD)).const_mul 16
  rw [mul_zero] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hκ0)).exists_forall_of_atTop
  refine ⟨N, fun r hrN hmeven => ?_⟩
  rw [Binv_mix h1 hsupp hmom]
  have hA := pow_pos (Ac_pos h0 h1) (r + 1)
  rw [← mul_lt_mul_iff_of_pos_left hA, mul_zero, ← integral_const_mul]
  have hup : ∀ᵐ x ∂μ, Ac p ^ (r + 1) * Binv p (fun s => (ρ * x) ^ (s + 1)) r ≤
      2 * D0 ^ (r + 1) - 2 * bb p ρ / (1 + 2 * bb p ρ) ^ 2 * x * catalan r / 4 ^ (r + 1) := by
    filter_upwards [hsupp] with x hx
    have hy : 0 ≤ ρ * x := mul_nonneg hρ0.le hx.1
    rw [Binv_geo_eq h0 h1 hy]
    refine (beta_upper_even h0 h1 hy hmeven).trans ?_
    rw [bb_mul]
    have h2 := Dc_mono hb0.le hx.1 hx.2
    have h3 := pow_le_pow_left₀ (Dc_nonneg (mul_nonneg hb0.le hx.1)) h2 (r + 1)
    have h4 := ttc_ge hb0.le hx.1 hx.2
    have h5 : 2 * bb p ρ / (1 + 2 * bb p ρ) ^ 2 * x * catalan r / 4 ^ (r + 1) ≤
        (1 - tc (bb p ρ * x)) * tc (bb p ρ * x) * catalan r / 4 ^ (r + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    linarith
  have hcf : Continuous (fun x : ℝ =>
      2 * bb p ρ / (1 + 2 * bb p ρ) ^ 2 * x * catalan r / 4 ^ (r + 1)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).div_const _
  have hI2 : Integrable (fun x : ℝ => 2 * D0 ^ (r + 1) -
      2 * bb p ρ / (1 + 2 * bb p ρ) ^ 2 * x * catalan r / 4 ^ (r + 1)) μ :=
    (integrable_const _).sub (integrable_of_cont hsupp hcf)
  have hint := integral_mono_ae ((integrable_of_cont hsupp (Binv_geo_cont ρ r)).const_mul _)
    hI2 hup
  have e1 : ∫ x, 2 * bb p ρ / (1 + 2 * bb p ρ) ^ 2 * x * catalan r / 4 ^ (r + 1) ∂μ =
      κ * catalan r / 4 ^ (r + 1) := by
    have : (fun x : ℝ => 2 * bb p ρ / (1 + 2 * bb p ρ) ^ 2 * x * catalan r / 4 ^ (r + 1)) =
        fun x => (2 * bb p ρ / (1 + 2 * bb p ρ) ^ 2 * catalan r / 4 ^ (r + 1)) * x ^ 1 := by
      funext x; ring
    rw [this, integral_const_mul, hmom, hκ]; ring
  rw [integral_sub (integrable_const _) (integrable_of_cont hsupp hcf), e1,
    integral_const, probReal_univ, one_smul] at hint
  -- the bound is negative
  have hcat := cat_lower r
  have hN' := hN (r + 1) (by omega)
  push_cast at hN'
  have hc4 : (0 : ℝ) < 4 ^ (r + 1) := by positivity
  have h8 : 2 * D0 ^ (r + 1) < κ * catalan r / 4 ^ (r + 1) := by
    rw [lt_div_iff₀ hc4]
    have hr0 := Nat.cast_nonneg (α := ℝ) r
    have h9 : 2 * D0 ^ (r + 1) * (4 * (r + 1) * (2 * r + 1)) ≤
        16 * ((r + 1 : ℝ) ^ 2 * D0 ^ (r + 1)) := by
      have : 0 ≤ D0 ^ (r + 1) := pow_nonneg hD0nn _
      nlinarith
    have h10 : 2 * D0 ^ (r + 1) * (4 * (r + 1) * (2 * r + 1) * catalan r) < κ * catalan r := by
      have hc : (0 : ℝ) < catalan r := by
        have := Nat.centralBinom_pos r
        rw [← succ_mul_catalan_eq_centralBinom] at this
        exact_mod_cast Nat.pos_of_mul_pos_left this
      have : 2 * D0 ^ (r + 1) * (4 * (r + 1) * (2 * r + 1)) < κ := by push_cast at hN'; linarith
      nlinarith
    calc 2 * D0 ^ (r + 1) * 4 ^ (r + 1) ≤ 2 * D0 ^ (r + 1) * (4 * (r + 1) * (2 * r + 1) * catalan r) :=
          mul_le_mul_of_nonneg_left hcat (by positivity)
      _ < κ * catalan r := h10
  linarith

/-- `D(b) ≥ 1 ↔ b ≥ 1 + √2` for `b ≥ 0`. -/
lemma Dc_ge_one_iff {b : ℝ} (hb : 0 ≤ b) : 1 ≤ Dc b ↔ 1 + Real.sqrt 2 ≤ b := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  unfold Dc
  rw [le_div_iff₀ (by linarith), one_mul]
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos (sub_pos.2 hcon) (show 0 < b + Real.sqrt 2 - 1 by linarith)]
  · intro h
    nlinarith [mul_self_le_mul_self hs0 (show Real.sqrt 2 ≤ b - 1 by linarith)]

/-- `b₀ ≥ 1 + √2 ↔ ρ ≥ ρ₀ = 2(1+√2)p/(1-p)`. -/
lemma bb_ge_iff (h0 : 0 < p) (h1 : p < 1) (ρ : ℝ) :
    1 + Real.sqrt 2 ≤ bb p ρ ↔ 2 * (1 + Real.sqrt 2) * p / (1 - p) ≤ ρ := by
  have hq : 0 < 1 - p := by linarith
  unfold bb
  rw [le_div_iff₀ (by positivity), div_le_iff₀ hq]
  constructor <;> intro h <;> linarith

/-- **Theorem 4 (phase transition at `ρ₀`).**  Let `ρ` be the normalizing root.  If
`ρ ≥ ρ₀ = 2(1+√2)p/(1-p)`, then `c(p) = U = -(1+p) log ρ` and the unique optimal input law is
the formal inverse, with full support and output `Q`; if `ρ < ρ₀` then `c(p) < U`. -/
theorem phase_transition (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hQ : HasSum (Qd p ρ) 1) :
    (2 * (1 + Real.sqrt 2) * p / (1 - p) ≤ ρ →
      cap 0 p = Uf p ρ ∧ ∃ P : PosIntDist, IsOpt 0 p P ∧ (∀ r, 0 < P.pmf r) ∧
        out p P = Qd p ρ ∧ ∀ P', IsOpt 0 p P' → P' = P) ∧
    (ρ < 2 * (1 + Real.sqrt 2) * p / (1 - p) → cap 0 p < Uf p ρ) := by
  have hq : 0 < 1 - p := by linarith
  have hb0 : 0 ≤ bb p ρ := bb_nonneg h1 h0 hρ0.le
  obtain ⟨hiff, hopt⟩ := exact_iff h0 h1 hρ0 hρ1 hQ
  constructor
  · intro hρ
    have hD : 1 ≤ Dc (bb p ρ) := (Dc_ge_one_iff hb0).2 ((bb_ge_iff h0 h1 ρ).2 hρ)
    have hB := Binv_pos h0 h1 hρ0 hD
    obtain ⟨P, hP, hPo, hPout⟩ := hopt fun r => (hB r).le
    refine ⟨hiff.2 fun r => (hB r).le, P, hPo, fun r => by rw [hP]; exact hB r, hPout,
      fun P' hP' => opt_unique h0 h1 hP' hPo⟩
  · intro hρ
    have hD : Dc (bb p ρ) < 1 := by
      by_contra h
      push_neg at h
      exact absurd ((bb_ge_iff h0 h1 ρ).1 ((Dc_ge_one_iff hb0).1 h)) (not_le.2 hρ)
    obtain ⟨N, hN⟩ := Binv_neg h0 h1 hρ0 hD
    have hr := hN (2 * N + 1) (by omega) ⟨N + 1, by ring⟩
    exact lt_of_le_of_ne (cap_le_U h0 h1 hρ0 hQ) fun h => absurd (hiff.1 h _) (not_le.2 hr)

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
