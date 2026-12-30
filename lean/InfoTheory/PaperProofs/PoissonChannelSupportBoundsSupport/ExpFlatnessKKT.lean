/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms

/-!
# Theorem 2 (Part 4): Weighted KKT Energy Identity & Four-Region Upper Bound

Formalizes eqs. (17)–(18) of `paper/poisson-channel-support-bounds/main.tex`:
1. `gammaWeightH_le_zero_of_ge_78`: `H_θ(x) ≤ 0` for `x ≥ 7/8` and `θ ∈ (0, 3/4]`, so `χ̃(y) ≤ 2`
   on Region 3 (`0.94 B < y ≤ 4 B`).
2. `qOut_bulk_le_exp`: exponential suppression of `q_out(y) = q(y) - q_B(y)` on `[0.01 B, 0.94 B]`.
3. `kkt_remainder_norm_le` & `kkt_inner_upper_bound` (`kkt_energy_and_remainder_bounds`): defines
   the remainder `R(y) = √(χ̃(y)/w_y) g_A(y) + c₀⁻¹ W_-(y)` and proves both
   `‖R‖_{ℓ²} ≤ (1/(20 c₀)) ‖W_-‖_{ℓ²} + M_R B^{5/2}` and the weighted KKT upper bound
   `⟨W_-, W_+⟩ ≤ (1/10) ‖W_-‖² + c₀ ‖R‖ (‖W_+‖ + ‖W_-‖) + C_0 B^5`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Elementary Inequalities for `H_θ`, `q_out`, `log(1 + t)`, and `ℓ²` Cauchy–Schwarz -/

/-- For `0 < θ ≤ 3/4` and `7/8 ≤ x`, `gammaWeightH θ x ≤ 0`. -/
lemma gammaWeightH_le_zero_of_ge_78 {θ x : ℝ} (hθ0 : 0 < θ) (hθ2 : θ ≤ 3 / 4) (hx : (7 / 8 : ℝ) ≤ x) :
    gammaWeightH θ x ≤ 0 := by
  unfold gammaWeightH
  have hlog : Real.log (x / (7 / 8 : ℝ)) ≤ x / (7 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlin : (7 / 8 - x) / θ ≤ (7 / 8 - x) / (3 / 4 : ℝ) := by
    rw [div_le_div_iff₀ hθ0 (by norm_num)]
    nlinarith
  linarith

lemma centralBinomWeight_ge_one (y : ℕ) : (1 : ℝ) ≤ centralBinomWeight y := by
  induction y with
  | zero => simp [centralBinomWeight]
  | succ n ih =>
    rw [centralBinomWeight_succ, le_div_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Lower-tail Poisson bound: for `u > 0` and `(y : ℝ) ≤ (94 / 100) * u`, `p_u(y) ≤ exp(-u / 1200)`. -/
lemma poissonPmf_lo_tail_le {u : ℝ} (hu : 0 < u) {y : ℕ} (hy : (y : ℝ) ≤ (94 / 100 : ℝ) * u) :
    poissonPmf u y ≤ Real.exp (-u / 1200) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy_pos
  · unfold poissonPmf; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hy_rpos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
    have hfac := nat_factorial_ge_div_exp_pow y
    have h1 : poissonPmf u y ≤ Real.exp (-u) * (u * Real.exp 1 / (y : ℝ)) ^ y := by
      unfold poissonPmf
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos y))]
      calc u ^ y = (u * Real.exp 1 / (y : ℝ)) ^ y * ((y : ℝ) / Real.exp 1) ^ y := by
            rw [← mul_pow]; congr 1; field_simp [Real.exp_ne_zero]
        _ ≤ (u * Real.exp 1 / (y : ℝ)) ^ y * (y.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
    have h2 : (u * Real.exp 1 / (y : ℝ)) ^ y = Real.exp ((y : ℝ) * (1 + Real.log (u / (y : ℝ)))) := by
      rw [← Real.exp_log (by positivity : 0 < (u * Real.exp 1 / (y : ℝ)) ^ y),
        Real.log_pow, show u * Real.exp 1 / (y : ℝ) = (u / (y : ℝ)) * Real.exp 1 by ring,
        Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
      congr 1; ring
    rw [h2, ← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    set t : ℝ := (y : ℝ) / u
    have ht_pos : 0 < t := div_pos hy_rpos hu
    have ht_le : t ≤ 94 / 100 := (div_le_iff₀ hu).mpr hy
    have hinv : u / (y : ℝ) = t⁻¹ := by dsimp [t]; rw [inv_div]
    have hlog : Real.log (t⁻¹) ≤ 2 * ((Real.sqrt t)⁻¹ - 1) := by
      have hsq : Real.log (t⁻¹) = 2 * Real.log ((Real.sqrt t)⁻¹) := by
        rw [Real.log_inv, Real.log_inv, Real.log_sqrt ht_pos.le]; ring
      rw [hsq]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht_pos))]
    have hrt_le : Real.sqrt t ≤ 97 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hquad : t - 1 + t * (2 * ((Real.sqrt t)⁻¹ - 1)) = -(1 - Real.sqrt t) ^ 2 := by
      have hrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      field_simp; nlinarith [hsq]
    have hmain : t - 1 + t * Real.log (u / (y : ℝ)) ≤ -(1 / 1200 : ℝ) := by
      rw [hinv]
      have hle1 : t - 1 + t * Real.log t⁻¹ ≤ -(1 - Real.sqrt t) ^ 2 := by
        rw [← hquad]; gcongr
      have hle2 : (3 / 100 : ℝ) ^ 2 ≤ (1 - Real.sqrt t) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith
    have hy_eq : (y : ℝ) = u * t := (mul_div_cancel₀ (y : ℝ) hu.ne').symm
    have hmul := mul_le_mul_of_nonneg_left hmain hu.le
    have hEq : u * (t - 1 + t * Real.log (u / (y : ℝ))) = (y : ℝ) * (1 + Real.log (u / (y : ℝ))) - u := by
      rw [hy_eq]; ring
    linarith only [hmul, hEq]

/-- Elementary `log(a / b)` comparison for `|a / b - 1| ≤ 1 / 2`. -/
lemma log_ratio_bulk_approx {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hclose : |a / b - 1| ≤ 1 / 2) :
    (1 - |a / b - 1|) * (a - b) ^ 2 / b ≤ (a - b) * Real.log (a / b) ∧
    |Real.log (a / b) - (a - b) / b| ≤ 2 * |a / b - 1| * |a - b| / b := by
  set t : ℝ := a / b - 1
  have hab : a / b = 1 + t := by dsimp [t]; ring
  have hab_sub : (a - b) / b = t := by dsimp [t]; field_simp
  have ht_pos : 0 < 1 + t := by rw [← hab]; exact div_pos ha hb
  have ht_ge : -(1 / 2 : ℝ) ≤ t := (abs_le.mp hclose).1
  have ht_le : t ≤ 1 / 2 := (abs_le.mp hclose).2
  have hlog_ub : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hlog_lb : t / (1 + t) ≤ Real.log (1 + t) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [ht_pos.ne']; ring
    linarith
  have hdiff_le : |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
    rw [abs_le]
    refine ⟨?_, by linarith [sq_nonneg t]⟩
    have h1 : t - 2 * t ^ 2 ≤ t / (1 + t) := by
      rw [le_div_iff₀ ht_pos]
      have hsq : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith [show (t - 2 * t ^ 2) * (1 + t) = t - t ^ 2 - 2 * t ^ 3 by ring]
    linarith
  constructor
  · have hstep : (1 - |t|) * t ^ 2 ≤ t * Real.log (1 + t) := by
      by_cases ht0 : 0 ≤ t
      · rw [abs_of_nonneg ht0]
        have h1 : (1 - t) * t ≤ t / (1 + t) := by
          rw [le_div_iff₀ ht_pos]; nlinarith [sq_nonneg t]
        have h2 : (1 - t) * t ≤ Real.log (1 + t) := h1.trans hlog_lb
        have h3 := mul_le_mul_of_nonneg_left h2 ht0
        linarith [show t * ((1 - t) * t) = (1 - t) * t ^ 2 by ring]
      · push Not at ht0
        have h1 : t ^ 2 ≤ t * Real.log (1 + t) := by nlinarith
        have h2 : (1 - |t|) * t ^ 2 ≤ t ^ 2 := by nlinarith [abs_nonneg t, sq_nonneg t]
        linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hb.le
    rw [hab]
    have hEq1 : b * ((1 - |t|) * t ^ 2) = (1 - |t|) * (a - b) ^ 2 / b := by
      rw [← hab_sub]; field_simp
    have hEq2 : b * (t * Real.log (1 + t)) = (a - b) * Real.log (1 + t) := by
      rw [← hab_sub]; field_simp
    linarith
  · rw [hab, hab_sub]
    have hEq : 2 * |t| * |a - b| / b = 2 * t ^ 2 := by
      have h1 : |a - b| / b = |t| := by rw [← hab_sub, abs_div, abs_of_pos hb]
      calc 2 * |t| * |a - b| / b = 2 * |t| * (|a - b| / b) := by ring
        _ = 2 * |t| * |t| := by rw [h1]
        _ = 2 * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    rw [hEq]; exact hdiff_le

/-- Elementary `ℓ²` Cauchy–Schwarz via AM–GM. -/
lemma tsum_mul_le_sqrt_mul_sqrt {a b : ℕ → ℝ} (ha : Summable (fun y => a y ^ 2))
    (hb : Summable (fun y => b y ^ 2)) :
    Summable (fun y => a y * b y) ∧
    (∑' y : ℕ, a y * b y) ≤ Real.sqrt (∑' y : ℕ, a y ^ 2) * Real.sqrt (∑' y : ℕ, b y ^ 2) := by
  have hsum_ab : Summable (fun y => a y * b y) := by
    refine Summable.of_norm_bounded (g := fun y => (a y ^ 2 + b y ^ 2) / 2)
      ((ha.add hb).div_const 2) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|a y| - |b y|), sq_abs (a y), sq_abs (b y)]
  refine ⟨hsum_ab, ?_⟩
  set A2 := ∑' y : ℕ, a y ^ 2
  set B2 := ∑' y : ℕ, b y ^ 2
  have hA2 : 0 ≤ A2 := tsum_nonneg fun _ => sq_nonneg _
  have hB2 : 0 ≤ B2 := tsum_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hA2 with hA0 | hApos
  · have ha0 : ∀ y, a y = 0 := fun y => by
      have hle : a y ^ 2 ≤ A2 := ha.le_tsum y (fun _ _ => sq_nonneg _)
      nlinarith [sq_nonneg (a y)]
    simp [ha0, ← hA0]
  · rcases eq_or_lt_of_le hB2 with hB0 | hBpos
    · have hb0 : ∀ y, b y = 0 := fun y => by
        have hle : b y ^ 2 ≤ B2 := hb.le_tsum y (fun _ _ => sq_nonneg _)
        nlinarith [sq_nonneg (b y)]
      simp [hb0, ← hB0]
    · set t := Real.sqrt B2 / Real.sqrt A2
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
      have hpt : ∀ y, a y * b y ≤ (t / 2) * a y ^ 2 + (1 / (2 * t)) * b y ^ 2 := fun y => by
        have hsq : 0 ≤ (Real.sqrt t * a y - (Real.sqrt t)⁻¹ * b y) ^ 2 := sq_nonneg _
        rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt ht.le] at hsq
        have hmid : 2 * (Real.sqrt t * a y) * ((Real.sqrt t)⁻¹ * b y) = 2 * (a y * b y) := by
          have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
          field_simp
        have hdiv : (t / 2) * a y ^ 2 + (1 / (2 * t)) * b y ^ 2 = (t * a y ^ 2 + t⁻¹ * b y ^ 2) / 2 := by
          field_simp [ht.ne']
        linarith
      have hle := Summable.tsum_le_tsum hpt hsum_ab ((ha.mul_left (t / 2)).add (hb.mul_left (1 / (2 * t))))
      rw [(ha.mul_left (t / 2)).tsum_add (hb.mul_left (1 / (2 * t))), tsum_mul_left, tsum_mul_left] at hle
      have heq : (t / 2) * A2 + (1 / (2 * t)) * B2 = Real.sqrt A2 * Real.sqrt B2 := by
        dsimp [t]
        have h1 : Real.sqrt A2 ^ 2 = A2 := Real.sq_sqrt hA2
        have h2 : Real.sqrt B2 ^ 2 = B2 := Real.sq_sqrt hB2
        have hne1 : Real.sqrt A2 ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
        have hne2 : Real.sqrt B2 ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
        field_simp; nlinarith [h1, h2]
      linarith

/-- `opt.rescaledQ y = ∫ u, poissonPmf u y ∂opt.rescaledInput`. -/
lemma rescaledQ_eq_integral {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (opt : ShamaiOptimizer lam₀ A) (y : ℕ) :
    opt.rescaledQ y = ∫ u : ℝ, poissonPmf u y ∂opt.rescaledInput := by
  unfold ShamaiOptimizer.rescaledQ ShamaiOptimizer.rescaledInput
  have haux : ∀ s : Finset (Fin opt.k),
      ∫ u, poissonPmf u y ∂(∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀)) =
        ∑ i ∈ s, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hint_a : Integrable (fun u => poissonPmf u y)
          (ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf a) • Measure.dirac (opt.pts a + lam₀)) := by
        refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
        exact integrable_dirac (by simp)
      have hint_s : Integrable (fun u => poissonPmf u y)
          (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀)) := by
        haveI : IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀)) := by
          constructor
          have hfin_t : ∀ t : Finset (Fin opt.k),
              (∑ i ∈ t, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀)) Set.univ < ⊤ := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp
            | @insert b t hb iht =>
              rw [Finset.sum_insert hb, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
              exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp), iht⟩
          exact hfin_t s
        refine Integrable.of_bound (measurable_poissonPmf y).aestronglyMeasurable 1 ?_
        rw [ae_iff]
        have hmeas_set : MeasurableSet {u : ℝ | ¬ ‖poissonPmf u y‖ ≤ 1} :=
          (measurableSet_le (measurable_poissonPmf y).norm measurable_const).compl
        have h0 : ∀ t : Finset (Fin opt.k),
            (∑ i ∈ t, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀))
              {u : ℝ | ¬ ‖poissonPmf u y‖ ≤ 1} = 0 := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert b t hb iht =>
            rw [Finset.sum_insert hb, Measure.coe_add, Pi.add_apply, iht, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
            have hle1 : ‖poissonPmf (opt.pts b + lam₀) y‖ ≤ 1 := by
              rw [Real.norm_eq_abs, abs_of_nonneg (poissonPmf_nonneg (add_nonneg (opt.pts_mem b).1 hlam) y)]
              exact poissonPmf_le_one (add_nonneg (opt.pts_mem b).1 hlam) y
            have hnot : opt.pts b + lam₀ ∉ {u : ℝ | ¬ ‖poissonPmf u y‖ ≤ 1} := by simpa using hle1
            rw [Measure.dirac_apply' _ hmeas_set, Set.indicator_of_notMem hnot, mul_zero]
        exact h0 s
      rw [Finset.sum_insert ha, integral_add_measure hint_a hint_s, ih, Finset.sum_insert ha,
        integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (opt.w.nonneg a)),
        smul_eq_mul, integral_dirac' _ _ (measurable_poissonPmf y).stronglyMeasurable]
  rw [haux Finset.univ, ShamaiOptimizer.optQ]
  unfold outputPmf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ## 2. Exponential Tail of `q_out(y)` on `[0.01 B, 0.94 B]` -/

lemma digammaMeasure_poisson_integral_univ (hρ : DigammaInfDivInput) (y : ℕ) :
    ∫ u : ℝ, poissonPmf u y ∂(digammaMeasure hρ) = digammaWeight y := by
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := by ext u; simp [not_lt]
  have hzero : digammaMeasure hρ (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    rw [hcompl]; exact digammaMeasure_Iic_zero hρ
  have h1 := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi (digammaMeasure_poisson_integrable hρ y)
  rw [setIntegral_measure_zero _ hzero, add_zero, digammaMeasure_poisson_integral hρ y] at h1
  exact h1.symm

/-- Out-of-bulk reference tail `q_out(y) = q(y) - q_B(y)`. -/
noncomputable def qOut (hρ : DigammaInfDivInput) (lam₀ B : ℝ) (y : ℕ) : ℝ :=
  digammaWeight y - ∫ u : ℝ, poissonPmf u y ∂(rhoBulk hρ lam₀ B)

lemma qOut_nonneg (hρ : DigammaInfDivInput) {lam₀ B : ℝ} (y : ℕ) :
    0 ≤ qOut hρ lam₀ B y := by
  unfold qOut rhoBulk
  rw [← digammaMeasure_poisson_integral_univ hρ y]
  have hint : Integrable (fun u : ℝ => poissonPmf u y) (digammaMeasure hρ) :=
    digammaMeasure_poisson_integrable hρ y
  have hnn : ∀ᵐ u ∂(digammaMeasure hρ), 0 ≤ poissonPmf u y := by
    have hIio : digammaMeasure hρ (Iio 0) = 0 :=
      measure_mono_null Set.Iio_subset_Iic_self (digammaMeasure_Iic_zero hρ)
    have h0 : ∀ᵐ u ∂(digammaMeasure hρ), 0 ≤ u := by
      rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hIio
    exact h0.mono fun u hu => poissonPmf_nonneg hu y
  have hle : ∫ u in Icc lam₀ B, poissonPmf u y ∂(digammaMeasure hρ) ≤
      ∫ u, poissonPmf u y ∂(digammaMeasure hρ) :=
    setIntegral_le_integral hint hnn
  linarith

/-- Uniform exponential bound on `q_out(y)` for `0.01 B ≤ y ≤ 0.94 B`. -/
theorem qOut_bulk_le_exp (hρ : DigammaInfDivInput) {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ C_out : ℝ, 0 < C_out ∧
      ∀ {B : ℝ}, max ((10 : ℝ) ^ 9) (1000 * lam₀ + 1000) ≤ B →
        ∀ {y : ℕ}, (1 / 100 : ℝ) * B ≤ (y : ℝ) → (y : ℝ) ≤ (94 / 100 : ℝ) * B →
          qOut hρ lam₀ B y ≤ C_out * Real.exp (-B / 2400) := by
  have hsum_j : Summable (fun j : ℕ => Real.exp 4 * Real.exp (-((j : ℝ) ^ 2) / 9600)) := by
    refine Summable.mul_left _ ?_
    have hgeom : Summable (fun j : ℕ => (Real.exp (-(1 / 9600 : ℝ))) ^ j) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_) hgeom
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp
      · have h1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hjpos
        nlinarith
    linarith
  set I_tail : ℝ := ∑' j : ℕ, Real.exp 4 * Real.exp (-((j : ℝ) ^ 2) / 9600)
  have hItail_nn : 0 ≤ I_tail := tsum_nonneg fun _ => by positivity
  refine ⟨I_tail + 250, by linarith, fun {B} hB {y} hy1 hy2 => ?_⟩
  have hB9 : (10 : ℝ) ^ 9 ≤ B := (le_max_left _ _).trans hB
  have hBlam : 1000 * lam₀ + 1000 ≤ B := (le_max_right _ _).trans hB
  have hB_pos : 0 < B := by positivity
  have hρ_neg : digammaMeasure hρ (Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (digammaMeasure_Iic_zero hρ)
  have hint_all : Integrable (fun u : ℝ => poissonPmf u y) (digammaMeasure hρ) :=
    digammaMeasure_poisson_integrable hρ y
  have hqOut_eq : qOut hρ lam₀ B y =
      ∫ u in (Icc lam₀ B)ᶜ, poissonPmf u y ∂(digammaMeasure hρ) := by
    unfold qOut rhoBulk
    rw [← digammaMeasure_poisson_integral_univ hρ y]
    have hsplit := integral_add_compl (s := Icc lam₀ B) measurableSet_Icc hint_all
    linarith
  rw [hqOut_eq]
  have hcompl_eq : (Icc lam₀ B)ᶜ = Iio lam₀ ∪ Ioi B := by
    ext u; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
  have hdisj : Disjoint (Iio lam₀) (Ioi B) := Set.disjoint_left.mpr fun u h1 h2 => by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn]
  have hpart1 : ∫ u in Iio lam₀, poissonPmf u y ∂(digammaMeasure hρ) ≤ 250 * Real.exp (-B / 2400) := by
    have hsub : Iio lam₀ =ᵐ[digammaMeasure hρ] Ico (0 : ℝ) lam₀ := by
      have hdiff1 : Iio lam₀ \ Ico (0 : ℝ) lam₀ = Iio (0 : ℝ) := by
        ext u; simp only [Set.mem_diff, Set.mem_Iio, Set.mem_Ico, not_and, not_lt]
        constructor
        · rintro ⟨h1, h2⟩; by_contra h0; linarith [h2 (not_lt.mp h0)]
        · intro h0; exact ⟨lt_of_lt_of_le h0 hlam, fun h => by linarith⟩
      have hdiff2 : Ico (0 : ℝ) lam₀ \ Iio lam₀ = ∅ := by
        ext u; simp only [Set.mem_diff, Set.mem_Ico, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro h; exact h.2
      exact ae_eq_set.mpr ⟨by rw [hdiff1]; exact hρ_neg, by rw [hdiff2, measure_empty]⟩
    rw [setIntegral_congr_set hsub]
    haveI : IsFiniteMeasure ((digammaMeasure hρ).restrict (Ico 0 lam₀)) := by
      constructor; rw [Measure.restrict_apply_univ]
      exact (measure_mono (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by linarith)))).trans_lt
        (digammaMeasure_Icc_lt_top hρ B)
    have hle_const : ∫ u in Ico 0 lam₀, poissonPmf u y ∂(digammaMeasure hρ) ≤
        ((digammaMeasure hρ) (Ico 0 lam₀)).toReal * Real.exp (-(y : ℝ) / 3) := by
      calc ∫ u in Ico 0 lam₀, poissonPmf u y ∂(digammaMeasure hρ)
          ≤ ∫ _u in Ico 0 lam₀, Real.exp (-(y : ℝ) / 3) ∂(digammaMeasure hρ) := by
            refine integral_mono_ae hint_all.integrableOn (integrable_const _) ?_
            change ∀ᵐ u ∂((digammaMeasure hρ).restrict (Ico 0 lam₀)), poissonPmf u y ≤ Real.exp (-(y : ℝ) / 3)
            rw [ae_restrict_iff' measurableSet_Ico]
            refine Filter.Eventually.of_forall fun u hu => ?_
            exact poissonPmf_hi_tail_le (B := B / 1000) (by positivity) hu.1 (by linarith [hu.2]) (by linarith)
        _ = ((digammaMeasure hρ) (Ico 0 lam₀)).toReal * Real.exp (-(y : ℝ) / 3) := by
            rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
    have hmass_le : ((digammaMeasure hρ) (Ico 0 lam₀)).toReal ≤ 240 * Real.sqrt B := by
      have h1 : (digammaMeasure hρ) (Ico 0 lam₀) ≤ rhoBulk hρ 0 B univ := by
        rw [rhoBulk, Measure.restrict_apply_univ]
        exact measure_mono (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by linarith)))
      have hfin : rhoBulk hρ 0 B univ ≠ ⊤ := by
        rw [rhoBulk, Measure.restrict_apply_univ]; exact (digammaMeasure_Icc_lt_top hρ B).ne
      exact (ENNReal.toReal_mono hfin h1).trans (rhoBulk_univ_le hρ le_rfl (by linarith))
    have hexp_crush : Real.sqrt B * Real.exp (-(y : ℝ) / 3) ≤ Real.exp (-B / 2400) := by
      have hrt_le : Real.sqrt B ≤ Real.exp (B / 1000) := by
        have h1 : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
        have h2 : B ≤ Real.exp (B / 1000) := by
          have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ B / 1000 by positivity) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hs
          nlinarith
        exact h1.trans h2
      calc Real.sqrt B * Real.exp (-(y : ℝ) / 3)
          ≤ Real.exp (B / 1000) * Real.exp (-(y : ℝ) / 3) := mul_le_mul_of_nonneg_right hrt_le (Real.exp_pos _).le
        _ = Real.exp (B / 1000 - (y : ℝ) / 3) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-B / 2400) := Real.exp_le_exp.mpr (by linarith)
    calc ∫ u in Ico 0 lam₀, poissonPmf u y ∂(digammaMeasure hρ)
        ≤ (240 * Real.sqrt B) * Real.exp (-(y : ℝ) / 3) :=
          hle_const.trans (mul_le_mul_of_nonneg_right hmass_le (Real.exp_pos _).le)
      _ = 240 * (Real.sqrt B * Real.exp (-(y : ℝ) / 3)) := by ring
      _ ≤ 240 * Real.exp (-B / 2400) := mul_le_mul_of_nonneg_left hexp_crush (by norm_num)
      _ ≤ 250 * Real.exp (-B / 2400) := by linarith [Real.exp_pos (-B / 2400)]
  have hpart2 : ∫ u in Ioi B, poissonPmf u y ∂(digammaMeasure hρ) ≤ I_tail * Real.exp (-B / 2400) := by
    have hle_lint : ENNReal.ofReal (∫ u in Ioi B, poissonPmf u y ∂(digammaMeasure hρ)) ≤
        ENNReal.ofReal (I_tail * Real.exp (-B / 2400)) := by
      have hnn : ∀ᵐ u ∂((digammaMeasure hρ).restrict (Ioi B)), 0 ≤ poissonPmf u y := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun u hu => poissonPmf_nonneg (by linarith [Set.mem_Ioi.mp hu]) y
      rw [ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn hnn]
      have hpw : ∀ᵐ u ∂((digammaMeasure hρ).restrict (Ioi B)),
          ENNReal.ofReal (poissonPmf u y) ≤
            ENNReal.ofReal (Real.exp (-B / 2400)) * ENNReal.ofReal (Real.exp (-u / 2400)) := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun u hu => ?_
        have huB : B < u := Set.mem_Ioi.mp hu
        have h1 : poissonPmf u y ≤ Real.exp (-u / 1200) :=
          poissonPmf_lo_tail_le (by linarith) (by linarith)
        have h2 : Real.exp (-u / 1200) ≤ Real.exp (-B / 2400) * Real.exp (-u / 2400) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (h1.trans h2)
      calc ∫⁻ u in Ioi B, ENNReal.ofReal (poissonPmf u y) ∂(digammaMeasure hρ)
          ≤ ∫⁻ u in Ioi B, ENNReal.ofReal (Real.exp (-B / 2400)) * ENNReal.ofReal (Real.exp (-u / 2400)) ∂(digammaMeasure hρ) :=
            lintegral_mono_ae hpw
        _ = ENNReal.ofReal (Real.exp (-B / 2400)) * ∫⁻ u in Ioi B, ENNReal.ofReal (Real.exp (-u / 2400)) ∂(digammaMeasure hρ) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (Real.exp (-B / 2400)) * ∫⁻ u in Ici 0, ENNReal.ofReal (Real.exp (-u / 2400)) ∂(digammaMeasure hρ) :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set (fun u hu => Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hu]))) zero_le'
        _ ≤ ENNReal.ofReal (Real.exp (-B / 2400)) * ENNReal.ofReal I_tail := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le'
            have hcov : Ici (0 : ℝ) ⊆ ⋃ j : ℕ, unitCell j := by
              intro u hu
              refine Set.mem_iUnion.mpr ⟨Nat.floor (2 * Real.sqrt u), hu,
                Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
            calc ∫⁻ u in Ici 0, ENNReal.ofReal (Real.exp (-u / 2400)) ∂(digammaMeasure hρ)
                ≤ ∫⁻ u in ⋃ j : ℕ, unitCell j, ENNReal.ofReal (Real.exp (-u / 2400)) ∂(digammaMeasure hρ) :=
                  lintegral_mono_set hcov
              _ ≤ ∑' j : ℕ, ∫⁻ u in unitCell j, ENNReal.ofReal (Real.exp (-u / 2400)) ∂(digammaMeasure hρ) :=
                  lintegral_iUnion_le _ _
              _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp 4 * Real.exp (-((j : ℝ) ^ 2) / 9600)) := by
                  refine tsum_le_tsum (fun j => ?_)
                  have hcell : ∀ u ∈ unitCell j, ENNReal.ofReal (Real.exp (-u / 2400)) ≤
                      ENNReal.ofReal (Real.exp (-((j : ℝ) ^ 2) / 9600)) := fun u hu => by
                    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
                    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg j) hu.2.1 2
                    unfold rootCoord at hsq; rw [mul_pow, Real.sq_sqrt hu.1] at hsq; linarith
                  have hmeas_cell : MeasurableSet (unitCell j) := by
                    unfold unitCell rootCoord
                    have h1 : MeasurableSet {u : ℝ | (j : ℝ) ≤ 2 * Real.sqrt u} :=
                      measurableSet_le measurable_const (measurable_const.mul Real.continuous_sqrt.measurable)
                    have h2 : MeasurableSet {u : ℝ | 2 * Real.sqrt u < (j : ℝ) + 1} :=
                      measurableSet_lt (measurable_const.mul Real.continuous_sqrt.measurable) measurable_const
                    exact measurableSet_Ici.inter (h1.inter h2)
                  calc ∫⁻ u in unitCell j, ENNReal.ofReal (Real.exp (-u / 2400)) ∂(digammaMeasure hρ)
                      ≤ ∫⁻ _u in unitCell j, ENNReal.ofReal (Real.exp (-((j : ℝ) ^ 2) / 9600)) ∂(digammaMeasure hρ) :=
                        setLIntegral_mono' hmeas_cell (fun u hu => hcell u hu)
                    _ = ENNReal.ofReal (Real.exp (-((j : ℝ) ^ 2) / 9600)) * digammaMeasure hρ (unitCell j) := by
                        rw [setLIntegral_const]
                    _ ≤ ENNReal.ofReal (Real.exp (-((j : ℝ) ^ 2) / 9600)) * ENNReal.ofReal (Real.exp 4) :=
                        mul_le_mul_of_nonneg_left (digammaMeasure_unitCell_le hρ j) zero_le'
                    _ = ENNReal.ofReal (Real.exp 4 * Real.exp (-((j : ℝ) ^ 2) / 9600)) := by
                        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
              _ = ENNReal.ofReal I_tail := (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_j).symm
        _ = ENNReal.ofReal (I_tail * Real.exp (-B / 2400)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hItail_nn (Real.exp_pos _).le)).mp hle_lint
  linarith

/-! ## 3. Weighted KKT Remainder Bound & Inner Product Upper Bound (eqs. (17)–(18)) -/

/-- Remainder sequence `R(y) = √(χ̃(y) / w_y) g_A(y) + c₀⁻¹ W_-(y)` of Theorem 2. -/
noncomputable def kktRemainder (hρ : DigammaInfDivInput) {lam₀ A : ℝ}
    (opt : ShamaiOptimizer lam₀ A) (θ : ℝ) (y : ℕ) : ℝ :=
  Real.sqrt (matchedOutputWeight θ (A + lam₀) y / centralBinomWeight y) * opt.logRatio y +
    c₀⁻¹ * WMinus hρ opt θ y

set_option maxHeartbeats 800000 in
/-- **Block 2 (Weighted KKT Inner Product Upper Bound via Fubini + KKT):**
    For any `A ≥ 1`, `B := A + lam₀ ≥ 10^9`, `θ ∈ [1/4, 3/4]`, and `opt : ShamaiOptimizer lam₀ A`,
    whenever `kktRemainder hρ opt θ` is square-summable,
    `⟨W_-, W_+⟩ ≤ (1/10) ‖W_-‖² + c₀ ‖R‖ (‖W_+‖ + ‖W_-‖) + 260 * B^5`. -/
theorem kkt_inner_upper_bound (hρ : DigammaInfDivInput) {lam₀ A θ : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 1 ≤ A) (hB9 : (10 : ℝ) ^ 9 ≤ A + lam₀)
    (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4) (opt : ShamaiOptimizer lam₀ A)
    (hR_summ : Summable (fun y : ℕ => kktRemainder hρ opt θ y ^ 2)) :
    let B := A + lam₀
    let R := kktRemainder hρ opt θ
    let W_m := Real.sqrt (∑' y : ℕ, WMinus hρ opt θ y ^ 2)
    let W_p := Real.sqrt (∑' y : ℕ, WPlus hρ opt θ y ^ 2)
    let R_norm := Real.sqrt (∑' y : ℕ, R y ^ 2)
    (∑' y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y) ≤
      (1 / 10 : ℝ) * W_m ^ 2 + c₀ * R_norm * (W_p + W_m) + 260 * B ^ (5 : ℕ) := by
  intro B R W_m W_p R_norm
  obtain ⟨K_g, hKg_pos, hKg_bd⟩ := rescaledLogRatio_quad_bound hlam
  have hc₀_pos : 0 < c₀ := by unfold c₀; positivity
  have hB_pos : 0 < B := by positivity
  have hA_pos : 0 < A := by linarith
  have hθ_pos : 0 < θ := by linarith
  have hWm_sum := (WMinus_norm_sq_le hρ hlam hA_pos hθ1 hθ2 hB9 opt).1
  have hWp_sum := (WPlus_norm_sq_le hρ hlam hA_pos hθ1 hθ2 hB9 opt).1
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  have hμ1 : rhoBulk hρ lam₀ B (Iio 0) = 0 := rhoBulk_Iio_zero hρ hlam
  have hμ2 : opt.rescaledInput (Iio 0) = 0 := rescaledInput_Iio_zero hlam opt
  have hnn1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ1
  have hnn2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ2
  have hFub_lb : -(260 * B) ≤ ∑' y : ℕ, (R y - c₀⁻¹ * WMinus hρ opt θ y) * WPlus hρ opt θ y := by
    have hterm_eq : ∀ y : ℕ, (R y - c₀⁻¹ * WMinus hρ opt θ y) * WPlus hρ opt θ y =
        (∫ u, canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y) ∂(rhoBulk hρ lam₀ B)) -
        (∫ u, canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y) ∂opt.rescaledInput) := by
      intro y
      have hsub : R y - c₀⁻¹ * WMinus hρ opt θ y =
          Real.sqrt (matchedOutputWeight θ B y / centralBinomWeight y) * opt.logRatio y := by
        dsimp [R, kktRemainder]; ring
      rw [hsub]
      unfold WPlus rhoBulkFull rescaledInputFull
      have hχ_pos : 0 < matchedOutputWeight θ B y := matchedOutputWeight_pos hθ1 hθ2 hB9 y
      have hw_pos : 0 < centralBinomWeight y := centralBinomWeight_pos y
      have hcancel : Real.sqrt (matchedOutputWeight θ B y / centralBinomWeight y) *
          Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg hχ_pos.le hw_pos.le),
          div_mul_div_cancel₀ hw_pos.ne', div_self hχ_pos.ne', Real.sqrt_one]
      rw [integral_withDensity_ofReal_mul (measurable_canonGammaInput θ B)
          (hnn1.mono fun u hu => canonGammaInput_nonneg hB_pos hu) (measurable_poissonPmf y),
        integral_withDensity_ofReal_mul (measurable_canonGammaInput θ B)
          (hnn2.mono fun u hu => canonGammaInput_nonneg hB_pos hu) (measurable_poissonPmf y)]
      calc Real.sqrt (matchedOutputWeight θ B y / centralBinomWeight y) * opt.logRatio y *
              (Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) *
                ((∫ u, canonGammaInput θ B u * poissonPmf u y ∂rhoBulk hρ lam₀ B) -
                 (∫ u, canonGammaInput θ B u * poissonPmf u y ∂opt.rescaledInput)))
          = (Real.sqrt (matchedOutputWeight θ B y / centralBinomWeight y) *
              Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y)) *
              (opt.logRatio y * ((∫ u, canonGammaInput θ B u * poissonPmf u y ∂rhoBulk hρ lam₀ B) -
                 (∫ u, canonGammaInput θ B u * poissonPmf u y ∂opt.rescaledInput))) := by ring
        _ = opt.logRatio y * (∫ u, canonGammaInput θ B u * poissonPmf u y ∂rhoBulk hρ lam₀ B) -
              opt.logRatio y * (∫ u, canonGammaInput θ B u * poissonPmf u y ∂opt.rescaledInput) := by
            rw [hcancel, one_mul, mul_sub]
        _ = _ := by
            rw [← integral_const_mul, ← integral_const_mul]
            congr 1 <;> (refine integral_congr_ae (Filter.Eventually.of_forall fun u => by ring))
    set N4 : ℕ := Nat.floor (4 * B) + 1
    set C_χ : ℝ := Real.exp (2 * (gammaWeightK B : ℝ) * gammaWeightH θ θ)
    have hgeom8 : Summable (fun y : ℕ => Real.exp (-(y : ℝ) / 8)) := by
      have h1 : (fun y : ℕ => Real.exp (-(y : ℝ) / 8)) = (fun y : ℕ => (Real.exp (-(1 / 8 : ℝ))) ^ y) := by
        ext y; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [h1]; exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    let M_f : ℕ → ℝ := fun y =>
      if y < N4 then C_χ * (K_g * (1 + (y : ℝ)) ^ 2)
      else C_χ * K_g * Real.exp (-(y : ℝ) / 8)
    have hMf_summ : Summable M_f := by
      rw [← summable_nat_add_iff N4]
      have hEq : (fun n : ℕ => M_f (n + N4)) = (fun n : ℕ => C_χ * K_g * Real.exp (-((n + N4 : ℕ) : ℝ) / 8)) := by
        ext n; dsimp [M_f]; rw [if_neg (by omega)]
      rw [hEq]; exact (hgeom8.comp_injective (add_left_injective N4)).mul_left (C_χ * K_g)
    have hMf_dom : ∀ (y : ℕ) (u : ℝ), 0 ≤ u → u ≤ B →
        |canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y)| ≤ M_f y := by
      intro y u hu0 huB
      have hχ_le : canonGammaInput θ B u ≤ C_χ := canonGammaInput_le_exp_diag hθ_pos hB_pos hu0
      have hg_le : |opt.logRatio y| ≤ K_g * (1 + (y : ℝ)) ^ 2 := hKg_bd hA opt y
      rw [abs_mul, abs_mul, abs_of_nonneg (canonGammaInput_nonneg hB_pos hu0), abs_of_nonneg (poissonPmf_nonneg hu0 y)]
      dsimp only [M_f]
      split_ifs with hyN
      · calc canonGammaInput θ B u * (poissonPmf u y * |opt.logRatio y|)
            ≤ C_χ * (1 * (K_g * (1 + (y : ℝ)) ^ 2)) :=
              mul_le_mul hχ_le (mul_le_mul (poissonPmf_le_one hu0 y) hg_le (abs_nonneg _) zero_le_one)
                (mul_nonneg (poissonPmf_nonneg hu0 y) (abs_nonneg _)) (Real.exp_pos _).le
          _ = C_χ * (K_g * (1 + (y : ℝ)) ^ 2) := by ring
      · have hy4 : 4 * B < (y : ℝ) := lt_of_lt_of_le (by push_cast [N4]; exact Nat.lt_floor_add_one (4 * B))
          (Nat.cast_le.mpr (not_lt.mp hyN))
        have hpmf := poissonPmf_hi_tail_le hB_pos hu0 huB hy4
        have hpoly : (1 + (y : ℝ)) ^ 2 ≤ Real.exp ((y : ℝ) / 8) := by
          have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ (y : ℝ) / 8 by linarith) 4
          have ht3 : ((y : ℝ) / 8) ^ 3 / 6 ≤ Real.exp ((y : ℝ) / 8) := by
            have h1 := Finset.single_le_sum (f := fun i : ℕ => ((y : ℝ) / 8) ^ i / (i.factorial : ℝ))
              (fun _ _ => by positivity) (Finset.mem_range.mpr (show 3 < 4 by norm_num))
            simpa [Nat.factorial] using h1.trans hs
          have h1y : (1 + (y : ℝ)) ^ 2 ≤ 4 * (y : ℝ) ^ 2 := by nlinarith
          have h3 : 4 * (y : ℝ) ^ 2 ≤ ((y : ℝ) / 8) ^ 3 / 6 := by
            have h8 : (4 : ℝ) ≤ (y : ℝ) / (8 ^ 3 * 6) := by rw [le_div_iff₀ (by norm_num)]; linarith
            have hEq : ((y : ℝ) / 8) ^ 3 / 6 = ((y : ℝ) / (8 ^ 3 * 6)) * (y : ℝ) ^ 2 := by ring
            rw [hEq]; exact mul_le_mul_of_nonneg_right h8 (sq_nonneg (y : ℝ))
          exact (h1y.trans h3).trans ht3
        calc canonGammaInput θ B u * (poissonPmf u y * |opt.logRatio y|)
            ≤ C_χ * (Real.exp (-(y : ℝ) / 3) * (K_g * Real.exp ((y : ℝ) / 8))) :=
              mul_le_mul hχ_le (mul_le_mul hpmf (hg_le.trans (mul_le_mul_of_nonneg_left hpoly hKg_pos.le))
                (abs_nonneg _) (Real.exp_pos _).le) (mul_nonneg (poissonPmf_nonneg hu0 y) (abs_nonneg _)) (Real.exp_pos _).le
          _ = C_χ * K_g * Real.exp (-(y : ℝ) / 3 + (y : ℝ) / 8) := by
              rw [show C_χ * (Real.exp (-(y : ℝ) / 3) * (K_g * Real.exp ((y : ℝ) / 8))) =
                C_χ * K_g * (Real.exp (-(y : ℝ) / 3) * Real.exp ((y : ℝ) / 8)) by ring, ← Real.exp_add]
          _ ≤ C_χ * K_g * Real.exp (-(y : ℝ) / 8) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have hFub_mu : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u ∧ u ≤ B) →
        Summable (fun y : ℕ => ∫ u, canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y) ∂μ) ∧
        (∑' y : ℕ, ∫ u, canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y) ∂μ) =
          ∫ u, canonGammaInput θ B u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂μ := by
      intro μ _ hae
      have hmeas_y : ∀ y : ℕ, AEStronglyMeasurable (fun u => canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y)) μ :=
        fun y => ((measurable_canonGammaInput θ B).mul ((measurable_poissonPmf y).mul measurable_const)).aestronglyMeasurable
      have hsum_lint : (∑' y : ℕ, ∫⁻ u, ‖canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y)‖ₑ ∂μ) ≠ ⊤ := by
        have hle_y : ∀ y : ℕ, ∫⁻ u, ‖canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y)‖ₑ ∂μ ≤
            ENNReal.ofReal (M_f y) * μ univ := fun y => by
          calc ∫⁻ u, ‖canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y)‖ₑ ∂μ
              ≤ ∫⁻ _u, ENNReal.ofReal (M_f y) ∂μ :=
                lintegral_mono_ae (hae.mono fun u hu => by
                  rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hMf_dom y u hu.1 hu.2))
            _ = ENNReal.ofReal (M_f y) * μ univ := lintegral_const _
        have htot : (∑' y : ℕ, ∫⁻ u, ‖canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y)‖ₑ ∂μ) ≤
            ENNReal.ofReal (∑' y : ℕ, M_f y) * μ univ := by
          calc _ ≤ ∑' y : ℕ, ENNReal.ofReal (M_f y) * μ univ := ENNReal.tsum_le_tsum hle_y
            _ = (∑' y : ℕ, ENNReal.ofReal (M_f y)) * μ univ := ENNReal.tsum_mul_right
            _ = ENNReal.ofReal (∑' y : ℕ, M_f y) * μ univ := by
                rw [ENNReal.ofReal_tsum_of_nonneg (fun y => by dsimp [M_f]; split_ifs <;> positivity) hMf_summ]
        exact ne_of_lt (htot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)))
      have hFub := integral_tsum hmeas_y hsum_lint
      have hsumm_int : Summable (fun y : ℕ => ∫ u, canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y) ∂μ) := by
        refine Summable.of_norm_bounded (g := fun y => (μ univ).toReal * M_f y)
          (hMf_summ.mul_left (μ univ).toReal) fun y => ?_
        rw [Real.norm_eq_abs]
        calc |∫ u, canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y) ∂μ|
            ≤ ∫ u, |canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y)| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _u, M_f y ∂μ :=
              integral_mono_ae (Integrable.of_bound (hmeas_y y).norm (M_f y)
                (hae.mono fun u hu => by simpa only [Real.norm_eq_abs, abs_abs] using hMf_dom y u hu.1 hu.2))
                (integrable_const _) (hae.mono fun u hu => hMf_dom y u hu.1 hu.2)
          _ = (μ univ).toReal * M_f y := by rw [integral_const, Measure.real_def, smul_eq_mul]
      refine ⟨hsumm_int, ?_⟩
      rw [← hFub]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [tsum_mul_left]
    have hae_leB1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u ∧ u ≤ B := by
      have hIcc : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), u ∈ Icc lam₀ B := by
        rw [rhoBulk, ae_restrict_iff' measurableSet_Icc]; exact Filter.Eventually.of_forall fun _ hu => hu
      exact hIcc.mono fun u hu => ⟨le_trans hlam hu.1, hu.2⟩
    have hae_leB2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u ∧ u ≤ B := by
      rw [ae_iff]
      have hmeas_set : MeasurableSet {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} := (measurableSet_Icc (a := (0 : ℝ)) (b := B)).compl
      unfold ShamaiOptimizer.rescaledInput
      have haux : ∀ s : Finset (Fin opt.k),
          (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀))
            {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ hmeas_set]
          have hmem : ¬ (opt.pts a + lam₀ ∈ {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)}) := by
            simp only [Set.mem_setOf_eq, not_not]
            exact ⟨add_nonneg (opt.pts_mem a).1 hlam, by dsimp [B]; linarith [(opt.pts_mem a).2]⟩
          rw [Set.indicator_of_notMem hmem, mul_zero]
      exact haux Finset.univ
    have hF1 := hFub_mu (rhoBulk hρ lam₀ B) hae_leB1
    have hF2 := hFub_mu opt.rescaledInput hae_leB2
    simp_rw [hterm_eq]
    rw [hF1.1.tsum_sub hF2.1, hF1.2, hF2.2]
    have hI1_nn : 0 ≤ ∫ u, canonGammaInput θ B u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂(rhoBulk hρ lam₀ B) := by
      refine integral_nonneg_of_ae ?_
      have hIcc : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), u ∈ Icc lam₀ B := by
        rw [rhoBulk, ae_restrict_iff' measurableSet_Icc]; exact Filter.Eventually.of_forall fun _ hu => hu
      exact hIcc.mono fun u hu => mul_nonneg (canonGammaInput_nonneg hB_pos (le_trans hlam hu.1))
        ((digammaDualGap_nonneg (le_trans hlam hu.1)).trans ((opt.kkt_logRatio hlam hA_pos).1 u hu.1 hu.2))
    have hI2_le : ∫ u, canonGammaInput θ B u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂opt.rescaledInput ≤ 260 * B := by
      have hchi_exp : ∀ u : ℝ, 0 ≤ u → canonGammaInput θ B u * Real.exp (-u) ≤ 1 := fun u hu => by
        have h := poissonPmf_mul_canonGammaInput_le_one_of_lt hθ1 hθ2 hB9 hu (y := 0) (by positivity)
        unfold poissonPmf at h; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h
        linarith [mul_comm (Real.exp (-u)) (canonGammaInput θ B u)]
      have hae_le1 : ∀ᵐ u ∂opt.rescaledInput,
          canonGammaInput θ B u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ≤ 1 := by
        rw [ae_iff]
        have hmeas_set : MeasurableSet {u : ℝ | ¬ (canonGammaInput θ B u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ≤ 1)} :=
          (measurableSet_le ((measurable_canonGammaInput θ B).mul
            (Measurable.tsum fun y => (measurable_poissonPmf y).mul measurable_const)) measurable_const).compl
        unfold ShamaiOptimizer.rescaledInput
        have haux : ∀ s : Finset (Fin opt.k),
            (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀))
              {u : ℝ | ¬ (canonGammaInput θ B u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ≤ 1)} = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
            have hle1 : canonGammaInput θ B (opt.pts a + lam₀) * (∑' y : ℕ, poissonPmf (opt.pts a + lam₀) y * opt.logRatio y) ≤ 1 := by
              rw [(opt.kkt_logRatio hlam hA_pos).2 a]
              have hu0 : 0 ≤ opt.pts a + lam₀ := add_nonneg (opt.pts_mem a).1 hlam
              exact (mul_le_mul_of_nonneg_left (digammaDualGap_le_exp_neg hu0) (canonGammaInput_nonneg hB_pos hu0)).trans (hchi_exp _ hu0)
            have hnot : opt.pts a + lam₀ ∉ {u : ℝ | ¬ (canonGammaInput θ B u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ≤ 1)} := by
              simpa using hle1
            rw [Measure.dirac_apply' _ hmeas_set, Set.indicator_of_notMem hnot, mul_zero]
        exact haux Finset.univ
      have hint2 : Integrable (fun u => canonGammaInput θ B u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y)) opt.rescaledInput := by
        refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (∑' y : ℕ, M_f y) (hae_leB2.mono fun u hu => ?_)
        · exact (measurable_canonGammaInput θ B).mul (Measurable.tsum fun y => (measurable_poissonPmf y).mul measurable_const)
        · rw [Real.norm_eq_abs, ← tsum_mul_left]
          have hsum_u : Summable (fun y : ℕ => canonGammaInput θ B u * (poissonPmf u y * opt.logRatio y)) :=
            Summable.of_norm_bounded hMf_summ fun y => by rw [Real.norm_eq_abs]; exact hMf_dom y u hu.1 hu.2
          have hnorm := norm_tsum_le_tsum_norm hsum_u.norm
          simp only [Real.norm_eq_abs] at hnorm
          exact hnorm.trans (Summable.tsum_le_tsum (fun y => hMf_dom y u hu.1 hu.2) hsum_u.abs hMf_summ)
      have hres_le : (opt.rescaledInput univ).toReal ≤ 260 * B := by
        have h1 := rescaledInput_univ_le hlam hA_pos (by linarith) opt
        have hrt : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
        nlinarith
      calc ∫ u, canonGammaInput θ B u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂opt.rescaledInput
          ≤ ∫ _u, (1 : ℝ) ∂opt.rescaledInput := integral_mono_ae hint2 (integrable_const _) hae_le1
        _ = (opt.rescaledInput univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
        _ ≤ 260 * B := hres_le
    linarith
  have hCS_RW := tsum_mul_le_sqrt_mul_sqrt hR_summ hWp_sum
  have hCS_WW := tsum_mul_le_sqrt_mul_sqrt hWm_sum hWp_sum
  have hsplit_inner : (∑' y : ℕ, (R y - c₀⁻¹ * WMinus hρ opt θ y) * WPlus hρ opt θ y) =
      (∑' y : ℕ, R y * WPlus hρ opt θ y) - c₀⁻¹ * (∑' y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y) := by
    have hpt : ∀ y : ℕ, (R y - c₀⁻¹ * WMinus hρ opt θ y) * WPlus hρ opt θ y =
        R y * WPlus hρ opt θ y - c₀⁻¹ * (WMinus hρ opt θ y * WPlus hρ opt θ y) := fun y => by ring
    simp_rw [hpt]
    rw [hCS_RW.1.tsum_sub (hCS_WW.1.mul_left c₀⁻¹), tsum_mul_left]
  rw [hsplit_inner] at hFub_lb
  have hmul_c0 := mul_le_mul_of_nonneg_left (show c₀⁻¹ * (∑' y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y) ≤
    R_norm * W_p + 260 * B by linarith [hCS_RW.2]) hc₀_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hc₀_pos.ne', one_mul] at hmul_c0
  have hnn1 : 0 ≤ (1 / 10 : ℝ) * W_m ^ 2 := by positivity
  have hnn2 : 0 ≤ c₀ * R_norm * W_m := by positivity
  have hB_le : c₀ * (260 * B) ≤ 260 * B ^ (5 : ℕ) := by
    have hc₀_le1 : c₀ ≤ 1 := by
      unfold c₀; rw [inv_le_one_iff₀]; right
      exact Real.one_le_sqrt.mpr (by linarith [Real.exp_one_gt_d9])
    have hB15 : B ≤ B ^ (5 : ℕ) := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ B) (by norm_num : 1 ≤ 5); simpa using this
    nlinarith
  linarith [show c₀ * (R_norm * W_p + 260 * B) = c₀ * R_norm * W_p + c₀ * (260 * B) by ring,
    show c₀ * R_norm * (W_p + W_m) = c₀ * R_norm * W_p + c₀ * R_norm * W_m by ring]

set_option maxHeartbeats 400000 in
/-- Pointwise bulk bound for `kktRemainder` in `S_bulk`. -/
private lemma kktRemainder_bulk_pt_sq_le (hρ : DigammaInfDivInput) {lam₀ A θ C_out : ℝ}
    (hlam : 0 ≤ lam₀) (hA_pos : 0 < A) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB9 : (10 : ℝ) ^ 9 ≤ A + lam₀) (hCout_pos : 0 < C_out)
    (hCout_B : (10000 * (C_out + 1)) ^ 2 ≤ A + lam₀)
    (opt : ShamaiOptimizer lam₀ A) {y : ℕ}
    (hy1 : (1 / 100 : ℝ) * (A + lam₀) ≤ (y : ℝ)) (hy2 : (y : ℝ) ≤ (94 / 100 : ℝ) * (A + lam₀))
    (hclose : |opt.rescaledQ y / digammaWeight y - 1| ≤ 1 / 200)
    (hqO_ub : qOut hρ lam₀ (A + lam₀) y ≤ C_out * Real.exp (-(A + lam₀) / 2400)) :
    kktRemainder hρ opt θ y ^ 2 ≤ (1 / (20 * c₀)) ^ 2 * WMinus hρ opt θ y ^ 2 + 2 := by
  set B := A + lam₀
  have hB_pos : 0 < B := by positivity
  have hθ_pos : 0 < θ := by linarith
  have hc₀_pos : 0 < c₀ := by unfold c₀; positivity
  have hc₀_gt : (1 / 3 : ℝ) < c₀ := by
    unfold c₀
    rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
    have he := Real.exp_one_lt_d9
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hy4 : (y : ℝ) ≤ 4 * B := by linarith
  have hlog_apx := (log_ratio_bulk_approx (opt.rescaledQ_pos hlam hA_pos y) (digammaWeight_pos y) (by linarith)).2
  have hwq := centralBinomWeight_mul_digammaWeight_asymptotic y
  have hy_inv : 1 / ((y : ℝ) + 1) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hwq_close : |centralBinomWeight y * digammaWeight y / c₀ - 1| ≤ 1 / 1000 := hwq.trans hy_inv
  have hwq_lb : (999 / 1000 : ℝ) * c₀ ≤ centralBinomWeight y * digammaWeight y := by
    have h1 := (abs_le.mp hwq_close).1
    have h2 : (999 / 1000 : ℝ) ≤ centralBinomWeight y * digammaWeight y / c₀ := by linarith only [h1]
    exact (le_div_iff₀ hc₀_pos).mp h2
  set χy := matchedOutputWeight θ B y
  set wy := centralBinomWeight y
  set qy := digammaWeight y
  set qAy := opt.rescaledQ y
  set qBy := ∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)
  set qOy := qOut hρ lam₀ B y
  have hχ_pos : 0 < χy := matchedOutputWeight_pos hθ1 hθ2 hB9 y
  have hw_pos : 0 < wy := centralBinomWeight_pos y
  have hq_pos : 0 < qy := digammaWeight_pos y
  have hq_rel : qAy - qy = -(qBy - qAy) - qOy := by dsimp [qOy, qOut, qBy, qy]; ring
  have hW_eq : WMinus hρ opt θ y = Real.sqrt (χy * wy) * (qBy - qAy) := by
    unfold WMinus; rw [← rescaledQ_eq_integral hlam opt y]
  have hR_decomp : kktRemainder hρ opt θ y =
      Real.sqrt (χy / wy) * (opt.logRatio y - (qAy - qy) / qy) +
      (c₀⁻¹ - (wy * qy)⁻¹) * WMinus hρ opt θ y -
      Real.sqrt (χy / wy) * (qOy / qy) := by
    dsimp [kktRemainder, χy, wy, qy, qAy]
    rw [hW_eq, hq_rel]
    have hrt_mul : Real.sqrt (χy / wy) * (1 / qy) = (wy * qy)⁻¹ * Real.sqrt (χy * wy) := by
      rw [Real.sqrt_div hχ_pos.le, Real.sqrt_mul hχ_pos.le]
      have hne : Real.sqrt wy ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
      have hsq : Real.sqrt wy ^ 2 = wy := Real.sq_sqrt hw_pos.le
      field_simp [hq_pos.ne', hw_pos.ne']; nlinarith [hsq]
    have h1 : Real.sqrt (χy / wy) * ((-(qBy - qAy) - qOy) / qy) =
        -(wy * qy)⁻¹ * (Real.sqrt (χy * wy) * (qBy - qAy)) - Real.sqrt (χy / wy) * (qOy / qy) := by
      calc Real.sqrt (χy / wy) * ((-(qBy - qAy) - qOy) / qy)
          = -(Real.sqrt (χy / wy) * (1 / qy)) * (qBy - qAy) - Real.sqrt (χy / wy) * (qOy / qy) := by ring
        _ = -((wy * qy)⁻¹ * Real.sqrt (χy * wy)) * (qBy - qAy) - Real.sqrt (χy / wy) * (qOy / qy) := by rw [hrt_mul]
        _ = _ := by ring
    linarith only [h1]
  have hqO_term : Real.sqrt (χy / wy) * (qOy / qy) ≤ 1 / 2 := by
    have hχ_ub : χy ≤ 2 * Real.exp ((5 / 2 : ℝ) * (gammaWeightK B : ℝ)) := by
      have h1 : χy ≤ 2 * canonGammaInput θ B (y : ℝ) :=
        (gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB9 hy1 hy4).2.2.2
      have h2 : canonGammaInput θ B (y : ℝ) ≤ Real.exp ((5 / 2 : ℝ) * (gammaWeightK B : ℝ)) := by
        have hc := (canonGammaInput_le_exp_diag hθ_pos hB_pos (Nat.cast_nonneg y)).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (gammaWeightH_diag_le hθ1 hθ2) (by positivity)))
        exact hc.trans_eq (by congr 1; ring)
      linarith only [h1, h2]
    have hsqrt_χ : Real.sqrt (χy / wy) ≤ 2 * Real.exp ((5 / 4 : ℝ) * (gammaWeightK B : ℝ)) := by
      have h1 : χy / wy ≤ 4 * Real.exp ((5 / 2 : ℝ) * (gammaWeightK B : ℝ)) :=
        (div_le_self hχ_pos.le (centralBinomWeight_ge_one y)).trans
          (by linarith only [hχ_ub, Real.exp_pos ((5 / 2 : ℝ) * (gammaWeightK B : ℝ))])
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast
      have hEq : (4 : ℝ) * Real.exp ((5 / 2 : ℝ) * (gammaWeightK B : ℝ)) =
          2 ^ 2 * Real.exp (2 * ((5 / 4 : ℝ) * (gammaWeightK B : ℝ))) := by
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num,
          show 2 * ((5 / 4 : ℝ) * (gammaWeightK B : ℝ)) = (5 / 2 : ℝ) * (gammaWeightK B : ℝ) by ring]
      linarith only [h1, hEq]
    have hqy_inv : qy⁻¹ ≤ 20 * B / c₀ := by
      have hw_ub : wy ≤ 2 * B := by linarith only [centralBinomWeight_le_succ y, hy2, hB9]
      rw [inv_le_comm₀ hq_pos (by positivity)]
      have h1 : c₀ / (20 * B) ≤ (999 / 1000 : ℝ) * c₀ / wy := by
        rw [div_le_div_iff₀ (by positivity) hw_pos]
        have hmul := mul_le_mul_of_nonneg_left hw_ub hc₀_pos.le
        linarith only [hmul, mul_pos hc₀_pos hB_pos]
      have h2 : (999 / 1000 : ℝ) * c₀ / wy ≤ qy := (div_le_iff₀ hw_pos).mpr (by linarith only [hwq_lb])
      have h3 : (20 * B / c₀)⁻¹ = c₀ / (20 * B) := by rw [inv_div]
      rw [h3]; exact h1.trans h2
    have hC_B : 120 * C_out * B ≤ Real.exp (B / 5000) := by
      have hC_le : C_out + 1 ≤ Real.sqrt B / 10000 := by
        have h3 : 10000 * (C_out + 1) ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hCout_B
        linarith only [h3]
      have hB2 : 120 * C_out * B ≤ B ^ 2 := by
        have hrt : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
        nlinarith
      have hexp : B ^ 2 ≤ Real.exp (B / 5000) := by
        have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ B / 5000 by positivity) 5
        have ht4 : (B / 5000) ^ 4 / ((4 : ℕ).factorial : ℝ) ≤
            ∑ i ∈ Finset.range 5, (B / 5000) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ => (B / 5000) ^ i / (i.factorial : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (by norm_num))
        have hle4 : (B / 5000) ^ 4 / 24 ≤ Real.exp (B / 5000) := by simpa [Nat.factorial] using ht4.trans hs
        have hB2_big : (24 : ℝ) * 5000 ^ 4 ≤ B ^ 2 := by
          have h1 : (10 : ℝ) ^ 18 ≤ B ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hB9 2; norm_num at this ⊢; linarith
          norm_num at h1 ⊢; linarith
        have hpoly : B ^ 2 ≤ (B / 5000) ^ 4 / 24 := by
          have : (B / 5000) ^ 4 / 24 = B ^ 2 * (B ^ 2 / (24 * 5000 ^ 4)) := by ring
          rw [this]; exact le_mul_of_one_le_right (sq_nonneg B) ((one_le_div (by norm_num)).mpr hB2_big)
        exact hpoly.trans hle4
      exact hB2.trans hexp
    have hqO_nn : 0 ≤ qOy := qOut_nonneg hρ y
    have hk_small : (gammaWeightK B : ℝ) ≤ B / 100000 := by
      have h1 : (gammaWeightK B : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have hB23 : (1000 : ℝ) ≤ B ^ (2 / 3 : ℝ) := by
        have ha : ((10 : ℝ) ^ 3) ^ (3 : ℕ) ≤ B := by norm_num at hB9 ⊢; linarith
        have hb := Real.rpow_le_rpow (by positivity) ha (show (0 : ℝ) ≤ 2 / 3 by norm_num)
        rw [← Real.rpow_natCast ((10 : ℝ) ^ 3) 3, ← Real.rpow_mul (by positivity)] at hb
        norm_num at hb ⊢; linarith
      have hB13 : B ^ (1 / 3 : ℝ) ≤ B / 1000 := by
        rw [le_div_iff₀ (by norm_num)]
        calc B ^ (1 / 3 : ℝ) * 1000 ≤ B ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hB23 (by positivity)
          _ = B ^ ((1 / 3 : ℝ) + 2 / 3) := (Real.rpow_add hB_pos _ _).symm
          _ = B := by norm_num
      linarith only [h1, hB13]
    calc Real.sqrt (χy / wy) * (qOy / qy)
        = Real.sqrt (χy / wy) * qOy * qy⁻¹ := by ring
      _ ≤ (2 * Real.exp ((5 / 4 : ℝ) * (gammaWeightK B : ℝ))) * (C_out * Real.exp (-B / 2400)) * (20 * B / c₀) :=
          mul_le_mul (mul_le_mul hsqrt_χ hqO_ub hqO_nn (by positivity)) hqy_inv (inv_nonneg.mpr hq_pos.le) (by positivity)
      _ ≤ (120 * C_out * B) * Real.exp ((5 / 4 : ℝ) * (gammaWeightK B : ℝ) - B / 2400) := by
          have hc_inv : (20 * B / c₀) ≤ 60 * B := by
            rw [div_le_iff₀ hc₀_pos]
            have h1 := mul_le_mul_of_nonneg_left hc₀_gt.le (show 0 ≤ 60 * B by positivity)
            linarith only [h1]
          have h1 : (2 * Real.exp ((5 / 4 : ℝ) * (gammaWeightK B : ℝ))) * (C_out * Real.exp (-B / 2400)) * (20 * B / c₀) ≤
              (2 * Real.exp ((5 / 4 : ℝ) * (gammaWeightK B : ℝ))) * (C_out * Real.exp (-B / 2400)) * (60 * B) :=
            mul_le_mul_of_nonneg_left hc_inv (by positivity)
          refine h1.trans_eq ?_
          rw [show (2 * Real.exp ((5 / 4 : ℝ) * (gammaWeightK B : ℝ))) * (C_out * Real.exp (-B / 2400)) * (60 * B) =
            (120 * C_out * B) * (Real.exp ((5 / 4 : ℝ) * (gammaWeightK B : ℝ)) * Real.exp (-B / 2400)) by ring,
            ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (B / 5000) * Real.exp ((5 / 4 : ℝ) * (gammaWeightK B : ℝ) - B / 2400) :=
          mul_le_mul_of_nonneg_right hC_B (Real.exp_pos _).le
      _ = Real.exp (B / 5000 + (5 / 4 : ℝ) * (gammaWeightK B : ℝ) - B / 2400) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hk_small, hB9])
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          have h2inv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
          linarith only [Real.exp_one_gt_d9, h2inv]
  have hR_abs : |kktRemainder hρ opt θ y| ≤ (1 / (40 * c₀)) * |WMinus hρ opt θ y| + 1 := by
    have hT1 : |Real.sqrt (χy / wy) * (opt.logRatio y - (qAy - qy) / qy)| ≤
        (1 / 100 : ℝ) * ((wy * qy)⁻¹ * |WMinus hρ opt θ y| + Real.sqrt (χy / wy) * (qOy / qy)) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : |opt.logRatio y - (qAy - qy) / qy| ≤ (1 / 100 : ℝ) * (|qAy - qy| / qy) := by
        have h2 : 2 * |qAy / qy - 1| * |qAy - qy| / qy ≤ 2 * (1 / 200 : ℝ) * |qAy - qy| / qy := by gcongr
        have h3 : 2 * (1 / 200 : ℝ) * |qAy - qy| / qy = (1 / 100 : ℝ) * (|qAy - qy| / qy) := by ring
        have hlog_eq : opt.logRatio y = Real.log (qAy / qy) := rfl
        rw [hlog_eq]; linarith only [hlog_apx, h2, h3]
      have htri_q : |qAy - qy| ≤ |qBy - qAy| + qOy := by
        rw [hq_rel]
        have h := abs_sub (-(qBy - qAy)) qOy
        rw [abs_neg, abs_of_nonneg (qOut_nonneg hρ y)] at h; exact h
      have hrt_mul : Real.sqrt (χy / wy) * (|qBy - qAy| / qy) = (wy * qy)⁻¹ * |WMinus hρ opt θ y| := by
        rw [hW_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hχ_pos.le, Real.sqrt_mul hχ_pos.le]
        have hne : Real.sqrt wy ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
        have hsq : Real.sqrt wy ^ 2 = wy := Real.sq_sqrt hw_pos.le
        field_simp [hq_pos.ne', hw_pos.ne']; rw [hsq]; ring
      calc Real.sqrt (χy / wy) * |opt.logRatio y - (qAy - qy) / qy|
          ≤ Real.sqrt (χy / wy) * ((1 / 100 : ℝ) * ((|qBy - qAy| + qOy) / qy)) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri_q hq_pos.le) (by norm_num)))
              (Real.sqrt_nonneg _)
        _ = (1 / 100 : ℝ) * (Real.sqrt (χy / wy) * (|qBy - qAy| / qy) + Real.sqrt (χy / wy) * (qOy / qy)) := by ring
        _ = (1 / 100 : ℝ) * ((wy * qy)⁻¹ * |WMinus hρ opt θ y| + Real.sqrt (χy / wy) * (qOy / qy)) := by rw [hrt_mul]
    have hT2 : |(c₀⁻¹ - (wy * qy)⁻¹) * WMinus hρ opt θ y| ≤ (1 / 500 : ℝ) * c₀⁻¹ * |WMinus hρ opt θ y| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hEq : c₀⁻¹ - (wy * qy)⁻¹ = (wy * qy / c₀ - 1) / (wy * qy) := by
        field_simp [hc₀_pos.ne', hw_pos.ne', hq_pos.ne']
      rw [hEq, abs_div, abs_of_pos (mul_pos hw_pos hq_pos)]
      have h1 : |wy * qy / c₀ - 1| / (wy * qy) ≤ (1 / 1000 : ℝ) / ((999 / 1000 : ℝ) * c₀) :=
        div_le_div₀ (by norm_num) hwq_close (by positivity) hwq_lb
      have h2 : (1 / 1000 : ℝ) / ((999 / 1000 : ℝ) * c₀) ≤ (1 / 500 : ℝ) * c₀⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 / 500 : ℝ) * c₀⁻¹ * ((999 / 1000 : ℝ) * c₀) = 999 / 500000 := by field_simp [hc₀_pos.ne']; ring
        linarith only [this]
      exact h1.trans h2
    have hwq_inv_le : (wy * qy)⁻¹ ≤ (1000 / 999 : ℝ) * c₀⁻¹ := by
      rw [inv_le_comm₀ (mul_pos hw_pos hq_pos) (by positivity)]
      have : ((1000 / 999 : ℝ) * c₀⁻¹)⁻¹ = (999 / 1000 : ℝ) * c₀ := by field_simp [hc₀_pos.ne']
      rw [this]; exact hwq_lb
    rw [hR_decomp]
    have htri1 := abs_sub (Real.sqrt (χy / wy) * (opt.logRatio y - (qAy - qy) / qy) +
      (c₀⁻¹ - (wy * qy)⁻¹) * WMinus hρ opt θ y) (Real.sqrt (χy / wy) * (qOy / qy))
    have htri2 := abs_add_le (Real.sqrt (χy / wy) * (opt.logRatio y - (qAy - qy) / qy))
      ((c₀⁻¹ - (wy * qy)⁻¹) * WMinus hρ opt θ y)
    have hqO_nn : 0 ≤ Real.sqrt (χy / wy) * (qOy / qy) :=
      mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (qOut_nonneg hρ y) hq_pos.le)
    rw [abs_of_nonneg hqO_nn] at htri1
    have hmul_w : (wy * qy)⁻¹ * |WMinus hρ opt θ y| ≤ (1000 / 999 : ℝ) * c₀⁻¹ * |WMinus hρ opt θ y| :=
      mul_le_mul_of_nonneg_right hwq_inv_le (abs_nonneg _)
    have hcoeff : ((1 / 100 : ℝ) * (1000 / 999 : ℝ) + 1 / 500) * c₀⁻¹ ≤ 1 / (40 * c₀) := by
      rw [show (1 : ℝ) / (40 * c₀) = (1 / 40 : ℝ) * c₀⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hc₀_pos.le)
    have hmul_c : ((1 / 100 : ℝ) * (1000 / 999 : ℝ) + 1 / 500) * c₀⁻¹ * |WMinus hρ opt θ y| ≤
        (1 / (40 * c₀)) * |WMinus hρ opt θ y| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    linarith only [htri1, htri2, hT1, hT2, hqO_term, hmul_w, hmul_c]
  have hsq : kktRemainder hρ opt θ y ^ 2 ≤ 2 * ((1 / (40 * c₀)) * |WMinus hρ opt θ y|) ^ 2 + 2 := by
    calc kktRemainder hρ opt θ y ^ 2 = |kktRemainder hρ opt θ y| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 / (40 * c₀)) * |WMinus hρ opt θ y| + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hR_abs 2
      _ ≤ 2 * ((1 / (40 * c₀)) * |WMinus hρ opt θ y|) ^ 2 + 2 := by
          nlinarith [sq_nonneg ((1 / (40 * c₀)) * |WMinus hρ opt θ y| - 1)]
  rw [mul_pow, sq_abs] at hsq
  have h240 : 2 * (1 / (40 * c₀)) ^ 2 ≤ (1 / (20 * c₀)) ^ 2 := by
    have : (1 / (20 * c₀)) ^ 2 = 4 * (1 / (40 * c₀)) ^ 2 := by field_simp [hc₀_pos.ne']; ring
    linarith only [this, sq_nonneg (1 / (40 * c₀))]
  have hmul := mul_le_mul_of_nonneg_right h240 (sq_nonneg (WMinus hρ opt θ y))
  linarith only [hsq, hmul]

/-- Pointwise boundary bound for `kktRemainder` in `S_bdy`. -/
private lemma kktRemainder_bdy_pt_sq_le (hρ : DigammaInfDivInput) {lam₀ A θ K_g : ℝ}
    (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4) (hB9 : (10 : ℝ) ^ 9 ≤ A + lam₀)
    (hKg_pos : 0 < K_g) (opt : ShamaiOptimizer lam₀ A) {y : ℕ}
    (hy_le : (y : ℝ) ≤ 4 * (A + lam₀))
    (hnot_bulk : ¬ ((1 / 100 : ℝ) * (A + lam₀) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (94 / 100 : ℝ) * (A + lam₀)))
    (hg_y : |opt.logRatio y| ≤ K_g * (1 + (y : ℝ)) ^ 2)
    (hqDiff_y : |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ (A + lam₀)) - ∫ u, poissonPmf u y ∂opt.rescaledInput| ≤ 260 * (A + lam₀)) :
    kktRemainder hρ opt θ y ^ 2 ≤ 4000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * (A + lam₀) ^ (4 : ℕ) := by
  set B := A + lam₀
  have hB_pos : 0 < B := by positivity
  have hθ_pos : 0 < θ := by linarith
  have hχ_le2 : matchedOutputWeight θ B y ≤ 2 := by
    by_cases h1 : (y : ℝ) < (1 / 100 : ℝ) * B
    · unfold matchedOutputWeight; rw [if_pos h1]; norm_num
    · have hy_ge : (94 / 100 : ℝ) * B < (y : ℝ) := by
        by_contra hle; push_neg at hle; exact hnot_bulk ⟨not_lt.mp h1, hle⟩
      have hratio := (gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB9 (not_lt.mp h1) hy_le).2.2.2
      have hH_le : gammaWeightH θ ((y : ℝ) / B) ≤ 0 :=
        gammaWeightH_le_zero_of_ge_78 hθ_pos hθ2 (by rw [le_div_iff₀ hB_pos]; linarith)
      have hchi_le1 : canonGammaInput θ B (y : ℝ) ≤ 1 := by
        rw [canonGammaInput_eq_exp_H hθ_pos hB_pos (by linarith)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hH_le)
      linarith only [hratio, hchi_le1]
  have hw_le : centralBinomWeight y ≤ 5 * B := by linarith [centralBinomWeight_le_succ y]
  have hg : opt.logRatio y ^ 2 ≤ K_g ^ 2 * (5 * B) ^ 4 := by
    have h1 : |opt.logRatio y| ≤ K_g * (5 * B) ^ 2 :=
      hg_y.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hKg_pos.le)
    calc opt.logRatio y ^ 2 = |opt.logRatio y| ^ 2 := (sq_abs _).symm
      _ ≤ (K_g * (5 * B) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = K_g ^ 2 * (5 * B) ^ 4 := by ring
  have hW_sq : WMinus hρ opt θ y ^ 2 ≤ 2 * (5 * B) * (260 * B) ^ 2 := by
    unfold WMinus
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (matchedOutputWeight_pos hθ1 hθ2 hB9 y).le (centralBinomWeight_pos y).le)]
    have hd : (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2 ≤ (260 * B) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqDiff_y 2
    exact mul_le_mul (mul_le_mul hχ_le2 hw_le (centralBinomWeight_pos y).le (by norm_num)) hd (sq_nonneg _) (by positivity)
  have hR_split : kktRemainder hρ opt θ y ^ 2 ≤ 2 * (matchedOutputWeight θ B y / centralBinomWeight y * opt.logRatio y ^ 2) +
      2 * (c₀⁻¹ ^ 2 * WMinus hρ opt θ y ^ 2) := by
    have h1 : kktRemainder hρ opt θ y ^ 2 ≤
        2 * (Real.sqrt (matchedOutputWeight θ B y / centralBinomWeight y) * opt.logRatio y) ^ 2 +
        2 * (c₀⁻¹ * WMinus hρ opt θ y) ^ 2 := by
      dsimp [kktRemainder]
      nlinarith [sq_nonneg (Real.sqrt (matchedOutputWeight θ B y / centralBinomWeight y) * opt.logRatio y - c₀⁻¹ * WMinus hρ opt θ y)]
    rw [mul_pow, Real.sq_sqrt (div_nonneg (matchedOutputWeight_pos hθ1 hθ2 hB9 y).le (centralBinomWeight_pos y).le), mul_pow] at h1
    exact h1
  have ht1 : matchedOutputWeight θ B y / centralBinomWeight y * opt.logRatio y ^ 2 ≤ 2 * (K_g ^ 2 * (5 * B) ^ 4) :=
    mul_le_mul ((div_le_self (matchedOutputWeight_pos hθ1 hθ2 hB9 y).le (centralBinomWeight_ge_one y)).trans hχ_le2) hg (sq_nonneg _) (by norm_num)
  have ht2 : 2 * (c₀⁻¹ ^ 2 * (2 * (5 * B) * (260 * B) ^ 2)) ≤ 4000 * c₀⁻¹ ^ 2 * B ^ (4 : ℕ) := by
    have hB34 : 1352000 * B ^ (3 : ℕ) ≤ 4000 * B ^ (4 : ℕ) := by
      have h1 : (1352000 : ℝ) ≤ 4000 * B := by linarith
      calc 1352000 * B ^ (3 : ℕ) ≤ (4000 * B) * B ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 4000 * B ^ (4 : ℕ) := by ring
    have hmul := mul_le_mul_of_nonneg_left hB34 (sq_nonneg c₀⁻¹)
    linarith only [hmul, show 2 * (c₀⁻¹ ^ 2 * (2 * (5 * B) * (260 * B) ^ 2)) = c₀⁻¹ ^ 2 * (1352000 * B ^ (3 : ℕ)) by ring]
  have ht1' : 2 * (2 * (K_g ^ 2 * (5 * B) ^ 4)) = 2500 * K_g ^ 2 * B ^ (4 : ℕ) := by ring
  have hB4_nn : 0 ≤ K_g ^ 2 * B ^ (4 : ℕ) := by positivity
  have hW_mul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_sq (sq_nonneg c₀⁻¹)) (by norm_num : (0 : ℝ) ≤ 2)
  linarith only [hR_split, ht1, ht1', ht2, hW_mul, hB4_nn,
    show 4000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (4 : ℕ) = 4000 * K_g ^ 2 * B ^ (4 : ℕ) + 4000 * c₀⁻¹ ^ 2 * B ^ (4 : ℕ) by ring]

set_option maxHeartbeats 800000 in
/-- **Block 1 (Four-Region Remainder Norm Bound):**
    `Summable (R^2)` and `‖R‖_{ℓ²} ≤ (1 / (20 c₀)) ‖W_-‖_{ℓ²} + M_R B^{5/2}`. -/
theorem kkt_remainder_norm_le (hρ : DigammaInfDivInput) {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ (B₀ M_R : ℝ), (10 : ℝ) ^ 9 ≤ B₀ ∧ 0 < M_R ∧
      ∀ {A θ : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
        (opt : ShamaiOptimizer lam₀ A),
        let B := A + lam₀
        let R := kktRemainder hρ opt θ
        let W_m := Real.sqrt (∑' y : ℕ, WMinus hρ opt θ y ^ 2)
        let R_norm := Real.sqrt (∑' y : ℕ, R y ^ 2)
        Summable (fun y : ℕ => R y ^ 2) ∧
        R_norm ≤ (1 / (20 * c₀)) * W_m + M_R * B ^ (5 / 2 : ℝ) := by
  obtain ⟨B_bulk, _, _, C₃, _, _, _, hC₃_pos, hbulk⟩ := lemma2_part3_full hρ hlam
  obtain ⟨K_g, hKg_pos, hKg_bd⟩ := rescaledLogRatio_quad_bound hlam
  obtain ⟨C_out, hCout_pos, hqOut_bd⟩ := qOut_bulk_le_exp hρ hlam
  have hc₀_pos : 0 < c₀ := by unfold c₀; positivity
  have hc₀_gt : (1 / 3 : ℝ) < c₀ := by
    unfold c₀
    rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
    have he := Real.exp_one_lt_d9
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  set B₀ : ℝ := max (max ((10 : ℝ) ^ 9) (1000 * lam₀ + 1000))
    (max B_bulk ((200 * C₃ + 1) ^ 12 + (10000 * (C_out + 1)) ^ 2))
  set M_R : ℝ := 1000 * (K_g + 1) * (1 + c₀⁻¹)
  refine ⟨B₀, M_R, (le_max_left _ _).trans (le_max_left _ _), by positivity, ?_⟩
  intro A θ hA hB hθ1 hθ2 opt B R W_m R_norm
  have hB9 : (10 : ℝ) ^ 9 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hBlam : 1000 * lam₀ + 1000 ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans hB
  have hBbulk : B_bulk ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hBC3 : (200 * C₃ + 1) ^ 12 ≤ B := by
    have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
    linarith [sq_nonneg (10000 * (C_out + 1))]
  have hB_pos : 0 < B := by positivity
  have hA_pos : 0 < A := by linarith
  have hθ_pos : 0 < θ := by linarith
  have hbulk_opt := hbulk hA hBbulk opt
  have hWm_sum := (WMinus_norm_sq_le hρ hlam hA_pos hθ1 hθ2 hB9 opt).1
  have hδ_le : C₃ * B ^ (-(1 / 12 : ℝ)) ≤ 1 / 200 := by
    have h1 : 200 * C₃ + 1 ≤ B ^ (1 / 12 : ℝ) := by
      have ha := Real.rpow_le_rpow (by positivity) hBC3 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
      rw [← Real.rpow_natCast (200 * C₃ + 1) 12, ← Real.rpow_mul (by positivity)] at ha
      norm_num at ha; exact ha
    rw [Real.rpow_neg hB_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hB_pos _)]
    linarith
  set N4 : ℕ := Nat.floor (4 * B) + 1
  have hterm_g_hi : ∀ y : ℕ, N4 ≤ y →
      matchedOutputWeight θ B y / centralBinomWeight y * opt.logRatio y ^ 2 ≤
        K_g ^ 2 * Real.exp (-(y : ℝ) / 8) := by
    intro y hyN
    have hy4 : 4 * B < (y : ℝ) := lt_of_lt_of_le (by push_cast [N4]; exact Nat.lt_floor_add_one (4 * B)) (Nat.cast_le.mpr hyN)
    have hmatched : matchedOutputWeight θ B y = Real.exp (-(y : ℝ) / 4) := by
      unfold matchedOutputWeight; rw [if_neg (by linarith), if_neg (not_le.mpr hy4)]
    have hg : |opt.logRatio y| ≤ K_g * (1 + (y : ℝ)) ^ 2 := hKg_bd hA opt y
    have hpoly : (1 + (y : ℝ)) ^ 4 ≤ Real.exp ((y : ℝ) / 8) := by
      have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (y : ℝ) / 8 by linarith) 6
      have hterm5 : ((y : ℝ) / 8) ^ 5 / ((5 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 6, ((y : ℝ) / 8) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ => ((y : ℝ) / 8) ^ i / (i.factorial : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by norm_num))
      have hle5 : ((y : ℝ) / 8) ^ 5 / 120 ≤ Real.exp ((y : ℝ) / 8) := by
        simpa [Nat.factorial] using hterm5.trans hs
      have h4 : (1 + (y : ℝ)) ^ 4 ≤ 16 * (y : ℝ) ^ 4 := by
        calc (1 + (y : ℝ)) ^ 4 ≤ (2 * (y : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = 16 * (y : ℝ) ^ 4 := by ring
      have h5 : 16 * (y : ℝ) ^ 4 ≤ ((y : ℝ) / 8) ^ 5 / 120 := by
        have h8 : (16 : ℝ) ≤ (y : ℝ) / (8 ^ 5 * 120) := by rw [le_div_iff₀ (by norm_num)]; linarith
        have hEq : ((y : ℝ) / 8) ^ 5 / 120 = ((y : ℝ) / (8 ^ 5 * 120)) * (y : ℝ) ^ 4 := by ring
        rw [hEq]; exact mul_le_mul_of_nonneg_right h8 (by positivity)
      exact (h4.trans h5).trans hle5
    rw [hmatched]
    calc Real.exp (-(y : ℝ) / 4) / centralBinomWeight y * opt.logRatio y ^ 2
        ≤ Real.exp (-(y : ℝ) / 4) * (K_g * (1 + (y : ℝ)) ^ 2) ^ 2 := by
          refine mul_le_mul (div_le_self (Real.exp_pos _).le (centralBinomWeight_ge_one y)) ?_ (sq_nonneg _) (Real.exp_pos _).le
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
      _ = K_g ^ 2 * (Real.exp (-(y : ℝ) / 4) * (1 + (y : ℝ)) ^ 4) := by ring
      _ ≤ K_g ^ 2 * (Real.exp (-(y : ℝ) / 4) * Real.exp ((y : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le) (sq_nonneg _)
      _ = K_g ^ 2 * Real.exp (-(y : ℝ) / 8) := by rw [← Real.exp_add]; congr 2; ring
  have hgeom8 : Summable (fun y : ℕ => Real.exp (-(y : ℝ) / 8)) := by
    have h1 : (fun y : ℕ => Real.exp (-(y : ℝ) / 8)) = (fun y : ℕ => (Real.exp (-(1 / 8 : ℝ))) ^ y) := by
      ext y; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]; exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hR_summ : Summable (fun y : ℕ => R y ^ 2) := by
    rw [← summable_nat_add_iff N4]
    have hdom : ∀ n : ℕ, R (n + N4) ^ 2 ≤
        2 * (K_g ^ 2 * Real.exp (-((n + N4 : ℕ) : ℝ) / 8)) + 2 * (c₀⁻¹ ^ 2 * WMinus hρ opt θ (n + N4) ^ 2) := by
      intro n
      have h1 : R (n + N4) ^ 2 ≤
          2 * (Real.sqrt (matchedOutputWeight θ B (n + N4) / centralBinomWeight (n + N4)) * opt.logRatio (n + N4)) ^ 2 +
          2 * (c₀⁻¹ * WMinus hρ opt θ (n + N4)) ^ 2 := by
        dsimp [R, kktRemainder]
        nlinarith [sq_nonneg (Real.sqrt (matchedOutputWeight θ B (n + N4) / centralBinomWeight (n + N4)) * opt.logRatio (n + N4) - c₀⁻¹ * WMinus hρ opt θ (n + N4))]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (matchedOutputWeight_pos hθ1 hθ2 hB9 _).le (centralBinomWeight_pos _).le), mul_pow] at h1
      linarith [hterm_g_hi (n + N4) (Nat.le_add_left N4 n)]
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hdom
      (((hgeom8.comp_injective (add_left_injective N4)).mul_left (K_g ^ 2)).mul_left 2 |>.add
        (((summable_nat_add_iff N4).mpr hWm_sum).mul_left (c₀⁻¹ ^ 2) |>.mul_left 2))
  refine ⟨hR_summ, ?_⟩
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  have hμ1 : rhoBulk hρ lam₀ B (Iio 0) = 0 := rhoBulk_Iio_zero hρ hlam
  have hμ2 : opt.rescaledInput (Iio 0) = 0 := rescaledInput_Iio_zero hlam opt
  have hnn1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ1
  have hnn2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ2
  have hM_tot : (rhoBulk hρ lam₀ B univ).toReal + (opt.rescaledInput univ).toReal ≤ 260 * B := by
    have h1 := rhoBulk_univ_le hρ hlam (show 1 ≤ B by linarith)
    have h2 := rescaledInput_univ_le hlam hA_pos (show 1 ≤ B by linarith) opt
    have hrt : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
    linarith only [h1, h2, hrt, hB_pos]
  have hqDiff_le : ∀ y : ℕ, |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput| ≤ 260 * B := by
    intro y
    have h1 : |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)| ≤ (rhoBulk hρ lam₀ B univ).toReal := by
      calc |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)|
          ≤ ∫ u, |poissonPmf u y| ∂(rhoBulk hρ lam₀ B) := abs_integral_le_integral_abs
        _ ≤ ∫ _u, (1 : ℝ) ∂(rhoBulk hρ lam₀ B) := by
            refine integral_mono_ae ?_ (integrable_const _) (hnn1.mono fun u hu => ?_)
            · exact Integrable.of_bound ((measurable_poissonPmf y).norm.aestronglyMeasurable) 1
                (hnn1.mono fun u hu => by simp only [Real.norm_eq_abs, abs_of_nonneg (poissonPmf_nonneg hu y)]; exact poissonPmf_le_one hu y)
            · dsimp only; rw [abs_of_nonneg (poissonPmf_nonneg hu y)]; exact poissonPmf_le_one hu y
        _ = (rhoBulk hρ lam₀ B univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
    have h2 : |∫ u, poissonPmf u y ∂opt.rescaledInput| ≤ (opt.rescaledInput univ).toReal := by
      calc |∫ u, poissonPmf u y ∂opt.rescaledInput|
          ≤ ∫ u, |poissonPmf u y| ∂opt.rescaledInput := abs_integral_le_integral_abs
        _ ≤ ∫ _u, (1 : ℝ) ∂opt.rescaledInput := by
            refine integral_mono_ae ?_ (integrable_const _) (hnn2.mono fun u hu => ?_)
            · exact Integrable.of_bound ((measurable_poissonPmf y).norm.aestronglyMeasurable) 1
                (hnn2.mono fun u hu => by simp only [Real.norm_eq_abs, abs_of_nonneg (poissonPmf_nonneg hu y)]; exact poissonPmf_le_one hu y)
            · dsimp only; rw [abs_of_nonneg (poissonPmf_nonneg hu y)]; exact poissonPmf_le_one hu y
        _ = (opt.rescaledInput univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
    have htri := abs_sub (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)) (∫ u, poissonPmf u y ∂opt.rescaledInput)
    linarith
  have hR_sq_le : (∑' y : ℕ, R y ^ 2) ≤
      (1 / (20 * c₀)) ^ 2 * (∑' y : ℕ, WMinus hρ opt θ y ^ 2) + (M_R * B ^ (5 / 2 : ℝ)) ^ 2 := by
    rw [← hR_summ.sum_add_tsum_nat_add N4]
    have hreg4 : (∑' n : ℕ, R (n + N4) ^ 2) ≤
        20 * K_g ^ 2 + 2 * c₀⁻¹ ^ 2 * (∑' n : ℕ, WMinus hρ opt θ (n + N4) ^ 2) := by
      have hdom : ∀ n : ℕ, R (n + N4) ^ 2 ≤
          2 * (K_g ^ 2 * Real.exp (-((n + N4 : ℕ) : ℝ) / 8)) + 2 * (c₀⁻¹ ^ 2 * WMinus hρ opt θ (n + N4) ^ 2) := by
        intro n
        have h1 : R (n + N4) ^ 2 ≤
            2 * (Real.sqrt (matchedOutputWeight θ B (n + N4) / centralBinomWeight (n + N4)) * opt.logRatio (n + N4)) ^ 2 +
            2 * (c₀⁻¹ * WMinus hρ opt θ (n + N4)) ^ 2 := by
          dsimp [R, kktRemainder]
          nlinarith [sq_nonneg (Real.sqrt (matchedOutputWeight θ B (n + N4) / centralBinomWeight (n + N4)) * opt.logRatio (n + N4) - c₀⁻¹ * WMinus hρ opt θ (n + N4))]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (matchedOutputWeight_pos hθ1 hθ2 hB9 _).le (centralBinomWeight_pos _).le), mul_pow] at h1
        linarith [hterm_g_hi (n + N4) (Nat.le_add_left N4 n)]
      have hs1 : Summable (fun n : ℕ => 2 * (K_g ^ 2 * Real.exp (-((n + N4 : ℕ) : ℝ) / 8))) :=
        ((hgeom8.comp_injective (add_left_injective N4)).mul_left (K_g ^ 2)).mul_left 2
      have hs2 : Summable (fun n : ℕ => 2 * (c₀⁻¹ ^ 2 * WMinus hρ opt θ (n + N4) ^ 2)) :=
        (((summable_nat_add_iff N4).mpr hWm_sum).mul_left (c₀⁻¹ ^ 2)).mul_left 2
      have hle := Summable.tsum_le_tsum hdom ((summable_nat_add_iff N4).mpr hR_summ) (hs1.add hs2)
      rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left] at hle
      have hg8_le : (∑' n : ℕ, Real.exp (-((n + N4 : ℕ) : ℝ) / 8)) ≤ 10 := by
        have h1 : (∑' n : ℕ, Real.exp (-((n + N4 : ℕ) : ℝ) / 8)) ≤ ∑' y : ℕ, Real.exp (-(y : ℝ) / 8) :=
          Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N4]))
            (hgeom8.comp_injective (add_left_injective N4)) hgeom8
        have hEq : (fun y : ℕ => Real.exp (-(y : ℝ) / 8)) = (fun y : ℕ => (Real.exp (-(1 / 8 : ℝ))) ^ y) := by
          ext y; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hEq, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))] at h1
        have hlt : Real.exp (-(1 / 8 : ℝ)) ≤ 9 / 10 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have := Real.add_one_le_exp (1 / 8 : ℝ); linarith
        have hinv : (1 - Real.exp (-(1 / 8 : ℝ)))⁻¹ ≤ 10 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          have h10 : (10 : ℝ)⁻¹ = 1 / 10 := by norm_num
          linarith only [hlt, h10]
        linarith only [h1, hinv]
      have hmul := mul_le_mul_of_nonneg_left hg8_le (show 0 ≤ 2 * K_g ^ 2 by positivity)
      linarith only [hle, hmul]
    have hWm_tail : (∑' n : ℕ, WMinus hρ opt θ (n + N4) ^ 2) ≤ 3 * (260 * B) ^ 2 := by
      have hae_leB1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u ∧ u ≤ B := by
        have hIcc : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), u ∈ Icc lam₀ B := by
          rw [rhoBulk, ae_restrict_iff' measurableSet_Icc]; exact Filter.Eventually.of_forall fun _ hu => hu
        exact hIcc.mono fun u hu => ⟨le_trans hlam hu.1, hu.2⟩
      have hae_leB2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u ∧ u ≤ B := by
        rw [ae_iff]
        have hmeas_set : MeasurableSet {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} := (measurableSet_Icc (a := (0 : ℝ)) (b := B)).compl
        unfold ShamaiOptimizer.rescaledInput
        have haux : ∀ s : Finset (Fin opt.k),
            (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀))
              {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
              Measure.dirac_apply' _ hmeas_set]
            have hmem : ¬ (opt.pts a + lam₀ ∈ {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)}) := by
              simp only [Set.mem_setOf_eq, not_not]
              exact ⟨add_nonneg (opt.pts_mem a).1 hlam, by dsimp [B]; linarith [(opt.pts_mem a).2]⟩
            rw [Set.indicator_of_notMem hmem, mul_zero]
        exact haux Finset.univ
      have hhi : ∀ n : ℕ, WMinus hρ opt θ (n + N4) ^ 2 ≤ (260 * B) ^ 2 * Real.exp (-((n + N4 : ℕ) : ℝ) / 2) := by
        intro n
        set y := n + N4
        have hy4 : 4 * B < (y : ℝ) := lt_of_lt_of_le (by push_cast [N4]; exact Nat.lt_floor_add_one (4 * B)) (Nat.cast_le.mpr (Nat.le_add_left N4 n))
        have hmatched : matchedOutputWeight θ B y = Real.exp (-(y : ℝ) / 4) := by
          unfold matchedOutputWeight; rw [if_neg (by linarith), if_neg (not_le.mpr hy4)]
        have hw_le : matchedOutputWeight θ B y * centralBinomWeight y ≤ Real.exp ((y : ℝ) / 6) := by
          rw [hmatched]
          have hw : centralBinomWeight y ≤ 2 * (y : ℝ) := by linarith [centralBinomWeight_le_succ y]
          have h2y : 2 * (y : ℝ) ≤ Real.exp ((y : ℝ) / 4) := by
            have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (y : ℝ) / 4 by linarith) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h1; nlinarith
          calc Real.exp (-(y : ℝ) / 4) * centralBinomWeight y
              ≤ Real.exp (-(y : ℝ) / 4) * Real.exp ((y : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left (hw.trans h2y) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
            _ ≤ Real.exp ((y : ℝ) / 6) := Real.one_le_exp (by linarith)
        have hint_hi : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u ∧ u ≤ B) →
            |∫ u, poissonPmf u y ∂μ| ≤ (μ univ).toReal * Real.exp (-(y : ℝ) / 3) := by
          intro μ _ hae
          calc |∫ u, poissonPmf u y ∂μ| ≤ ∫ u, |poissonPmf u y| ∂μ := abs_integral_le_integral_abs
            _ ≤ ∫ _u, Real.exp (-(y : ℝ) / 3) ∂μ := by
                refine integral_mono_ae ?_ (integrable_const _) (hae.mono fun u hu => ?_)
                · exact Integrable.of_bound ((measurable_poissonPmf y).norm.aestronglyMeasurable) 1
                    (hae.mono fun u hu => by simp only [Real.norm_eq_abs, abs_of_nonneg (poissonPmf_nonneg hu.1 y)]; exact poissonPmf_le_one hu.1 y)
                · dsimp only; rw [abs_of_nonneg (poissonPmf_nonneg hu.1 y)]; exact poissonPmf_hi_tail_le hB_pos hu.1 hu.2 hy4
            _ = (μ univ).toReal * Real.exp (-(y : ℝ) / 3) := by rw [integral_const, Measure.real_def, smul_eq_mul]
        have hdiff : |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput| ≤
            260 * B * Real.exp (-(y : ℝ) / 3) := by
          have h1 := hint_hi (rhoBulk hρ lam₀ B) hae_leB1
          have h2 := hint_hi opt.rescaledInput hae_leB2
          have htri := abs_sub (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)) (∫ u, poissonPmf u y ∂opt.rescaledInput)
          nlinarith [Real.exp_pos (-(y : ℝ) / 3)]
        unfold WMinus
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (matchedOutputWeight_pos hθ1 hθ2 hB9 y).le (centralBinomWeight_pos y).le)]
        have hsq : (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2 ≤
            (260 * B * Real.exp (-(y : ℝ) / 3)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        calc matchedOutputWeight θ B y * centralBinomWeight y *
                (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2
            ≤ Real.exp ((y : ℝ) / 6) * (260 * B * Real.exp (-(y : ℝ) / 3)) ^ 2 :=
              mul_le_mul hw_le hsq (sq_nonneg _) (Real.exp_pos _).le
          _ = (260 * B) ^ 2 * Real.exp (-(y : ℝ) / 2) := by
              rw [mul_pow, ← Real.exp_nat_mul]; push_cast
              calc Real.exp ((y : ℝ) / 6) * ((260 * B) ^ 2 * Real.exp (2 * (-(y : ℝ) / 3)))
                  = (260 * B) ^ 2 * (Real.exp ((y : ℝ) / 6) * Real.exp (2 * (-(y : ℝ) / 3))) := by ring
                _ = (260 * B) ^ 2 * Real.exp ((y : ℝ) / 6 + 2 * (-(y : ℝ) / 3)) := by rw [← Real.exp_add]
                _ = (260 * B) ^ 2 * Real.exp (-(y : ℝ) / 2) := by congr 2; ring
      have hgeom2 : Summable (fun y : ℕ => Real.exp (-(y : ℝ) / 2)) := by
        have h1 : (fun y : ℕ => Real.exp (-(y : ℝ) / 2)) = (fun y : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ y) := by
          ext y; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h1]; exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
      have h1 := Summable.tsum_le_tsum hhi ((summable_nat_add_iff N4).mpr hWm_sum)
        ((hgeom2.comp_injective (add_left_injective N4)).mul_left ((260 * B) ^ 2))
      rw [tsum_mul_left] at h1
      have h2 : (∑' n : ℕ, Real.exp (-((n + N4 : ℕ) : ℝ) / 2)) ≤ 3 := by
        have ha := Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N4]))
          (hgeom2.comp_injective (add_left_injective N4)) hgeom2
        have hEq : (fun y : ℕ => Real.exp (-(y : ℝ) / 2)) = (fun y : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ y) := by
          ext y; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hEq, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))] at ha
        have hlt : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have he := Real.exp_one_gt_d9
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hinv : (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ 3 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          have h3inv : (3 : ℝ)⁻¹ = 1 / 3 := by norm_num
          linarith only [hlt, h3inv]
        linarith only [ha, hinv]
      nlinarith [sq_nonneg (260 * B)]
    set S_bulk := (Finset.range N4).filter (fun (y : ℕ) => (1 / 100 : ℝ) * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ (94 / 100 : ℝ) * B)
    set S_bdy := (Finset.range N4).filter (fun (y : ℕ) => ¬ ((1 / 100 : ℝ) * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ (94 / 100 : ℝ) * B))
    have hsplit : ∑ y ∈ Finset.range N4, R y ^ 2 = ∑ y ∈ S_bulk, R y ^ 2 + ∑ y ∈ S_bdy, R y ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range N4) _ _).symm
    have hreg2 : ∑ y ∈ S_bulk, R y ^ 2 ≤
        (1 / (20 * c₀)) ^ 2 * (∑' y : ℕ, WMinus hρ opt θ y ^ 2) + 10 * B := by
      have hCout_B : (10000 * (C_out + 1)) ^ 2 ≤ B := by
        have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
        linarith [pow_nonneg (show 0 ≤ 200 * C₃ + 1 by positivity) 12]
      have hpt : ∀ y ∈ S_bulk, R y ^ 2 ≤ (1 / (20 * c₀)) ^ 2 * WMinus hρ opt θ y ^ 2 + 2 := by
        intro y hy
        have hy_b := (Finset.mem_filter.mp hy).2
        have hclose : |opt.rescaledQ y / digammaWeight y - 1| ≤ 1 / 200 :=
          (hbulk_opt.2.2 y hy_b.1 hy_b.2).1.trans hδ_le
        have hqO_ub : qOut hρ lam₀ B y ≤ C_out * Real.exp (-B / 2400) :=
          hqOut_bd (max_le hB9 hBlam) hy_b.1 hy_b.2
        exact kktRemainder_bulk_pt_sq_le hρ hlam hA_pos hθ1 hθ2 hB9 hCout_pos hCout_B opt
          hy_b.1 hy_b.2 hclose hqO_ub
      have hcard : (S_bulk.card : ℝ) ≤ 5 * B := by
        have hc : S_bulk.card ≤ N4 := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
        have hN4 : (N4 : ℝ) ≤ 4 * B + 1 := by push_cast [N4]; linarith [Nat.floor_le (show 0 ≤ 4 * B by positivity)]
        exact (Nat.cast_le.mpr hc).trans (by linarith)
      calc ∑ y ∈ S_bulk, R y ^ 2
          ≤ ∑ y ∈ S_bulk, ((1 / (20 * c₀)) ^ 2 * WMinus hρ opt θ y ^ 2 + 2) := Finset.sum_le_sum hpt
        _ = (1 / (20 * c₀)) ^ 2 * (∑ y ∈ S_bulk, WMinus hρ opt θ y ^ 2) + (S_bulk.card : ℝ) * 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / (20 * c₀)) ^ 2 * (∑' y : ℕ, WMinus hρ opt θ y ^ 2) + 10 * B := by
            have hle := hWm_sum.sum_le_tsum S_bulk (fun _ _ => sq_nonneg _)
            have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg (1 / (20 * c₀)))
            linarith only [hmul, hcard]
    have hreg13 : ∑ y ∈ S_bdy, R y ^ 2 ≤ 20000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (5 : ℕ) := by
      have hpt : ∀ y ∈ S_bdy, R y ^ 2 ≤ 4000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (4 : ℕ) := by
        intro y hy
        have hy_le : (y : ℝ) ≤ 4 * B :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hy).1))).trans
            (Nat.floor_le (by positivity))
        have hnot_bulk : ¬ ((1 / 100 : ℝ) * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ (94 / 100 : ℝ) * B) :=
          (Finset.mem_filter.mp hy).2
        exact kktRemainder_bdy_pt_sq_le hρ hθ1 hθ2 hB9 hKg_pos opt hy_le hnot_bulk (hKg_bd hA opt y) (hqDiff_le y)
      have hcard : (S_bdy.card : ℝ) ≤ 5 * B := by
        have hc : S_bdy.card ≤ N4 := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
        have hN4 : (N4 : ℝ) ≤ 4 * B + 1 := by push_cast [N4]; linarith [Nat.floor_le (show 0 ≤ 4 * B by positivity)]
        exact (Nat.cast_le.mpr hc).trans (by linarith)
      calc ∑ y ∈ S_bdy, R y ^ 2
          ≤ ∑ _y ∈ S_bdy, 4000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (4 : ℕ) := Finset.sum_le_sum hpt
        _ = (S_bdy.card : ℝ) * (4000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (4 : ℕ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * B) * (4000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (4 : ℕ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 20000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (5 : ℕ) := by ring
    have hMR_sq : (M_R * B ^ (5 / 2 : ℝ)) ^ 2 = M_R ^ 2 * B ^ (5 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (B ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hB_pos.le]
      norm_num
    have htail_comb : 20 * K_g ^ 2 + 2 * c₀⁻¹ ^ 2 * (3 * (260 * B) ^ 2) + 10 * B +
        20000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (5 : ℕ) ≤ M_R ^ 2 * B ^ (5 : ℕ) := by
      have hB5 : (1 : ℝ) ≤ B ^ (5 : ℕ) := one_le_pow₀ (by linarith)
      have hB25 : B ^ (2 : ℕ) ≤ B ^ (5 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hB15 : B ≤ B ^ (5 : ℕ) := by
        have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ B) (by norm_num : 1 ≤ 5); simpa using this
      have hMR_lb : 500000 * (K_g ^ 2 + c₀⁻¹ ^ 2 + 1) ≤ M_R ^ 2 := by
        dsimp [M_R]
        have hc_nn : 0 ≤ c₀⁻¹ := inv_nonneg.mpr hc₀_pos.le
        have h1 : K_g ^ 2 + 1 ≤ (K_g + 1) ^ 2 := by nlinarith only [hKg_pos]
        have h2 : c₀⁻¹ ^ 2 + 1 ≤ (1 + c₀⁻¹) ^ 2 := by nlinarith only [hc_nn]
        have h3 : 1 ≤ (K_g + 1) ^ 2 := by nlinarith only [hKg_pos]
        have h4 : 1 ≤ (1 + c₀⁻¹) ^ 2 := by nlinarith only [hc_nn]
        have hprod : K_g ^ 2 + c₀⁻¹ ^ 2 + 1 ≤ (K_g + 1) ^ 2 * (1 + c₀⁻¹) ^ 2 := by
          nlinarith only [h1, h2, h3, h4, sq_nonneg K_g, sq_nonneg c₀⁻¹]
        have hsq_eq : (1000 * (K_g + 1) * (1 + c₀⁻¹)) ^ 2 = 1000000 * ((K_g + 1) ^ 2 * (1 + c₀⁻¹) ^ 2) := by ring
        rw [hsq_eq]
        have hnn : 0 ≤ K_g ^ 2 + c₀⁻¹ ^ 2 + 1 := by positivity
        linarith only [hprod, hnn]
      have hsum_terms : 20 * K_g ^ 2 + 2 * c₀⁻¹ ^ 2 * (3 * (260 * B) ^ 2) + 10 * B +
          20000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (5 : ℕ) ≤ 500000 * (K_g ^ 2 + c₀⁻¹ ^ 2 + 1) * B ^ (5 : ℕ) := by
        have h1 : 20 * K_g ^ 2 ≤ 20 * K_g ^ 2 * B ^ (5 : ℕ) := le_mul_of_one_le_right (by positivity) hB5
        have h2 : 2 * c₀⁻¹ ^ 2 * (3 * (260 * B) ^ 2) ≤ 405600 * c₀⁻¹ ^ 2 * B ^ (5 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hB25 (show 0 ≤ 405600 * c₀⁻¹ ^ 2 by positivity)
          linarith only [this, show 2 * c₀⁻¹ ^ 2 * (3 * (260 * B) ^ 2) = 405600 * c₀⁻¹ ^ 2 * B ^ (2 : ℕ) by ring]
        have h3 : 10 * B ≤ 10 * B ^ (5 : ℕ) := by linarith only [hB15]
        have h4 : 0 ≤ K_g ^ 2 * B ^ (5 : ℕ) := by positivity
        have h5 : 0 ≤ c₀⁻¹ ^ 2 * B ^ (5 : ℕ) := by positivity
        have h6 : 0 ≤ B ^ (5 : ℕ) := by positivity
        linarith only [h1, h2, h3, h4, h5, h6,
          show 20000 * (K_g ^ 2 + c₀⁻¹ ^ 2) * B ^ (5 : ℕ) = 20000 * K_g ^ 2 * B ^ (5 : ℕ) + 20000 * c₀⁻¹ ^ 2 * B ^ (5 : ℕ) by ring,
          show 500000 * (K_g ^ 2 + c₀⁻¹ ^ 2 + 1) * B ^ (5 : ℕ) = 500000 * K_g ^ 2 * B ^ (5 : ℕ) + 500000 * c₀⁻¹ ^ 2 * B ^ (5 : ℕ) + 500000 * B ^ (5 : ℕ) by ring]
      exact hsum_terms.trans (mul_le_mul_of_nonneg_right hMR_lb (by positivity))
    have hWm_mul := mul_le_mul_of_nonneg_left hWm_tail (show 0 ≤ 2 * c₀⁻¹ ^ 2 by positivity)
    rw [hMR_sq]; linarith only [hsplit, hreg2, hreg13, hreg4, hWm_mul, htail_comb]
  have hWm_sq : W_m ^ 2 = ∑' y : ℕ, WMinus hρ opt θ y ^ 2 :=
    Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, mul_pow, hWm_sq]
  have hcross : 0 ≤ 2 * (1 / (20 * c₀) * W_m) * (M_R * B ^ (5 / 2 : ℝ)) := by positivity
  linarith only [hR_sq_le, hcross]

/-- **Combined KKT Energy & Remainder Bounds (eqs. (17)–(18)):** -/
theorem kkt_energy_and_remainder_bounds (hρ : DigammaInfDivInput) {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ (B₀ M_R C_0 : ℝ), (10 : ℝ) ^ 9 ≤ B₀ ∧ 0 < M_R ∧ 0 < C_0 ∧
      ∀ {A θ : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
        (opt : ShamaiOptimizer lam₀ A),
        let B := A + lam₀
        let R := kktRemainder hρ opt θ
        let W_m := Real.sqrt (∑' y : ℕ, WMinus hρ opt θ y ^ 2)
        let W_p := Real.sqrt (∑' y : ℕ, WPlus hρ opt θ y ^ 2)
        let R_norm := Real.sqrt (∑' y : ℕ, R y ^ 2)
        Summable (fun y : ℕ => R y ^ 2) ∧
        R_norm ≤ (1 / (20 * c₀)) * W_m + M_R * B ^ (5 / 2 : ℝ) ∧
        (∑' y : ℕ, WMinus hρ opt θ y * WPlus hρ opt θ y) ≤
          (1 / 10 : ℝ) * W_m ^ 2 + c₀ * R_norm * (W_p + W_m) + C_0 * B ^ (5 : ℕ) := by
  obtain ⟨B₀, M_R, hB₀, hMR, hrem⟩ := kkt_remainder_norm_le hρ hlam
  refine ⟨B₀, M_R, 260, hB₀, hMR, by norm_num, fun {A θ} hA hB hθ1 hθ2 opt => ?_⟩
  obtain ⟨hR_summ, hR_bd⟩ := hrem hA hB hθ1 hθ2 opt
  exact ⟨hR_summ, hR_bd, kkt_inner_upper_bound hρ hlam hA (hB₀.trans hB) hθ1 hθ2 opt hR_summ⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
