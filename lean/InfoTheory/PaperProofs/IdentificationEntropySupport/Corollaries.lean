import InfoTheory.PaperProofs.IdentificationEntropySupport.Theorem1
import InfoTheory.PaperProofs.IdentificationEntropySupport.Consequences

/-!
# Corollaries 1, 2, and 3: Capacity, Small-Exponent Reliability, and Parallel Products

This module proves **Corollary 1** (`cor:capacity`), **Corollary 2** (`cor:reliability`),
and **Corollary 3** (`cor:parallel`) from `main.tex`, instantiating `Theorem1.lean` and
`Consequences.lean` across both classical and quantum channels, and both unconstrained and
cost-constrained models.
-/

open scoped BigOperators ENNReal Matrix Topology ComplexOrder
open Filter MeasureTheory InfoTheory

namespace InfoTheory.PaperProofs.IdentificationEntropy

section AbstractLimitEngines

/-- Helper: `EReal` division by `2` equals multiplication by `(1/2 : ℝ)`. -/
private lemma ereal_div_two_eq (x : EReal) : x / (2 : EReal) = ((1 / 2 : ℝ) : EReal) * x := by
  cases x with
  | bot =>
    rw [div_eq_mul_inv]
    have h2 : ((2 : EReal)⁻¹) = ((1 / 2 : ℝ) : EReal) := by
      change ((2 : ℝ) : EReal)⁻¹ = ((1 / 2 : ℝ) : EReal)
      rw [← EReal.coe_inv]; norm_num
    rw [h2, mul_comm]
  | top =>
    rw [div_eq_mul_inv]
    have h2 : ((2 : EReal)⁻¹) = ((1 / 2 : ℝ) : EReal) := by
      change ((2 : ℝ) : EReal)⁻¹ = ((1 / 2 : ℝ) : EReal)
      rw [← EReal.coe_inv]; norm_num
    rw [h2, mul_comm]
  | coe r =>
    change ((r : EReal) / ((2 : ℝ) : EReal)) = ((1 / 2 : ℝ) : EReal) * (r : EReal)
    rw [← EReal.coe_div, ← EReal.coe_mul]
    congr 1; ring

/-- Helper: for `x, y : EReal` with `x ≥ 0` and `c > 0`, `x / (c : EReal) = ((1 / c : ℝ) : EReal) * x`. -/
private lemma ereal_div_coe_eq (x : EReal) {c : ℝ} (hc : 0 < c) :
    x / (c : EReal) = ((1 / c : ℝ) : EReal) * x := by
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  rw [← EReal.coe_inv, one_div]

private lemma ereal_coe_min (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

private lemma logENat_one : logENat 1 = 0 := by
  have h1 : (1 : ENat) = ((1 : ℕ) : ENat) := rfl
  rw [h1, logENat_coe, Nat.cast_one, Real.log_one, EReal.coe_zero]

private lemma tendsto_log_inv_ratio_of_ratio (u : ℕ → ℝ)
    (hu_pos : ∀ᶠ n in atTop, 0 < u n) (hu_zero : Tendsto u atTop (nhds 0))
    (hu_ratio : Tendsto (fun n => u (n + 1) / u n) atTop (nhds 1)) :
    Tendsto (fun n => Real.log (1 / u (n + 1)) / Real.log (1 / u n)) atTop (nhds 1) := by
  have hinv_inf : Tendsto (fun n => 1 / u n) atTop atTop := by
    have hinv : Tendsto (fun x : ℝ => x⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
    have hcomp := hinv.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_zero hu_pos)
    simpa [one_div, Function.comp_def] using hcomp
  have hlog_inf : Tendsto (fun n => Real.log (1 / u n)) atTop atTop := Real.tendsto_log_atTop.comp hinv_inf
  have hnum : Tendsto (fun n => Real.log (u (n + 1) / u n)) atTop (nhds 0) := by
    simpa [Real.log_one, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hu_ratio
  have hdiv : Tendsto (fun n => Real.log (u (n + 1) / u n) / Real.log (1 / u n)) atTop (nhds 0) := by
    have := hnum.mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_inf)
    simpa [div_eq_mul_inv] using this
  have h1 : Tendsto (fun n => 1 - Real.log (u (n + 1) / u n) / Real.log (1 / u n)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  refine h1.congr' ?_
  have hu_pos1 : ∀ᶠ n in atTop, 0 < u (n + 1) := (Filter.tendsto_add_atTop_nat 1).eventually hu_pos
  have hlog_pos : ∀ᶠ n in atTop, 0 < Real.log (1 / u n) := hlog_inf.eventually (eventually_gt_atTop 0)
  filter_upwards [hu_pos, hu_pos1, hlog_pos] with n h0 h1' hln
  rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div h1'.ne' h0.ne']
  have hlu_ne : Real.log (u n) ≠ 0 := by rw [one_div, Real.log_inv] at hln; linarith
  field_simp [hlu_ne]; ring

private lemma ereal_add_div_coe {a b : EReal} {c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    (a + b) / (c : EReal) = a / (c : EReal) + b / (c : EReal) := by
  have hpos : (0 : EReal) < ((1 / c : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)
  cases a with
  | bot => exact absurd ha (not_le_of_gt (EReal.bot_lt_coe 0))
  | top =>
    cases b with
    | bot => exact absurd hb (not_le_of_gt (EReal.bot_lt_coe 0))
    | top => rw [ereal_div_coe_eq _ hc, ereal_div_coe_eq _ hc, EReal.top_add_top, EReal.mul_top_of_pos hpos, EReal.top_add_top]
    | coe r => rw [ereal_div_coe_eq _ hc, ereal_div_coe_eq _ hc, ereal_div_coe_eq _ hc, EReal.top_add_coe, EReal.mul_top_of_pos hpos, ← EReal.coe_mul, EReal.top_add_coe]
  | coe r =>
    cases b with
    | bot => exact absurd hb (not_le_of_gt (EReal.bot_lt_coe 0))
    | top => rw [ereal_div_coe_eq _ hc, ereal_div_coe_eq _ hc, ereal_div_coe_eq _ hc, EReal.coe_add_top, EReal.mul_top_of_pos hpos, ← EReal.coe_mul, EReal.coe_add_top]
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add]
      congr 1; ring

private lemma ereal_div_le_div_of_le {a b : EReal} {c : ℝ} (hc : 0 < c) (h : a ≤ b) :
    a / (c : EReal) ≤ b / (c : EReal) := by
  rw [ereal_div_coe_eq a hc, ereal_div_coe_eq b hc]
  have hpos : (0 : EReal) < ((1 / c : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)
  cases a with
  | bot => rw [EReal.mul_bot_of_pos hpos]; exact bot_le
  | top =>
    cases b with
    | top => exact le_rfl
    | bot => exact absurd h (by simp)
    | coe r => exact absurd h (not_le_of_gt (EReal.coe_lt_top r))
  | coe r =>
    cases b with
    | bot => exact absurd h (not_le_of_gt (EReal.bot_lt_coe r))
    | top => rw [EReal.mul_top_of_pos hpos]; exact le_top
    | coe s =>
      rw [← EReal.coe_mul, ← EReal.coe_mul]
      exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp h) (by positivity))

/-- Helper: adding a real sequence tending to `0` does not change `liminf` or `limsup` in `EReal`. -/
lemma liminf_limsup_add_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot]
    (f : α → EReal) (r : α → ℝ) (hr : Tendsto r l (nhds 0)) :
    Filter.liminf (fun x => f x + (r x : EReal)) l = Filter.liminf f l ∧
    Filter.limsup (fun x => f x + (r x : EReal)) l = Filter.limsup f l := by
  have hadd_const : ∀ c : ℝ,
      Filter.liminf (fun x => f x + (c : EReal)) l = Filter.liminf f l + (c : EReal) ∧
      Filter.limsup (fun x => f x + (c : EReal)) l = Filter.limsup f l + (c : EReal) := by
    intro c
    let g : EReal ≃o EReal :=
      { toFun := fun y => y + (c : EReal)
        invFun := fun y => y + ((-c : ℝ) : EReal)
        left_inv := fun y => by
          cases y with
          | bot => simp
          | top => simp
          | coe a => dsimp only; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
        right_inv := fun y => by
          cases y with
          | bot => simp
          | top => simp
          | coe a => dsimp only; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
        map_rel_iff' := fun {a b} => by
          constructor
          · intro h
            cases a with
            | bot => exact bot_le
            | top =>
              cases b with
              | top => exact le_rfl
              | bot => exact absurd h (by simp)
              | coe s =>
                change (⊤ : EReal) + (c : EReal) ≤ (s : EReal) + (c : EReal) at h
                rw [EReal.top_add_coe, ← EReal.coe_add] at h
                exact absurd h (not_le_of_gt (EReal.coe_lt_top _))
            | coe a' =>
              cases b with
              | bot =>
                change (a' : EReal) + (c : EReal) ≤ ⊥ + (c : EReal) at h
                rw [EReal.bot_add, ← EReal.coe_add] at h
                exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
              | top => exact le_top
              | coe b' =>
                change (a' : EReal) + (c : EReal) ≤ (b' : EReal) + (c : EReal) at h
                rw [← EReal.coe_add, ← EReal.coe_add] at h
                exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp h])
          · intro h; exact add_le_add h le_rfl }
    exact ⟨(OrderIso.liminf_apply g).symm, (OrderIso.limsup_apply g).symm⟩
  have hsand : ∀ ε : ℝ, 0 < ε →
      Filter.liminf f l + ((-ε : ℝ) : EReal) ≤ Filter.liminf (fun x => f x + (r x : EReal)) l ∧
      Filter.liminf (fun x => f x + (r x : EReal)) l ≤ Filter.liminf f l + (ε : EReal) ∧
      Filter.limsup f l + ((-ε : ℝ) : EReal) ≤ Filter.limsup (fun x => f x + (r x : EReal)) l ∧
      Filter.limsup (fun x => f x + (r x : EReal)) l ≤ Filter.limsup f l + (ε : EReal) := by
    intro ε hε
    have hr_ev := hr.eventually (Icc_mem_nhds (by linarith : -ε < 0) (by linarith : (0 : ℝ) < ε))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← (hadd_const (-ε)).1]
      exact Filter.liminf_le_liminf (hr_ev.mono fun x hx => add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hx.1))
    · rw [← (hadd_const ε).1]
      exact Filter.liminf_le_liminf (hr_ev.mono fun x hx => add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hx.2))
    · rw [← (hadd_const (-ε)).2]
      exact Filter.limsup_le_limsup (hr_ev.mono fun x hx => add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hx.1))
    · rw [← (hadd_const ε).2]
      exact Filter.limsup_le_limsup (hr_ev.mono fun x hx => add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hx.2))
  have heq : ∀ a b : EReal, (∀ ε : ℝ, 0 < ε → b + ((-ε : ℝ) : EReal) ≤ a ∧ a ≤ b + (ε : EReal)) → a = b := by
    intro a b h
    cases b with
    | bot =>
      have h1 := (h 1 zero_lt_one).2
      rw [EReal.bot_add] at h1
      exact bot_unique h1
    | top =>
      have h1 := (h 1 zero_lt_one).1
      rw [EReal.top_add_coe] at h1
      exact top_unique h1
    | coe r =>
      cases a with
      | bot =>
        have h1 := (h 1 zero_lt_one).1
        rw [← EReal.coe_add] at h1
        exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
      | top =>
        have h1 := (h 1 zero_lt_one).2
        rw [← EReal.coe_add] at h1
        exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
      | coe s =>
        congr 1
        by_contra hne
        have hε : 0 < |s - r| / 2 := by positivity
        rcases h (|s - r| / 2) hε with ⟨h1, h2⟩
        rw [← EReal.coe_add] at h1 h2
        have h1' := EReal.coe_le_coe_iff.mp h1
        have h2' := EReal.coe_le_coe_iff.mp h2
        have habs : |s - r| ≤ |s - r| / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
  exact ⟨heq _ _ fun ε hε => ⟨(hsand ε hε).1, (hsand ε hε).2.1⟩,
    heq _ _ fun ε hε => ⟨(hsand ε hε).2.2.1, (hsand ε hε).2.2.2⟩⟩

/-- Helper: `log x / x → 0` as `x → ∞` (using `log x ≤ 2 √x`). -/
lemma tendsto_log_div_self_atTop : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
  · refine eventually_atTop.mpr ⟨1, fun x hx => div_nonneg (Real.log_nonneg hx) (by linarith)⟩
  · refine eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlog : Real.log x ≤ 2 * Real.sqrt x := by
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx_pos.le]; ring
      linarith
    have hsqrt : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
    have hdiv : 2 * Real.sqrt x / x = 2 / x ^ ((1 : ℝ) / 2) := by
      rw [← hsqrt]
      have hsq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx_pos.le).symm
      have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      calc
        2 * Real.sqrt x / x = 2 * Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by rw [← hsq]
        _ = 2 / Real.sqrt x := by field_simp [hpos.ne']
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hlog hx_pos.le

/-- Helper: `x ↦ (log x)^10 / √x` is antitone on `[exp 20, ∞)`. -/
lemma antitoneOn_log10_div_sqrt :
    AntitoneOn (fun x : ℝ => (Real.log x) ^ 10 / Real.sqrt x) (Set.Ici (Real.exp 20)) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hLx : 20 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 20) hx; rwa [Real.log_exp] at this
  have hLy : 20 ≤ Real.log y := le_trans hLx (Real.log_le_log hx_pos hxy)
  -- Compare `log((log y)^10 / √y) ≤ log((log x)^10 / √x)`, i.e.,
  -- `10 (log (log y) - log (log x)) ≤ (log y - log x) / 2`.
  -- By `log (b / a) ≤ b / a - 1 = (b - a) / a` with `a = log x ≥ 20`, `b = log y`:
  -- `10 * log (log y / log x) ≤ 10 * (log y - log x) / log x ≤ (10 / 20) * (log y - log x) = (log y - log x) / 2`!
  have hlog_ineq : Real.log ((Real.log y) ^ 10 / Real.sqrt y) ≤ Real.log ((Real.log x) ^ 10 / Real.sqrt x) := by
    rw [Real.log_div (pow_pos (by linarith) 10).ne' (Real.sqrt_pos.mpr hy_pos).ne',
      Real.log_div (pow_pos (by linarith) 10).ne' (Real.sqrt_pos.mpr hx_pos).ne',
      Real.log_pow, Real.log_pow, Real.log_sqrt hy_pos.le, Real.log_sqrt hx_pos.le]
    have hdiv_pos : 0 < Real.log y / Real.log x := div_pos (by linarith) (by linarith)
    have h1 : Real.log (Real.log y) - Real.log (Real.log x) ≤ (Real.log y - Real.log x) / Real.log x := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have h2 := Real.log_le_sub_one_of_pos hdiv_pos
      have h3 : Real.log y / Real.log x - 1 = (Real.log y - Real.log x) / Real.log x := by
        field_simp [(by linarith : Real.log x ≠ 0)]
      linarith
    have h2 : (Real.log y - Real.log x) / Real.log x ≤ (Real.log y - Real.log x) / 20 := by
      have hdiff_nn : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log hx_pos hxy)
      exact div_le_div_of_nonneg_left hdiff_nn (by norm_num) hLx
    push_cast
    linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_ineq

/-- Helper: `(log x)^10 / √x → 0` as `x → ∞`. -/
lemma tendsto_log10_div_sqrt_atTop :
    Tendsto (fun x : ℝ => (Real.log x) ^ 10 / Real.sqrt x) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := ((40 : ℝ) ^ 10))).div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)))
  · refine eventually_atTop.mpr ⟨1, fun x hx => div_nonneg (pow_nonneg (Real.log_nonneg hx) 10) (Real.sqrt_nonneg x)⟩
  · -- For `x ≥ 1`, `log x = 40 * log (x^(1/40)) ≤ 40 * x^(1/40)`, so `(log x)^10 ≤ 40^10 * x^(1/4)`,
    -- hence `(log x)^10 / √x ≤ 40^10 / x^(1/4)`.
    refine eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlog : Real.log x ≤ 40 * x ^ ((1 : ℝ) / 40) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 40))
      rw [Real.log_rpow hx_pos] at h1
      linarith
    have hpow : (Real.log x) ^ 10 ≤ (40 : ℝ) ^ 10 * x ^ ((1 : ℝ) / 4) := by
      calc
        (Real.log x) ^ 10 ≤ (40 * x ^ ((1 : ℝ) / 40)) ^ 10 :=
          pow_le_pow_left₀ (Real.log_nonneg hx) hlog 10
        _ = (40 : ℝ) ^ 10 * (x ^ ((1 : ℝ) / 40)) ^ 10 := mul_pow _ _ 10
        _ = (40 : ℝ) ^ 10 * x ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 40)) 10, ← Real.rpow_mul hx_pos.le]
          norm_num
    have hsqrt : Real.sqrt x = x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    calc
      (Real.log x) ^ 10 / Real.sqrt x
        ≤ ((40 : ℝ) ^ 10 * x ^ ((1 : ℝ) / 4)) / (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) := by
            rw [← hsqrt]; exact div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg x)
      _ = (40 : ℝ) ^ 10 / x ^ ((1 : ℝ) / 4) := by
            field_simp [(Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 4)).ne']

/-- Abstract sequence-level sandwich-to-limits engine (proves Corollary 1 across all regimes):
if `F : ℝ → EReal` is antitone and nonnegative on `(0, 1)`, `m : ℕ → ℝ` tends to `∞`, is
eventually nondecreasing, and has `m (n + 1) / m n → 1`, and `R : ℕ → EReal` satisfies
the Theorem 1 upper and truncated-lower packing sandwich along `m`, then:
`liminf (R n / log (m n)) = lowerDim F / 2` and `limsup (R n / log (m n)) = upperDim F / 2`. -/
theorem sandwich_seq_limits (F : ℝ → EReal) (R : ℕ → EReal) (m : ℕ → ℝ)
    (hF_anti : ∀ s t, 0 < s → s ≤ t → t < 1 → F t ≤ F s)
    (hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t)
    (hm_inf : Tendsto m atTop atTop)
    (hm_mono : ∀ᶠ n in atTop, m n ≤ m (n + 1))
    (hm_ratio : Tendsto (fun n => m (n + 1) / m n) atTop (nhds 1))
    (hup : ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, R n ≤ F (c₀ / Real.sqrt (m n)) + ((K * Real.log (Real.log (m n)) : ℝ) : EReal))
    (hlo : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop,
        min (F ((Real.log (m n)) ^ 10 / Real.sqrt (m n))) ((B * Real.log (m n) : ℝ) : EReal) -
          ((K * Real.log (Real.log (m n)) : ℝ) : EReal) ≤ R n) :
    Filter.liminf (fun n => R n / (Real.log (m n) : EReal)) atTop = lowerDim F / (2 : EReal) ∧
    Filter.limsup (fun n => R n / (Real.log (m n) : EReal)) atTop = upperDim F / (2 : EReal) := by
  have hlogm_inf : Tendsto (fun n => Real.log (m n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hm_inf
  have hlogm_pos : ∀ᶠ n in atTop, 0 < Real.log (m n) :=
    hlogm_inf.eventually (eventually_gt_atTop 0)
  have hm_pos : ∀ᶠ n in atTop, 0 < m n :=
    hm_inf.eventually (eventually_gt_atTop 0)
  have hrem_zero : ∀ K : ℝ, Tendsto (fun n => K * Real.log (Real.log (m n)) / Real.log (m n)) atTop (nhds 0) := by
    intro K
    have h1 : Tendsto (fun n => Real.log (Real.log (m n)) / Real.log (m n)) atTop (nhds 0) :=
      tendsto_log_div_self_atTop.comp hlogm_inf
    simpa [mul_div_assoc] using h1.const_mul K
  -- Upper bound: `liminf ≤ lowerDim F / 2` and `limsup ≤ upperDim F / 2`.
  have hupper_lim :
      Filter.liminf (fun n => R n / (Real.log (m n) : EReal)) atTop ≤ lowerDim F / (2 : EReal) ∧
      Filter.limsup (fun n => R n / (Real.log (m n) : EReal)) atTop ≤ upperDim F / (2 : EReal) := by
    rcases hup with ⟨c₀, K, hc₀, hK, hup_ev⟩
    let u : ℕ → ℝ := fun n => c₀ / Real.sqrt (m n)
    have hu_pos : ∀ᶠ n in atTop, 0 < u n := hm_pos.mono fun n hn => div_pos hc₀ (Real.sqrt_pos.mpr hn)
    have hu_zero : Tendsto u atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hm_inf)
    have hu_anti : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
      filter_upwards [hm_pos, hm_mono] with n hn hle
      exact div_le_div_of_nonneg_left hc₀.le (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt hle)
    have hu_ratio : Tendsto (fun n => u (n + 1) / u n) atTop (nhds 1) := by
      have h1 : Tendsto (fun n => Real.sqrt (m n / m (n + 1))) atTop (nhds 1) := by
        have hinv : Tendsto (fun n => (m (n + 1) / m n)⁻¹) atTop (nhds 1) := by
          simpa using hm_ratio.inv₀ one_ne_zero
        have heq : (fun n => Real.sqrt (m n / m (n + 1))) = fun n => Real.sqrt ((m (n + 1) / m n)⁻¹) := by
          funext n; rw [inv_div]
        rw [heq]
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hinv
      refine h1.congr' ?_
      filter_upwards [hm_pos, hm_mono] with n hn hle
      have hn1 : 0 < m (n + 1) := lt_of_lt_of_le hn hle
      simp only [u]
      rw [Real.sqrt_div hn.le]
      field_simp [hc₀.ne', (Real.sqrt_pos.mpr hn).ne', (Real.sqrt_pos.mpr hn1).ne']
    have hscale := monotone_seq_scale_comparison F hF_nn hF_anti u hu_pos hu_anti hu_zero
      (tendsto_log_inv_ratio_of_ratio u hu_pos hu_zero hu_ratio)
    have hlog_ratio : Tendsto (fun n => Real.log (1 / u n) / Real.log (m n)) atTop (nhds (1 / 2)) := by
      have hconst : Tendsto (fun n => (1 / 2 : ℝ) - Real.log c₀ / Real.log (m n)) atTop (nhds (1 / 2)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlogm_inf)
      refine hconst.congr' ?_
      filter_upwards [hm_pos, hlogm_pos] with n hn hln
      simp only [u, one_div, inv_div]
      rw [Real.log_div (Real.sqrt_pos.mpr hn).ne' hc₀.ne', Real.log_sqrt hn.le]
      field_simp [hln.ne']
    have hFu_nn : ∀ᶠ n in atTop, 0 ≤ F (u n) / (Real.log (1 / u n) : EReal) := by
      filter_upwards [hu_pos, hu_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn0 hn1
      have hlog1 : 0 < Real.log (1 / u n) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hn0, by linarith⟩)
      have hF0 : 0 ≤ F (u n) := hF_nn (u n) hn0 (by linarith)
      rw [ereal_div_coe_eq _ hlog1]
      cases hF : F (u n) with
      | bot => rw [hF] at hF0; exact absurd hF0 (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => exact le_trans (by simp) (le_of_eq (EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))).symm)
      | coe r =>
        rw [hF] at hF0; rw [← EReal.coe_mul]
        exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (EReal.coe_nonneg.mp hF0))
    have hmul := liminf_limsup_mul_tendsto (fun n => F (u n) / (Real.log (1 / u n) : EReal))
      (fun n => Real.log (1 / u n) / Real.log (m n)) (by norm_num : (0 : ℝ) < 1 / 2) hFu_nn hlog_ratio
    rw [hscale.1, hscale.2] at hmul
    -- Compare `R n / log (m n)` with `(log (1 / u n) / log (m n)) * (F (u n) / log (1 / u n)) + rem`.
    have hev_le : ∀ᶠ n in atTop,
        R n / (Real.log (m n) : EReal) ≤
        ((Real.log (1 / u n) / Real.log (m n) : ℝ) : EReal) * (F (u n) / (Real.log (1 / u n) : EReal)) +
        ((K * Real.log (Real.log (m n)) / Real.log (m n) : ℝ) : EReal) := by
      filter_upwards [hup_ev, hlogm_pos, hu_pos, hu_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
        with n hle hln hu0 hu1
      have hlog1 : 0 < Real.log (1 / u n) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hu0, by linarith⟩)
      have hdiv_le : R n / (Real.log (m n) : EReal) ≤
          (F (u n) + ((K * Real.log (Real.log (m n)) : ℝ) : EReal)) / (Real.log (m n) : EReal) :=
        ereal_div_le_div_of_le hln hle
      refine le_trans hdiv_le ?_
      cases hF : F (u n) with
      | bot =>
        rw [EReal.bot_add, ereal_div_coe_eq _ hln, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
        exact bot_le
      | top =>
        rw [ereal_div_coe_eq _ hlog1, EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr (div_pos hlog1 hln)), EReal.top_add_coe]
        exact le_top
      | coe r =>
        rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_mul, ← EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr (by field_simp [hln.ne', hlog1.ne']; exact le_rfl)
    have hadd := liminf_limsup_add_tendsto_zero
      (fun n => ((Real.log (1 / u n) / Real.log (m n) : ℝ) : EReal) * (F (u n) / (Real.log (1 / u n) : EReal)))
      (fun n => K * Real.log (Real.log (m n)) / Real.log (m n)) (hrem_zero K)
    constructor
    · calc
        Filter.liminf (fun n => R n / (Real.log (m n) : EReal)) atTop
          ≤ Filter.liminf (fun n => ((Real.log (1 / u n) / Real.log (m n) : ℝ) : EReal) *
              (F (u n) / (Real.log (1 / u n) : EReal)) +
              ((K * Real.log (Real.log (m n)) / Real.log (m n) : ℝ) : EReal)) atTop :=
              Filter.liminf_le_liminf hev_le
        _ = ((1 / 2 : ℝ) : EReal) * lowerDim F := by rw [hadd.1, hmul.1]
        _ = lowerDim F / (2 : EReal) := (ereal_div_two_eq _).symm
    · calc
        Filter.limsup (fun n => R n / (Real.log (m n) : EReal)) atTop
          ≤ Filter.limsup (fun n => ((Real.log (1 / u n) / Real.log (m n) : ℝ) : EReal) *
              (F (u n) / (Real.log (1 / u n) : EReal)) +
              ((K * Real.log (Real.log (m n)) / Real.log (m n) : ℝ) : EReal)) atTop :=
              Filter.limsup_le_limsup hev_le
        _ = ((1 / 2 : ℝ) : EReal) * upperDim F := by rw [hadd.2, hmul.2]
        _ = upperDim F / (2 : EReal) := (ereal_div_two_eq _).symm
  -- Lower bound: for every `B > 0`, `min (lowerDim F / 2) B ≤ liminf` and `min (upperDim F / 2) B ≤ limsup`.
  have hlower_B : ∀ B : ℝ, 0 < B →
      min (lowerDim F / (2 : EReal)) (B : EReal) ≤
        Filter.liminf (fun n => R n / (Real.log (m n) : EReal)) atTop ∧
      min (upperDim F / (2 : EReal)) (B : EReal) ≤
        Filter.limsup (fun n => R n / (Real.log (m n) : EReal)) atTop := by
    intro B hB
    rcases hlo B hB with ⟨K, hK, hlo_ev⟩
    let v : ℕ → ℝ := fun n => (Real.log (m n)) ^ 10 / Real.sqrt (m n)
    have hv_pos : ∀ᶠ n in atTop, 0 < v n := by
      filter_upwards [hm_pos, hlogm_pos] with n hn hln
      exact div_pos (pow_pos hln 10) (Real.sqrt_pos.mpr hn)
    have hv_zero : Tendsto v atTop (nhds 0) := tendsto_log10_div_sqrt_atTop.comp hm_inf
    have hv_anti : ∀ᶠ n in atTop, v (n + 1) ≤ v n := by
      filter_upwards [hm_inf.eventually (eventually_ge_atTop (Real.exp 20)), hm_mono] with n hn hle
      exact antitoneOn_log10_div_sqrt hn (le_trans hn hle) hle
    have hv_ratio : Tendsto (fun n => v (n + 1) / v n) atTop (nhds 1) := by
      -- `v (n+1) / v n = (log (m (n+1)) / log (m n))^10 * √(m n / m (n+1)) → 1^10 * √1 = 1`.
      have hlog_rat : Tendsto (fun n => Real.log (m (n + 1)) / Real.log (m n)) atTop (nhds 1) := by
        have h1 : Tendsto (fun n => 1 + Real.log (m (n + 1) / m n) / Real.log (m n)) atTop (nhds 1) := by
          have hnum : Tendsto (fun n => Real.log (m (n + 1) / m n)) atTop (nhds 0) := by
            simpa [Real.log_one, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hm_ratio
          have hdiv : Tendsto (fun n => Real.log (m (n + 1) / m n) / Real.log (m n)) atTop (nhds 0) := by
            have := hnum.mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlogm_inf)
            simpa [div_eq_mul_inv] using this
          simpa using tendsto_const_nhds.add hdiv
        refine h1.congr' ?_
        filter_upwards [hm_pos, hm_mono, hlogm_pos] with n hn hle hln
        have hn1 : 0 < m (n + 1) := lt_of_lt_of_le hn hle
        rw [Real.log_div hn1.ne' hn.ne']
        field_simp [hln.ne']; ring
      have hsqrt_rat : Tendsto (fun n => Real.sqrt (m n / m (n + 1))) atTop (nhds 1) := by
        have hinv : Tendsto (fun n => (m (n + 1) / m n)⁻¹) atTop (nhds 1) := by
          simpa using hm_ratio.inv₀ one_ne_zero
        have heq : (fun n => Real.sqrt (m n / m (n + 1))) = fun n => Real.sqrt ((m (n + 1) / m n)⁻¹) := by funext n; rw [inv_div]
        rw [heq]
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hinv
      have hprod : Tendsto (fun n => (Real.log (m (n + 1)) / Real.log (m n)) ^ 10 * Real.sqrt (m n / m (n + 1)))
          atTop (nhds 1) := by
        simpa using (hlog_rat.pow 10).mul hsqrt_rat
      refine hprod.congr' ?_
      filter_upwards [hm_pos, hm_mono, hlogm_pos] with n hn hle hln
      have hn1 : 0 < m (n + 1) := lt_of_lt_of_le hn hle
      simp only [v]
      rw [div_pow, Real.sqrt_div hn.le]
      field_simp [hln.ne', (Real.sqrt_pos.mpr hn).ne', (Real.sqrt_pos.mpr hn1).ne']
    have hscale := monotone_seq_scale_comparison F hF_nn hF_anti v hv_pos hv_anti hv_zero
      (tendsto_log_inv_ratio_of_ratio v hv_pos hv_zero hv_ratio)
    have hlog_ratio : Tendsto (fun n => Real.log (1 / v n) / Real.log (m n)) atTop (nhds (1 / 2)) := by
      have hconst : Tendsto (fun n => (1 / 2 : ℝ) - 10 * Real.log (Real.log (m n)) / Real.log (m n)) atTop (nhds (1 / 2)) := by
        simpa using tendsto_const_nhds.sub (hrem_zero 10)
      refine hconst.congr' ?_
      filter_upwards [hm_pos, hlogm_pos] with n hn hln
      simp only [v, one_div, inv_div]
      rw [Real.log_div (Real.sqrt_pos.mpr hn).ne' (pow_pos hln 10).ne', Real.log_sqrt hn.le, Real.log_pow]
      push_cast; field_simp [hln.ne']
    have hFv_nn : ∀ᶠ n in atTop, 0 ≤ F (v n) / (Real.log (1 / v n) : EReal) := by
      filter_upwards [hv_pos, hv_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn0 hn1
      have hlog1 : 0 < Real.log (1 / v n) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hn0, by linarith⟩)
      have hF0 : 0 ≤ F (v n) := hF_nn (v n) hn0 (by linarith)
      rw [ereal_div_coe_eq _ hlog1]
      cases hF : F (v n) with
      | bot => rw [hF] at hF0; exact absurd hF0 (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => exact le_trans (by simp) (le_of_eq (EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))).symm)
      | coe r =>
        rw [hF] at hF0; rw [← EReal.coe_mul]
        exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (EReal.coe_nonneg.mp hF0))
    have hmul := liminf_limsup_mul_tendsto (fun n => F (v n) / (Real.log (1 / v n) : EReal))
      (fun n => Real.log (1 / v n) / Real.log (m n)) (by norm_num : (0 : ℝ) < 1 / 2) hFv_nn hlog_ratio
    rw [hscale.1, hscale.2] at hmul
    let g : ℕ → EReal := fun n =>
      ((Real.log (1 / v n) / Real.log (m n) : ℝ) : EReal) * (F (v n) / (Real.log (1 / v n) : EReal))
    have hev_ge : ∀ᶠ n in atTop,
        min (g n) (B : EReal) + ((-K * Real.log (Real.log (m n)) / Real.log (m n) : ℝ) : EReal) ≤
        R n / (Real.log (m n) : EReal) := by
      filter_upwards [hlo_ev, hlogm_pos, hv_pos, hv_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
        with n hle hln hv0 hv1
      have hlog1 : 0 < Real.log (1 / v n) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hv0, by linarith⟩)
      have hdiv_ge : (min (F (v n)) ((B * Real.log (m n) : ℝ) : EReal) -
          ((K * Real.log (Real.log (m n)) : ℝ) : EReal)) / (Real.log (m n) : EReal) ≤
          R n / (Real.log (m n) : EReal) :=
        ereal_div_le_div_of_le hln hle
      refine le_trans ?_ hdiv_ge
      simp only [g]
      cases hF : F (v n) with
      | bot =>
        rw [min_eq_left bot_le, ereal_div_coe_eq _ hlog1, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr (div_pos hlog1 hln)), min_eq_left bot_le, EReal.bot_add]
        exact bot_le
      | top =>
        rw [min_eq_right le_top, ereal_div_coe_eq _ hlog1, EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr (div_pos hlog1 hln)), min_eq_right le_top,
          ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr (by field_simp [hln.ne']; ring_nf; exact le_rfl)
      | coe r =>
        rw [← EReal.coe_div, ← EReal.coe_mul, ← ereal_coe_min, ← ereal_coe_min,
          ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_add]
        refine EReal.coe_le_coe_iff.mpr ?_
        have h1 : Real.log (1 / v n) / Real.log (m n) * (r / Real.log (1 / v n)) = r / Real.log (m n) := by
          field_simp [hln.ne', hlog1.ne']
        rw [h1]
        have h2 : min (r / Real.log (m n)) B = min r (B * Real.log (m n)) / Real.log (m n) := by
          rcases le_total r (B * Real.log (m n)) with hle' | hle'
          · rw [min_eq_left hle', min_eq_left ((div_le_iff₀ hln).mpr hle')]
          · rw [min_eq_right hle', min_eq_right ((le_div_iff₀ hln).mpr hle')]; field_simp [hln.ne']
        rw [h2]; ring_nf; exact le_rfl
    have hadd := liminf_limsup_add_tendsto_zero (fun n => min (g n) (B : EReal))
      (fun n => -K * Real.log (Real.log (m n)) / Real.log (m n)) (by simpa [neg_mul] using hrem_zero (-K))
    have hmin_liminf : min (Filter.liminf g atTop) (B : EReal) ≤ Filter.liminf (fun n => min (g n) (B : EReal)) atTop := by
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      have ha1 : a < Filter.liminf g atTop := lt_of_lt_of_le ha (min_le_left _ _)
      have ha2 : a < (B : EReal) := lt_of_lt_of_le ha (min_le_right _ _)
      have hev : ∀ᶠ n in atTop, a ≤ min (g n) (B : EReal) :=
        (Filter.eventually_lt_of_lt_liminf ha1).mono fun n hn => le_min hn.le ha2.le
      exact Filter.le_liminf_of_le (by isBoundedDefault) hev
    have hmin_limsup : min (Filter.limsup g atTop) (B : EReal) ≤ Filter.limsup (fun n => min (g n) (B : EReal)) atTop := by
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      have ha1 : a < Filter.limsup g atTop := lt_of_lt_of_le ha (min_le_left _ _)
      have ha2 : a < (B : EReal) := lt_of_lt_of_le ha (min_le_right _ _)
      have hfreq : ∃ᶠ n in atTop, a ≤ min (g n) (B : EReal) :=
        (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) ha1).mono fun n hn => le_min hn.le ha2.le
      exact Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)
    constructor
    · calc
        min (lowerDim F / (2 : EReal)) (B : EReal)
          = min (Filter.liminf g atTop) (B : EReal) := by rw [hmul.1, ereal_div_two_eq]
        _ ≤ Filter.liminf (fun n => min (g n) (B : EReal)) atTop := hmin_liminf
        _ = Filter.liminf (fun n => min (g n) (B : EReal) + ((-K * Real.log (Real.log (m n)) / Real.log (m n) : ℝ) : EReal)) atTop :=
              hadd.1.symm
        _ ≤ Filter.liminf (fun n => R n / (Real.log (m n) : EReal)) atTop := Filter.liminf_le_liminf hev_ge
    · calc
        min (upperDim F / (2 : EReal)) (B : EReal)
          = min (Filter.limsup g atTop) (B : EReal) := by rw [hmul.2, ereal_div_two_eq]
        _ ≤ Filter.limsup (fun n => min (g n) (B : EReal)) atTop := hmin_limsup
        _ = Filter.limsup (fun n => min (g n) (B : EReal) + ((-K * Real.log (Real.log (m n)) / Real.log (m n) : ℝ) : EReal)) atTop :=
              hadd.2.symm
        _ ≤ Filter.limsup (fun n => R n / (Real.log (m n) : EReal)) atTop := Filter.limsup_le_limsup hev_ge
  -- Take `B → ∞` to remove the truncation!
  have hremove_B : ∀ (a b : EReal), (∀ B : ℝ, 0 < B → min a (B : EReal) ≤ b) → a ≤ b := by
    intro a b h
    cases a with
    | bot => exact bot_le
    | coe r =>
      have h1 := h (max 1 (r + 1)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      have hle : (r : EReal) ≤ ((max 1 (r + 1) : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (le_trans (by linarith) (le_max_right _ _))
      rwa [min_eq_left hle] at h1
    | top =>
      cases b with
      | top => exact le_rfl
      | bot =>
        have h1 := h 1 zero_lt_one
        rw [min_eq_right le_top] at h1
        exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe 1))
      | coe s =>
        have h1 := h (max 1 (s + 1)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        rw [min_eq_right le_top] at h1
        have hle := EReal.coe_le_coe_iff.mp h1
        linarith [le_max_right (1 : ℝ) (s + 1)]
  exact ⟨le_antisymm hupper_lim.1 (hremove_B _ _ fun B hB => (hlower_B B hB).1),
    le_antisymm hupper_lim.2 (hremove_B _ _ fun B hB => (hlower_B B hB).2)⟩

/-- Continuous scale-comparison engine for Corollary 2 (`cor:reliability`):
if `R : ℝ → EReal` satisfies the Theorem 1 upper and truncated-lower packing sandwich as `E ↓ 0`
at scale `m = 1 / E`, then `liminf_{E↓0} R(E) / log(1/E) = lowerDim F / 2` and
`limsup_{E↓0} R(E) / log(1/E) = upperDim F / 2`. -/
theorem sandwich_continuous_limits (F : ℝ → EReal) (R : ℝ → EReal)
    (hF_anti : ∀ s t, 0 < s → s ≤ t → t < 1 → F t ≤ F s)
    (hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t)
    (hup : ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 ≤ K ∧
      ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        R E ≤ F (c₀ * Real.sqrt E) + ((K * Real.log (Real.log (1 / E)) : ℝ) : EReal))
    (hlo : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        min (F ((Real.log (1 / E)) ^ 10 * Real.sqrt E)) ((B * Real.log (1 / E) : ℝ) : EReal) -
          ((K * Real.log (Real.log (1 / E)) : ℝ) : EReal) ≤ R E) :
    Filter.liminf (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) =
      lowerDim F / (2 : EReal) ∧
    Filter.limsup (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) =
      upperDim F / (2 : EReal) := by
  have hinv_inf : Tendsto (fun E : ℝ => 1 / E) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.congr fun E => (one_div E).symm
  have hlog_inf : Tendsto (fun E : ℝ => Real.log (1 / E)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_inf
  have hrem_zero : ∀ K : ℝ,
      Tendsto (fun E : ℝ => K * Real.log (Real.log (1 / E)) / Real.log (1 / E)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    fun K => by simpa [mul_div_assoc] using (tendsto_log_div_self_atTop.comp hlog_inf).const_mul K
  -- Helper: if `φ : ℝ → ℝ` maps `nhdsWithin 0 (Ioi 0)` to `nhdsWithin 0 (Ioi 0)` and is surjective onto
  -- `(0, δ)` for some `δ > 0`, then `liminf_{E↓0} F (φ E) / log (1 / φ E) = lowerDim F` and similarly for `limsup`.
  have hcomp_dim : ∀ (φ : ℝ → ℝ),
      Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) →
      (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∃ E > 0, φ E = t) →
      (∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∃ E ∈ Set.Ioo (0 : ℝ) ε, φ E = t) →
      Filter.liminf (fun E => F (φ E) / (Real.log (1 / φ E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = lowerDim F ∧
      Filter.limsup (fun E => F (φ E) / (Real.log (1 / φ E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = upperDim F := by
    intro φ hφ_tend _ hφ_surj
    have hlo_ge : lowerDim F ≤
        Filter.liminf (fun E => F (φ E) / (Real.log (1 / φ E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) :=
      liminf_le_liminf_comp_ereal hφ_tend (fun t => F t / (Real.log (1 / t) : EReal))
    have hup_le : Filter.limsup (fun E => F (φ E) / (Real.log (1 / φ E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) ≤
        upperDim F :=
      limsup_comp_le_limsup_ereal hφ_tend (fun t => F t / (Real.log (1 / t) : EReal))
    have hlo_le : Filter.liminf (fun E => F (φ E) / (Real.log (1 / φ E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) ≤
        lowerDim F := by
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      have hev : ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0), a < F (φ E) / (Real.log (1 / φ E) : EReal) :=
        Filter.eventually_lt_of_lt_liminf ha
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨ε, hε, hε_prop⟩
      rcases hφ_surj ε hε with ⟨δ, hδ, hsurj⟩
      have hev_t : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), a ≤ F t / (Real.log (1 / t) : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        rcases hsurj t ht with ⟨E, ⟨hE0, hEε⟩, hEq⟩
        have hE_dist : dist E 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hE0]; exact hEε
        have h1 := hε_prop hE_dist hE0
        rw [hEq] at h1
        exact h1.le
      exact Filter.le_liminf_of_le (by isBoundedDefault) hev_t
    have hup_ge : upperDim F ≤
        Filter.limsup (fun E => F (φ E) / (Real.log (1 / φ E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      have hfreq : ∃ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), a < F t / (Real.log (1 / t) : EReal) :=
        Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) ha
      have hfreq_E : ∃ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0), a ≤ F (φ E) / (Real.log (1 / φ E) : EReal) := by
        by_contra hnot
        rw [Filter.not_frequently] at hnot
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot
        rcases hnot with ⟨ε, hε, hε_prop⟩
        rcases hφ_surj ε hε with ⟨δ, hδ, hsurj⟩
        have hev_t : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ¬ (a < F t / (Real.log (1 / t) : EReal)) := by
          filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
          rcases hsurj t ht with ⟨E, ⟨hE0, hEε⟩, hEq⟩
          have hE_dist : dist E 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hE0]; exact hEε
          have hnotE := hε_prop hE_dist hE0
          rw [hEq] at hnotE
          exact fun hlt => hnotE hlt.le
        exact hfreq hev_t
      exact Filter.le_limsup_of_frequently_le hfreq_E (by isBoundedDefault)
    exact ⟨le_antisymm hlo_le hlo_ge, le_antisymm hup_le hup_ge⟩
  -- Upper bound using `φ₁ E = c₀ * √E`.
  have hupper_lim :
      Filter.liminf (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) ≤ lowerDim F / (2 : EReal) ∧
      Filter.limsup (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) ≤ upperDim F / (2 : EReal) := by
    rcases hup with ⟨c₀, K, hc₀, hK, hup_ev⟩
    let φ₁ : ℝ → ℝ := fun E => c₀ * Real.sqrt E
    have hφ₁_tend : Tendsto φ₁ (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun E : ℝ => c₀ * Real.sqrt E) (nhdsWithin 0 (Set.Ioi 0)) (nhds (c₀ * Real.sqrt 0)) :=
          ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul c₀
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with E hE
        exact mul_pos hc₀ (Real.sqrt_pos.mpr hE)
    have hφ₁_surj : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∃ E ∈ Set.Ioo (0 : ℝ) ε, φ₁ E = t := by
      intro ε hε
      refine ⟨c₀ * Real.sqrt ε, mul_pos hc₀ (Real.sqrt_pos.mpr hε), fun t ⟨ht0, htδ⟩ => ?_⟩
      refine ⟨(t / c₀) ^ 2, ⟨sq_pos_of_pos (div_pos ht0 hc₀), ?_⟩, ?_⟩
      · have h1 : t / c₀ < Real.sqrt ε := (div_lt_iff₀ hc₀).mpr (by linarith)
        have h2 := mul_self_lt_mul_self (div_nonneg ht0.le hc₀.le) h1
        rwa [Real.mul_self_sqrt hε.le, ← sq] at h2
      · simp only [φ₁, Real.sqrt_sq (div_nonneg ht0.le hc₀.le)]
        field_simp [hc₀.ne']
    have hdim₁ := hcomp_dim φ₁ hφ₁_tend ⟨1, zero_lt_one, fun t ht => by
      rcases hφ₁_surj ((1 / c₀) ^ 2 + 1) (by positivity) with ⟨_, _, _⟩
      exact ⟨(t / c₀) ^ 2, sq_pos_of_pos (div_pos ht.1 hc₀), by
        simp only [φ₁, Real.sqrt_sq (div_nonneg ht.1.le hc₀.le)]; field_simp [hc₀.ne']⟩⟩ hφ₁_surj
    have hlog_rat : Tendsto (fun E => Real.log (1 / φ₁ E) / Real.log (1 / E)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
      have hconst : Tendsto (fun E => (1 / 2 : ℝ) - Real.log c₀ / Real.log (1 / E)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_inf)
      refine hconst.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with E ⟨hE0, hE1⟩
      have hlogE : 0 < Real.log (1 / E) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hE0, by linarith⟩)
      have hlogE_ne : Real.log E ≠ 0 := (Real.log_neg hE0 (by linarith)).ne
      simp only [φ₁]
      rw [Real.log_div one_ne_zero (mul_pos hc₀ (Real.sqrt_pos.mpr hE0)).ne', Real.log_one, zero_sub,
        Real.log_mul hc₀.ne' (Real.sqrt_pos.mpr hE0).ne', Real.log_sqrt hE0.le,
        Real.log_div one_ne_zero hE0.ne', Real.log_one, zero_sub]
      field_simp [hlogE_ne]; ring
    have hFφ_nn : ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ F (φ₁ E) / (Real.log (1 / φ₁ E) : EReal) := by
      filter_upwards [self_mem_nhdsWithin, hφ₁_tend.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))]
        with E _ ⟨h0, h1⟩
      have hlog1 : 0 < Real.log (1 / φ₁ E) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨h0, by linarith⟩)
      have hF0 := hF_nn (φ₁ E) h0 (by linarith)
      rw [ereal_div_coe_eq _ hlog1]
      cases hF : F (φ₁ E) with
      | bot => rw [hF] at hF0; exact absurd hF0 (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => exact le_trans (by simp) (le_of_eq (EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))).symm)
      | coe r =>
        rw [hF] at hF0; rw [← EReal.coe_mul]
        exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (EReal.coe_nonneg.mp hF0))
    have hmul := liminf_limsup_mul_tendsto (fun E => F (φ₁ E) / (Real.log (1 / φ₁ E) : EReal))
      (fun E => Real.log (1 / φ₁ E) / Real.log (1 / E)) (by norm_num : (0 : ℝ) < 1 / 2) hFφ_nn hlog_rat
    rw [hdim₁.1, hdim₁.2] at hmul
    have hadd := liminf_limsup_add_tendsto_zero
      (fun E => ((Real.log (1 / φ₁ E) / Real.log (1 / E) : ℝ) : EReal) * (F (φ₁ E) / (Real.log (1 / φ₁ E) : EReal)))
      (fun E => K * Real.log (Real.log (1 / E)) / Real.log (1 / E)) (hrem_zero K)
    have hev_le : ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        R E / (Real.log (1 / E) : EReal) ≤
        ((Real.log (1 / φ₁ E) / Real.log (1 / E) : ℝ) : EReal) * (F (φ₁ E) / (Real.log (1 / φ₁ E) : EReal)) +
        ((K * Real.log (Real.log (1 / E)) / Real.log (1 / E) : ℝ) : EReal) := by
      filter_upwards [hup_ev, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
        hφ₁_tend.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with E hle ⟨hE0, hE1⟩ ⟨h0, h1⟩
      have hln : 0 < Real.log (1 / E) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hE0, by linarith⟩)
      have hlog1 : 0 < Real.log (1 / φ₁ E) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨h0, by linarith⟩)
      have hdiv_le : R E / (Real.log (1 / E) : EReal) ≤
          (F (φ₁ E) + ((K * Real.log (Real.log (1 / E)) : ℝ) : EReal)) / (Real.log (1 / E) : EReal) :=
        ereal_div_le_div_of_le hln hle
      refine le_trans hdiv_le ?_
      cases hF : F (φ₁ E) with
      | bot =>
        rw [EReal.bot_add, ereal_div_coe_eq _ hln, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
        exact bot_le
      | top =>
        rw [ereal_div_coe_eq _ hlog1, EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr (div_pos hlog1 hln)), EReal.top_add_coe]
        exact le_top
      | coe r =>
        rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_mul, ← EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr (by field_simp [hln.ne', hlog1.ne']; exact le_rfl)
    exact ⟨by
      calc
        Filter.liminf (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0))
          ≤ Filter.liminf (fun E => ((Real.log (1 / φ₁ E) / Real.log (1 / E) : ℝ) : EReal) *
              (F (φ₁ E) / (Real.log (1 / φ₁ E) : EReal)) +
              ((K * Real.log (Real.log (1 / E)) / Real.log (1 / E) : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) :=
              Filter.liminf_le_liminf hev_le
        _ = lowerDim F / (2 : EReal) := by rw [hadd.1, hmul.1, ereal_div_two_eq],
      by
      calc
        Filter.limsup (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0))
          ≤ Filter.limsup (fun E => ((Real.log (1 / φ₁ E) / Real.log (1 / E) : ℝ) : EReal) *
              (F (φ₁ E) / (Real.log (1 / φ₁ E) : EReal)) +
              ((K * Real.log (Real.log (1 / E)) / Real.log (1 / E) : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) :=
              Filter.limsup_le_limsup hev_le
        _ = upperDim F / (2 : EReal) := by rw [hadd.2, hmul.2, ereal_div_two_eq]⟩
  -- Lower bound using `φ₂ E = (log (1 / E))^10 * √E` via Intermediate Value Theorem on `(0, ε)`.
  have hlower_B : ∀ B : ℝ, 0 < B →
      min (lowerDim F / (2 : EReal)) (B : EReal) ≤
        Filter.liminf (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) ∧
      min (upperDim F / (2 : EReal)) (B : EReal) ≤
        Filter.limsup (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
    intro B hB
    rcases hlo B hB with ⟨K, hK, hlo_ev⟩
    let φ₂ : ℝ → ℝ := fun E => (Real.log (1 / E)) ^ 10 * Real.sqrt E
    have hφ₂_eq : ∀ E : ℝ, 0 < E → φ₂ E = (Real.log (1 / E)) ^ 10 / Real.sqrt (1 / E) := fun E hE => by
      simp only [φ₂, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one]
    have hφ₂_tend : Tendsto φ₂ (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun E => (Real.log (1 / E)) ^ 10 / Real.sqrt (1 / E)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_log10_div_sqrt_atTop.comp hinv_inf
        exact h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun E hE => (hφ₂_eq E hE).symm)
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with E ⟨hE0, hE1⟩
        have hlogE : 0 < Real.log (1 / E) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hE0, by linarith⟩)
        exact mul_pos (pow_pos hlogE 10) (Real.sqrt_pos.mpr hE0)
    have hφ₂_surj : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∃ E ∈ Set.Ioo (0 : ℝ) ε, φ₂ E = t := by
      intro ε hε
      set ε₁ : ℝ := min (ε / 2) (1 / 2)
      have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (by norm_num)
      have hε₁_lt : ε₁ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hφ_ε₁_pos : 0 < φ₂ ε₁ := by
        have hlog : 0 < Real.log (1 / ε₁) := Real.log_pos (by
          rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hε₁_pos, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩)
        exact mul_pos (pow_pos hlog 10) (Real.sqrt_pos.mpr hε₁_pos)
      refine ⟨φ₂ ε₁, hφ_ε₁_pos, fun t ⟨ht0, htδ⟩ => ?_⟩
      -- Since `φ₂ E → 0` as `E ↓ 0`, pick `ε₀ ∈ (0, ε₁)` with `φ₂ ε₀ < t`, and apply IVT on `[ε₀, ε₁]`!
      have hev_lt : ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0), φ₂ E < t :=
        (hφ₂_tend.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds ht0)
      have hev_both := hev_lt.and (Ioo_mem_nhdsGT hε₁_pos)
      rcases hev_both.exists with ⟨ε₀, hφ₀_lt, hε₀_pos, hε₀_lt⟩
      have hcont : ContinuousOn φ₂ (Set.Icc ε₀ ε₁) := by
        refine ContinuousOn.mul ?_ Real.continuous_sqrt.continuousOn
        refine ContinuousOn.pow ?_ 10
        refine ContinuousOn.log (continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hε₀_pos hx.1).ne') ?_
        intro x hx; exact (div_pos zero_lt_one (lt_of_lt_of_le hε₀_pos hx.1)).ne'
      have ht_mem : t ∈ Set.Icc (φ₂ ε₀) (φ₂ ε₁) := ⟨hφ₀_lt.le, htδ.le⟩
      rcases intermediate_value_Icc hε₀_lt.le hcont ht_mem with ⟨E, ⟨hE0, hE1⟩, hEq⟩
      exact ⟨E, ⟨lt_of_lt_of_le hε₀_pos hE0, lt_of_le_of_lt hE1 hε₁_lt⟩, hEq⟩
    have hdim₂ := hcomp_dim φ₂ hφ₂_tend (by
      rcases hφ₂_surj 1 zero_lt_one with ⟨δ, hδ, hs⟩
      exact ⟨δ, hδ, fun t ht => let ⟨E, hE, hEq⟩ := hs t ht; ⟨E, hE.1, hEq⟩⟩) hφ₂_surj
    have hlog_rat : Tendsto (fun E => Real.log (1 / φ₂ E) / Real.log (1 / E)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
      have hconst : Tendsto (fun E => (1 / 2 : ℝ) - 10 * Real.log (Real.log (1 / E)) / Real.log (1 / E))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
        simpa using tendsto_const_nhds.sub (hrem_zero 10)
      refine hconst.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with E ⟨hE0, hE1⟩
      have hlogE : 0 < Real.log (1 / E) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hE0, by linarith⟩)
      simp only [φ₂]
      rw [Real.log_div one_ne_zero (mul_pos (pow_pos hlogE 10) (Real.sqrt_pos.mpr hE0)).ne', Real.log_one, zero_sub,
        Real.log_mul (pow_pos hlogE 10).ne' (Real.sqrt_pos.mpr hE0).ne', Real.log_pow, Real.log_sqrt hE0.le]
      have hlog_inv : Real.log E = -Real.log (1 / E) := by
        rw [Real.log_div one_ne_zero hE0.ne', Real.log_one, zero_sub, neg_neg]
      rw [hlog_inv]; push_cast; field_simp [hlogE.ne']; ring
    have hFφ_nn : ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ F (φ₂ E) / (Real.log (1 / φ₂ E) : EReal) := by
      filter_upwards [self_mem_nhdsWithin, hφ₂_tend.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))]
        with E _ ⟨h0, h1⟩
      have hlog1 : 0 < Real.log (1 / φ₂ E) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨h0, by linarith⟩)
      have hF0 := hF_nn (φ₂ E) h0 (by linarith)
      rw [ereal_div_coe_eq _ hlog1]
      cases hF : F (φ₂ E) with
      | bot => rw [hF] at hF0; exact absurd hF0 (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => exact le_trans (by simp) (le_of_eq (EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))).symm)
      | coe r =>
        rw [hF] at hF0; rw [← EReal.coe_mul]
        exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (EReal.coe_nonneg.mp hF0))
    have hmul := liminf_limsup_mul_tendsto (fun E => F (φ₂ E) / (Real.log (1 / φ₂ E) : EReal))
      (fun E => Real.log (1 / φ₂ E) / Real.log (1 / E)) (by norm_num : (0 : ℝ) < 1 / 2) hFφ_nn hlog_rat
    rw [hdim₂.1, hdim₂.2] at hmul
    let g : ℝ → EReal := fun E =>
      ((Real.log (1 / φ₂ E) / Real.log (1 / E) : ℝ) : EReal) * (F (φ₂ E) / (Real.log (1 / φ₂ E) : EReal))
    have hadd := liminf_limsup_add_tendsto_zero (fun E => min (g E) (B : EReal))
      (fun E => -K * Real.log (Real.log (1 / E)) / Real.log (1 / E)) (by simpa [neg_mul] using hrem_zero (-K))
    have hev_ge : ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        min (g E) (B : EReal) + ((-K * Real.log (Real.log (1 / E)) / Real.log (1 / E) : ℝ) : EReal) ≤
        R E / (Real.log (1 / E) : EReal) := by
      filter_upwards [hlo_ev, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
        hφ₂_tend.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with E hle ⟨hE0, hE1⟩ ⟨h0, h1⟩
      have hln : 0 < Real.log (1 / E) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hE0, by linarith⟩)
      have hlog1 : 0 < Real.log (1 / φ₂ E) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨h0, by linarith⟩)
      have hdiv_ge : (min (F (φ₂ E)) ((B * Real.log (1 / E) : ℝ) : EReal) -
          ((K * Real.log (Real.log (1 / E)) : ℝ) : EReal)) / (Real.log (1 / E) : EReal) ≤
          R E / (Real.log (1 / E) : EReal) :=
        ereal_div_le_div_of_le hln hle
      refine le_trans ?_ hdiv_ge
      simp only [g]
      cases hF : F (φ₂ E) with
      | bot =>
        rw [min_eq_left bot_le, ereal_div_coe_eq _ hlog1, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr (div_pos hlog1 hln)), min_eq_left bot_le, EReal.bot_add]
        exact bot_le
      | top =>
        rw [min_eq_right le_top, ereal_div_coe_eq _ hlog1, EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr (div_pos hlog1 hln)), min_eq_right le_top,
          ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr (by field_simp [hln.ne']; ring_nf; exact le_rfl)
      | coe r =>
        rw [← EReal.coe_div, ← EReal.coe_mul, ← ereal_coe_min, ← ereal_coe_min,
          ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_add]
        refine EReal.coe_le_coe_iff.mpr ?_
        have h1' : Real.log (1 / φ₂ E) / Real.log (1 / E) * (r / Real.log (1 / φ₂ E)) = r / Real.log (1 / E) := by
          field_simp [hln.ne', hlog1.ne']
        rw [h1']
        have h2' : min (r / Real.log (1 / E)) B = min r (B * Real.log (1 / E)) / Real.log (1 / E) := by
          rcases le_total r (B * Real.log (1 / E)) with hle' | hle'
          · rw [min_eq_left hle', min_eq_left ((div_le_iff₀ hln).mpr hle')]
          · rw [min_eq_right hle', min_eq_right ((le_div_iff₀ hln).mpr hle')]; field_simp [hln.ne']
        rw [h2']; ring_nf; exact le_rfl
    have hmin_liminf : min (Filter.liminf g (nhdsWithin 0 (Set.Ioi 0))) (B : EReal) ≤
        Filter.liminf (fun E => min (g E) (B : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      have hev := (Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le ha (min_le_left _ _))).mono
        fun E hE => le_min hE.le (lt_of_lt_of_le ha (min_le_right _ _)).le
      exact Filter.le_liminf_of_le (by isBoundedDefault) hev
    have hmin_limsup : min (Filter.limsup g (nhdsWithin 0 (Set.Ioi 0))) (B : EReal) ≤
        Filter.limsup (fun E => min (g E) (B : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      have hfreq := (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) (lt_of_lt_of_le ha (min_le_left _ _))).mono
        fun E hE => le_min hE.le (lt_of_lt_of_le ha (min_le_right _ _)).le
      exact Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)
    constructor
    · calc
        min (lowerDim F / (2 : EReal)) (B : EReal)
          = min (Filter.liminf g (nhdsWithin 0 (Set.Ioi 0))) (B : EReal) := by rw [hmul.1, ereal_div_two_eq]
        _ ≤ Filter.liminf (fun E => min (g E) (B : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := hmin_liminf
        _ = Filter.liminf (fun E => min (g E) (B : EReal) +
              ((-K * Real.log (Real.log (1 / E)) / Real.log (1 / E) : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) :=
              hadd.1.symm
        _ ≤ Filter.liminf (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) :=
              Filter.liminf_le_liminf hev_ge
    · calc
        min (upperDim F / (2 : EReal)) (B : EReal)
          = min (Filter.limsup g (nhdsWithin 0 (Set.Ioi 0))) (B : EReal) := by rw [hmul.2, ereal_div_two_eq]
        _ ≤ Filter.limsup (fun E => min (g E) (B : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := hmin_limsup
        _ = Filter.limsup (fun E => min (g E) (B : EReal) +
              ((-K * Real.log (Real.log (1 / E)) / Real.log (1 / E) : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) :=
              hadd.2.symm
        _ ≤ Filter.limsup (fun E => R E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) :=
              Filter.limsup_le_limsup hev_ge
  have hremove_B : ∀ (a b : EReal), (∀ B : ℝ, 0 < B → min a (B : EReal) ≤ b) → a ≤ b := by
    intro a b h
    cases a with
    | bot => exact bot_le
    | coe r =>
      have h1 := h (max 1 (r + 1)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      have hle : (r : EReal) ≤ ((max 1 (r + 1) : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (le_trans (by linarith) (le_max_right _ _))
      rwa [min_eq_left hle] at h1
    | top =>
      cases b with
      | top => exact le_rfl
      | bot =>
        have h1 := h 1 zero_lt_one; rw [min_eq_right le_top] at h1
        exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe 1))
      | coe s =>
        have h1 := h (max 1 (s + 1)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        rw [min_eq_right le_top] at h1
        linarith [EReal.coe_le_coe_iff.mp h1, le_max_right (1 : ℝ) (s + 1)]
  exact ⟨le_antisymm hupper_lim.1 (hremove_B _ _ fun B hB => (hlower_B B hB).1),
    le_antisymm hupper_lim.2 (hremove_B _ _ fun B hB => (hlower_B B hB).2)⟩

/-- Uniform binary affinity bound for the strong converse:
if `0 ≤ a, b` and `a + b ≤ η < 1`, then `√((1 - a) b) + √(a (1 - b)) ≤ √(1 - (1 - η)² / 4) < 1`. -/
lemma binary_affinity_uniform_le {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b ≤ η) (hη : η < 1) :
    Real.sqrt ((1 - a) * b) + Real.sqrt (a * (1 - b)) ≤ Real.sqrt (1 - (1 - η) ^ 2 / 4) := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have h1a : 0 ≤ 1 - a := by linarith
  have h1b : 0 ≤ 1 - b := by linarith
  have hη_sq : 0 ≤ 1 - (1 - η) ^ 2 / 4 := by nlinarith
  have hsq : (Real.sqrt ((1 - a) * b) + Real.sqrt (a * (1 - b))) ^ 2 ≤ 1 - (1 - η) ^ 2 / 4 := by
    rw [add_sq, Real.sq_sqrt (mul_nonneg h1a hb), Real.sq_sqrt (mul_nonneg ha h1b)]
    have hprod_eq : (1 - a) * b * (a * (1 - b)) = (1 - a) * (1 - b) * (a * b) := by ring
    have hsqrt_eq : Real.sqrt ((1 - a) * b) * Real.sqrt (a * (1 - b)) =
        Real.sqrt ((1 - a) * (1 - b)) * Real.sqrt (a * b) := by
      rw [← Real.sqrt_mul (mul_nonneg h1a hb), hprod_eq, Real.sqrt_mul (mul_nonneg h1a h1b)]
    -- `1 - LHS² = (√((1 - a)(1 - b)) - √(a b))²`.
    have hid : 1 - ((1 - a) * b + 2 * (Real.sqrt ((1 - a) * b) * Real.sqrt (a * (1 - b))) + a * (1 - b)) =
        (Real.sqrt ((1 - a) * (1 - b)) - Real.sqrt (a * b)) ^ 2 := by
      rw [hsqrt_eq, sub_sq, Real.sq_sqrt (mul_nonneg h1a h1b), Real.sq_sqrt (mul_nonneg ha hb)]
      ring
    -- And `√((1 - a)(1 - b)) - √(a b) ≥ (1 - η) / 2`.
    have hdiff : (1 - η) / 2 ≤ Real.sqrt ((1 - a) * (1 - b)) - Real.sqrt (a * b) := by
      have hsum_le2 : Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b) ≤ 2 := by
        have h1 : Real.sqrt ((1 - a) * (1 - b)) ≤ 1 := by
          simpa using Real.sqrt_le_sqrt (show (1 - a) * (1 - b) ≤ 1 by nlinarith)
        have h2 : Real.sqrt (a * b) ≤ 1 := by
          simpa using Real.sqrt_le_sqrt (show a * b ≤ 1 by nlinarith)
        linarith
      have hmul_eq : (Real.sqrt ((1 - a) * (1 - b)) - Real.sqrt (a * b)) *
          (Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b)) = 1 - a - b := by
        have := sq_sub_sq (Real.sqrt ((1 - a) * (1 - b))) (Real.sqrt (a * b))
        rw [Real.sq_sqrt (mul_nonneg h1a h1b), Real.sq_sqrt (mul_nonneg ha hb)] at this
        linarith
      have hpos_sum : 0 < Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b) := by
        by_contra hle
        have h0 : Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b) = 0 :=
          le_antisymm (not_lt.mp hle) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        rw [h0, mul_zero] at hmul_eq
        linarith
      nlinarith
    have hsq_diff : (1 - η) ^ 2 / 4 ≤ (Real.sqrt ((1 - a) * (1 - b)) - Real.sqrt (a * b)) ^ 2 := by
      have h1 : ((1 - η) / 2) ^ 2 ≤ (Real.sqrt ((1 - a) * (1 - b)) - Real.sqrt (a * b)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hdiff 2
      linarith [show ((1 - η) / 2) ^ 2 = (1 - η) ^ 2 / 4 by ring]
    linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1

end AbstractLimitEngines

section Corollary1

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- **Corollary 1 (Classical Unconstrained, Exponential Tolerances)**:
for any eventually nondecreasing sequence `m n = n / s n → ∞` with `s n ≥ 1` and
`m (n + 1) / m n → 1`, the lower and upper limits of `log N / (n log m)` equal `d_- / 2` and `d_+ / 2`. -/
theorem corollary1_classical_unconstrained_exp [Nonempty X] (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] (s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (hm_inf : Tendsto (fun n : ℕ => (n : ℝ) / s n) atTop atTop)
    (hm_mono : ∀ᶠ n : ℕ in atTop, (n : ℝ) / s n ≤ ((n + 1 : ℕ) : ℝ) / s (n + 1))
    (hm_ratio : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / s (n + 1)) / ((n : ℝ) / s n)) atTop (nhds 1)) :
    let F := fun t => logENat (packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
    Filter.liminf (fun n => logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop = lowerDim F / (2 : EReal) ∧
    Filter.limsup (fun n => logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop = upperDim F / (2 : EReal) := by
  let F : ℝ → EReal := fun t => logENat (packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
  let R : ℕ → EReal := fun n => logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) / ((n : ℝ) : EReal)
  let m : ℕ → ℝ := fun n => (n : ℝ) / s n
  have hF_anti : ∀ a b, 0 < a → a ≤ b → b < 1 → F b ≤ F a := fun a b _ hab _ =>
    logENat_mono (packingNumber_antitone _ hab)
  have hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t := fun t _ _ => by
    have h1 : (1 : ENat) ≤ packingNumber (fun x y => classicalHellinger (p x) (p y)) t :=
      one_le_packingNumber _ t
    have hlog := logENat_mono h1
    rw [logENat_one] at hlog; exact hlog
  have hup : ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, R n ≤ F (c₀ / Real.sqrt (m n)) + ((K * Real.log (Real.log (m n)) : ℝ) : EReal) := by
    obtain ⟨c₀, m₀, hc₀, _, hbound⟩ := theorem1_classical_unconstrained_upper_exp p
    refine ⟨c₀, 0, hc₀, le_rfl, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop m₀)] with n hn
    simpa only [m, F, R, zero_mul, EReal.coe_zero, add_zero] using hbound n (s n) (hs n) hn
  have hlo : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop,
        min (F ((Real.log (m n)) ^ 10 / Real.sqrt (m n))) ((B * Real.log (m n) : ℝ) : EReal) -
          ((K * Real.log (Real.log (m n)) : ℝ) : EReal) ≤ R n := by
    intro B hB
    obtain ⟨m₀, K, _, hK, hbound⟩ := theorem1_classical_unconstrained_lower_exp p hB
    refine ⟨K, hK, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop m₀)] with n hn
    exact hbound n (s n) (hs n) hn
  have hres := sandwich_seq_limits F R m hF_anti hF_nn hm_inf hm_mono hm_ratio hup hlo
  have hcongr : (fun n => logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal)) =ᶠ[atTop]
      (fun n => R n / (Real.log (m n) : EReal)) := by
    filter_upwards [hm_inf.eventually (eventually_gt_atTop (Real.exp 1))] with n hn
    have hm_pos : 0 < m n := lt_trans (Real.exp_pos 1) hn
    have hlog_pos : 0 < Real.log (m n) := by
      have := Real.log_lt_log (Real.exp_pos 1) hn; rw [Real.log_exp] at this; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := (div_pos_iff_of_pos_right (by linarith [hs n])).mp hm_pos
    simp only [R, m]
    cases logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) with
    | bot =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos,
        ereal_div_coe_eq _ hlog_pos,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
    | top =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos,
        ereal_div_coe_eq _ hlog_pos,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))]
    | coe r =>
      rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_div]
      congr 1; field_simp [hn_pos.ne', hlog_pos.ne']
  rw [Filter.liminf_congr hcongr, Filter.limsup_congr hcongr]
  exact hres

/-- **Corollary 1 (Classical Unconstrained, Fixed Tolerances)**:
for fixed `eps₁, eps₂ > 0` with `eps₁ + eps₂ < 1`, the lower and upper limits of
`log N(n, eps₁, eps₂) / (n log n)` equal `d_- / 2` and `d_+ / 2`. -/
theorem corollary1_classical_unconstrained_fixed [Nonempty X] (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) (hsum : eps₁ + eps₂ < 1) :
    let F := fun t => logENat (packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
    Filter.liminf (fun n => logENat (classicalSupCodeSize p n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop = lowerDim F / (2 : EReal) ∧
    Filter.limsup (fun n => logENat (classicalSupCodeSize p n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop = upperDim F / (2 : EReal) := by
  let F : ℝ → EReal := fun t => logENat (packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
  let R : ℕ → EReal := fun n => logENat (classicalSupCodeSize p n eps₁ eps₂) / ((n : ℝ) : EReal)
  let m : ℕ → ℝ := fun n => (n : ℝ)
  have hm_inf : Tendsto m atTop atTop := tendsto_natCast_atTop_atTop
  have hm_mono : ∀ᶠ n in atTop, m n ≤ m (n + 1) := Eventually.of_forall fun n => by simp [m]
  have hm_ratio : Tendsto (fun n => m (n + 1) / m n) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    simp only [m]; push_cast
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hn_ne]
  have hF_anti : ∀ a b, 0 < a → a ≤ b → b < 1 → F b ≤ F a := fun a b _ hab _ =>
    logENat_mono (packingNumber_antitone _ hab)
  have hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t := fun t _ _ => by
    have hlog := logENat_mono (one_le_packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
    rw [logENat_one] at hlog; exact hlog
  have hup : ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, R n ≤ F (c₀ / Real.sqrt (m n)) + ((K * Real.log (Real.log (m n)) : ℝ) : EReal) := by
    obtain ⟨c₀, n₀, hc₀, _, hbound⟩ := theorem1_classical_unconstrained_upper_fixed p h1 h2 hsum
    refine ⟨c₀, 0, hc₀, le_rfl, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop n₀)] with n hn
    simpa only [m, F, R, zero_mul, EReal.coe_zero, add_zero] using hbound n hn
  have hlo : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop,
        min (F ((Real.log (m n)) ^ 10 / Real.sqrt (m n))) ((B * Real.log (m n) : ℝ) : EReal) -
          ((K * Real.log (Real.log (m n)) : ℝ) : EReal) ≤ R n := by
    intro B hB
    obtain ⟨n₀, K, _, hK, hbound⟩ := theorem1_classical_unconstrained_lower_fixed p hB h1 h2
    refine ⟨K, hK, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop n₀)] with n hn
    exact hbound n hn
  have hres := sandwich_seq_limits F R m hF_anti hF_nn hm_inf hm_mono hm_ratio hup hlo
  have hcongr : (fun n => logENat (classicalSupCodeSize p n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
      (fun n => R n / (Real.log (m n) : EReal)) := by
    filter_upwards [hm_inf.eventually (eventually_gt_atTop (Real.exp 1))] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos 1) hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 1) hn; rw [Real.log_exp] at this; linarith
    simp only [R, m]
    cases logENat (classicalSupCodeSize p n eps₁ eps₂) with
    | bot =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos, ereal_div_coe_eq _ hlog_pos,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
    | top =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos, ereal_div_coe_eq _ hlog_pos,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))]
    | coe r =>
      rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_div]
      congr 1; field_simp [hn_pos.ne', hlog_pos.ne']
  rw [Filter.liminf_congr hcongr, Filter.limsup_congr hcongr]
  exact hres

/-- **Corollary 1 (Quantum Unconstrained, Fixed Tolerances)**. -/
theorem corollary1_quantum_unconstrained_fixed [Nonempty X] {d : ℕ} (hd : 0 < d)
    (ρ : X → DensityMatrix d) {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) (hsum : eps₁ + eps₂ < 1) :
    let F := fun t => logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) t)
    Filter.liminf (fun n => logENat (quantumSupCodeSize ρ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop = lowerDim F / (2 : EReal) ∧
    Filter.limsup (fun n => logENat (quantumSupCodeSize ρ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop = upperDim F / (2 : EReal) := by
  let F : ℝ → EReal := fun t => logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) t)
  let R : ℕ → EReal := fun n => logENat (quantumSupCodeSize ρ n eps₁ eps₂) / ((n : ℝ) : EReal)
  let m : ℕ → ℝ := fun n => (n : ℝ)
  have hm_inf : Tendsto m atTop atTop := tendsto_natCast_atTop_atTop
  have hm_mono : ∀ᶠ n in atTop, m n ≤ m (n + 1) := Eventually.of_forall fun n => by simp [m]
  have hm_ratio : Tendsto (fun n => m (n + 1) / m n) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    simp only [m]; push_cast; field_simp [(Nat.cast_pos.mpr hn).ne']
  have hF_anti : ∀ a b, 0 < a → a ≤ b → b < 1 → F b ≤ F a := fun a b _ hab _ =>
    logENat_mono (packingNumber_antitone _ hab)
  have hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t := fun t _ _ => by
    have hlog := logENat_mono (one_le_packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) t)
    rw [logENat_one] at hlog; exact hlog
  have hup : ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, R n ≤ F (c₀ / Real.sqrt (m n)) + ((K * Real.log (Real.log (m n)) : ℝ) : EReal) := by
    obtain ⟨c₀, n₀, hc₀, _, hbound⟩ := theorem1_quantum_unconstrained_upper_fixed ρ h1 h2 hsum
    refine ⟨c₀, 0, hc₀, le_rfl, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop n₀)] with n hn
    simpa only [m, F, R, zero_mul, EReal.coe_zero, add_zero] using hbound n hn
  have hlo : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop,
        min (F ((Real.log (m n)) ^ 10 / Real.sqrt (m n))) ((B * Real.log (m n) : ℝ) : EReal) -
          ((K * Real.log (Real.log (m n)) : ℝ) : EReal) ≤ R n := by
    intro B hB
    obtain ⟨n₀, K, _, hK, hbound⟩ := theorem1_quantum_unconstrained_lower_fixed hd ρ hB h1 h2
    refine ⟨K, hK, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop n₀)] with n hn
    exact hbound n hn
  have hres := sandwich_seq_limits F R m hF_anti hF_nn hm_inf hm_mono hm_ratio hup hlo
  have hcongr : (fun n => logENat (quantumSupCodeSize ρ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
      (fun n => R n / (Real.log (m n) : EReal)) := by
    filter_upwards [hm_inf.eventually (eventually_gt_atTop (Real.exp 1))] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos 1) hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 1) hn; rw [Real.log_exp] at this; linarith
    simp only [R, m]
    cases logENat (quantumSupCodeSize ρ n eps₁ eps₂) with
    | bot =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos, ereal_div_coe_eq _ hlog_pos,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
    | top =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos, ereal_div_coe_eq _ hlog_pos,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))]
    | coe r =>
      rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_div]
      congr 1; field_simp [hn_pos.ne', hlog_pos.ne']
  rw [Filter.liminf_congr hcongr, Filter.limsup_congr hcongr]
  exact hres

/-- **Corollary 1 (Quantum Unconstrained, Exponential Tolerances)**. -/
theorem corollary1_quantum_unconstrained_exp [Nonempty X] {d : ℕ} (hd : 0 < d)
    (ρ : X → DensityMatrix d) (s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (hm_inf : Tendsto (fun n : ℕ => (n : ℝ) / s n) atTop atTop)
    (hm_mono : ∀ᶠ n : ℕ in atTop, (n : ℝ) / s n ≤ ((n + 1 : ℕ) : ℝ) / s (n + 1))
    (hm_ratio : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / s (n + 1)) / ((n : ℝ) / s n)) atTop (nhds 1)) :
    let F := fun t => logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) t)
    Filter.liminf (fun n => logENat (quantumSupCodeSize ρ n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop = lowerDim F / (2 : EReal) ∧
    Filter.limsup (fun n => logENat (quantumSupCodeSize ρ n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop = upperDim F / (2 : EReal) := by
  let F : ℝ → EReal := fun t => logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) t)
  let R : ℕ → EReal := fun n => logENat (quantumSupCodeSize ρ n (Real.exp (-s n)) (Real.exp (-s n))) / ((n : ℝ) : EReal)
  let m : ℕ → ℝ := fun n => (n : ℝ) / s n
  have hF_anti : ∀ a b, 0 < a → a ≤ b → b < 1 → F b ≤ F a := fun a b _ hab _ =>
    logENat_mono (packingNumber_antitone _ hab)
  have hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t := fun t _ _ => by
    have hlog := logENat_mono (one_le_packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) t)
    rw [logENat_one] at hlog; exact hlog
  have hup : ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, R n ≤ F (c₀ / Real.sqrt (m n)) + ((K * Real.log (Real.log (m n)) : ℝ) : EReal) := by
    obtain ⟨c₀, m₀, hc₀, _, hbound⟩ := theorem1_quantum_unconstrained_upper_exp ρ
    refine ⟨c₀, 0, hc₀, le_rfl, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop m₀)] with n hn
    simpa only [m, F, R, zero_mul, EReal.coe_zero, add_zero] using hbound n (s n) (hs n) hn
  have hlo : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop,
        min (F ((Real.log (m n)) ^ 10 / Real.sqrt (m n))) ((B * Real.log (m n) : ℝ) : EReal) -
          ((K * Real.log (Real.log (m n)) : ℝ) : EReal) ≤ R n := by
    intro B hB
    obtain ⟨m₀, K, _, hK, hbound⟩ := theorem1_quantum_unconstrained_lower_exp hd ρ hB
    refine ⟨K, hK, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop m₀)] with n hn
    exact hbound n (s n) (hs n) hn
  have hres := sandwich_seq_limits F R m hF_anti hF_nn hm_inf hm_mono hm_ratio hup hlo
  have hcongr : (fun n => logENat (quantumSupCodeSize ρ n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal)) =ᶠ[atTop]
      (fun n => R n / (Real.log (m n) : EReal)) := by
    filter_upwards [hm_inf.eventually (eventually_gt_atTop (Real.exp 1))] with n hn
    have hm_pos : 0 < m n := lt_trans (Real.exp_pos 1) hn
    have hlog_pos : 0 < Real.log (m n) := by
      have := Real.log_lt_log (Real.exp_pos 1) hn; rw [Real.log_exp] at this; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := (div_pos_iff_of_pos_right (by linarith [hs n])).mp hm_pos
    simp only [R, m]
    cases logENat (quantumSupCodeSize ρ n (Real.exp (-s n)) (Real.exp (-s n))) with
    | bot =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos, ereal_div_coe_eq _ hlog_pos,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
    | top =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos, ereal_div_coe_eq _ hlog_pos,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))]
    | coe r =>
      rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_div]
      congr 1; field_simp [hn_pos.ne', hlog_pos.ne']
  rw [Filter.liminf_congr hcongr, Filter.limsup_congr hcongr]
  exact hres

/-- **Corollary 1 (Cost-Constrained, Classical & Quantum, Exponential Tolerances)**:
same `d_- / 2` and `d_+ / 2` limits with `F(t) = costEnvelope h c t Γ`. -/
theorem corollary1_classical_cost_exp (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    (c : X → ℝ) (hc_nn : ∀ x, 0 ≤ c x) {x₀ : X} (hx₀ : c x₀ = 0) {C D Γ : ℝ}
    (hG : HasPolyPackingGrowth (fun x y => classicalHellinger (p x) (p y)) c C D) (hΓ : 0 < Γ)
    (s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (hm_inf : Tendsto (fun n : ℕ => (n : ℝ) / s n) atTop atTop)
    (hm_mono : ∀ᶠ n : ℕ in atTop, (n : ℝ) / s n ≤ ((n + 1 : ℕ) : ℝ) / s (n + 1))
    (hm_ratio : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / s (n + 1)) / ((n : ℝ) / s n)) atTop (nhds 1)) :
    let F := fun t => (costEnvelope (fun x y => classicalHellinger (p x) (p y)) c t Γ : EReal)
    Filter.liminf (fun n => logENat (classicalCostSupCodeSize p c Γ n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop = lowerDim F / (2 : EReal) ∧
    Filter.limsup (fun n => logENat (classicalCostSupCodeSize p c Γ n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop = upperDim F / (2 : EReal) := by
  let F : ℝ → EReal := fun t => (costEnvelope (fun x y => classicalHellinger (p x) (p y)) c t Γ : EReal)
  let R : ℕ → EReal := fun n => logENat (classicalCostSupCodeSize p c Γ n (Real.exp (-s n)) (Real.exp (-s n))) / ((n : ℝ) : EReal)
  let m : ℕ → ℝ := fun n => (n : ℝ) / s n
  have hF_anti : ∀ a b, 0 < a → a ≤ b → b < 1 → F b ≤ F a := fun a b ha hab hb =>
    EReal.coe_le_coe_iff.mpr (costEnvelope_antitone_t hG hx₀ ha hab hb hΓ.le)
  have hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t := fun t ht0 ht1 =>
    EReal.coe_nonneg.mpr (costEnvelope_nonneg hG hx₀ ht0 ht1 hΓ.le)
  have hup : ∃ (c₀ K : ℝ), 0 < c₀ ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, R n ≤ F (c₀ / Real.sqrt (m n)) + ((K * Real.log (Real.log (m n)) : ℝ) : EReal) := by
    obtain ⟨c₀, m₀, K, hc₀, _, hK, hbound⟩ := theorem1_classical_cost_upper_exp p c hc_nn hx₀ hG hΓ
    refine ⟨c₀, K, hc₀, hK, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop m₀)] with n hn
    simpa [F, R, m, EReal.coe_add] using hbound n (s n) (hs n) hn
  have hlo : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop,
        min (F ((Real.log (m n)) ^ 10 / Real.sqrt (m n))) ((B * Real.log (m n) : ℝ) : EReal) -
          ((K * Real.log (Real.log (m n)) : ℝ) : EReal) ≤ R n := by
    intro B _
    obtain ⟨m₀, K, _, hK, hbound⟩ := theorem1_classical_cost_lower_exp p c hx₀ hG hΓ
    refine ⟨K, hK, ?_⟩
    filter_upwards [hm_inf.eventually (eventually_ge_atTop m₀)] with n hn
    have h1 := hbound n (s n) (hs n) hn
    refine le_trans ?_ h1
    have hmin : min (F ((Real.log (m n)) ^ 10 / Real.sqrt (m n))) ((B * Real.log (m n) : ℝ) : EReal) ≤
        F ((Real.log (m n)) ^ 10 / Real.sqrt (m n)) := min_le_left _ _
    simp only [F, m] at hmin ⊢
    rw [← ereal_coe_min, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (sub_le_sub_right (EReal.coe_le_coe_iff.mp (by simpa [← ereal_coe_min] using hmin)) _)
  have hres := sandwich_seq_limits F R m hF_anti hF_nn hm_inf hm_mono hm_ratio hup hlo
  have hcongr : (fun n => logENat (classicalCostSupCodeSize p c Γ n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal)) =ᶠ[atTop]
      (fun n => R n / (Real.log (m n) : EReal)) := by
    filter_upwards [hm_inf.eventually (eventually_gt_atTop (Real.exp 1))] with n hn
    have hm_pos : 0 < m n := lt_trans (Real.exp_pos 1) hn
    have hlog_pos : 0 < Real.log (m n) := by
      have := Real.log_lt_log (Real.exp_pos 1) hn; rw [Real.log_exp] at this; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := (div_pos_iff_of_pos_right (by linarith [hs n])).mp hm_pos
    simp only [R, m]
    cases logENat (classicalCostSupCodeSize p c Γ n (Real.exp (-s n)) (Real.exp (-s n))) with
    | bot =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos, ereal_div_coe_eq _ hlog_pos,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
    | top =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlog_pos), ereal_div_coe_eq _ hn_pos, ereal_div_coe_eq _ hlog_pos,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))]
    | coe r =>
      rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_div]
      congr 1; field_simp [hn_pos.ne', hlog_pos.ne']
  rw [Filter.liminf_congr hcongr, Filter.limsup_congr hcongr]
  exact hres

/-- **Corollary 1 (Stretched Exponential `s n = n^γ`, `0 < γ < 1`)**:
on the `n log n` scale, the lower and upper limits are `(1 - γ) d_- / 2` and `(1 - γ) d_+ / 2`. -/
theorem corollary1_stretched_exponential [Nonempty X] (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let F := fun t => logENat (packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
    let s : ℕ → ℝ := fun n => max 1 ((n : ℝ) ^ γ)
    Filter.liminf (fun n => logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop =
      ((1 - γ : ℝ) : EReal) * (lowerDim F / (2 : EReal)) ∧
    Filter.limsup (fun n => logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop =
      ((1 - γ : ℝ) : EReal) * (upperDim F / (2 : EReal)) := by
  let s : ℕ → ℝ := fun n => max 1 ((n : ℝ) ^ γ)
  have hs : ∀ n, 1 ≤ s n := fun n => le_max_left _ _
  have hm_eq : ∀ᶠ n : ℕ in atTop, (n : ℝ) / s n = (n : ℝ) ^ (1 - γ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hge1 : 1 ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn1 hγ0.le
    simp only [s, max_eq_right hge1]
    rw [Real.rpow_sub (by linarith : (0 : ℝ) < (n : ℝ)), Real.rpow_one]
  have hm_inf : Tendsto (fun n : ℕ => (n : ℝ) / s n) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - γ)).comp tendsto_natCast_atTop_atTop).congr'
      (hm_eq.mono fun _ h => h.symm)
  have hm_mono : ∀ᶠ n : ℕ in atTop, (n : ℝ) / s n ≤ ((n + 1 : ℕ) : ℝ) / s (n + 1) := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have h1 : (n : ℝ) / s n = (n : ℝ) ^ (1 - γ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simp only [s, max_eq_right (Real.one_le_rpow hn1 hγ0.le)]
      rw [Real.rpow_sub (by linarith : (0 : ℝ) < (n : ℝ)), Real.rpow_one]
    have h2 : ((n + 1 : ℕ) : ℝ) / s (n + 1) = ((n + 1 : ℕ) : ℝ) ^ (1 - γ) := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      simp only [s, max_eq_right (Real.one_le_rpow hn1 hγ0.le)]
      rw [Real.rpow_sub (by linarith : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)), Real.rpow_one]
    rw [h1, h2]
    exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by push_cast; linarith) (by linarith)
  have hm_ratio : Tendsto (fun n => (((n + 1 : ℕ) : ℝ) / s (n + 1)) / ((n : ℝ) / s n)) atTop (nhds 1) := by
    have hbase : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (1 - γ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        have h' : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
        refine h'.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
        push_cast; field_simp [(Nat.cast_pos.mpr hn).ne']
      simpa [Function.comp_def] using ((Real.continuousAt_rpow_const 1 (1 - γ) (Or.inl one_ne_zero)).tendsto).comp h1
    refine hbase.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1' : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    simp only [s, max_eq_right (Real.one_le_rpow hn1 hγ0.le), max_eq_right (Real.one_le_rpow hn1' hγ0.le)]
    rw [Real.div_rpow (by linarith) (by linarith),
      Real.rpow_sub (by linarith : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
      Real.rpow_sub (by linarith : (0 : ℝ) < (n : ℝ)), Real.rpow_one, Real.rpow_one]
  have hbase := corollary1_classical_unconstrained_exp p s hs hm_inf hm_mono hm_ratio
  -- Multiply by `log ((n : ℝ) / s n) / log n = 1 - γ` (eventually constant!).
  have hcongr : (fun n => logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
      (fun n => ((1 - γ : ℝ) : EReal) *
        (logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) /
          (((n : ℝ) * Real.log ((n : ℝ) / s n) : ℝ) : EReal))) := by
    filter_upwards [hm_eq, eventually_atTop.mpr ⟨3, fun n hn => hn⟩] with n hmn hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogm_eq : Real.log ((n : ℝ) / s n) = (1 - γ) * Real.log (n : ℝ) := by
      rw [hmn, Real.log_rpow hn_pos]
    have hlogm_pos : 0 < Real.log ((n : ℝ) / s n) := by rw [hlogm_eq]; exact mul_pos (by linarith) hlogn_pos
    cases logENat (classicalSupCodeSize p n (Real.exp (-s n)) (Real.exp (-s n))) with
    | bot =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlogn_pos), ereal_div_coe_eq _ (mul_pos hn_pos hlogm_pos),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by linarith : 0 < 1 - γ))]
    | top =>
      rw [ereal_div_coe_eq _ (mul_pos hn_pos hlogn_pos), ereal_div_coe_eq _ (mul_pos hn_pos hlogm_pos),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by linarith : 0 < 1 - γ))]
    | coe r =>
      rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_mul]
      congr 1; rw [hlogm_eq]; field_simp [hn_pos.ne', hlogn_pos.ne', (by linarith : (1 - γ) ≠ 0)]
  dsimp only
  rw [Filter.liminf_congr hcongr, Filter.limsup_congr hcongr,
    liminf_const_mul_ereal (by linarith : 0 < 1 - γ), limsup_const_mul_ereal (by linarith : 0 < 1 - γ)]
  exact ⟨by rw [hbase.1], by rw [hbase.2]⟩

/-- **Corollary 1 (Strong Converse at Fixed Tolerances, Classical Unconstrained)**:
if a sequence of classical identification codes of sizes `M n` and tolerances `(eps₁ n, eps₂ n)`
achieves `liminf_n (log (M n) / (n log n)) > d_+ / 2`, then `liminf_n (eps₁ n + eps₂ n) ≥ 1`. -/
theorem corollary1_strong_converse_classical [Nonempty X] (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)]
    (M : ℕ → ℕ) (eps₁ eps₂ : ℕ → ℝ)
    (he1 : ∀ n, 0 ≤ eps₁ n) (he2 : ∀ n, 0 ≤ eps₂ n)
    (hcodes : ∀ n, Nonempty (ClassicalIdCode p n (M n) (eps₁ n) (eps₂ n)))
    (hrate : upperDim (fun t => logENat (packingNumber (fun x y => classicalHellinger (p x) (p y)) t)) / (2 : EReal) <
      Filter.liminf (fun n => ((Real.log (M n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) : ℝ) : EReal)) atTop) :
    (1 : EReal) ≤ Filter.liminf (fun n => ((eps₁ n + eps₂ n : ℝ) : EReal)) atTop := by
  by_contra hlt
  push_neg at hlt
  -- Pick `η < 1` strictly above `liminf (eps₁ n + eps₂ n)`.
  have hfreq_eta : ∃ η : ℝ, η < 1 ∧ ∃ᶠ n in atTop, eps₁ n + eps₂ n ≤ η := by
    cases hL : Filter.liminf (fun n => ((eps₁ n + eps₂ n : ℝ) : EReal)) atTop with
    | top => rw [hL] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | bot =>
      refine ⟨1 / 2, by norm_num, ?_⟩
      have hf := Filter.frequently_lt_of_liminf_lt
        (f := atTop) (u := fun n : ℕ => ((eps₁ n + eps₂ n : ℝ) : EReal)) (by isBoundedDefault)
        (by rw [hL]; exact EReal.bot_lt_coe (1 / 2))
      exact hf.mono fun n hn => (EReal.coe_lt_coe_iff.mp hn).le
    | coe r =>
      rw [hL] at hlt
      have hr : r < 1 := EReal.coe_lt_coe_iff.mp hlt
      refine ⟨(r + 1) / 2, by linarith, ?_⟩
      have hf := Filter.frequently_lt_of_liminf_lt
        (f := atTop) (u := fun n : ℕ => ((eps₁ n + eps₂ n : ℝ) : EReal)) (by isBoundedDefault)
        (by rw [hL]; exact EReal.coe_lt_coe_iff.mpr (by linarith : r < (r + 1) / 2))
      exact hf.mono fun n hn => (EReal.coe_lt_coe_iff.mp hn).le
  rcases hfreq_eta with ⟨η, hη1, hfreq⟩
  -- Uniform affinity bound `≤ √(1 - (1 - η)² / 4) = exp (-κ) < 1`.
  set q : ℝ := Real.sqrt (1 - (1 - η) ^ 2 / 4)
  have hq_pos : 0 < q := by
    apply Real.sqrt_pos.mpr
    have hη0 : 0 ≤ η := by
      rcases hfreq.exists with ⟨n, hn⟩; linarith [he1 n, he2 n]
    nlinarith
  have hq_lt1 : q < 1 := by
    have h1 : 1 - (1 - η) ^ 2 / 4 < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hη1)]
    have h2 := Real.sqrt_lt_sqrt (by linarith [sq_nonneg q, Real.sq_sqrt (show 0 ≤ 1 - (1 - η) ^ 2 / 4 by
      have hη0 : 0 ≤ η := by rcases hfreq.exists with ⟨n, hn⟩; linarith [he1 n, he2 n]
      nlinarith)]) h1
    simpa [q] using h2
  set κ : ℝ := -Real.log q
  have hκ_pos : 0 < κ := by simp only [κ]; linarith [Real.log_neg hq_pos hq_lt1]
  set c₀ : ℝ := Real.sqrt (κ / 8)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hκ_pos (by norm_num))
  have hκ_lt : 4 * c₀ ^ 2 < κ := by
    simp only [c₀]; rw [Real.sq_sqrt (div_nonneg hκ_pos.le (by norm_num))]; linarith
  -- Along the frequent set `eps₁ n + eps₂ n ≤ η` (with `n` large), `log M n / n ≤ F (c₀ / √n)`.
  let F : ℝ → EReal := fun t => logENat (packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
  have hbound_freq : ∃ᶠ n in atTop,
      ((Real.log (M n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) : ℝ) : EReal) ≤
      F (c₀ / Real.sqrt (n : ℝ)) / (Real.log (n : ℝ) : EReal) := by
    have hev_n : ∀ᶠ n : ℕ in atTop, max (Real.exp 2) (4 * c₀ ^ 2) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    refine (hfreq.and_eventually hev_n).mono fun n ⟨hsum_le, hn_ge⟩ => ?_
    have hn_ge_e2 : Real.exp 2 ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
    have hn_ge4 : 4 * c₀ ^ 2 ≤ (n : ℝ) / 1 := by simpa using le_trans (le_max_right _ _) hn_ge
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hn_ge_e2
    have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_r
    have hlogn_pos : 0 < Real.log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 2) hn_ge_e2; rw [Real.log_exp] at this; linarith
    rcases hcodes n with ⟨C⟩
    have hup := unconstrained_upper_bound_abstract
      (fun x y => classicalHellinger (p x) (p y)) (fun x y => classicalAffinity (p x) (p y))
      (fun x y => classicalHellinger_nonneg _ _) (fun x => classicalHellinger_self _)
      (fun x y => classicalHellinger_symm _ _) (fun x y z => classicalHellinger_triangle _ _ _)
      (fun x y => classicalHellinger_sq _ _)
      hn_pos zero_lt_one hc₀ hκ_lt hn_ge4 C.code fun i j hne => by
        have haff := classical_effect_affinity_le (fun k => p (C.code i k)) (fun k => p (C.code j k))
          (C.test i) (C.test_measurable i) (C.test_nonneg i) (C.test_le_one i)
        have hbin := (binary_affinity_le
          (integral_nonneg fun ω => sub_nonneg.mpr (C.test_le_one i ω))
          (integral_nonneg fun ω => C.test_nonneg i ω)
          (C.err1 i) (C.err2 i j hne.symm) (by linarith)).1
        have hunif := binary_affinity_uniform_le (he1 n) (he2 n) hsum_le hη1
        have hexp_eq : Real.exp (-κ * 1) = q := by
          simp only [κ, mul_one, neg_neg]; exact Real.exp_log hq_pos
        rw [hexp_eq]; exact le_trans haff (le_trans hbin hunif)
    rw [div_one] at hup
    have hdiv : ((Real.log (M n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) : ℝ) : EReal) =
        ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal) / (Real.log (n : ℝ) : EReal) := by
      rw [← EReal.coe_div]; congr 1; field_simp [hn_pos_r.ne', hlogn_pos.ne']
    rw [hdiv]
    exact ereal_div_le_div_of_le hlogn_pos hup
  -- Meanwhile `limsup (F (c₀ / √n) / log n) = upperDim F / 2`.
  have hF_up : Filter.limsup (fun n : ℕ => F (c₀ / Real.sqrt (n : ℝ)) / (Real.log (n : ℝ) : EReal)) atTop =
      upperDim F / (2 : EReal) := by
    have hF_anti : ∀ a b, 0 < a → a ≤ b → b < 1 → F b ≤ F a := fun a b _ hab _ =>
      logENat_mono (packingNumber_antitone _ hab)
    have hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t := fun t _ _ => by
      have hlog := logENat_mono (one_le_packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
      rw [logENat_one] at hlog; exact hlog
    let u : ℕ → ℝ := fun n => c₀ / Real.sqrt (n : ℝ)
    have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n :=
      eventually_atTop.mpr ⟨1, fun n hn => div_pos hc₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))⟩
    have hu_zero : Tendsto u atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hu_anti : ∀ᶠ n : ℕ in atTop, u (n + 1) ≤ u n :=
      eventually_atTop.mpr ⟨1, fun n hn => div_le_div_of_nonneg_left hc₀.le
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (Real.sqrt_le_sqrt (by push_cast; linarith))⟩
    have hu_ratio : Tendsto (fun n => u (n + 1) / u n) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
        have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
          have h' : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
          refine h'.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
          push_cast; field_simp [(Nat.cast_pos.mpr hn).ne']
        have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹) atTop (nhds 1) := by
          simpa using h2.inv₀ one_ne_zero
        have heq : (fun n : ℕ => Real.sqrt ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) =
            fun n => Real.sqrt ((((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹) := by
          funext n; rw [inv_div]
        rw [heq]; simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hinv
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      simp only [u]; rw [Real.sqrt_div hn_pos.le]
      field_simp [hc₀.ne', (Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hn1_pos).ne']
    have hsc := monotone_seq_scale_comparison F hF_nn hF_anti u hu_pos hu_anti hu_zero
      (tendsto_log_inv_ratio_of_ratio u hu_pos hu_zero hu_ratio)
    have hlog_rat : Tendsto (fun n : ℕ => Real.log (1 / u n) / Real.log (n : ℝ)) atTop (nhds (1 / 2)) := by
      have hconst : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - Real.log c₀ / Real.log (n : ℝ)) atTop (nhds (1 / 2)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      refine hconst.congr' (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      simp only [u, one_div, inv_div]
      rw [Real.log_div (Real.sqrt_pos.mpr hn_pos).ne' hc₀.ne', Real.log_sqrt hn_pos.le]
      field_simp [hln.ne']
    have hFu_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ F (u n) / (Real.log (1 / u n) : EReal) := by
      filter_upwards [hu_pos, hu_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n h0 h1
      have hlog1 : 0 < Real.log (1 / u n) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨h0, by linarith⟩)
      have hF0 := hF_nn (u n) h0 (by linarith)
      rw [ereal_div_coe_eq _ hlog1]
      cases hF : F (u n) with
      | bot => rw [hF] at hF0; exact absurd hF0 (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => exact le_trans (by simp) (le_of_eq (EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))).symm)
      | coe r =>
        rw [hF] at hF0; rw [← EReal.coe_mul]
        exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (EReal.coe_nonneg.mp hF0))
    have hmul := liminf_limsup_mul_tendsto (fun n => F (u n) / (Real.log (1 / u n) : EReal))
      (fun n => Real.log (1 / u n) / Real.log (n : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2) hFu_nn hlog_rat
    have hmul2 := hmul.2
    rw [hsc.2, ← ereal_div_two_eq] at hmul2
    rw [← hmul2]
    refine Filter.limsup_congr ?_
    filter_upwards [eventually_atTop.mpr ⟨2, fun n hn => hn⟩, hu_pos,
      hu_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn2 hu0 hu1
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog1 : 0 < Real.log (1 / u n) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hu0, by linarith⟩)
    cases F (u n) with
    | bot =>
      rw [ereal_div_coe_eq _ hln, ereal_div_coe_eq _ hlog1,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (div_pos hlog1 hln))]
    | top =>
      rw [ereal_div_coe_eq _ hln, ereal_div_coe_eq _ hlog1,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (div_pos hlog1 hln))]
    | coe r =>
      rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_mul]
      congr 1; field_simp [hln.ne', hlog1.ne']
  -- Contradiction: `hrate` says eventually `a < log M n / (n log n)`, while frequently `≤ F (c₀ / √n) / log n`.
  obtain ⟨a, ha1, ha2⟩ := exists_between hrate
  have hev_a := Filter.eventually_lt_of_lt_liminf ha2
  have hfreq_a : ∃ᶠ n : ℕ in atTop, a ≤ F (c₀ / Real.sqrt (n : ℝ)) / (Real.log (n : ℝ) : EReal) :=
    (hbound_freq.and_eventually hev_a).mono fun n ⟨h1, h2⟩ => le_trans h2.le h1
  have ha_le_up := Filter.le_limsup_of_frequently_le hfreq_a (by isBoundedDefault)
  rw [hF_up] at ha_le_up
  exact not_lt_of_ge ha_le_up ha1

end Corollary1

section Corollary2

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- **Corollary 2 (Small-Exponent Reliability Function, Classical Unconstrained)**:
for `R(E)` equal to EITHER `liminf_n` OR `limsup_n` of `n⁻¹ log N(n, e^{-nE}, e^{-nE})`,
`liminf_{E↓0} R(E) / log(1/E) = d_- / 2` and `limsup_{E↓0} R(E) / log(1/E) = d_+ / 2`. -/
theorem corollary2_classical_unconstrained [Nonempty X] (p : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (p x)] :
    let F := fun t => logENat (packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
    let R_lo : ℝ → EReal := fun E =>
      Filter.liminf (fun n : ℕ => logENat (classicalSupCodeSize p n (Real.exp (-(n : ℝ) * E))
        (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop
    let R_hi : ℝ → EReal := fun E =>
      Filter.limsup (fun n : ℕ => logENat (classicalSupCodeSize p n (Real.exp (-(n : ℝ) * E))
        (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop
    (Filter.liminf (fun E => R_lo E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = lowerDim F / (2 : EReal) ∧
     Filter.limsup (fun E => R_lo E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = upperDim F / (2 : EReal)) ∧
    (Filter.liminf (fun E => R_hi E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = lowerDim F / (2 : EReal) ∧
     Filter.limsup (fun E => R_hi E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = upperDim F / (2 : EReal)) := by
  let F : ℝ → EReal := fun t => logENat (packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
  have hF_anti : ∀ a b, 0 < a → a ≤ b → b < 1 → F b ≤ F a := fun a b _ hab _ =>
    logENat_mono (packingNumber_antitone _ hab)
  have hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t := fun t _ _ => by
    have hlog := logENat_mono (one_le_packingNumber (fun x y => classicalHellinger (p x) (p y)) t)
    rw [logENat_one] at hlog; exact hlog
  -- Uniform-in-`n` bounds from Theorem 1 at `s = n * E` (`n / s = 1 / E`).
  obtain ⟨c₀, m₀_up, hc₀, hm₀_up, hbound_up⟩ := theorem1_classical_unconstrained_upper_exp p
  have hup_R : ∀ (useSup : Bool), ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (if useSup then
        Filter.limsup (fun n : ℕ => logENat (classicalSupCodeSize p n (Real.exp (-(n : ℝ) * E))
          (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop
       else
        Filter.liminf (fun n : ℕ => logENat (classicalSupCodeSize p n (Real.exp (-(n : ℝ) * E))
          (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop) ≤
      F (c₀ * Real.sqrt E) + ((0 * Real.log (Real.log (1 / E)) : ℝ) : EReal) := by
    intro useSup
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hm₀_up))] with E ⟨hE0, hE1⟩
    have hinv_ge : m₀_up ≤ 1 / E := by
      rw [one_div, le_inv_comm₀ (lt_of_lt_of_le zero_lt_one hm₀_up) hE0]; exact hE1.le
    have hev_n : ∀ᶠ n : ℕ in atTop,
        logENat (classicalSupCodeSize p n (Real.exp (-(n : ℝ) * E)) (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal) ≤
        F (c₀ * Real.sqrt E) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / E))] with n hn
      have hs1 : 1 ≤ (n : ℝ) * E := by
        have := (div_le_iff₀ hE0).mp hn; linarith
      have hm_eq : (n : ℝ) / ((n : ℝ) * E) = 1 / E := by
        have hn_ne : (n : ℝ) ≠ 0 := by
          have : 0 < 1 / E := by positivity
          linarith
        field_simp [hn_ne, hE0.ne']
      have h1 := hbound_up n ((n : ℝ) * E) hs1 (by rwa [hm_eq])
      rw [hm_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one] at h1
      simpa [neg_mul] using h1
    simp only [zero_mul, EReal.coe_zero, add_zero]
    cases useSup
    · exact le_trans Filter.liminf_le_limsup (Filter.limsup_le_of_le (by isBoundedDefault) hev_n)
    · exact Filter.limsup_le_of_le (by isBoundedDefault) hev_n
  have hlo_R : ∀ (useSup : Bool) (B : ℝ), 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        min (F ((Real.log (1 / E)) ^ 10 * Real.sqrt E)) ((B * Real.log (1 / E) : ℝ) : EReal) -
          ((K * Real.log (Real.log (1 / E)) : ℝ) : EReal) ≤
        (if useSup then
          Filter.limsup (fun n : ℕ => logENat (classicalSupCodeSize p n (Real.exp (-(n : ℝ) * E))
            (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop
         else
          Filter.liminf (fun n : ℕ => logENat (classicalSupCodeSize p n (Real.exp (-(n : ℝ) * E))
            (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop) := by
    intro useSup B hB
    obtain ⟨m₀_lo, K, hm₀_lo, hK, hbound_lo⟩ := theorem1_classical_unconstrained_lower_exp p hB
    refine ⟨K, hK, ?_⟩
    have hm₀_pos : 0 < m₀_lo := lt_of_lt_of_le (Real.exp_pos 10) hm₀_lo
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hm₀_pos)] with E ⟨hE0, hE1⟩
    have hinv_ge : m₀_lo ≤ 1 / E := by
      rw [one_div, le_inv_comm₀ hm₀_pos hE0]; exact hE1.le
    have hev_n : ∀ᶠ n : ℕ in atTop,
        min (F ((Real.log (1 / E)) ^ 10 * Real.sqrt E)) ((B * Real.log (1 / E) : ℝ) : EReal) -
          ((K * Real.log (Real.log (1 / E)) : ℝ) : EReal) ≤
        logENat (classicalSupCodeSize p n (Real.exp (-(n : ℝ) * E)) (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / E))] with n hn
      have hs1 : 1 ≤ (n : ℝ) * E := by
        have := (div_le_iff₀ hE0).mp hn; linarith
      have hm_eq : (n : ℝ) / ((n : ℝ) * E) = 1 / E := by
        have hn_ne : (n : ℝ) ≠ 0 := by
          have : 0 < 1 / E := by positivity
          linarith
        field_simp [hn_ne, hE0.ne']
      have h1 := hbound_lo n ((n : ℝ) * E) hs1 (by rwa [hm_eq])
      dsimp only at h1
      rw [hm_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one] at h1
      simpa [neg_mul] using h1
    cases useSup
    · exact Filter.le_liminf_of_le (by isBoundedDefault) hev_n
    · exact le_trans (Filter.le_liminf_of_le (by isBoundedDefault) hev_n) Filter.liminf_le_limsup
  exact ⟨sandwich_continuous_limits F _ hF_anti hF_nn ⟨c₀, 0, hc₀, le_rfl, hup_R false⟩ (hlo_R false),
    sandwich_continuous_limits F _ hF_anti hF_nn ⟨c₀, 0, hc₀, le_rfl, hup_R true⟩ (hlo_R true)⟩

/-- **Corollary 2 (Small-Exponent Reliability Function, Quantum Unconstrained)**. -/
theorem corollary2_quantum_unconstrained [Nonempty X] {d : ℕ} (hd : 0 < d)
    (ρ : X → DensityMatrix d) :
    let F := fun t => logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) t)
    let R_lo : ℝ → EReal := fun E =>
      Filter.liminf (fun n : ℕ => logENat (quantumSupCodeSize ρ n (Real.exp (-(n : ℝ) * E))
        (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop
    let R_hi : ℝ → EReal := fun E =>
      Filter.limsup (fun n : ℕ => logENat (quantumSupCodeSize ρ n (Real.exp (-(n : ℝ) * E))
        (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop
    (Filter.liminf (fun E => R_lo E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = lowerDim F / (2 : EReal) ∧
     Filter.limsup (fun E => R_lo E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = upperDim F / (2 : EReal)) ∧
    (Filter.liminf (fun E => R_hi E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = lowerDim F / (2 : EReal) ∧
     Filter.limsup (fun E => R_hi E / (Real.log (1 / E) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) = upperDim F / (2 : EReal)) := by
  let F : ℝ → EReal := fun t => logENat (packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) t)
  have hF_anti : ∀ a b, 0 < a → a ≤ b → b < 1 → F b ≤ F a := fun a b _ hab _ =>
    logENat_mono (packingNumber_antitone _ hab)
  have hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t := fun t _ _ => by
    have hlog := logENat_mono (one_le_packingNumber (fun x y => quantumHellinger (ρ x) (ρ y)) t)
    rw [logENat_one] at hlog; exact hlog
  obtain ⟨c₀, m₀_up, hc₀, hm₀_up, hbound_up⟩ := theorem1_quantum_unconstrained_upper_exp ρ
  have hup_R : ∀ (useSup : Bool), ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (if useSup then
        Filter.limsup (fun n : ℕ => logENat (quantumSupCodeSize ρ n (Real.exp (-(n : ℝ) * E))
          (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop
       else
        Filter.liminf (fun n : ℕ => logENat (quantumSupCodeSize ρ n (Real.exp (-(n : ℝ) * E))
          (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop) ≤
      F (c₀ * Real.sqrt E) + ((0 * Real.log (Real.log (1 / E)) : ℝ) : EReal) := by
    intro useSup
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hm₀_up))] with E ⟨hE0, hE1⟩
    have hinv_ge : m₀_up ≤ 1 / E := by
      rw [one_div, le_inv_comm₀ (lt_of_lt_of_le zero_lt_one hm₀_up) hE0]; exact hE1.le
    have hev_n : ∀ᶠ n : ℕ in atTop,
        logENat (quantumSupCodeSize ρ n (Real.exp (-(n : ℝ) * E)) (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal) ≤
        F (c₀ * Real.sqrt E) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / E))] with n hn
      have hs1 : 1 ≤ (n : ℝ) * E := by have := (div_le_iff₀ hE0).mp hn; linarith
      have hm_eq : (n : ℝ) / ((n : ℝ) * E) = 1 / E := by
        have hn_ne : (n : ℝ) ≠ 0 := by
          have : 0 < 1 / E := by positivity
          linarith
        field_simp [hn_ne, hE0.ne']
      have h1 := hbound_up n ((n : ℝ) * E) hs1 (by rwa [hm_eq])
      rw [hm_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one] at h1
      simpa [neg_mul] using h1
    simp only [zero_mul, EReal.coe_zero, add_zero]
    cases useSup
    · exact le_trans Filter.liminf_le_limsup (Filter.limsup_le_of_le (by isBoundedDefault) hev_n)
    · exact Filter.limsup_le_of_le (by isBoundedDefault) hev_n
  have hlo_R : ∀ (useSup : Bool) (B : ℝ), 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ E in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        min (F ((Real.log (1 / E)) ^ 10 * Real.sqrt E)) ((B * Real.log (1 / E) : ℝ) : EReal) -
          ((K * Real.log (Real.log (1 / E)) : ℝ) : EReal) ≤
        (if useSup then
          Filter.limsup (fun n : ℕ => logENat (quantumSupCodeSize ρ n (Real.exp (-(n : ℝ) * E))
            (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop
         else
          Filter.liminf (fun n : ℕ => logENat (quantumSupCodeSize ρ n (Real.exp (-(n : ℝ) * E))
            (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal)) atTop) := by
    intro useSup B hB
    obtain ⟨m₀_lo, K, hm₀_lo, hK, hbound_lo⟩ := theorem1_quantum_unconstrained_lower_exp hd ρ hB
    refine ⟨K, hK, ?_⟩
    have hm₀_pos : 0 < m₀_lo := lt_of_lt_of_le (Real.exp_pos 10) hm₀_lo
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hm₀_pos)] with E ⟨hE0, hE1⟩
    have hinv_ge : m₀_lo ≤ 1 / E := by
      rw [one_div, le_inv_comm₀ hm₀_pos hE0]; exact hE1.le
    have hev_n : ∀ᶠ n : ℕ in atTop,
        min (F ((Real.log (1 / E)) ^ 10 * Real.sqrt E)) ((B * Real.log (1 / E) : ℝ) : EReal) -
          ((K * Real.log (Real.log (1 / E)) : ℝ) : EReal) ≤
        logENat (quantumSupCodeSize ρ n (Real.exp (-(n : ℝ) * E)) (Real.exp (-(n : ℝ) * E))) / ((n : ℝ) : EReal) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / E))] with n hn
      have hs1 : 1 ≤ (n : ℝ) * E := by have := (div_le_iff₀ hE0).mp hn; linarith
      have hm_eq : (n : ℝ) / ((n : ℝ) * E) = 1 / E := by
        have hn_ne : (n : ℝ) ≠ 0 := by
          have : 0 < 1 / E := by positivity
          linarith
        field_simp [hn_ne, hE0.ne']
      have h1 := hbound_lo n ((n : ℝ) * E) hs1 (by rwa [hm_eq])
      dsimp only at h1
      rw [hm_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one] at h1
      simpa [neg_mul] using h1
    cases useSup
    · exact Filter.le_liminf_of_le (by isBoundedDefault) hev_n
    · exact le_trans (Filter.le_liminf_of_le (by isBoundedDefault) hev_n) Filter.liminf_le_limsup
  exact ⟨sandwich_continuous_limits F _ hF_anti hF_nn ⟨c₀, 0, hc₀, le_rfl, hup_R false⟩ (hlo_R false),
    sandwich_continuous_limits F _ hF_anti hF_nn ⟨c₀, 0, hc₀, le_rfl, hup_R true⟩ (hlo_R true)⟩

end Corollary2

section Corollary3

/-- Algebraic Hellinger sandwich from product affinity `A₁₂ = A₁ * A₂`:
if `h_i² = 2 - 2 A_i` with `0 ≤ A_i ≤ 1` and `h_i ≥ 0`, then
`max h₁ h₂ ≤ h₁₂ ≤ √(h₁² + h₂²)`. -/
lemma hellinger_product_bounds {h₁ h₂ h₁₂ A₁ A₂ : ℝ}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hh₁₂ : 0 ≤ h₁₂)
    (hA₁0 : 0 ≤ A₁) (hA₁1 : A₁ ≤ 1) (hA₂0 : 0 ≤ A₂) (hA₂1 : A₂ ≤ 1)
    (heq₁ : h₁ ^ 2 = 2 - 2 * A₁) (heq₂ : h₂ ^ 2 = 2 - 2 * A₂)
    (heq₁₂ : h₁₂ ^ 2 = 2 - 2 * (A₁ * A₂)) :
    max h₁ h₂ ≤ h₁₂ ∧ h₁₂ ≤ Real.sqrt (h₁ ^ 2 + h₂ ^ 2) := by
  constructor
  · refine max_le ?_ ?_
    · have hsq : h₁ ^ 2 ≤ h₁₂ ^ 2 := by nlinarith
      nlinarith
    · have hsq : h₂ ^ 2 ≤ h₁₂ ^ 2 := by nlinarith
      nlinarith
  · have hsq : h₁₂ ^ 2 ≤ h₁ ^ 2 + h₂ ^ 2 := by nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hh₁₂] at h1

/-- Classical affinity multiplies on `Measure.prod`. -/
lemma classicalAffinity_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ ν₁ : Measure Ω₁) (μ₂ ν₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    classicalAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      classicalAffinity μ₁ ν₁ * classicalAffinity μ₂ ν₂ := by
  let η₁ := halfMean μ₁ ν₁
  let η₂ := halfMean μ₂ ν₂
  haveI : IsProbabilityMeasure η₁ := halfMean_isProbabilityMeasure μ₁ ν₁
  haveI : IsProbabilityMeasure η₂ := halfMean_isProbabilityMeasure μ₂ ν₂
  have hμ₁ : μ₁ ≪ η₁ := absolutelyContinuous_halfMean_left μ₁ ν₁
  have hν₁ : ν₁ ≪ η₁ := absolutelyContinuous_halfMean_right μ₁ ν₁
  have hμ₂ : μ₂ ≪ η₂ := absolutelyContinuous_halfMean_left μ₂ ν₂
  have hν₂ : ν₂ ≪ η₂ := absolutelyContinuous_halfMean_right μ₂ ν₂
  have hμ₁₂ : μ₁.prod μ₂ ≪ η₁.prod η₂ := hμ₁.prod hμ₂
  have hν₁₂ : ν₁.prod ν₂ ≪ η₁.prod η₂ := hν₁.prod hν₂
  rw [classicalAffinity_eq_of_dominating _ _ (η₁.prod η₂) hμ₁₂ hν₁₂]
  have hrn_μ : (μ₁.prod μ₂).rnDeriv (η₁.prod η₂) =ᵐ[η₁.prod η₂]
      fun ω : Ω₁ × Ω₂ => μ₁.rnDeriv η₁ ω.1 * μ₂.rnDeriv η₂ ω.2 := by
    have hwd : μ₁.prod μ₂ = (η₁.prod η₂).withDensity
        (fun ω : Ω₁ × Ω₂ => μ₁.rnDeriv η₁ ω.1 * μ₂.rnDeriv η₂ ω.2) := by
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict,
        lintegral_prod_mul (Measure.measurable_rnDeriv μ₁ η₁).aemeasurable (Measure.measurable_rnDeriv μ₂ η₂).aemeasurable,
        ← withDensity_apply _ hs, ← withDensity_apply _ ht,
        Measure.withDensity_rnDeriv_eq μ₁ η₁ hμ₁, Measure.withDensity_rnDeriv_eq μ₂ η₂ hμ₂]
    have hmeas : Measurable (fun ω : Ω₁ × Ω₂ => μ₁.rnDeriv η₁ ω.1 * μ₂.rnDeriv η₂ ω.2) :=
      ((Measure.measurable_rnDeriv μ₁ η₁).comp measurable_fst).mul
        ((Measure.measurable_rnDeriv μ₂ η₂).comp measurable_snd)
    rw [hwd]; exact Measure.rnDeriv_withDensity (η₁.prod η₂) hmeas
  have hrn_ν : (ν₁.prod ν₂).rnDeriv (η₁.prod η₂) =ᵐ[η₁.prod η₂]
      fun ω : Ω₁ × Ω₂ => ν₁.rnDeriv η₁ ω.1 * ν₂.rnDeriv η₂ ω.2 := by
    have hwd : ν₁.prod ν₂ = (η₁.prod η₂).withDensity
        (fun ω : Ω₁ × Ω₂ => ν₁.rnDeriv η₁ ω.1 * ν₂.rnDeriv η₂ ω.2) := by
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict,
        lintegral_prod_mul (Measure.measurable_rnDeriv ν₁ η₁).aemeasurable (Measure.measurable_rnDeriv ν₂ η₂).aemeasurable,
        ← withDensity_apply _ hs, ← withDensity_apply _ ht,
        Measure.withDensity_rnDeriv_eq ν₁ η₁ hν₁, Measure.withDensity_rnDeriv_eq ν₂ η₂ hν₂]
    have hmeas : Measurable (fun ω : Ω₁ × Ω₂ => ν₁.rnDeriv η₁ ω.1 * ν₂.rnDeriv η₂ ω.2) :=
      ((Measure.measurable_rnDeriv ν₁ η₁).comp measurable_fst).mul
        ((Measure.measurable_rnDeriv ν₂ η₂).comp measurable_snd)
    rw [hwd]; exact Measure.rnDeriv_withDensity (η₁.prod η₂) hmeas
  have hae : (fun ω : Ω₁ × Ω₂ => Real.sqrt (((μ₁.prod μ₂).rnDeriv (η₁.prod η₂) ω).toReal *
        ((ν₁.prod ν₂).rnDeriv (η₁.prod η₂) ω).toReal)) =ᵐ[η₁.prod η₂]
      fun ω : Ω₁ × Ω₂ =>
        Real.sqrt ((μ₁.rnDeriv η₁ ω.1).toReal * (ν₁.rnDeriv η₁ ω.1).toReal) *
        Real.sqrt ((μ₂.rnDeriv η₂ ω.2).toReal * (ν₂.rnDeriv η₂ ω.2).toReal) := by
    filter_upwards [hrn_μ, hrn_ν] with ω h1 h2
    rw [h1, h2, ENNReal.toReal_mul, ENNReal.toReal_mul]
    rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    congr 1; ring
  rw [integral_congr_ae hae]
  exact integral_prod_mul
    (f := fun ω₁ => Real.sqrt ((μ₁.rnDeriv η₁ ω₁).toReal * (ν₁.rnDeriv η₁ ω₁).toReal))
    (g := fun ω₂ => Real.sqrt ((μ₂.rnDeriv η₂ ω₂).toReal * (ν₂.rnDeriv η₂ ω₂).toReal))

/-- Kronecker product of two density matrices `ρ₁ : DensityMatrix d₁` and `ρ₂ : DensityMatrix d₂`
as a `DensityMatrix (d₁ * d₂)`. -/
noncomputable def kronDensityMatrix {d₁ d₂ : ℕ} (ρ₁ : DensityMatrix d₁) (ρ₂ : DensityMatrix d₂) :
    DensityMatrix (d₁ * d₂) where
  mat := Matrix.of fun i j =>
    let a := finProdFinEquiv.symm i
    let b := finProdFinEquiv.symm j
    ρ₁.mat a.1 b.1 * ρ₂.mat a.2 b.2
  posSemidef := by
    let S₁ := posSemidefSqrt ρ₁.posSemidef
    let S₂ := posSemidefSqrt ρ₂.posSemidef
    let S : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := Matrix.of fun i j =>
      let a := finProdFinEquiv.symm i
      let b := finProdFinEquiv.symm j
      S₁ a.1 b.1 * S₂ a.2 b.2
    have hprod : Matrix.of (fun i j : Fin (d₁ * d₂) =>
        let a := finProdFinEquiv.symm i
        let b := finProdFinEquiv.symm j
        ρ₁.mat a.1 b.1 * ρ₂.mat a.2 b.2) = S * Sᴴ := by
      ext i j
      simp only [S, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
      have heq : ∑ k : Fin (d₁ * d₂),
          S₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1 *
            S₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2 *
          (star (S₁ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1) *
            star (S₂ (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2)) =
          (∑ k₁ : Fin d₁, S₁ (finProdFinEquiv.symm i).1 k₁ * S₁ᴴ k₁ (finProdFinEquiv.symm j).1) *
          (∑ k₂ : Fin d₂, S₂ (finProdFinEquiv.symm i).2 k₂ * S₂ᴴ k₂ (finProdFinEquiv.symm j).2) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_apply]; ring
      rw [heq]
      have h1 : ∑ k₁ : Fin d₁, S₁ (finProdFinEquiv.symm i).1 k₁ * S₁ᴴ k₁ (finProdFinEquiv.symm j).1 =
          ρ₁.mat (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 := by
        have h := congrFun (congrFun (by rw [(posSemidefSqrt_isHermitian ρ₁.posSemidef).eq, posSemidefSqrt_mul_self ρ₁.posSemidef] : S₁ * S₁ᴴ = ρ₁.mat) (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm j).1
        simpa [Matrix.mul_apply] using h
      have h2 : ∑ k₂ : Fin d₂, S₂ (finProdFinEquiv.symm i).2 k₂ * S₂ᴴ k₂ (finProdFinEquiv.symm j).2 =
          ρ₂.mat (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
        have h := congrFun (congrFun (by rw [(posSemidefSqrt_isHermitian ρ₂.posSemidef).eq, posSemidefSqrt_mul_self ρ₂.posSemidef] : S₂ * S₂ᴴ = ρ₂.mat) (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
        simpa [Matrix.mul_apply] using h
      rw [h1, h2]
    rw [hprod]
    have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same S
    rwa [Matrix.mul_one] at h
  trace_one := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have h1 : ∑ a : Fin d₁, ∑ b : Fin d₂, ρ₁.mat a a * ρ₂.mat b b =
        (∑ a : Fin d₁, ρ₁.mat a a) * (∑ b : Fin d₂, ρ₂.mat b b) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    simp only [Equiv.symm_apply_apply]
    rw [h1]
    have ht1 : ∑ a : Fin d₁, ρ₁.mat a a = 1 := ρ₁.trace_one
    have ht2 : ∑ b : Fin d₂, ρ₂.mat b b = 1 := ρ₂.trace_one
    rw [ht1, ht2, mul_one]

set_option maxHeartbeats 600000 in
/-- Quantum affinity multiplies on `kronDensityMatrix`. -/
lemma quantumAffinity_kron {d₁ d₂ : ℕ} (ρ₁ σ₁ : DensityMatrix d₁) (ρ₂ σ₂ : DensityMatrix d₂) :
    quantumAffinity (kronDensityMatrix ρ₁ ρ₂) (kronDensityMatrix σ₁ σ₂) =
      quantumAffinity ρ₁ σ₁ * quantumAffinity ρ₂ σ₂ := by
  -- Use uniqueness of PSD square root: `√(ρ₁ ⊗ ρ₂) = √ρ₁ ⊗ √ρ₂`!
  -- Actually even simpler: directly prove `posSemidefSqrt (kronDensityMatrix ρ₁ ρ₂).posSemidef = kron(√ρ₁, √ρ₂)`
  -- by checking `X.PosSemidef`, `X * X = kron(ρ₁, ρ₂)` and using `huniq`?
  -- Let's prove `posSemidef_sq_eq_imp_eq` directly in 10 lines via eigenvalues!
  have huniq : ∀ {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ),
      X.PosSemidef → Y.PosSemidef → X * X = Y * Y → X = Y := by
    intro d X Y hX hY hsq
    set U : Matrix (Fin d) (Fin d) ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    set V : Matrix (Fin d) (Fin d) ℂ := (hY.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    set W := Uᴴ * V
    set x := hX.isHermitian.eigenvalues
    set y := hY.isHermitian.eigenvalues
    have hX2 : X * X = U * Matrix.diagonal (fun a => ((x a ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      have hspec : X = U * Matrix.diagonal (fun a => (x a : ℂ)) * Uᴴ := spectral_decomp_gen hX.isHermitian
      rw [hspec]
      calc
        U * Matrix.diagonal (fun a => (x a : ℂ)) * Uᴴ * (U * Matrix.diagonal (fun a => (x a : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun a => (x a : ℂ)) * ((Uᴴ * U) * Matrix.diagonal (fun a => (x a : ℂ)))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun a => ((x a ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [unitary_conjTranspose_mul hX.isHermitian, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              congr 2; congr 1; funext a; push_cast; ring
    have hY2 : Y * Y = V * Matrix.diagonal (fun b => ((y b ^ 2 : ℝ) : ℂ)) * Vᴴ := by
      have hspec : Y = V * Matrix.diagonal (fun b => (y b : ℂ)) * Vᴴ := spectral_decomp_gen hY.isHermitian
      rw [hspec]
      calc
        V * Matrix.diagonal (fun b => (y b : ℂ)) * Vᴴ * (V * Matrix.diagonal (fun b => (y b : ℂ)) * Vᴴ)
          = V * (Matrix.diagonal (fun b => (y b : ℂ)) * ((Vᴴ * V) * Matrix.diagonal (fun b => (y b : ℂ)))) * Vᴴ := by
              simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun b => ((y b ^ 2 : ℝ) : ℂ)) * Vᴴ := by
              rw [unitary_conjTranspose_mul hY.isHermitian, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              congr 2; congr 1; funext b; push_cast; ring
    have hW_zero : ∀ a b, x a ≠ y b → W a b = 0 := by
      intro a b hne
      have h1 : (Uᴴ * (X * X) * V) a b = (Uᴴ * (Y * Y) * V) a b := by rw [hsq]
      have hl : Uᴴ * (X * X) * V = Matrix.diagonal (fun i => ((x i ^ 2 : ℝ) : ℂ)) * W := by
        rw [hX2]
        calc
          Uᴴ * (U * Matrix.diagonal (fun i => ((x i ^ 2 : ℝ) : ℂ)) * Uᴴ) * V
            = (Uᴴ * U) * Matrix.diagonal (fun i => ((x i ^ 2 : ℝ) : ℂ)) * (Uᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => ((x i ^ 2 : ℝ) : ℂ)) * W := by rw [unitary_conjTranspose_mul hX.isHermitian, Matrix.one_mul]
      have hr : Uᴴ * (Y * Y) * V = W * Matrix.diagonal (fun j => ((y j ^ 2 : ℝ) : ℂ)) := by
        rw [hY2]
        calc
          Uᴴ * (V * Matrix.diagonal (fun j => ((y j ^ 2 : ℝ) : ℂ)) * Vᴴ) * V
            = (Uᴴ * V) * (Matrix.diagonal (fun j => ((y j ^ 2 : ℝ) : ℂ)) * (Vᴴ * V)) := by simp only [Matrix.mul_assoc]
          _ = W * Matrix.diagonal (fun j => ((y j ^ 2 : ℝ) : ℂ)) := by rw [unitary_conjTranspose_mul hY.isHermitian, Matrix.mul_one]
      rw [hl, hr, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
      have hsub : (((x a ^ 2 - y b ^ 2 : ℝ) : ℂ)) * W a b = 0 := by
        push_cast at h1 ⊢; linear_combination h1
      have hne_sq : x a ^ 2 - y b ^ 2 ≠ 0 := by
        have hx0 := hX.eigenvalues_nonneg a
        have hy0 := hY.eigenvalues_nonneg b
        intro h0
        have : (x a - y b) * (x a + y b) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact hne (by linarith)
        · exact hne (by linarith)
      exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr hne_sq)
    have hUXV : Uᴴ * X * V = Uᴴ * Y * V := by
      have hl : Uᴴ * X * V = Matrix.diagonal (fun i => (x i : ℂ)) * W := by
        have hspec : X = U * Matrix.diagonal (fun i => (x i : ℂ)) * Uᴴ := spectral_decomp_gen hX.isHermitian
        rw [hspec]
        calc
          Uᴴ * (U * Matrix.diagonal (fun i => (x i : ℂ)) * Uᴴ) * V
            = (Uᴴ * U) * Matrix.diagonal (fun i => (x i : ℂ)) * (Uᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (x i : ℂ)) * W := by rw [unitary_conjTranspose_mul hX.isHermitian, Matrix.one_mul]
      have hr : Uᴴ * Y * V = W * Matrix.diagonal (fun j => (y j : ℂ)) := by
        have hspec : Y = V * Matrix.diagonal (fun j => (y j : ℂ)) * Vᴴ := spectral_decomp_gen hY.isHermitian
        rw [hspec]
        calc
          Uᴴ * (V * Matrix.diagonal (fun j => (y j : ℂ)) * Vᴴ) * V
            = (Uᴴ * V) * (Matrix.diagonal (fun j => (y j : ℂ)) * (Vᴴ * V)) := by simp only [Matrix.mul_assoc]
          _ = W * Matrix.diagonal (fun j => (y j : ℂ)) := by rw [unitary_conjTranspose_mul hY.isHermitian, Matrix.mul_one]
      rw [hl, hr]
      ext a b
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hab : x a = y b
      · rw [hab, mul_comm]
      · simp [hW_zero a b hab]
    calc
      X = U * (Uᴴ * X * V) * Vᴴ := by
        calc
          X = (U * Uᴴ) * X * (V * Vᴴ) := by
            rw [unitary_mul_conjTranspose_gen hX.isHermitian, unitary_mul_conjTranspose_gen hY.isHermitian,
              Matrix.one_mul, Matrix.mul_one]
          _ = U * (Uᴴ * X * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Uᴴ * Y * V) * Vᴴ := by rw [hUXV]
      _ = Y := by
        calc
          U * (Uᴴ * Y * V) * Vᴴ = (U * Uᴴ) * Y * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
          _ = Y := by
            rw [unitary_mul_conjTranspose_gen hX.isHermitian, unitary_mul_conjTranspose_gen hY.isHermitian,
              Matrix.one_mul, Matrix.mul_one]
  -- Helper: Kronecker product of two PSD square roots equals `posSemidefSqrt (kronDensityMatrix ...).posSemidef`.
  have hsqrt_kron : ∀ (τ₁ : DensityMatrix d₁) (τ₂ : DensityMatrix d₂),
      posSemidefSqrt (kronDensityMatrix τ₁ τ₂).posSemidef =
      Matrix.of fun i j =>
        posSemidefSqrt τ₁.posSemidef (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        posSemidefSqrt τ₂.posSemidef (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
    intro τ₁ τ₂
    let K : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := Matrix.of fun i j =>
      posSemidefSqrt τ₁.posSemidef (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      posSemidefSqrt τ₂.posSemidef (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    have hK_psd : K.PosSemidef := by
      let T₁ := posSemidefSqrt (posSemidefSqrt_posSemidef τ₁.posSemidef)
      let T₂ := posSemidefSqrt (posSemidefSqrt_posSemidef τ₂.posSemidef)
      let T : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := Matrix.of fun i j =>
        T₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        T₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      have hprod : K = T * Tᴴ := by
        ext i j
        simp only [K, T, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        have hfac : ∑ k₁ : Fin d₁, ∑ k₂ : Fin d₂,
            T₁ (finProdFinEquiv.symm i).1 k₁ * T₂ (finProdFinEquiv.symm i).2 k₂ *
              (star (T₁ (finProdFinEquiv.symm j).1 k₁) * star (T₂ (finProdFinEquiv.symm j).2 k₂)) =
            (∑ k₁ : Fin d₁, T₁ (finProdFinEquiv.symm i).1 k₁ * T₁ᴴ k₁ (finProdFinEquiv.symm j).1) *
            (∑ k₂ : Fin d₂, T₂ (finProdFinEquiv.symm i).2 k₂ * T₂ᴴ k₂ (finProdFinEquiv.symm j).2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
          simp only [Matrix.conjTranspose_apply]; ring
        simp only [Equiv.symm_apply_apply]
        rw [hfac]
        have h1 := congrFun (congrFun (by rw [(posSemidefSqrt_isHermitian _).eq, posSemidefSqrt_mul_self _] : T₁ * T₁ᴴ = posSemidefSqrt τ₁.posSemidef) (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm j).1
        have h2 := congrFun (congrFun (by rw [(posSemidefSqrt_isHermitian _).eq, posSemidefSqrt_mul_self _] : T₂ * T₂ᴴ = posSemidefSqrt τ₂.posSemidef) (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
        simp only [Matrix.mul_apply] at h1 h2
        rw [h1, h2]
      rw [hprod]
      have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same T
      rwa [Matrix.mul_one] at h
    have hK_sq : K * K = (kronDensityMatrix τ₁ τ₂).mat := by
      ext i j
      simp only [K, kronDensityMatrix, Matrix.mul_apply, Matrix.of_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      have hfac : ∑ k₁ : Fin d₁, ∑ k₂ : Fin d₂,
          posSemidefSqrt τ₁.posSemidef (finProdFinEquiv.symm i).1 k₁ *
            posSemidefSqrt τ₂.posSemidef (finProdFinEquiv.symm i).2 k₂ *
          (posSemidefSqrt τ₁.posSemidef k₁ (finProdFinEquiv.symm j).1 *
            posSemidefSqrt τ₂.posSemidef k₂ (finProdFinEquiv.symm j).2) =
          (∑ k₁ : Fin d₁, posSemidefSqrt τ₁.posSemidef (finProdFinEquiv.symm i).1 k₁ *
            posSemidefSqrt τ₁.posSemidef k₁ (finProdFinEquiv.symm j).1) *
          (∑ k₂ : Fin d₂, posSemidefSqrt τ₂.posSemidef (finProdFinEquiv.symm i).2 k₂ *
            posSemidefSqrt τ₂.posSemidef k₂ (finProdFinEquiv.symm j).2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => by ring
      rw [hfac]
      have h1 := congrFun (congrFun (posSemidefSqrt_mul_self τ₁.posSemidef) (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm j).1
      have h2 := congrFun (congrFun (posSemidefSqrt_mul_self τ₂.posSemidef) (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
      simpa [Matrix.mul_apply] using congrArg₂ (· * ·) h1 h2
    exact huniq _ _ (posSemidefSqrt_posSemidef _) hK_psd (by rw [posSemidefSqrt_mul_self, hK_sq])
  unfold quantumAffinity
  rw [hsqrt_kron ρ₁ ρ₂, hsqrt_kron σ₁ σ₂]
  have htr : ((Matrix.of fun i j : Fin (d₁ * d₂) =>
        posSemidefSqrt ρ₁.posSemidef (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        posSemidefSqrt ρ₂.posSemidef (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) *
      (Matrix.of fun i j : Fin (d₁ * d₂) =>
        posSemidefSqrt σ₁.posSemidef (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        posSemidefSqrt σ₂.posSemidef (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)).trace =
      (posSemidefSqrt ρ₁.posSemidef * posSemidefSqrt σ₁.posSemidef).trace *
      (posSemidefSqrt ρ₂.posSemidef * posSemidefSqrt σ₂.posSemidef).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Equiv.symm_apply_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => by ring
  rw [htr, Complex.mul_re, quantumAffinity_im ρ₁ σ₁, quantumAffinity_im ρ₂ σ₂, mul_zero, sub_zero]

/-- **Corollary 3 (Parallel Product of Two Unconstrained Classical Channels)**:
for two unconstrained classical channels `p₁, p₂`, write `gᵢ(t) = log Pᵢ(t) / log (1/t)`.
1. For the parallel product `p₁₂ (x₁, x₂) = (p₁ x₁).prod (p₂ x₂)`, the lower and upper
   coefficients at fixed tolerances equal `(1/2) liminf_{t↓0} (g₁ t + g₂ t)` and
   `(1/2) limsup_{t↓0} (g₁ t + g₂ t)`.
2. When the individual lower coefficients `d₁/2, d₂/2` are finite, the lower coefficient is
   additive iff some common sequence `t_k ↓ 0` realizes both `d₁` and `d₂`.
3. When both individual lower coefficients are `0`, the parallel product has a strictly
   positive lower coefficient iff no such common sequence exists. -/
theorem corollary3_parallel_classical {X₁ X₂ Ω₁ Ω₂ : Type*}
    [Nonempty X₁] [Nonempty X₂] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (p₁ : X₁ → Measure Ω₁) [∀ x, IsProbabilityMeasure (p₁ x)]
    (p₂ : X₂ → Measure Ω₂) [∀ x, IsProbabilityMeasure (p₂ x)]
    {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) (hsum : eps₁ + eps₂ < 1) :
    let p₁₂ : X₁ × X₂ → Measure (Ω₁ × Ω₂) := fun x => (p₁ x.1).prod (p₂ x.2)
    let g₁ : ℝ → EReal := fun t => logENat (packingNumber (fun x y => classicalHellinger (p₁ x) (p₁ y)) t) / (Real.log (1 / t) : EReal)
    let g₂ : ℝ → EReal := fun t => logENat (packingNumber (fun x y => classicalHellinger (p₂ x) (p₂ y)) t) / (Real.log (1 / t) : EReal)
    let C_lo := Filter.liminf (fun n => logENat (classicalSupCodeSize p₁₂ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop
    let C_hi := Filter.limsup (fun n => logENat (classicalSupCodeSize p₁₂ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop
    C_lo = Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) ∧
    C_hi = Filter.limsup (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) ∧
    (∀ d₁ d₂ : ℝ, Filter.liminf g₁ (nhdsWithin 0 (Set.Ioi 0)) = (d₁ : EReal) →
      Filter.liminf g₂ (nhdsWithin 0 (Set.Ioi 0)) = (d₂ : EReal) →
      (C_lo = ((d₁ : EReal) / (2 : EReal) + (d₂ : EReal) / (2 : EReal)) ↔
        ∃ seq : ℕ → ℝ, (∀ k, 0 < seq k) ∧ Tendsto seq atTop (nhds 0) ∧
          Tendsto (fun k => g₁ (seq k)) atTop (nhds (d₁ : EReal)) ∧
          Tendsto (fun k => g₂ (seq k)) atTop (nhds (d₂ : EReal)))) ∧
    (Filter.liminf g₁ (nhdsWithin 0 (Set.Ioi 0)) = 0 →
     Filter.liminf g₂ (nhdsWithin 0 (Set.Ioi 0)) = 0 →
     (0 < C_lo ↔ ¬ ∃ seq : ℕ → ℝ, (∀ k, 0 < seq k) ∧ Tendsto seq atTop (nhds 0) ∧
       Tendsto (fun k => g₁ (seq k)) atTop (nhds 0) ∧
       Tendsto (fun k => g₂ (seq k)) atTop (nhds 0))) := by
  let p₁₂ : X₁ × X₂ → Measure (Ω₁ × Ω₂) := fun x => (p₁ x.1).prod (p₂ x.2)
  haveI : ∀ x : X₁ × X₂, IsProbabilityMeasure (p₁₂ x) := fun x => inferInstance
  let h₁ := fun x y => classicalHellinger (p₁ x) (p₁ y)
  let h₂ := fun x y => classicalHellinger (p₂ x) (p₂ y)
  let h₁₂ := fun x y => classicalHellinger (p₁₂ x) (p₁₂ y)
  let F₁ := fun t => logENat (packingNumber h₁ t)
  let F₂ := fun t => logENat (packingNumber h₂ t)
  let F₁₂ := fun t => logENat (packingNumber h₁₂ t)
  let g₁ := fun t => F₁ t / (Real.log (1 / t) : EReal)
  let g₂ := fun t => F₂ t / (Real.log (1 / t) : EReal)
  -- Step 1: `P₁(t) * P₂(t) ≤ P₁₂(t) ≤ P₁(t/3) * P₂(t/3)`.
  have hpack : ∀ t > 0, packingNumber h₁ t * packingNumber h₂ t ≤ packingNumber h₁₂ t ∧
      packingNumber h₁₂ t ≤ packingNumber h₁ (t / 3) * packingNumber h₂ (t / 3) := fun t ht =>
    parallel_packing_sandwich h₁ h₂ h₁₂
      (fun x y => classicalHellinger_nonneg _ _) (fun x y => classicalHellinger_nonneg _ _)
      (fun x => classicalHellinger_self _) (fun x => classicalHellinger_self _)
      (fun x y => classicalHellinger_symm _ _) (fun x y => classicalHellinger_symm _ _)
      (fun x y z => classicalHellinger_triangle _ _ _) (fun x y z => classicalHellinger_triangle _ _ _)
      (fun a b => (hellinger_product_bounds (classicalHellinger_nonneg _ _) (classicalHellinger_nonneg _ _)
        (classicalHellinger_nonneg _ _) (classicalAffinity_nonneg _ _) (classicalAffinity_le_one _ _)
        (classicalAffinity_nonneg _ _) (classicalAffinity_le_one _ _)
        (classicalHellinger_sq _ _) (classicalHellinger_sq _ _)
        (by rw [classicalHellinger_sq, classicalAffinity_prod])).1)
      (fun a b => (hellinger_product_bounds (classicalHellinger_nonneg _ _) (classicalHellinger_nonneg _ _)
        (classicalHellinger_nonneg _ _) (classicalAffinity_nonneg _ _) (classicalAffinity_le_one _ _)
        (classicalAffinity_nonneg _ _) (classicalAffinity_le_one _ _)
        (classicalHellinger_sq _ _) (classicalHellinger_sq _ _)
        (by rw [classicalHellinger_sq, classicalAffinity_prod])).2) ht
  -- Step 2: `lowerDim F₁₂ = liminf (g₁ + g₂)` and `upperDim F₁₂ = limsup (g₁ + g₂)`.
  have hF_sum : ∀ t, 0 < t → t < 1 →
      F₁ t + F₂ t ≤ F₁₂ t ∧ F₁₂ t ≤ F₁ (t / 3) + F₂ (t / 3) := by
    intro t ht0 _
    have h1 := logENat_mono (hpack t ht0).1
    have h2 := logENat_mono (hpack t ht0).2
    have hP1 : (1 : ENat) ≤ packingNumber h₁ t := one_le_packingNumber h₁ t
    have hP2 : (1 : ENat) ≤ packingNumber h₂ t := one_le_packingNumber h₂ t
    have hP1' : (1 : ENat) ≤ packingNumber h₁ (t / 3) := one_le_packingNumber h₁ (t / 3)
    have hP2' : (1 : ENat) ≤ packingNumber h₂ (t / 3) := one_le_packingNumber h₂ (t / 3)
    have hlog_mul : ∀ a b : ENat, (1 : ENat) ≤ a → (1 : ENat) ≤ b → logENat (a * b) = logENat a + logENat b := by
      intro a b ha hb
      cases a with
      | top =>
        have hb0 : b ≠ 0 := fun h0 => by rw [h0] at hb; exact absurd hb (by decide)
        rw [ENat.top_mul hb0, logENat_top]
        cases b with
        | top => simp [logENat_top]
        | coe k => rw [logENat_coe, EReal.top_add_coe]
      | coe j =>
        have hj0 : (j : ENat) ≠ 0 := fun h0 => by rw [h0] at ha; exact absurd ha (by decide)
        cases b with
        | top => rw [ENat.mul_top hj0, logENat_top, logENat_coe, EReal.coe_add_top]
        | coe k =>
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.cast_le.mp ha)
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.cast_le.mp hb)
          rw [← Nat.cast_mul, logENat_coe, logENat_coe, logENat_coe, ← EReal.coe_add]
          congr 1; push_cast; exact Real.log_mul hj_pos.ne' hk_pos.ne'
    rw [hlog_mul _ _ hP1 hP2] at h1
    rw [hlog_mul _ _ hP1' hP2'] at h2
    exact ⟨h1, h2⟩
  have hFsum_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F₁ t + F₂ t := fun t _ _ =>
    add_nonneg (by have h := logENat_mono (one_le_packingNumber h₁ t); rw [logENat_one] at h; exact h)
      (by have h := logENat_mono (one_le_packingNumber h₂ t); rw [logENat_one] at h; exact h)
  have hresc := lowerDim_rescale (fun t => F₁ t + F₂ t) hFsum_nn (by norm_num : (0 : ℝ) < 1 / 3)
  have hF_div_sum : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (F₁ t + F₂ t) / (Real.log (1 / t) : EReal) = g₁ t + g₂ t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
    have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
    have h1nn : 0 ≤ F₁ t := by have h := logENat_mono (one_le_packingNumber h₁ t); rw [logENat_one] at h; exact h
    have h2nn : 0 ≤ F₂ t := by have h := logENat_mono (one_le_packingNumber h₂ t); rw [logENat_one] at h; exact h
    exact ereal_add_div_coe h1nn h2nn hlog
  have hdim_eq : lowerDim F₁₂ = Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) ∧
      upperDim F₁₂ = Filter.limsup (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) := by
    have h1 : lowerDim (fun t => F₁ t + F₂ t) = Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) :=
      Filter.liminf_congr hF_div_sum
    have h2 : upperDim (fun t => F₁ t + F₂ t) = Filter.limsup (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) :=
      Filter.limsup_congr hF_div_sum
    have hle1 : lowerDim (fun t => F₁ t + F₂ t) ≤ lowerDim F₁₂ := by
      refine Filter.liminf_le_liminf ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
      have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      exact ereal_div_le_div_of_le hlog (hF_sum t ht0 (by linarith)).1
    have hle2 : lowerDim F₁₂ ≤ lowerDim (fun t => F₁ (1 / 3 * t) + F₂ (1 / 3 * t)) := by
      refine Filter.liminf_le_liminf ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
      have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      have h := (hF_sum t ht0 (by linarith)).2
      rw [show t / 3 = 1 / 3 * t by ring] at h
      exact ereal_div_le_div_of_le hlog h
    have hup1 : upperDim (fun t => F₁ t + F₂ t) ≤ upperDim F₁₂ := by
      refine Filter.limsup_le_limsup ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
      have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      exact ereal_div_le_div_of_le hlog (hF_sum t ht0 (by linarith)).1
    have hup2 : upperDim F₁₂ ≤ upperDim (fun t => F₁ (1 / 3 * t) + F₂ (1 / 3 * t)) := by
      refine Filter.limsup_le_limsup ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
      have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      have h := (hF_sum t ht0 (by linarith)).2
      rw [show t / 3 = 1 / 3 * t by ring] at h
      exact ereal_div_le_div_of_le hlog h
    rw [hresc.1] at hle2; rw [hresc.2] at hup2
    exact ⟨by rw [← h1]; exact le_antisymm hle2 hle1, by rw [← h2]; exact le_antisymm hup2 hup1⟩
  -- Step 3: Apply Corollary 1 and `liminf_add_eq_iff_common_seq`!
  have hcor1 := corollary1_classical_unconstrained_fixed p₁₂ h1 h2 hsum
  have hC_lo : Filter.liminf (fun n => logENat (classicalSupCodeSize p₁₂ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop =
      Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) := by
    rw [hcor1.1, hdim_eq.1]
  have hC_hi : Filter.limsup (fun n => logENat (classicalSupCodeSize p₁₂ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop =
      Filter.limsup (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) := by
    rw [hcor1.2, hdim_eq.2]
  refine ⟨hC_lo, hC_hi, ?_, ?_⟩
  · intro d₁ d₂ hd₁ hd₂
    rw [hC_lo]
    have hiff := liminf_add_eq_iff_common_seq g₁ g₂ hd₁ hd₂
    have hdiv_iff : Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) =
        ((d₁ : EReal) / (2 : EReal) + (d₂ : EReal) / (2 : EReal)) ↔
        Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) = ((d₁ + d₂ : ℝ) : EReal) := by
      have hrhs : (d₁ : EReal) / (2 : EReal) + (d₂ : EReal) / (2 : EReal) = ((d₁ + d₂ : ℝ) : EReal) / (2 : EReal) := by
        rw [ereal_div_two_eq, ereal_div_two_eq, ereal_div_two_eq, ← EReal.coe_mul, ← EReal.coe_mul,
          ← EReal.coe_add, ← EReal.coe_mul]
        congr 1; ring
      rw [hrhs]
      constructor
      · intro h
        rw [ereal_div_two_eq, ereal_div_two_eq] at h
        cases hL : Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) with
        | bot =>
          rw [hL, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by norm_num)), ← EReal.coe_mul] at h
          exact absurd h (EReal.bot_ne_coe _)
        | top =>
          rw [hL, EReal.mul_top_of_pos (EReal.coe_pos.mpr (by norm_num)), ← EReal.coe_mul] at h
          exact absurd h (EReal.top_ne_coe _)
        | coe r =>
          rw [hL, ← EReal.coe_mul, ← EReal.coe_mul] at h
          congr 1; linarith [EReal.coe_eq_coe_iff.mp h]
      · intro h; rw [h]
    exact hdiv_iff.trans hiff
  · intro hd₁ hd₂
    rw [hC_lo]
    have hiff := liminf_add_eq_iff_common_seq g₁ g₂ (hd₁.trans EReal.coe_zero.symm) (hd₂.trans EReal.coe_zero.symm)
    have hnn : 0 ≤ Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) := by
      have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : EReal) ≤ g₁ t + g₂ t := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hF_div_sum] with t ⟨ht0, ht1⟩ heq
        rw [← heq]
        have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
        have h0 := hFsum_nn t ht0 (by linarith)
        rw [ereal_div_coe_eq _ hlog]
        cases hS : F₁ t + F₂ t with
        | bot => rw [hS] at h0; exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
        | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))]; exact le_top
        | coe r => rw [hS] at h0; rw [← EReal.coe_mul]; exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (EReal.coe_nonneg.mp h0))
      exact Filter.le_liminf_of_le (by isBoundedDefault) hev
    have hpos_iff : (0 : EReal) < Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) ↔
        Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) ≠ 0 := by
      rw [ereal_div_two_eq]
      cases hL : Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) with
      | bot => rw [hL] at hnn; exact absurd hnn (not_le_of_gt (EReal.bot_lt_coe 0))
      | top =>
        rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))]
        exact ⟨fun _ => EReal.top_ne_zero, fun _ => EReal.coe_lt_top 0⟩
      | coe r =>
        rw [hL] at hnn
        have hr0 : 0 ≤ r := EReal.coe_nonneg.mp hnn
        change (0 : EReal) < ((1 / 2 : ℝ) : EReal) * (r : EReal) ↔ (r : EReal) ≠ (0 : EReal)
        rw [← EReal.coe_mul, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
          EReal.coe_lt_coe_iff, ne_eq, EReal.coe_eq_coe_iff]
        exact ⟨fun h => by linarith, fun h => by linarith [lt_of_le_of_ne hr0 (Ne.symm h)]⟩
    rw [hpos_iff]
    simpa only [add_zero, EReal.coe_zero, not_exists, not_and] using not_congr hiff

/-- **Corollary 3 (Parallel Product of Two Unconstrained Quantum Channels)**:
same three conclusions for `ρ₁₂ (x₁, x₂) = kronDensityMatrix (ρ₁ x₁) (ρ₂ x₂)`. -/
theorem corollary3_parallel_quantum {X₁ X₂ : Type*} [Nonempty X₁] [Nonempty X₂]
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ρ₁ : X₁ → DensityMatrix d₁) (ρ₂ : X₂ → DensityMatrix d₂)
    {eps₁ eps₂ : ℝ} (h1 : 0 < eps₁) (h2 : 0 < eps₂) (hsum : eps₁ + eps₂ < 1) :
    let ρ₁₂ : X₁ × X₂ → DensityMatrix (d₁ * d₂) := fun x => kronDensityMatrix (ρ₁ x.1) (ρ₂ x.2)
    let g₁ : ℝ → EReal := fun t => logENat (packingNumber (fun x y => quantumHellinger (ρ₁ x) (ρ₁ y)) t) / (Real.log (1 / t) : EReal)
    let g₂ : ℝ → EReal := fun t => logENat (packingNumber (fun x y => quantumHellinger (ρ₂ x) (ρ₂ y)) t) / (Real.log (1 / t) : EReal)
    let C_lo := Filter.liminf (fun n => logENat (quantumSupCodeSize ρ₁₂ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop
    let C_hi := Filter.limsup (fun n => logENat (quantumSupCodeSize ρ₁₂ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop
    C_lo = Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) ∧
    C_hi = Filter.limsup (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) ∧
    (∀ d₁' d₂' : ℝ, Filter.liminf g₁ (nhdsWithin 0 (Set.Ioi 0)) = (d₁' : EReal) →
      Filter.liminf g₂ (nhdsWithin 0 (Set.Ioi 0)) = (d₂' : EReal) →
      (C_lo = ((d₁' : EReal) / (2 : EReal) + (d₂' : EReal) / (2 : EReal)) ↔
        ∃ seq : ℕ → ℝ, (∀ k, 0 < seq k) ∧ Tendsto seq atTop (nhds 0) ∧
          Tendsto (fun k => g₁ (seq k)) atTop (nhds (d₁' : EReal)) ∧
          Tendsto (fun k => g₂ (seq k)) atTop (nhds (d₂' : EReal)))) ∧
    (Filter.liminf g₁ (nhdsWithin 0 (Set.Ioi 0)) = 0 →
     Filter.liminf g₂ (nhdsWithin 0 (Set.Ioi 0)) = 0 →
     (0 < C_lo ↔ ¬ ∃ seq : ℕ → ℝ, (∀ k, 0 < seq k) ∧ Tendsto seq atTop (nhds 0) ∧
       Tendsto (fun k => g₁ (seq k)) atTop (nhds 0) ∧
       Tendsto (fun k => g₂ (seq k)) atTop (nhds 0))) := by
  let ρ₁₂ : X₁ × X₂ → DensityMatrix (d₁ * d₂) := fun x => kronDensityMatrix (ρ₁ x.1) (ρ₂ x.2)
  let h₁ := fun x y => quantumHellinger (ρ₁ x) (ρ₁ y)
  let h₂ := fun x y => quantumHellinger (ρ₂ x) (ρ₂ y)
  let h₁₂ := fun x y => quantumHellinger (ρ₁₂ x) (ρ₁₂ y)
  let F₁ := fun t => logENat (packingNumber h₁ t)
  let F₂ := fun t => logENat (packingNumber h₂ t)
  let F₁₂ := fun t => logENat (packingNumber h₁₂ t)
  let g₁ := fun t => F₁ t / (Real.log (1 / t) : EReal)
  let g₂ := fun t => F₂ t / (Real.log (1 / t) : EReal)
  have hpack : ∀ t > 0, packingNumber h₁ t * packingNumber h₂ t ≤ packingNumber h₁₂ t ∧
      packingNumber h₁₂ t ≤ packingNumber h₁ (t / 3) * packingNumber h₂ (t / 3) := fun t ht =>
    parallel_packing_sandwich h₁ h₂ h₁₂
      (fun x y => quantumHellinger_nonneg _ _) (fun x y => quantumHellinger_nonneg _ _)
      (fun x => quantumHellinger_self _) (fun x => quantumHellinger_self _)
      (fun x y => quantumHellinger_symm _ _) (fun x y => quantumHellinger_symm _ _)
      (fun x y z => quantumHellinger_triangle _ _ _) (fun x y z => quantumHellinger_triangle _ _ _)
      (fun a b => (hellinger_product_bounds (quantumHellinger_nonneg _ _) (quantumHellinger_nonneg _ _)
        (quantumHellinger_nonneg _ _) (quantumAffinity_nonneg _ _) (quantumAffinity_le_one _ _)
        (quantumAffinity_nonneg _ _) (quantumAffinity_le_one _ _)
        (quantumHellinger_sq _ _) (quantumHellinger_sq _ _)
        (by rw [quantumHellinger_sq, quantumAffinity_kron])).1)
      (fun a b => (hellinger_product_bounds (quantumHellinger_nonneg _ _) (quantumHellinger_nonneg _ _)
        (quantumHellinger_nonneg _ _) (quantumAffinity_nonneg _ _) (quantumAffinity_le_one _ _)
        (quantumAffinity_nonneg _ _) (quantumAffinity_le_one _ _)
        (quantumHellinger_sq _ _) (quantumHellinger_sq _ _)
        (by rw [quantumHellinger_sq, quantumAffinity_kron])).2) ht
  have hF_sum : ∀ t, 0 < t → t < 1 →
      F₁ t + F₂ t ≤ F₁₂ t ∧ F₁₂ t ≤ F₁ (t / 3) + F₂ (t / 3) := by
    intro t ht0 _
    have h1 := logENat_mono (hpack t ht0).1
    have h2 := logENat_mono (hpack t ht0).2
    have hlog_mul : ∀ a b : ENat, (1 : ENat) ≤ a → (1 : ENat) ≤ b → logENat (a * b) = logENat a + logENat b := by
      intro a b ha hb
      cases a with
      | top =>
        have hb0 : b ≠ 0 := fun h0 => by rw [h0] at hb; exact absurd hb (by decide)
        rw [ENat.top_mul hb0, logENat_top]
        cases b with
        | top => simp [logENat_top]
        | coe k => rw [logENat_coe, EReal.top_add_coe]
      | coe j =>
        have hj0 : (j : ENat) ≠ 0 := fun h0 => by rw [h0] at ha; exact absurd ha (by decide)
        cases b with
        | top => rw [ENat.mul_top hj0, logENat_top, logENat_coe, EReal.coe_add_top]
        | coe k =>
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.cast_le.mp ha)
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.cast_le.mp hb)
          rw [← Nat.cast_mul, logENat_coe, logENat_coe, logENat_coe, ← EReal.coe_add]
          congr 1; push_cast; exact Real.log_mul hj_pos.ne' hk_pos.ne'
    rw [hlog_mul _ _ (one_le_packingNumber h₁ t) (one_le_packingNumber h₂ t)] at h1
    rw [hlog_mul _ _ (one_le_packingNumber h₁ (t / 3)) (one_le_packingNumber h₂ (t / 3))] at h2
    exact ⟨h1, h2⟩
  have hFsum_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F₁ t + F₂ t := fun t _ _ =>
    add_nonneg (by have h := logENat_mono (one_le_packingNumber h₁ t); rw [logENat_one] at h; exact h)
      (by have h := logENat_mono (one_le_packingNumber h₂ t); rw [logENat_one] at h; exact h)
  have hresc := lowerDim_rescale (fun t => F₁ t + F₂ t) hFsum_nn (by norm_num : (0 : ℝ) < 1 / 3)
  have hF_div_sum : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (F₁ t + F₂ t) / (Real.log (1 / t) : EReal) = g₁ t + g₂ t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
    have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
    have h1nn : 0 ≤ F₁ t := by have h := logENat_mono (one_le_packingNumber h₁ t); rw [logENat_one] at h; exact h
    have h2nn : 0 ≤ F₂ t := by have h := logENat_mono (one_le_packingNumber h₂ t); rw [logENat_one] at h; exact h
    exact ereal_add_div_coe h1nn h2nn hlog
  have hdim_eq : lowerDim F₁₂ = Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) ∧
      upperDim F₁₂ = Filter.limsup (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) := by
    have h1 : lowerDim (fun t => F₁ t + F₂ t) = Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) :=
      Filter.liminf_congr hF_div_sum
    have h2 : upperDim (fun t => F₁ t + F₂ t) = Filter.limsup (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) :=
      Filter.limsup_congr hF_div_sum
    have hle1 : lowerDim (fun t => F₁ t + F₂ t) ≤ lowerDim F₁₂ := by
      refine Filter.liminf_le_liminf ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
      have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      exact ereal_div_le_div_of_le hlog (hF_sum t ht0 (by linarith)).1
    have hle2 : lowerDim F₁₂ ≤ lowerDim (fun t => F₁ (1 / 3 * t) + F₂ (1 / 3 * t)) := by
      refine Filter.liminf_le_liminf ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
      have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      have h := (hF_sum t ht0 (by linarith)).2
      rw [show t / 3 = 1 / 3 * t by ring] at h
      exact ereal_div_le_div_of_le hlog h
    have hup1 : upperDim (fun t => F₁ t + F₂ t) ≤ upperDim F₁₂ := by
      refine Filter.limsup_le_limsup ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
      have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      exact ereal_div_le_div_of_le hlog (hF_sum t ht0 (by linarith)).1
    have hup2 : upperDim F₁₂ ≤ upperDim (fun t => F₁ (1 / 3 * t) + F₂ (1 / 3 * t)) := by
      refine Filter.limsup_le_limsup ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
      have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      have h := (hF_sum t ht0 (by linarith)).2
      rw [show t / 3 = 1 / 3 * t by ring] at h
      exact ereal_div_le_div_of_le hlog h
    rw [hresc.1] at hle2; rw [hresc.2] at hup2
    exact ⟨by rw [← h1]; exact le_antisymm hle2 hle1, by rw [← h2]; exact le_antisymm hup2 hup1⟩
  have hcor1 := corollary1_quantum_unconstrained_fixed (Nat.mul_pos hd₁ hd₂) ρ₁₂ h1 h2 hsum
  have hC_lo : Filter.liminf (fun n => logENat (quantumSupCodeSize ρ₁₂ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop =
      Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) := by
    rw [hcor1.1, hdim_eq.1]
  have hC_hi : Filter.limsup (fun n => logENat (quantumSupCodeSize ρ₁₂ n eps₁ eps₂) /
        (((n : ℝ) * Real.log (n : ℝ) : ℝ) : EReal)) atTop =
      Filter.limsup (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) := by
    rw [hcor1.2, hdim_eq.2]
  refine ⟨hC_lo, hC_hi, ?_, ?_⟩
  · intro d₁' d₂' hd₁' hd₂'
    rw [hC_lo]
    have hiff := liminf_add_eq_iff_common_seq g₁ g₂ hd₁' hd₂'
    have hdiv_iff : Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) =
        ((d₁' : EReal) / (2 : EReal) + (d₂' : EReal) / (2 : EReal)) ↔
        Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) = ((d₁' + d₂' : ℝ) : EReal) := by
      have hrhs : (d₁' : EReal) / (2 : EReal) + (d₂' : EReal) / (2 : EReal) = ((d₁' + d₂' : ℝ) : EReal) / (2 : EReal) := by
        rw [ereal_div_two_eq, ereal_div_two_eq, ereal_div_two_eq, ← EReal.coe_mul, ← EReal.coe_mul,
          ← EReal.coe_add, ← EReal.coe_mul]
        congr 1; ring
      rw [hrhs]
      constructor
      · intro h
        rw [ereal_div_two_eq, ereal_div_two_eq] at h
        cases hL : Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) with
        | bot => rw [hL, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by norm_num)), ← EReal.coe_mul] at h; exact absurd h (EReal.bot_ne_coe _)
        | top => rw [hL, EReal.mul_top_of_pos (EReal.coe_pos.mpr (by norm_num)), ← EReal.coe_mul] at h; exact absurd h (EReal.top_ne_coe _)
        | coe r => rw [hL, ← EReal.coe_mul, ← EReal.coe_mul] at h; congr 1; linarith [EReal.coe_eq_coe_iff.mp h]
      · intro h; rw [h]
    exact hdiv_iff.trans hiff
  · intro hd₁' hd₂'
    rw [hC_lo]
    have hiff := liminf_add_eq_iff_common_seq g₁ g₂ (hd₁'.trans EReal.coe_zero.symm) (hd₂'.trans EReal.coe_zero.symm)
    have hnn : 0 ≤ Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) := by
      have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : EReal) ≤ g₁ t + g₂ t := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hF_div_sum] with t ⟨ht0, ht1⟩ heq
        rw [← heq]
        have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
        have h0 := hFsum_nn t ht0 (by linarith)
        rw [ereal_div_coe_eq _ hlog]
        cases hS : F₁ t + F₂ t with
        | bot => rw [hS] at h0; exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
        | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))]; exact le_top
        | coe r => rw [hS] at h0; rw [← EReal.coe_mul]; exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (EReal.coe_nonneg.mp h0))
      exact Filter.le_liminf_of_le (by isBoundedDefault) hev
    have hpos_iff : (0 : EReal) < Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) / (2 : EReal) ↔
        Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) ≠ 0 := by
      rw [ereal_div_two_eq]
      cases hL : Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) with
      | bot => rw [hL] at hnn; exact absurd hnn (not_le_of_gt (EReal.bot_lt_coe 0))
      | top =>
        rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))]
        exact ⟨fun _ => EReal.top_ne_zero, fun _ => EReal.coe_lt_top 0⟩
      | coe r =>
        rw [hL] at hnn
        have hr0 : 0 ≤ r := EReal.coe_nonneg.mp hnn
        change (0 : EReal) < ((1 / 2 : ℝ) : EReal) * (r : EReal) ↔ (r : EReal) ≠ (0 : EReal)
        rw [← EReal.coe_mul, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
          EReal.coe_lt_coe_iff, ne_eq, EReal.coe_eq_coe_iff]
        exact ⟨fun h => by linarith, fun h => by linarith [lt_of_le_of_ne hr0 (Ne.symm h)]⟩
    rw [hpos_iff]
    simpa only [add_zero, EReal.coe_zero, not_exists, not_and] using not_congr hiff

end Corollary3

end InfoTheory.PaperProofs.IdentificationEntropy
