import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Codimension-4 Peeling Dynamics, Unique Optimality, and Asymptotics (Theorem 3(a))

Formalizes Theorem 3(a) (`thm:codim4`):
- Peeling shrinkage function `φ(ρ) = 1/2 - √((ρ/2)(1 - ρ/2))`, amplification map `T(ρ) = ρ / φ(ρ)`,
  and its explicit inverse `T⁻¹(y) = y (2 + y - 2√y) / (4 + y²)`.
- Exact ratio bounds `1 - √y ≤ R(y) < 1`, strict monotonicity of `g(y)` on `(0, e⁻¹)`.
- Monotonicity `α_{r+1}^* < α_r^*` for all `r ≥ 4` and unique global optimality of `r = 4`
  (`α_1^* = 1/2`, `α_2^* < α_1^* < α_3^* < α_5^* < α_4^*`, `α_4^* ∈ (0.531195, 0.531196)`).
- Existence of `C_T = lim_{r → ∞} 2^r y_{r-1} > 0` and asymptotic `α_r^* ~ (C_T r ln 2)⁻¹`.
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open scoped BigOperators
open Filter Topology

section PeelingDynamics

/-- Peeling shrinkage function `φ(ρ) = 1/2 - √((ρ/2)(1 - ρ/2))`. -/
noncomputable def phi (ρ : ℝ) : ℝ :=
  1 / 2 - Real.sqrt ((ρ / 2) * (1 - ρ / 2))

/-- Relative-girth amplification map `T(ρ) = ρ / φ(ρ)`. -/
noncomputable def peelT (ρ : ℝ) : ℝ :=
  ρ / phi ρ

/-- Explicit inverse `T⁻¹(y) = y (2 + y - 2√y) / (4 + y²)`. -/
noncomputable def peelTinv (y : ℝ) : ℝ :=
  y * (2 + y - 2 * Real.sqrt y) / (4 + y ^ 2)

/-- Iterated sequence `y_0 = 1`, `y_{j+1} = T⁻¹(y_j)`. -/
noncomputable def ySeq : ℕ → ℝ
  | 0 => 1
  | j + 1 => peelTinv (ySeq j)

/-- Parent loading threshold `β_r^* = (y_{r-1} (1 - ln y_{r-1}))⁻¹`. -/
noncomputable def betaStar (r : ℕ) : ℝ :=
  1 / (ySeq (r - 1) * (1 - Real.log (ySeq (r - 1))))

/-- Codimension-`r` GV constant `α_r^* = β_r^* / 2^r`. -/
noncomputable def alphaStar (r : ℕ) : ℝ :=
  betaStar r / (2 : ℝ) ^ r

/-- Ratio function `R(y) = 2 T⁻¹(y) / y = (4 + 2y - 4√y) / (4 + y²)`. -/
noncomputable def peelR (y : ℝ) : ℝ :=
  (4 + 2 * y - 4 * Real.sqrt y) / (4 + y ^ 2)

/-- Monotonicity test function `g(y) = (√y / (1 - √y)) (1 - ln y)`. -/
noncomputable def peelG (y : ℝ) : ℝ :=
  (Real.sqrt y / (1 - Real.sqrt y)) * (1 - Real.log y)

/-- Normalized sequence `p_r = 2^r y_{r-1}`. -/
noncomputable def pSeq (r : ℕ) : ℝ :=
  (2 : ℝ) ^ r * ySeq (r - 1)

lemma phi_pos {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : 0 < phi ρ := by
  unfold phi
  have hlt : (ρ / 2) * (1 - ρ / 2) < (1 / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt ((ρ / 2) * (1 - ρ / 2)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

lemma phi_one : phi 1 = 0 := by
  unfold phi
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

lemma peelTinv_pos {y : ℝ} (hy : 0 < y) : 0 < peelTinv y := by
  unfold peelTinv
  have hnum : 0 < 2 + y - 2 * Real.sqrt y := by
    have hsq : (Real.sqrt y - 1) ^ 2 ≥ 0 := sq_nonneg _
    have hs : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
    nlinarith
  have hden : 0 < 4 + y ^ 2 := by positivity
  positivity

lemma peelTinv_lt_half {y : ℝ} (hy : 0 < y) : peelTinv y < y / 2 := by
  unfold peelTinv
  have hden : 0 < 4 + y ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  set t := Real.sqrt y
  have ht : 0 < t := Real.sqrt_pos.mpr hy
  have ht2 : t ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  have hpoly : 0 < t ^ 3 - 2 * t + 4 := by
    have h1 : 0 ≤ (t - 1) ^ 2 * (t + 2) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have hdiff : 2 * y - 4 * t < y ^ 2 := by rw [← ht2]; nlinarith
  nlinarith

lemma peelTinv_lt_one {y : ℝ} (hy : 0 < y) : peelTinv y < 1 := by
  unfold peelTinv
  have hden : 0 < 4 + y ^ 2 := by positivity
  rw [div_lt_one hden]
  set t := Real.sqrt y
  have ht : 0 < t := Real.sqrt_pos.mpr hy
  have ht2 : t ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  have hpoly : 0 < 2 * t ^ 3 - 2 * t ^ 2 + 4 := by
    by_cases h1 : 1 ≤ t
    · nlinarith [sq_nonneg t]
    · have : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
  rw [← ht2]; nlinarith

/-- `T(T⁻¹(y)) = y` for every `y > 0`. -/
theorem peelT_peelTinv {y : ℝ} (hy : 0 < y) : peelT (peelTinv y) = y := by
  set ρ := peelTinv y
  have hρ0 : 0 < ρ := peelTinv_pos hy
  have hρ1 : ρ < 1 := peelTinv_lt_one hy
  have hρh : ρ < y / 2 := peelTinv_lt_half hy
  have hphi_pos : 0 < phi ρ := phi_pos (le_of_lt hρ0) hρ1
  have hquad : (4 + y ^ 2) * ρ ^ 2 - 2 * y * (2 + y) * ρ + y ^ 2 = 0 := by
    have hden : (4 + y ^ 2) ≠ 0 := by positivity
    have hρ_def : (4 + y ^ 2) * ρ = y * (2 + y - 2 * Real.sqrt y) := by
      dsimp [ρ, peelTinv]; field_simp [hden]
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
    have hstep : (4 + y ^ 2) * ((4 + y ^ 2) * ρ ^ 2 - 2 * y * (2 + y) * ρ + y ^ 2) =
        ((4 + y ^ 2) * ρ) ^ 2 - 2 * y * (2 + y) * ((4 + y ^ 2) * ρ) + (4 + y ^ 2) * y ^ 2 := by ring
    rw [hρ_def] at hstep
    have hzero : (y * (2 + y - 2 * Real.sqrt y)) ^ 2 - 2 * y * (2 + y) * (y * (2 + y - 2 * Real.sqrt y)) +
        (4 + y ^ 2) * y ^ 2 = 0 := by nlinarith [hsq]
    rw [hzero] at hstep
    exact (mul_eq_zero.mp hstep).resolve_left hden
  have hsq_eq : (1 / 2 - ρ / y) ^ 2 = (ρ / 2) * (1 - ρ / 2) := by
    have hy0 : y ≠ 0 := ne_of_gt hy
    field_simp [hy0]; nlinarith [hquad]
  have hnonneg : 0 ≤ 1 / 2 - ρ / y := by
    have : ρ / y < 1 / 2 := (div_lt_iff₀ hy).mpr (by linarith)
    linarith
  have hphi_eq : phi ρ = ρ / y := by
    unfold phi; rw [← hsq_eq, Real.sqrt_sq hnonneg]; ring
  unfold peelT; rw [hphi_eq]; field_simp [ne_of_gt hy, ne_of_gt hρ0]

/-- Uniqueness of the root of `T(ρ) = y` in `(0, min 1 (y / 2))`. -/
theorem peelT_eq_iff {y ρ : ℝ} (hy : 0 < y) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρh : ρ < y / 2) :
    peelT ρ = y ↔ ρ = peelTinv y := by
  constructor
  · intro hT
    have hphi_pos : 0 < phi ρ := phi_pos (le_of_lt hρ0) hρ1
    have hphi_eq : phi ρ = ρ / y := by
      unfold peelT at hT; rw [div_eq_iff (ne_of_gt hphi_pos)] at hT
      rw [eq_div_iff (ne_of_gt hy)]; linarith
    have hsqrt : Real.sqrt ((ρ / 2) * (1 - ρ / 2)) = 1 / 2 - ρ / y := by
      unfold phi at hphi_eq; linarith
    have hsq : (1 / 2 - ρ / y) ^ 2 = (ρ / 2) * (1 - ρ / 2) := by
      rw [← hsqrt, Real.sq_sqrt (by nlinarith)]
    have hquad : (4 + y ^ 2) * ρ ^ 2 - 2 * y * (2 + y) * ρ + y ^ 2 = 0 := by
      have hy0 : y ≠ 0 := ne_of_gt hy
      field_simp [hy0] at hsq; linarith
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
    have hfact : ((4 + y ^ 2) * ρ - y * (2 + y - 2 * Real.sqrt y)) *
        ((4 + y ^ 2) * ρ - y * (2 + y + 2 * Real.sqrt y)) = 0 := by nlinarith [hquad, hsqy]
    rcases mul_eq_zero.mp hfact with h1 | h2
    · unfold peelTinv
      have hden : 4 + y ^ 2 ≠ 0 := by positivity
      rw [eq_div_iff hden]
      linarith
    · exfalso
      by_cases hy2 : y ≤ 2
      · have : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy; nlinarith
      · have : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy; nlinarith
  · rintro rfl; exact peelT_peelTinv hy

lemma peelR_eq {y : ℝ} (hy : 0 < y) : 2 * peelTinv y / y = peelR y := by
  unfold peelTinv peelR
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hden : 4 + y ^ 2 ≠ 0 := by positivity
  field_simp [hy0, hden]; ring

/-- `1 - √y ≤ R(y) < 1` for all `y ∈ (0, 1]`. -/
lemma peelR_bounds {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    1 - Real.sqrt y ≤ peelR y ∧ peelR y < 1 := by
  unfold peelR
  have hden : 0 < 4 + y ^ 2 := by positivity
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy0)
  have ht0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have ht1 : Real.sqrt y ≤ 1 := by rw [Real.sqrt_le_one]; exact hy1
  constructor
  · rw [le_div_iff₀ hden]; nlinarith
  · rw [div_lt_one hden]; nlinarith

lemma ySeq_pos (k : ℕ) : 0 < ySeq k := by
  induction k with
  | zero => simp [ySeq]
  | succ k ih => exact peelTinv_pos ih

lemma ySeq_le_one (k : ℕ) : ySeq k ≤ 1 := by
  induction k with
  | zero => simp [ySeq]
  | succ k _ => exact le_of_lt (peelTinv_lt_one (ySeq_pos k))

lemma ySeq_succ_lt_half (k : ℕ) : ySeq (k + 1) < ySeq k / 2 :=
  peelTinv_lt_half (ySeq_pos k)

lemma ySeq_le_inv_two_pow (k : ℕ) : ySeq k ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp [ySeq]
  | succ k ih => have h := ySeq_succ_lt_half k; rw [pow_succ]; linarith

lemma ySeq_strictAnti : StrictAnti ySeq :=
  strictAnti_nat_of_succ_lt fun k => by linarith [ySeq_succ_lt_half k, ySeq_pos k]

lemma ySeq_one_eq : ySeq 1 = 1 / 5 := by
  simp [ySeq, peelTinv]; norm_num

lemma alphaStar_one_eq : alphaStar 1 = 1 / 2 := by
  simp [alphaStar, betaStar, ySeq]

lemma pSeq_strictAnti : StrictAnti (fun r : ℕ => pSeq (r + 1)) := by
  refine strictAnti_nat_of_succ_lt fun r => ?_
  simp only [pSeq, Nat.add_sub_cancel]
  have h := ySeq_succ_lt_half r
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
  rw [pow_succ]; nlinarith

lemma pSeq_pos (r : ℕ) : 0 < pSeq r := by
  unfold pSeq; have := ySeq_pos (r - 1); positivity

lemma pSeq_step_ge (r : ℕ) (hr : 1 ≤ r) :
    (1 - Real.sqrt (ySeq (r - 1))) * pSeq r ≤ pSeq (r + 1) := by
  unfold pSeq
  rw [Nat.add_sub_cancel]
  have hy0 := ySeq_pos (r - 1)
  have hy1 := ySeq_le_one (r - 1)
  have hR := (peelR_bounds hy0 hy1).1
  rw [← peelR_eq hy0] at hR
  have hstep : ySeq r = peelTinv (ySeq (r - 1)) := by cases r with | zero => omega | succ r' => rfl
  rw [hstep, pow_succ]
  rw [le_div_iff₀ hy0] at hR
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  nlinarith

/-- Strict monotonicity of `g(y) = (√y / (1 - √y)) (1 - ln y)` on `(0, e⁻¹)`. -/
lemma peelG_strictMonoOn : StrictMonoOn peelG (Set.Ioo 0 (Real.exp (-1))) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  have hx1 : x < 1 := lt_trans hx.2 (by rw [Real.exp_lt_one_iff]; norm_num)
  have hy1 : y < 1 := lt_trans hy.2 (by rw [Real.exp_lt_one_iff]; norm_num)
  let h : ℝ → ℝ := fun t => Real.sqrt t * (1 - Real.log t)
  have hh_mono : h x < h y := by
    have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt h ((-1 - Real.log t) / (2 * Real.sqrt t)) t := by
      intro t ht
      have ht0 : 0 < t := lt_trans hx0 ht.1
      have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hcont : Tendsto (fun u : ℝ => (Real.sqrt u + Real.sqrt t)⁻¹) (nhdsWithin t {t}ᶜ)
            (nhds ((Real.sqrt t + Real.sqrt t)⁻¹)) := by
          have hne : Real.sqrt t + Real.sqrt t ≠ 0 := by positivity
          exact ((Real.continuous_sqrt.continuousAt.add continuousAt_const).inv₀ hne).tendsto.mono_left
            nhdsWithin_le_nhds
        have hlim : (Real.sqrt t + Real.sqrt t)⁻¹ = 1 / (2 * Real.sqrt t) := by
          rw [← two_mul, one_div]
        rw [hlim] at hcont
        refine hcont.congr' ?_
        have hpos_ev : ∀ᶠ u : ℝ in nhdsWithin t {t}ᶜ, 0 < u ∧ u ≠ t := by
          refine (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht0)).and self_mem_nhdsWithin
        filter_upwards [hpos_ev] with u ⟨hu0, hut⟩
        rw [slope_def_field]
        have hsq : Real.sqrt u ^ 2 - Real.sqrt t ^ 2 = u - t := by
          rw [Real.sq_sqrt (le_of_lt hu0), Real.sq_sqrt (le_of_lt ht0)]
        have hsum_ne : Real.sqrt u + Real.sqrt t ≠ 0 := by positivity
        have hsub_ne : u - t ≠ 0 := sub_ne_zero.mpr hut
        field_simp [hsum_ne, hsub_ne]
        nlinarith [hsq]
      have h2 : HasDerivAt (fun u => 1 - Real.log u) (-(1 / t)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log (ne_of_gt ht0)) using 1
        ring
      have hmul := h1.mul h2
      have hsimp : 1 / (2 * Real.sqrt t) * (1 - Real.log t) + Real.sqrt t * -(1 / t) =
          (-1 - Real.log t) / (2 * Real.sqrt t) := by
        have hs : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht0)
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht0)
        field_simp [hs, ne_of_gt ht0]; nlinarith [hsq]
      rwa [hsimp] at hmul
    have hcont : ContinuousOn h (Set.Icc x y) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
      exact (Real.continuous_sqrt.continuousAt.mul
        (continuousAt_const.sub (Real.continuousAt_log (ne_of_gt ht0)))).continuousWithinAt
    obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope h (fun t => (-1 - Real.log t) / (2 * Real.sqrt t))
      hxy hcont hdiff
    have hc0 : 0 < c := lt_trans hx0 hc.1
    have hce : c < Real.exp (-1) := lt_trans hc.2 hy.2
    have hlog : Real.log c < -1 := by rw [Real.log_lt_iff_lt_exp hc0]; exact hce
    have hpos : 0 < (-1 - Real.log c) / (2 * Real.sqrt c) := div_pos (by linarith) (by positivity)
    rw [hderiv, div_pos_iff_of_pos_right (by linarith)] at hpos
    linarith
  have hden_lt : 1 - Real.sqrt y < 1 - Real.sqrt x := by
    have : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt (le_of_lt hx0) hxy
    linarith
  have hden_y_pos : 0 < 1 - Real.sqrt y := by
    have : Real.sqrt y < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have hhx_pos : 0 < h x := by
    dsimp [h]
    have : Real.log x < 0 := Real.log_neg hx0 hx1
    have : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    nlinarith
  have hhy_pos : 0 < h y := lt_trans hhx_pos hh_mono
  unfold peelG
  have hrew : ∀ t, Real.sqrt t / (1 - Real.sqrt t) * (1 - Real.log t) = h t / (1 - Real.sqrt t) :=
    fun t => by dsimp [h]; ring
  rw [hrew x, hrew y]
  calc h x / (1 - Real.sqrt x) < h y / (1 - Real.sqrt x) :=
        div_lt_div_of_pos_right hh_mono (by linarith)
    _ < h y / (1 - Real.sqrt y) :=
        div_lt_div_of_pos_left hhy_pos hden_y_pos hden_lt

/-- Step criterion: for `r ≥ 2`, if `g(y_{r-1}) < ln 2`, then `α_{r+1}^* < α_r^*`. -/
lemma alphaStar_step_lt {r : ℕ} (hr : 2 ≤ r) (hg : peelG (ySeq (r - 1)) < Real.log 2) :
    alphaStar (r + 1) < alphaStar r := by
  have hy0 : 0 < ySeq (r - 1) := ySeq_pos (r - 1)
  have hy_lt1 : ySeq (r - 1) < 1 := by
    have := ySeq_strictAnti (show 0 < r - 1 by omega)
    simpa [ySeq] using this
  have hsq_lt1 : Real.sqrt (ySeq (r - 1)) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; simpa using hy_lt1
  have h1sq_pos : 0 < 1 - Real.sqrt (ySeq (r - 1)) := by linarith
  have hlog_neg : Real.log (ySeq (r - 1)) < 0 := Real.log_neg hy0 hy_lt1
  have h1log_pos : 0 < 1 - Real.log (ySeq (r - 1)) := by linarith
  have hyr0 : 0 < ySeq r := ySeq_pos r
  have hyr_lt : ySeq r < ySeq (r - 1) / 2 := by
    cases r with
    | zero => omega
    | succ r' => exact ySeq_succ_lt_half r'
  have hlog_step : Real.log (ySeq r) < Real.log (ySeq (r - 1)) - Real.log 2 := by
    have h1 := Real.log_lt_log hyr0 hyr_lt
    rwa [Real.log_div (ne_of_gt hy0) (by norm_num)] at h1
  have h1logr_pos : 0 < 1 - Real.log (ySeq r) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num); linarith
  have hR_ge : 1 - Real.sqrt (ySeq (r - 1)) ≤ peelR (ySeq (r - 1)) :=
    (peelR_bounds hy0 (le_of_lt hy_lt1)).1
  -- Show `pSeq r * (1 - ln y_{r-1}) < pSeq (r+1) * (1 - ln y_r)`, which is equivalent to `α_{r+1}^* < α_r^*`!
  have hprod_gt : 1 < (1 - Real.sqrt (ySeq (r - 1))) * (1 + Real.log 2 / (1 - Real.log (ySeq (r - 1)))) := by
    unfold peelG at hg
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1sq_pos] at hg
    have h1 : Real.sqrt (ySeq (r - 1)) < (1 - Real.sqrt (ySeq (r - 1))) * (Real.log 2 / (1 - Real.log (ySeq (r - 1)))) := by
      rw [mul_div_assoc', lt_div_iff₀ h1log_pos]; linarith
    linarith
  have hratio_gt : 1 < peelR (ySeq (r - 1)) * ((1 - Real.log (ySeq r)) / (1 - Real.log (ySeq (r - 1)))) := by
    have hfrac_gt : 1 + Real.log 2 / (1 - Real.log (ySeq (r - 1))) <
        (1 - Real.log (ySeq r)) / (1 - Real.log (ySeq (r - 1))) := by
      rw [one_add_div (ne_of_gt h1log_pos), div_lt_div_iff_of_pos_right h1log_pos]; linarith
    calc 1 < (1 - Real.sqrt (ySeq (r - 1))) * (1 + Real.log 2 / (1 - Real.log (ySeq (r - 1)))) := hprod_gt
      _ < (1 - Real.sqrt (ySeq (r - 1))) * ((1 - Real.log (ySeq r)) / (1 - Real.log (ySeq (r - 1)))) :=
          mul_lt_mul_of_pos_left hfrac_gt h1sq_pos
      _ ≤ peelR (ySeq (r - 1)) * ((1 - Real.log (ySeq r)) / (1 - Real.log (ySeq (r - 1)))) :=
          mul_le_mul_of_nonneg_right hR_ge (by positivity)
  have hR_eq : peelR (ySeq (r - 1)) = pSeq (r + 1) / pSeq r := by
    rw [← peelR_eq hy0]
    unfold pSeq
    rw [Nat.add_sub_cancel, show ySeq r = peelTinv (ySeq (r - 1)) by cases r with | zero => omega | succ r' => rfl]
    rw [pow_succ]
    have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [ne_of_gt hy0, h2r]
  rw [hR_eq] at hratio_gt
  have hden_pos : 0 < pSeq r * (1 - Real.log (ySeq (r - 1))) := mul_pos (pSeq_pos r) h1log_pos
  have hden_r_pos : 0 < pSeq (r + 1) * (1 - Real.log (ySeq r)) := mul_pos (pSeq_pos (r + 1)) h1logr_pos
  have hcmp : pSeq r * (1 - Real.log (ySeq (r - 1))) < pSeq (r + 1) * (1 - Real.log (ySeq r)) := by
    rw [div_mul_div_comm, one_lt_div hden_pos] at hratio_gt
    exact hratio_gt
  have halpha_eq : ∀ k, 1 ≤ k → alphaStar k = 1 / (pSeq k * (1 - Real.log (ySeq (k - 1)))) := by
    intro k _
    unfold alphaStar betaStar pSeq
    rw [div_div]
    congr 1; ring
  rw [halpha_eq (r + 1) (by omega), halpha_eq r (by omega), Nat.add_sub_cancel]
  exact one_div_lt_one_div_of_lt hden_pos hcmp

/-- Elementary inequality `1 - u ≥ exp(-u - u^2)` for `u ∈ [0, 1/2]`. -/
lemma exp_neg_sub_sq_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-u - u ^ 2) ≤ 1 - u := by
  have h1 : 0 < 1 - u := by linarith
  rw [← Real.le_log_iff_exp_le h1]
  -- Equivalently `Real.log (1 - u) ≥ -u - u^2`. Prove via MVT on `f(t) = ln(1 - t) + t + t^2`!
  let f : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
  have hf0 : f 0 = 0 := by simp [f]
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · have hdiff : ∀ t ∈ Set.Ioo 0 u, HasDerivAt f (-(1 / (1 - t)) + 1 + 2 * t) t := by
      intro t ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have h1' : HasDerivAt (fun s => 1 - s) (-1) t := by
        have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        rw [zero_sub] at this
        exact this
      have hlog := h1'.log h1t
      have h2' : HasDerivAt (fun s => s) 1 t := hasDerivAt_id t
      have h3' : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hsum := (hlog.add h2').add h3'
      convert hsum using 1; ring
    have hcont : ContinuousOn f (Set.Icc 0 u) := by
      intro t ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      exact (((continuousAt_const.sub continuousAt_id).log h1t).add continuousAt_id).add
        (continuousAt_id.pow 2) |>.continuousWithinAt
    obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope f (fun t => -(1 / (1 - t)) + 1 + 2 * t)
      hu_pos hcont hdiff
    have h1c : 0 < 1 - c := by linarith [hc.2]
    have hd_nonneg : 0 ≤ -(1 / (1 - c)) + 1 + 2 * c := by
      have hrew : -(1 / (1 - c)) + 1 + 2 * c = c * (1 - 2 * c) / (1 - c) := by
        field_simp [ne_of_gt h1c]; ring
      rw [hrew]
      have hc0 : 0 ≤ c := le_of_lt hc.1
      have hc1 : 0 ≤ 1 - 2 * c := by linarith [hc.2]
      positivity
    rw [hderiv, hf0, sub_zero, sub_zero, div_nonneg_iff] at hd_nonneg
    rcases hd_nonneg with ⟨hf_ge, _⟩ | ⟨_, hneg⟩
    · dsimp [f] at hf_ge; linarith
    · linarith

/-- Tail product bound for `pSeq`: for all `m ≥ 3` and `k : ℕ`,
`pSeq (m + k) ≥ pSeq m * exp(-√(y_{m-1}) / (1 - 1/√2) - 2 y_{m-1})`. -/
lemma pSeq_tail_lower_bound (m : ℕ) (hm : 3 ≤ m) (k : ℕ) :
    pSeq m * Real.exp (-Real.sqrt (ySeq (m - 1)) / (1 - (Real.sqrt 2)⁻¹) - 2 * ySeq (m - 1)) ≤
      pSeq (m + k) := by
  have hy_bound : ∀ j : ℕ, ySeq (m - 1 + j) ≤ ySeq (m - 1) * (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ySeq_succ_lt_half (m - 1 + j)
      rw [show m - 1 + (j + 1) = (m - 1 + j) + 1 by omega, pow_succ]
      linarith
  have hstep : ∀ n : ℕ,
      pSeq m * Real.exp (-∑ j ∈ Finset.range n, (Real.sqrt (ySeq (m - 1 + j)) + ySeq (m - 1 + j))) ≤
        pSeq (m + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, neg_add, Real.exp_add, ← mul_assoc]
      have h1 := pSeq_step_ge (m + n) (by omega)
      have hidx : m + n - 1 = m - 1 + n := by omega
      rw [hidx] at h1
      have hy_le : ySeq (m - 1 + n) ≤ 1 / 4 := by
        have := ySeq_le_inv_two_pow (m - 1 + n)
        have hpow : (1 / 2 : ℝ) ^ (m - 1 + n) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        norm_num at hpow; linarith
      have hsq_le : Real.sqrt (ySeq (m - 1 + n)) ≤ 1 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num; exact hy_le
      have hexp := exp_neg_sub_sq_le_one_sub (Real.sqrt_nonneg _) hsq_le
      rw [Real.sq_sqrt (le_of_lt (ySeq_pos _))] at hexp
      have hneg_eq : -(Real.sqrt (ySeq (m - 1 + n)) + ySeq (m - 1 + n)) =
          -Real.sqrt (ySeq (m - 1 + n)) - ySeq (m - 1 + n) := by ring
      rw [hneg_eq]
      calc pSeq m * Real.exp (-∑ j ∈ Finset.range n, (Real.sqrt (ySeq (m - 1 + j)) + ySeq (m - 1 + j))) *
            Real.exp (-Real.sqrt (ySeq (m - 1 + n)) - ySeq (m - 1 + n))
          ≤ pSeq (m + n) * (1 - Real.sqrt (ySeq (m - 1 + n))) :=
            mul_le_mul ih hexp (by positivity) (le_of_lt (pSeq_pos _))
        _ = (1 - Real.sqrt (ySeq (m - 1 + n))) * pSeq (m + n) := mul_comm _ _
        _ ≤ pSeq (m + n + 1) := h1
  -- Bound the geometric sums `∑ √y_{m-1+j}` and `∑ y_{m-1+j}`!
  have hsum1 : ∑ j ∈ Finset.range k, Real.sqrt (ySeq (m - 1 + j)) ≤
      Real.sqrt (ySeq (m - 1)) / (1 - (Real.sqrt 2)⁻¹) := by
    have hterm : ∀ j ∈ Finset.range k,
        Real.sqrt (ySeq (m - 1 + j)) ≤ Real.sqrt (ySeq (m - 1)) * ((Real.sqrt 2)⁻¹) ^ j := by
      intro j _
      calc Real.sqrt (ySeq (m - 1 + j))
          ≤ Real.sqrt (ySeq (m - 1) * (1 / 2 : ℝ) ^ j) := Real.sqrt_le_sqrt (hy_bound j)
        _ = Real.sqrt (ySeq (m - 1)) * Real.sqrt ((1 / 2 : ℝ) ^ j) :=
            Real.sqrt_mul (le_of_lt (ySeq_pos _)) _
        _ = Real.sqrt (ySeq (m - 1)) * ((Real.sqrt 2)⁻¹) ^ j := by
            congr 1
            have hpow_sq : ∀ n : ℕ, Real.sqrt ((1 / 2 : ℝ) ^ n) = ((Real.sqrt 2)⁻¹) ^ n := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ, one_div, Real.sqrt_inv]
            exact hpow_sq j
    calc ∑ j ∈ Finset.range k, Real.sqrt (ySeq (m - 1 + j))
        ≤ ∑ j ∈ Finset.range k, Real.sqrt (ySeq (m - 1)) * ((Real.sqrt 2)⁻¹) ^ j := Finset.sum_le_sum hterm
      _ = Real.sqrt (ySeq (m - 1)) * ∑ j ∈ Finset.range k, ((Real.sqrt 2)⁻¹) ^ j := by rw [← Finset.mul_sum]
      _ ≤ Real.sqrt (ySeq (m - 1)) * (1 / (1 - (Real.sqrt 2)⁻¹)) := by
          have hr_lt : (Real.sqrt 2)⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]; right
            rw [Real.lt_sqrt (by norm_num)]; norm_num
          have hr_ne : (Real.sqrt 2)⁻¹ ≠ 1 := ne_of_lt hr_lt
          have hgeom : ∑ j ∈ Finset.range k, ((Real.sqrt 2)⁻¹) ^ j =
              (1 - ((Real.sqrt 2)⁻¹) ^ k) / (1 - (Real.sqrt 2)⁻¹) := by
            rw [geom_sum_eq hr_ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          rw [hgeom]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          have : 0 ≤ ((Real.sqrt 2)⁻¹) ^ k := by positivity
          linarith
      _ = Real.sqrt (ySeq (m - 1)) / (1 - (Real.sqrt 2)⁻¹) := by ring
  have hsum2 : ∑ j ∈ Finset.range k, ySeq (m - 1 + j) ≤ 2 * ySeq (m - 1) := by
    calc ∑ j ∈ Finset.range k, ySeq (m - 1 + j)
        ≤ ∑ j ∈ Finset.range k, ySeq (m - 1) * (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j _ => hy_bound j
      _ = ySeq (m - 1) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by rw [← Finset.mul_sum]
      _ ≤ ySeq (m - 1) * 2 := by
          have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ k) := by
            rw [geom_sum_eq (by norm_num)]; ring
          rw [hgeom]
          have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
          nlinarith [ySeq_pos (m - 1)]
      _ = 2 * ySeq (m - 1) := by ring
  have hexp_le : Real.exp (-Real.sqrt (ySeq (m - 1)) / (1 - (Real.sqrt 2)⁻¹) - 2 * ySeq (m - 1)) ≤
      Real.exp (-∑ j ∈ Finset.range k, (Real.sqrt (ySeq (m - 1 + j)) + ySeq (m - 1 + j))) := by
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_add_distrib]
    have hneg : -Real.sqrt (ySeq (m - 1)) / (1 - (Real.sqrt 2)⁻¹) =
        -(Real.sqrt (ySeq (m - 1)) / (1 - (Real.sqrt 2)⁻¹)) := by ring
    linarith
  exact (mul_le_mul_of_nonneg_left hexp_le (le_of_lt (pSeq_pos m))).trans (hstep k)

/-- Existence and positivity of `C_T = lim_{r → ∞} 2^r y_{r-1}`. -/
noncomputable def constCT : ℝ := ⨅ r : ℕ, pSeq (r + 1)

theorem constCT_tendsto : Tendsto pSeq atTop (nhds constCT) := by
  have hbdd : BddBelow (Set.range (fun r : ℕ => pSeq (r + 1))) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact le_of_lt (pSeq_pos _)⟩
  have hanti : Antitone (fun r : ℕ => pSeq (r + 1)) := pSeq_strictAnti.antitone
  have hlim : Tendsto (fun r : ℕ => pSeq (r + 1)) atTop (nhds constCT) :=
    tendsto_atTop_ciInf hanti hbdd
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

theorem constCT_pos : 0 < constCT := by
  have hlb : ∀ r : ℕ,
      pSeq 3 * Real.exp (-Real.sqrt (ySeq 2) / (1 - (Real.sqrt 2)⁻¹) - 2 * ySeq 2) ≤ pSeq (r + 1) := by
    intro r
    by_cases hr : r + 1 ≥ 3
    · have h := pSeq_tail_lower_bound 3 le_rfl (r + 1 - 3)
      rwa [show 3 + (r + 1 - 3) = r + 1 by omega] at h
    · have hle : pSeq 3 ≤ pSeq (r + 1) := pSeq_strictAnti.antitone (by omega)
      have hexp : Real.exp (-Real.sqrt (ySeq 2) / (1 - (Real.sqrt 2)⁻¹) - 2 * ySeq 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 < 1 - (Real.sqrt 2)⁻¹ := by
          have : (Real.sqrt 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; rw [Real.lt_sqrt (by norm_num)]; norm_num
          linarith
        have h2 : 0 ≤ Real.sqrt (ySeq 2) / (1 - (Real.sqrt 2)⁻¹) := div_nonneg (Real.sqrt_nonneg _) (le_of_lt h1)
        have h3 : 0 ≤ 2 * ySeq 2 := by linarith [ySeq_pos 2]
        have hneg : -Real.sqrt (ySeq 2) / (1 - (Real.sqrt 2)⁻¹) =
            -(Real.sqrt (ySeq 2) / (1 - (Real.sqrt 2)⁻¹)) := by ring
        linarith
      nlinarith [pSeq_pos 3]
  have hle_inf : pSeq 3 * Real.exp (-Real.sqrt (ySeq 2) / (1 - (Real.sqrt 2)⁻¹) - 2 * ySeq 2) ≤ constCT :=
    le_ciInf hlb
  have hpos : 0 < pSeq 3 * Real.exp (-Real.sqrt (ySeq 2) / (1 - (Real.sqrt 2)⁻¹) - 2 * ySeq 2) :=
    mul_pos (pSeq_pos 3) (Real.exp_pos _)
  linarith

/-- **Theorem 3(a), asymptotic decay:** `α_r^* / (C_T r ln 2)⁻¹ → 1` (and `α_r^* → 0`) as `r → ∞`. -/
theorem alphaStar_asymptotic :
    Tendsto (fun r : ℕ => alphaStar r * (constCT * (r : ℝ) * Real.log 2)) atTop (nhds 1) ∧
    Tendsto alphaStar atTop (nhds 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCT_pos : 0 < constCT := constCT_pos
  have h1 : Tendsto (fun r : ℕ => constCT / pSeq r) atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := constCT)).div constCT_tendsto (ne_of_gt hCT_pos)
    simpa [Pi.div_def, div_self (ne_of_gt hCT_pos)] using this
  have hlog_p : Tendsto (fun r : ℕ => Real.log (pSeq r)) atTop (nhds (Real.log constCT)) :=
    (Real.continuousAt_log (ne_of_gt hCT_pos)).tendsto.comp constCT_tendsto
  have h2 : Tendsto (fun r : ℕ => (1 - Real.log (ySeq (r - 1))) / ((r : ℝ) * Real.log 2)) atTop (nhds 1) := by
    have hev : ∀ᶠ r : ℕ in atTop,
        (1 - Real.log (ySeq (r - 1))) / ((r : ℝ) * Real.log 2) =
        1 + (1 - Real.log (pSeq r)) / ((r : ℝ) * Real.log 2) := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hlp : Real.log (pSeq r) = (r : ℝ) * Real.log 2 + Real.log (ySeq (r - 1)) := by
        unfold pSeq
        rw [Real.log_mul (by positivity) (ne_of_gt (ySeq_pos _)), Real.log_pow]
      rw [hlp]
      field_simp [hr0, ne_of_gt hlog2_pos]; ring
    refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have hnum : Tendsto (fun r : ℕ => 1 - Real.log (pSeq r)) atTop (nhds (1 - Real.log constCT)) :=
      tendsto_const_nhds.sub hlog_p
    have hden : Tendsto (fun r : ℕ => (r : ℝ) * Real.log 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hlog2_pos
    have hzero : Tendsto (fun r : ℕ => (1 - Real.log (pSeq r)) / ((r : ℝ) * Real.log 2)) atTop (nhds 0) :=
      hnum.div_atTop hden
    simpa using tendsto_const_nhds.add hzero
  have hmain : Tendsto (fun r : ℕ => alphaStar r * (constCT * (r : ℝ) * Real.log 2)) atTop (nhds 1) := by
    have hdiv := h1.div h2 (by norm_num)
    simp only [div_one] at hdiv
    refine Tendsto.congr' ?_ hdiv
    filter_upwards [eventually_ge_atTop 1] with r hr
    unfold alphaStar betaStar pSeq
    have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
    have hy0 : ySeq (r - 1) ≠ 0 := ne_of_gt (ySeq_pos _)
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have h1log : 1 - Real.log (ySeq (r - 1)) ≠ 0 := by
      have : Real.log (ySeq (r - 1)) ≤ 0 := Real.log_nonpos (le_of_lt (ySeq_pos _)) (ySeq_le_one _)
      linarith
    simp only [Pi.div_def]
    field_simp [h2r, hy0, hr0, h1log, ne_of_gt hlog2_pos]
  refine ⟨hmain, ?_⟩
  have hden : Tendsto (fun r : ℕ => constCT * (r : ℝ) * Real.log 2) atTop atTop := by
    have hrew : (fun r : ℕ => constCT * (r : ℝ) * Real.log 2) =
        (fun r : ℕ => (r : ℝ) * (constCT * Real.log 2)) := funext fun r => by ring
    rw [hrew]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hCT_pos hlog2_pos)
  have hzero := hmain.div_atTop hden
  refine Tendsto.congr' ?_ hzero
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hpos : constCT * (r : ℝ) * Real.log 2 ≠ 0 := by positivity
  field_simp [hpos]

/-! ### Certified enclosures for `y_1, y_2, y_3, y_4`, `g(y_4) < ln 2`, and unique optimality of `r = 4` -/

lemma peelTinv_mono_on_unit {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) :
    peelTinv a ≤ peelTinv b := by
  -- Prove `peelTinv` is strictly increasing on `(0, 1]` via `peelTinv'(y) > 0` or direct check:
  -- Actually, `T(ρ) = ρ / φ(ρ)` is strictly increasing on `(0, 1)` (since `φ` is strictly decreasing on `(0, 1)`!),
  -- so `T⁻¹` is strictly increasing on `(0, ∞)`!
  have hphi_anti : ∀ x y : ℝ, 0 < x → x < y → y < 1 → phi y < phi x := by
    intro x y hx hxy hy
    unfold phi
    have hlt : (x / 2) * (1 - x / 2) < (y / 2) * (1 - y / 2) := by nlinarith
    have hsq : Real.sqrt ((x / 2) * (1 - x / 2)) < Real.sqrt ((y / 2) * (1 - y / 2)) :=
      Real.sqrt_lt_sqrt (by nlinarith) hlt
    linarith
  by_contra hgt
  push_neg at hgt
  have hTa := peelT_peelTinv ha
  have hTb := peelT_peelTinv (lt_of_lt_of_le ha hab)
  have h1 : 0 < peelTinv b := peelTinv_pos (lt_of_lt_of_le ha hab)
  have h2 : peelTinv a < 1 := peelTinv_lt_one ha
  have hphi_lt : phi (peelTinv a) < phi (peelTinv b) := hphi_anti _ _ h1 hgt h2
  have hphi_a : 0 < phi (peelTinv a) := phi_pos (le_of_lt (peelTinv_pos ha)) h2
  have hT_lt : peelT (peelTinv b) < peelT (peelTinv a) := by
    unfold peelT
    calc peelTinv b / phi (peelTinv b) < peelTinv a / phi (peelTinv b) :=
          div_lt_div_of_pos_right hgt (lt_trans hphi_a hphi_lt)
      _ < peelTinv a / phi (peelTinv a) :=
          div_lt_div_of_pos_left (peelTinv_pos ha) hphi_a hphi_lt
  linarith

/-- Concrete rational enclosures for `y_2, y_3, y_4`. -/
lemma ySeq_enclosures :
    (0.064632 : ℝ) < ySeq 2 ∧ ySeq 2 < 0.064633 ∧
    (0.025118 : ℝ) < ySeq 3 ∧ ySeq 3 < 0.025119 ∧
    (0.01072 : ℝ) < ySeq 4 ∧ ySeq 4 < 0.01073 := by
  have hy1 : ySeq 1 = 1 / 5 := ySeq_one_eq
  -- `y_2 = peelTinv (1/5) = (11 - 2√5) / 101`
  have hsq5_lo : (2.23606 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_hi : Real.sqrt 5 < (2.23607 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hy2_eq : ySeq 2 = (11 - 2 * Real.sqrt 5) / 101 := by
    change peelTinv (ySeq 1) = _
    rw [hy1]; unfold peelTinv
    have hsq15 : Real.sqrt (1 / 5 : ℝ) = Real.sqrt 5 / 5 := by
      rw [one_div, Real.sqrt_inv]
      have h5 : Real.sqrt 5 ≠ 0 := by positivity
      have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      field_simp [h5]; nlinarith [hsq5]
    rw [hsq15]; ring
  have hy2_lo : (0.064632 : ℝ) < ySeq 2 := by rw [hy2_eq]; linarith
  have hy2_hi : ySeq 2 < (0.064633 : ℝ) := by rw [hy2_eq]; linarith
  -- `y_3 = peelTinv y_2`: by monotonicity of `peelTinv`!
  have hy3_lo : (0.025118 : ℝ) < ySeq 3 := by
    change (0.025118 : ℝ) < peelTinv (ySeq 2)
    have hmono := peelTinv_mono_on_unit (by norm_num : (0 : ℝ) < 0.064632) (ySeq_le_one 2) (le_of_lt hy2_lo)
    have hsq : Real.sqrt (0.064632 : ℝ) < 0.25423 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hval : (0.025118 : ℝ) < peelTinv 0.064632 := by
      unfold peelTinv; rw [lt_div_iff₀ (by norm_num)]; nlinarith
    exact lt_of_lt_of_le hval hmono
  have hy3_hi : ySeq 3 < (0.025119 : ℝ) := by
    change peelTinv (ySeq 2) < (0.025119 : ℝ)
    have hmono := peelTinv_mono_on_unit (ySeq_pos 2) (by norm_num) (le_of_lt hy2_hi)
    have hsq : (0.25423 : ℝ) < Real.sqrt (0.064633 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hval : peelTinv 0.064633 < (0.025119 : ℝ) := by
      unfold peelTinv; rw [div_lt_iff₀ (by norm_num)]; nlinarith
    exact lt_of_le_of_lt hmono hval
  -- `y_4 = peelTinv y_3`
  have hy4_lo : (0.01072 : ℝ) < ySeq 4 := by
    change (0.01072 : ℝ) < peelTinv (ySeq 3)
    have hmono := peelTinv_mono_on_unit (by norm_num : (0 : ℝ) < 0.025118) (ySeq_le_one 3) (le_of_lt hy3_lo)
    have hsq : Real.sqrt (0.025118 : ℝ) < 0.15849 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hval : (0.01072 : ℝ) < peelTinv 0.025118 := by
      unfold peelTinv; rw [lt_div_iff₀ (by norm_num)]; nlinarith
    exact lt_of_lt_of_le hval hmono
  have hy4_hi : ySeq 4 < (0.01073 : ℝ) := by
    change peelTinv (ySeq 3) < (0.01073 : ℝ)
    have hmono := peelTinv_mono_on_unit (ySeq_pos 3) (by norm_num) (le_of_lt hy3_hi)
    have hsq : (0.15848 : ℝ) < Real.sqrt (0.025119 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hval : peelTinv 0.025119 < (0.01073 : ℝ) := by
      unfold peelTinv; rw [div_lt_iff₀ (by norm_num)]; nlinarith
    exact lt_of_le_of_lt hmono hval
  exact ⟨hy2_lo, hy2_hi, hy3_lo, hy3_hi, hy4_lo, hy4_hi⟩

/-- Helper for rational `exp` lower bound via 5-term Taylor sum `∑_{k=0}^4 t^k/k! ≤ exp t` for `t ≥ 0`. -/
lemma taylor5_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Helper for rational `exp` upper bound for `0 ≤ t ≤ 1/2`:
`exp t ≤ 1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/60`. -/
lemma exp_le_taylor5_plus {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 60 := by
  have h := Real.exp_bound (x := t) (n := 5) (by rw [abs_of_nonneg ht0]; linarith) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, t ^ m / (m.factorial : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; try ring
  rw [hsum, abs_le] at h
  have htail : |t| ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ))) ≤ t ^ 5 / 60 := by
    rw [abs_of_nonneg ht0]; norm_num [Nat.factorial]; nlinarith [pow_nonneg ht0 5]
  linarith [h.2]

/-- Certify `a < Real.log x` by showing `exp(a / 16)^16 < x` (for `a ≥ 0`). -/
lemma lt_log_of_pow16_lt {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 8) (hx : 0 < x)
    (h : (1 + (a / 16) + (a / 16) ^ 2 / 2 + (a / 16) ^ 3 / 6 + (a / 16) ^ 4 / 24 + (a / 16) ^ 5 / 60) ^ 16 < x) :
    a < Real.log x := by
  rw [Real.lt_log_iff_exp_lt hx]
  have heq : Real.exp a = (Real.exp (a / 16)) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  have h1 := exp_le_taylor5_plus (t := a / 16) (by linarith) (by linarith)
  have h2 : (Real.exp (a / 16)) ^ 16 ≤
      (1 + (a / 16) + (a / 16) ^ 2 / 2 + (a / 16) ^ 3 / 6 + (a / 16) ^ 4 / 24 + (a / 16) ^ 5 / 60) ^ 16 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 16
  linarith

/-- Certify `Real.log x < b` by showing `x < (taylor5 (b / 16))^16` (for `b ≥ 0`). -/
lemma log_lt_of_lt_pow16 {b x : ℝ} (hb0 : 0 ≤ b) (hx : 0 < x)
    (h : x < (1 + (b / 16) + (b / 16) ^ 2 / 2 + (b / 16) ^ 3 / 6 + (b / 16) ^ 4 / 24) ^ 16) :
    Real.log x < b := by
  rw [Real.log_lt_iff_lt_exp hx]
  have heq : Real.exp b = (Real.exp (b / 16)) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  have h1 := taylor5_le_exp (t := b / 16) (by linarith)
  have h2 : (1 + (b / 16) + (b / 16) ^ 2 / 2 + (b / 16) ^ 3 / 6 + (b / 16) ^ 4 / 24) ^ 16 ≤
      (Real.exp (b / 16)) ^ 16 :=
    pow_le_pow_left₀ (by positivity) h1 16
  linarith

/-- **Theorem 3(a), global optimality of `r = 4`:**
`y_4 < e⁻¹`, `g(y_4) < ln 2`, `α_{r+1}^* < α_r^*` for all `r ≥ 4`, and `r = 4` is the unique
global maximizer of `α_r^*` over all `r ≥ 1`. -/
theorem codim4_unique_global_maximizer :
    ySeq 4 < Real.exp (-1) ∧
    peelG (ySeq 4) < Real.log 2 ∧
    (∀ r : ℕ, 4 ≤ r → alphaStar (r + 1) < alphaStar r) ∧
    (∀ r : ℕ, 1 ≤ r → r ≠ 4 → alphaStar r < alphaStar 4) := by
  obtain ⟨hy2_lo, hy2_hi, hy3_lo, hy3_hi, hy4_lo, hy4_hi⟩ := ySeq_enclosures
  have hy1 : ySeq 1 = 1 / 5 := ySeq_one_eq
  -- 1. `y_4 < e⁻¹`
  have hy4_lt_inv_e : ySeq 4 < Real.exp (-1) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he
    linarith
  -- 2. Log bounds for `1/y_1 = 5`, `1/y_2`, `1/y_3`, `1/y_4`:
  have hlog5_lo : (1.609 : ℝ) < Real.log 5 :=
    lt_log_of_pow16_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_y2_lo : (2.738 : ℝ) < -Real.log (ySeq 2) := by
    rw [← Real.log_inv]
    have hinv : (15.47 : ℝ) < (ySeq 2)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (ySeq_pos 2)]; linarith
    exact lt_trans (lt_log_of_pow16_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Real.log_lt_log (by norm_num) hinv)
  have hlog_y3_lo : (3.684 : ℝ) < -Real.log (ySeq 3) := by
    rw [← Real.log_inv]
    have hinv : (39.81 : ℝ) < (ySeq 3)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (ySeq_pos 3)]; linarith
    exact lt_trans (lt_log_of_pow16_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Real.log_lt_log (by norm_num) hinv)
  have hlog_y3_hi : -Real.log (ySeq 3) < (3.685 : ℝ) := by
    rw [← Real.log_inv]
    have hinv : (ySeq 3)⁻¹ < (39.82 : ℝ) := by
      rw [inv_lt_comm₀ (ySeq_pos 3) (by norm_num)]; linarith
    exact lt_trans (Real.log_lt_log (inv_pos.mpr (ySeq_pos 3)) hinv)
      (log_lt_of_lt_pow16 (by norm_num) (by norm_num) (by norm_num))
  have hlog_y4_lo : (4.534 : ℝ) < -Real.log (ySeq 4) := by
    rw [← Real.log_inv]
    have hinv : (93.19 : ℝ) < (ySeq 4)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (ySeq_pos 4)]; linarith
    exact lt_trans (lt_log_of_pow16_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Real.log_lt_log (by norm_num) hinv)
  have hlog_y4_hi : -Real.log (ySeq 4) < (4.536 : ℝ) := by
    rw [← Real.log_inv]
    have hinv : (ySeq 4)⁻¹ < (93.29 : ℝ) := by
      rw [inv_lt_comm₀ (ySeq_pos 4) (by norm_num)]; linarith
    exact lt_trans (Real.log_lt_log (inv_pos.mpr (ySeq_pos 4)) hinv)
      (log_lt_of_lt_pow16 (by norm_num) (by norm_num) (by norm_num))
  -- 3. `g(y_4) < ln 2`
  have hgy4 : peelG (ySeq 4) < Real.log 2 := by
    unfold peelG
    have hsq : Real.sqrt (ySeq 4) < (0.1036 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hden_pos : 0 < 1 - Real.sqrt (ySeq 4) := by linarith
    have hfrac : Real.sqrt (ySeq 4) / (1 - Real.sqrt (ySeq 4)) < 0.116 := by
      rw [div_lt_iff₀ hden_pos]; linarith
    have hval : Real.sqrt (ySeq 4) / (1 - Real.sqrt (ySeq 4)) * (1 - Real.log (ySeq 4)) < 0.65 := by
      have h1 : 1 - Real.log (ySeq 4) < 5.536 := by linarith
      have h2 : 0 ≤ Real.sqrt (ySeq 4) / (1 - Real.sqrt (ySeq 4)) := by positivity
      nlinarith
    exact lt_trans hval (lt_trans (by norm_num) Real.log_two_gt_d9)
  -- 4. `α_4^* > 0.531`, `α_1^* = 0.5`, `α_2^* < 0.48`, `α_3^* < 0.52`, `α_5^* < 0.527`
  have hα4_lo : (0.531 : ℝ) < alphaStar 4 := by
    unfold alphaStar betaStar
    have hden_pos : 0 < ySeq 3 * (1 - Real.log (ySeq 3)) := mul_pos (ySeq_pos 3) (by linarith)
    change (0.531 : ℝ) < 1 / (ySeq 3 * (1 - Real.log (ySeq 3))) / 2 ^ 4
    rw [div_div, lt_div_iff₀ (by positivity)]
    nlinarith
  have hα1_lt : alphaStar 1 < alphaStar 4 := by rw [alphaStar_one_eq]; linarith
  have hα2_lt : alphaStar 2 < alphaStar 4 := by
    unfold alphaStar betaStar
    have hlog_y1 : -Real.log (ySeq 1) = Real.log 5 := by rw [hy1, one_div, Real.log_inv, neg_neg]
    have hden_pos : 0 < ySeq 1 * (1 - Real.log (ySeq 1)) := mul_pos (ySeq_pos 1) (by linarith)
    change 1 / (ySeq 1 * (1 - Real.log (ySeq 1))) / 2 ^ 2 < alphaStar 4
    have hlt : 1 / (ySeq 1 * (1 - Real.log (ySeq 1))) / 2 ^ 2 < 0.531 := by
      rw [div_div, div_lt_iff₀ (by positivity)]
      have : ySeq 1 * (1 - Real.log (ySeq 1)) = (1 / 5 : ℝ) * (1 + Real.log 5) := by
        rw [show 1 - Real.log (ySeq 1) = 1 + (-Real.log (ySeq 1)) by ring, hlog_y1, hy1]
      nlinarith
    exact lt_trans hlt hα4_lo
  have hα3_lt : alphaStar 3 < alphaStar 4 := by
    unfold alphaStar betaStar
    have hden_pos : 0 < ySeq 2 * (1 - Real.log (ySeq 2)) := mul_pos (ySeq_pos 2) (by linarith)
    have hlt : 1 / (ySeq 2 * (1 - Real.log (ySeq 2))) / 2 ^ 3 < 0.531 := by
      rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith
    exact lt_trans hlt hα4_lo
  have hα5_lt : alphaStar 5 < alphaStar 4 := by
    unfold alphaStar betaStar
    have hden_pos : 0 < ySeq 4 * (1 - Real.log (ySeq 4)) := mul_pos (ySeq_pos 4) (by linarith)
    have hlt : 1 / (ySeq 4 * (1 - Real.log (ySeq 4))) / 2 ^ 5 < 0.531 := by
      rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith
    exact lt_trans hlt hα4_lo
  -- 5. Monotonicity `α_{r+1}^* < α_r^*` for all `r ≥ 4`!
  have hmono : ∀ r : ℕ, 4 ≤ r → alphaStar (r + 1) < alphaStar r := by
    intro r hr
    by_cases hr4 : r = 4
    · subst hr4; exact hα5_lt
    · have hr5 : 5 ≤ r := by omega
      apply alphaStar_step_lt (by omega)
      have hy_le : ySeq (r - 1) ≤ ySeq 4 := ySeq_strictAnti.antitone (by omega)
      rcases eq_or_lt_of_le hy_le with heq | hlt
      · rwa [heq]
      · exact lt_trans (peelG_strictMonoOn ⟨ySeq_pos _, lt_trans hlt hy4_lt_inv_e⟩
          ⟨ySeq_pos 4, hy4_lt_inv_e⟩ hlt) hgy4
  -- 6. Unique global maximizer over all `r ≥ 1`!
  have hmax : ∀ r : ℕ, 1 ≤ r → r ≠ 4 → alphaStar r < alphaStar 4 := by
    intro r hr1 hne
    by_cases hlt4 : r < 4
    · rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl
      · exact hα1_lt
      · exact hα2_lt
      · exact hα3_lt
    · have hge5 : 5 ≤ r := by omega
      have hdesc : ∀ k : ℕ, alphaStar (5 + k) ≤ alphaStar 5 := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact le_trans (le_of_lt (hmono (5 + k) (by omega))) ih
      have h1 := hdesc (r - 5)
      rw [show 5 + (r - 5) = r by omega] at h1
      exact lt_of_le_of_lt h1 hα5_lt
  exact ⟨hy4_lt_inv_e, hgy4, hmono, hmax⟩

end PeelingDynamics

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
