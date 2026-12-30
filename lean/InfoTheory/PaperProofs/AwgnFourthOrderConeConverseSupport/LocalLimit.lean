import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapAsymptotics
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.GaussianProps
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapBijection
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ConeDeriv
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ChiSqIBP
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Limit of the Cone Statistic (Lemma 3, Appendix B)

Formalizes Lemma 3 of `paper/awgn-fourth-order-cone-converse/main.tex`:
- Step 1: `F_W_limit`, `f_W_limit`, `f_W_limit_uniform`.
- Step 2 (`lemma3_part_a`): `√n (q_n - c_star P) → tau_scale P * z_eps ε`.
- Step 3 (`lemma3_part_b_threshold`): `sup_{|b| ≤ β_n} √n |r_n(j_n + b) - q_n| → 0`.
- Step 4 (`lemma3_part_b_density`): `sup_{|b| ≤ β_n} |√n deriv (F_n P n) (j_n + b) - kappa P ε| → 0`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### 1. Auxiliary Bounds and FTC for `hPhi` -/

/-- `phi` is 1-Lipschitz: `|φ(a) - φ(b)| ≤ |a - b|`. -/
lemma phi_lipschitz (a b : ℝ) : |phi a - phi b| ≤ |a - b| := by
  have hderiv : ∀ x : ℝ, HasDerivAt phi (-x * phi x) x := by
    intro x
    unfold phi
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
      have h := (((hasDerivAt_id' x).pow 2).neg).div_const 2
      convert h using 1
      ring
    have h2 := (Real.hasDerivAt_exp _).comp x h1
    have h3 := h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    convert h3 using 1
    · ext y; rfl
    · ring
  have hbound : ∀ x ∈ Set.univ, ‖-x * phi x‖ ≤ (1 : ℝ) := by
    intro x _
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (le_of_lt (phi_pos x))]
    unfold phi
    have hexp : |x| ≤ Real.exp (x ^ 2 / 2) := by
      have h1 : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by linarith [Real.add_one_le_exp (x ^ 2 / 2)]
      have h2 : |x| ≤ 1 + x ^ 2 / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (|x| - 1)]
      linarith
    have hmul : |x| * Real.exp (-(x ^ 2) / 2) ≤ 1 := by
      rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one (Real.exp_pos _)]
      exact hexp
    have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
    calc
      |x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2) / 2)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hpi hmul (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hderiv x).hasDerivWithinAt) hbound (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- The rescaled CDF integrand `hPhi P n w x = Φ(w √(max 0 (m + √(2m) x)) - √(nP))`. -/
def hPhi (P : ℝ) (n : ℕ) (w x : ℝ) : ℝ :=
  Phi (w * Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
    Real.sqrt ((n : ℝ) * P))

/-- The derivative of `hPhi P n w` in `x` (supported on `x > -√(m/2)`). -/
def hPhiDeriv (P : ℝ) (n : ℕ) (w x : ℝ) : ℝ :=
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let s : ℝ := Real.sqrt (2 * m)
  if 0 < m + s * x then
    phi (w * Real.sqrt (m + s * x) - Real.sqrt ((n : ℝ) * P)) *
      (w * s / (2 * Real.sqrt (m + s * x)))
  else 0

lemma hPhiDeriv_nonneg {P w : ℝ} {n : ℕ} (hw : 0 ≤ w) (x : ℝ) :
    0 ≤ hPhiDeriv P n w x := by
  unfold hPhiDeriv
  dsimp only
  split_ifs with h
  · exact mul_nonneg (le_of_lt (phi_pos _)) (by positivity)
  · exact le_rfl

lemma hPhi_eq_const_add_integral {P w : ℝ} {n : ℕ} (hn : 2 ≤ n) (hw : 0 < w) :
    Integrable (hPhiDeriv P n w) volume ∧
    (∀ y : ℝ, hPhi P n w y = Phi (-Real.sqrt ((n : ℝ) * P)) + ∫ x in Iic y, hPhiDeriv P n w x) ∧
    ∫ x, |hPhiDeriv P n w x| ≤ 1 := by
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := by dsimp only [m]; exact_mod_cast (by omega : 0 < n - 1)
  set s : ℝ := Real.sqrt (2 * m)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set a : ℝ := -m / s
  have ha_iff : ∀ x : ℝ, 0 < m + s * x ↔ a < x := by
    intro x; dsimp only [a]; rw [div_lt_iff₀ hs_pos]; constructor <;> intro h <;> linarith
  -- HasDerivAt of hPhi on (a, ∞)
  have hderiv : ∀ x : ℝ, a < x → HasDerivAt (hPhi P n w) (hPhiDeriv P n w x) x := by
    intro x hx
    have hpos : 0 < m + s * x := (ha_iff x).mpr hx
    have hlin : HasDerivAt (fun t : ℝ => m + s * t) s x := by
      have h := ((hasDerivAt_id' x).const_mul s).const_add m
      convert h using 1; ring
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (m + s * t)) (s / (2 * Real.sqrt (m + s * x))) x :=
      hlin.sqrt hpos.ne'
    have harg : HasDerivAt (fun t : ℝ => w * Real.sqrt (m + s * t) - Real.sqrt ((n : ℝ) * P))
        (w * s / (2 * Real.sqrt (m + s * x))) x := by
      have h := (hsq.const_mul w).sub_const (Real.sqrt ((n : ℝ) * P))
      convert h using 1; ring
    have hcomp := (hasDerivAt_Phi _).comp x harg
    have h_ev : (fun t => Phi (w * Real.sqrt (m + s * t) - Real.sqrt ((n : ℝ) * P))) =ᶠ[𝓝 x]
        hPhi P n w := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have ht_pos : 0 < m + s * t := (ha_iff t).mpr ht.out
      unfold hPhi
      rw [max_eq_right (le_of_lt ht_pos)]
    have hres := hcomp.congr_of_eventuallyEq h_ev.symm
    convert hres using 1
    unfold hPhiDeriv
    dsimp only
    simp only [show 0 < ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x from hpos, ↓reduceIte]
    rfl
  -- Continuity of hPhi on ℝ
  have hcont : Continuous (hPhi P n w) := by
    unfold hPhi; exact Phi_continuous.comp (by fun_prop)
  -- Value of hPhi for x ≤ a
  have hle_a : ∀ x ≤ a, hPhi P n w x = Phi (-Real.sqrt ((n : ℝ) * P)) := by
    intro x hx
    have hnp : m + s * x ≤ 0 := by
      have : ¬ a < x := not_lt.mpr hx
      exact not_lt.mp (mt (ha_iff x).mp this)
    unfold hPhi
    rw [max_eq_left hnp, Real.sqrt_zero, mul_zero, zero_sub]
  -- Integral on [c, d] for a < c ≤ d
  have h_sub_cd : ∀ c d : ℝ, a < c → c ≤ d →
      ∫ x in Ioc c d, hPhiDeriv P n w x = hPhi P n w d - hPhi P n w c := by
    intro c d hc hcd
    rw [← intervalIntegral.integral_of_le hcd]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
    · rw [uIcc_of_le hcd] at hx
      exact hderiv x (lt_of_lt_of_le hc hx.1)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hcd]
      intro x hx
      have hpos : 0 < m + s * x := (ha_iff x).mpr (lt_of_lt_of_le hc hx.1)
      have hcont_at : ContinuousAt (fun t : ℝ =>
          phi (w * Real.sqrt (m + s * t) - Real.sqrt ((n : ℝ) * P)) *
            (w * s / (2 * Real.sqrt (m + s * t)))) x := by
        refine (phi_continuous.comp (by fun_prop)).continuousAt.mul ?_
        exact continuousAt_const.div (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
          (by fun_prop))) (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne')
      refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ (by
        unfold hPhiDeriv; dsimp only
        simp only [show 0 < ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x from hpos, ↓reduceIte]; rfl)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_lt_of_le hc hx.1))] with t ht
      unfold hPhiDeriv; dsimp only
      simp only [show 0 < ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * t from (ha_iff t).mpr ht.out, ↓reduceIte]; rfl
  -- Measurability of hPhiDeriv
  have hmeas : Measurable (hPhiDeriv P n w) := by
    unfold hPhiDeriv
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_const (by fun_prop)
    · exact (phi_continuous.measurable.comp (by fun_prop)).mul
        (measurable_const.div (measurable_const.mul (Real.continuous_sqrt.measurable.comp (by fun_prop))))
  -- For any y > a, IntegrableOn (hPhiDeriv P n w) (Ioc a y) and integral = hPhi y - hPhi a
  have h_Ioc_ay : ∀ y : ℝ, a < y →
      IntegrableOn (hPhiDeriv P n w) (Ioc a y) volume ∧
      ∫ x in Ioc a y, hPhiDeriv P n w x = hPhi P n w y - Phi (-Real.sqrt ((n : ℝ) * P)) := by
    intro y hy
    have hnn : ∀ x, 0 ≤ hPhiDeriv P n w x := hPhiDeriv_nonneg (le_of_lt hw)
    -- Use monotone convergence as k → ∞ with c_k = a + (y - a)/(k + 2)
    let c : ℕ → ℝ := fun k => a + (y - a) / ((k : ℝ) + 2)
    have hc_gt : ∀ k, a < c k := fun k => by
      dsimp only [c]; have : 0 < (y - a) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity); linarith
    have hc_lt : ∀ k, c k < y := fun k => by
      dsimp only [c]
      have h1 : (y - a) / ((k : ℝ) + 2) < y - a :=
        div_lt_self (by linarith) (by linarith : (1 : ℝ) < (k : ℝ) + 2)
      linarith
    have hc_tendsto : Tendsto c atTop (𝓝 a) := by
      have hdiv : Tendsto (fun k : ℕ => (y - a) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hdiv
    -- Lintegral over Ioc a y
    have hlint : ∫⁻ x in Ioc a y, ENNReal.ofReal (hPhiDeriv P n w x) =
        ENNReal.ofReal (hPhi P n w y - Phi (-Real.sqrt ((n : ℝ) * P))) := by
      have h_ind_tendsto : ∀ x ∈ Ioc a y, Tendsto
          (fun k : ℕ => (Ioc (c k) y).indicator (fun t => ENNReal.ofReal (hPhiDeriv P n w t)) x)
          atTop (𝓝 (ENNReal.ofReal (hPhiDeriv P n w x))) := by
        intro x hx
        have hev : ∀ᶠ k : ℕ in atTop, c k < x := hc_tendsto.eventually (Iio_mem_nhds hx.1)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        rw [Set.indicator_of_mem (show x ∈ Ioc (c k) y from ⟨hk, hx.2⟩)]
      have h_mono : Monotone (fun k : ℕ => (Ioc (c k) y).indicator (fun t => ENNReal.ofReal (hPhiDeriv P n w t))) := by
        intro k₁ k₂ hk x
        have hc_anti : c k₂ ≤ c k₁ := by
          dsimp only [c]
          gcongr
        dsimp only
        by_cases h1 : x ∈ Ioc (c k₁) y
        · rw [Set.indicator_of_mem h1,
            Set.indicator_of_mem (show x ∈ Ioc (c k₂) y from ⟨lt_of_le_of_lt hc_anti h1.1, h1.2⟩)]
        · rw [Set.indicator_of_notMem h1]; exact bot_le
      have h_lim := lintegral_tendsto_of_tendsto_of_monotone
        (μ := volume.restrict (Ioc a y))
        (f := fun k => (Ioc (c k) y).indicator (fun t => ENNReal.ofReal (hPhiDeriv P n w t)))
        (F := fun t => ENNReal.ofReal (hPhiDeriv P n w t))
        (fun k => (hmeas.ennreal_ofReal.indicator measurableSet_Ioc).aemeasurable)
        (Filter.Eventually.of_forall fun x => fun k₁ k₂ hk => h_mono hk x)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact h_ind_tendsto x hx)
      have h_eval : ∀ k : ℕ,
          ∫⁻ x in Ioc a y, (Ioc (c k) y).indicator (fun t => ENNReal.ofReal (hPhiDeriv P n w t)) x =
            ENNReal.ofReal (hPhi P n w y - hPhi P n w (c k)) := by
        intro k
        rw [setLIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_left.mpr (Ioc_subset_Ioc (le_of_lt (hc_gt k)) le_rfl)]
        have hint_ck : IntegrableOn (hPhiDeriv P n w) (Ioc (c k) y) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt (hc_lt k))]
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (le_of_lt (hc_lt k))]
          intro x hx
          have hpos : 0 < m + s * x := (ha_iff x).mpr (lt_of_lt_of_le (hc_gt k) hx.1)
          have hcont_at : ContinuousAt (fun t : ℝ =>
              phi (w * Real.sqrt (m + s * t) - Real.sqrt ((n : ℝ) * P)) *
                (w * s / (2 * Real.sqrt (m + s * t)))) x := by
            refine (phi_continuous.comp (by fun_prop)).continuousAt.mul ?_
            exact continuousAt_const.div (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
              (by fun_prop))) (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne')
          refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ (by
            unfold hPhiDeriv; dsimp only
            simp only [show 0 < ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x from hpos, ↓reduceIte]; rfl)
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_lt_of_le (hc_gt k) hx.1))] with t ht
          unfold hPhiDeriv; dsimp only
          simp only [show 0 < ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * t from (ha_iff t).mpr ht.out, ↓reduceIte]; rfl
        rw [← ofReal_integral_eq_lintegral_ofReal hint_ck (Filter.Eventually.of_forall hnn),
          h_sub_cd (c k) y (hc_gt k) (le_of_lt (hc_lt k))]
      have h_rhs : Tendsto (fun k : ℕ => ENNReal.ofReal (hPhi P n w y - hPhi P n w (c k))) atTop
          (𝓝 (ENNReal.ofReal (hPhi P n w y - Phi (-Real.sqrt ((n : ℝ) * P))))) := by
        rw [← hle_a a le_rfl]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (hcont.continuousAt.tendsto.comp hc_tendsto))
      exact tendsto_nhds_unique (h_lim.congr fun k => h_eval k) h_rhs
    have hint : IntegrableOn (hPhiDeriv P n w) (Ioc a y) volume := by
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn), hlint]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    have hnn_sub : 0 ≤ hPhi P n w y - Phi (-Real.sqrt ((n : ℝ) * P)) := by
      rw [← hle_a a le_rfl]
      unfold hPhi
      exact sub_nonneg.mpr (Phi_strictMono.monotone (by
        have h1 : 0 ≤ Real.sqrt (max 0 (m + s * y)) := Real.sqrt_nonneg _
        have h2 : max 0 (m + s * a) = 0 := max_eq_left (by dsimp only [a]; field_simp [hs_pos.ne']; linarith)
        rw [h2, Real.sqrt_zero, mul_zero]; nlinarith))
    have h_eq := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
    rw [hlint] at h_eq
    have hnn_int : 0 ≤ ∫ x in Ioc a y, hPhiDeriv P n w x :=
      setIntegral_nonneg measurableSet_Ioc fun x _ => hnn x
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_int hnn_sub).mp h_eq
  -- Now prove global integrability on ℝ and integral ≤ 1
  have hnn : ∀ x, 0 ≤ hPhiDeriv P n w x := hPhiDeriv_nonneg (le_of_lt hw)
  have hzero_le : ∀ x ≤ a, hPhiDeriv P n w x = 0 := by
    intro x hx; unfold hPhiDeriv; dsimp only
    have hnp : ¬ 0 < m + s * x := fun h => not_lt.mpr hx ((ha_iff x).mp h)
    simp only [show ¬ 0 < ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x from hnp, ↓reduceIte]
  have hlint_all : ∫⁻ x, ENNReal.ofReal (hPhiDeriv P n w x) ≤ ENNReal.ofReal 1 := by
    let y : ℕ → ℝ := fun k => a + (k : ℝ) + 1
    have hy_gt : ∀ k, a < y k := fun k => by dsimp only [y]; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
    have h_mono : Monotone (fun k : ℕ => (Ioc a (y k)).indicator (fun t => ENNReal.ofReal (hPhiDeriv P n w t))) := by
      intro k₁ k₂ hk x
      have hy_le : y k₁ ≤ y k₂ := by dsimp only [y]; gcongr
      dsimp only
      by_cases h1 : x ∈ Ioc a (y k₁)
      · rw [Set.indicator_of_mem h1,
          Set.indicator_of_mem (show x ∈ Ioc a (y k₂) from ⟨h1.1, h1.2.trans hy_le⟩)]
      · rw [Set.indicator_of_notMem h1]; exact bot_le
    have h_tendsto : ∀ x : ℝ, Tendsto
        (fun k : ℕ => (Ioc a (y k)).indicator (fun t => ENNReal.ofReal (hPhiDeriv P n w t)) x)
        atTop (𝓝 (ENNReal.ofReal (hPhiDeriv P n w x))) := by
      intro x
      by_cases hx : a < x
      · obtain ⟨K, hK⟩ := exists_nat_gt (x - a)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop K] with k hk
        have hxk : x ≤ y k := by
          dsimp only [y]
          have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        rw [Set.indicator_of_mem (show x ∈ Ioc a (y k) from ⟨hx, hxk⟩)]
      · have h0 : hPhiDeriv P n w x = 0 := hzero_le x (not_lt.mp hx)
        simp only [h0, ENNReal.ofReal_zero]
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => ?_)
        dsimp only
        rw [Set.indicator_of_notMem (show x ∉ Ioc a (y k) from fun h => hx h.1)]
    have h_lim := lintegral_tendsto_of_tendsto_of_monotone
      (μ := volume)
      (f := fun k => (Ioc a (y k)).indicator (fun t => ENNReal.ofReal (hPhiDeriv P n w t)))
      (F := fun t => ENNReal.ofReal (hPhiDeriv P n w t))
      (fun k => (hmeas.ennreal_ofReal.indicator measurableSet_Ioc).aemeasurable)
      (Filter.Eventually.of_forall fun x => fun k₁ k₂ hk => h_mono hk x)
      (Filter.Eventually.of_forall h_tendsto)
    refine le_of_tendsto h_lim (Filter.Eventually.of_forall fun k => ?_)
    rw [lintegral_indicator measurableSet_Ioc]
    have ⟨hint_k, hval_k⟩ := h_Ioc_ay (y k) (hy_gt k)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (Filter.Eventually.of_forall hnn), hval_k]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Phi_le_one (w * Real.sqrt (max 0 (m + s * y k)) - Real.sqrt ((n : ℝ) * P))
    have h2 := Phi_nonneg (-Real.sqrt ((n : ℝ) * P))
    unfold hPhi; linarith
  have hint_all : Integrable (hPhiDeriv P n w) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
    exact lt_of_le_of_lt hlint_all ENNReal.ofReal_lt_top
  refine ⟨hint_all, ?_, ?_⟩
  · intro y
    by_cases hy : y ≤ a
    · rw [hle_a y hy]
      have h0 : ∫ x in Iic y, hPhiDeriv P n w x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx => hzero_le x (hx.out.trans hy)
      rw [h0, add_zero]
    · push Not at hy
      have hsplit : Iic y = Iic a ∪ Ioc a y := (Set.Iic_union_Ioc_eq_Iic (le_of_lt hy)).symm
      rw [hsplit, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn]
      have h0 : ∫ x in Iic a, hPhiDeriv P n w x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx => hzero_le x hx.out
      rw [h0, zero_add, (h_Ioc_ay y hy).2]
      ring
  · have h_abs : ∫ x, |hPhiDeriv P n w x| = ∫ x, hPhiDeriv P n w x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => abs_of_nonneg (hnn x))
    rw [h_abs]
    have h_eq := ofReal_integral_eq_lintegral_ofReal hint_all (Filter.Eventually.of_forall hnn)
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, h_eq]
    exact hlint_all

/-! ### 2. Step 1: Limits for `F_W` and `f_W` -/

/-- **Appendix B, Step 1 (CDF limit)**:
`F_W P n (√P + u / √n) → Φ(u / B_scale P)` for every `u : ℝ`. -/
lemma F_W_limit (hF : FellerEdgeworthInput) {P : ℝ} (hP : 0 < P) (u : ℝ) :
    Tendsto (fun n : ℕ => F_W P n (Real.sqrt P + u / Real.sqrt (n : ℝ)))
      atTop (𝓝 (Phi (u / B_scale P))) := by
  set σ : ℝ := Real.sqrt (P / 2)
  have hB_eq : B_scale P = Real.sqrt (1 + σ ^ 2) := by
    unfold B_scale; dsimp only [σ]
    rw [Real.sq_sqrt (by positivity)]
  -- Gaussian limit: ∫ hPhi P n w_n x * phi x → ∫ Phi(u + σ x) phi x = Phi(u / B)
  have h_gauss : Tendsto (fun n : ℕ =>
      ∫ x, hPhi P n (Real.sqrt P + u / Real.sqrt (n : ℝ)) x * phi x)
      atTop (𝓝 (Phi (u / B_scale P))) := by
    rw [hB_eq, ← integral_Phi_mul_phi σ u]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence phi ?_ integrable_phi ?_ ?_
    · intro n
      exact ((Phi_continuous.comp (by fun_prop)).mul phi_continuous).aestronglyMeasurable
    · intro n
      filter_upwards with x
      unfold hPhi
      rw [Real.norm_of_nonneg (mul_nonneg (Phi_nonneg _) (le_of_lt (phi_pos x)))]
      exact mul_le_of_le_one_left (le_of_lt (phi_pos x)) (Phi_le_one _)
    · filter_upwards with x
      -- Show (√P + u/√n) √(max 0 (m + √(2m) x)) - √(nP) → u + σ x
      have harg : Tendsto (fun n : ℕ =>
          (Real.sqrt P + u / Real.sqrt (n : ℝ)) *
            Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
          Real.sqrt ((n : ℝ) * P)) atTop (𝓝 (u + σ * x)) := by
        -- For large n, m + √(2m) x > 0
        have hm_pos : ∀ᶠ n : ℕ in atTop,
            2 ≤ n ∧ 0 < ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x := by
          have ht : Tendsto (fun n : ℕ => Real.sqrt (2 / ((n - 1 : ℕ) : ℝ)) * |x|) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ => 2 / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
            simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).mul_const |x|
          filter_upwards [eventually_ge_atTop 2, ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hlt
          refine ⟨hn, ?_⟩
          have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
          have hsq : Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) =
              ((n - 1 : ℕ) : ℝ) * Real.sqrt (2 / ((n - 1 : ℕ) : ℝ)) := by
            rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
            field_simp [(Real.sqrt_pos.mpr hm).ne']
            rw [Real.sq_sqrt (le_of_lt hm)]
          have habs : |Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x| ≤ ((n - 1 : ℕ) : ℝ) / 2 := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hsq, mul_assoc]
            nlinarith [hlt]
          linarith [(abs_le.mp habs).1]
        -- Algebraic rewrite: √(H) - √n = (H - n) / (√H + √n) = (√(2m) x - 1) / (√H + √n) → x / √2
        -- and √(H / n) → 1
        have h_ratio : Tendsto (fun n : ℕ =>
            Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) /
              Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
          have h_inner : Tendsto (fun n : ℕ =>
              (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x) / (n : ℝ)) atTop (𝓝 1) := by
            have h1 : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
              have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
              have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
                simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_inv
              refine hsub.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with n hn
              have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
              rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn'.ne']
            have h2 : Tendsto (fun n : ℕ => Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
              have h_le : ∀ᶠ n : ℕ in atTop,
                  0 ≤ Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) / (n : ℝ) ∧
                  Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) / (n : ℝ) ≤ Real.sqrt 2 / Real.sqrt (n : ℝ) := by
                filter_upwards [eventually_ge_atTop 1] with n hn
                have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                refine ⟨by positivity, ?_⟩
                have hle : Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
                  rw [← Real.sqrt_mul (by norm_num)]
                  exact Real.sqrt_le_sqrt (by gcongr; exact_mod_cast Nat.sub_le n 1)
                rw [div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hn')]
                calc
                  Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * Real.sqrt (n : ℝ)
                    ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
                  _ = Real.sqrt 2 * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hn')]
              have h_zero : Tendsto (fun n : ℕ => Real.sqrt 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
              exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero
                (h_le.mono fun _ h => h.1) (h_le.mono fun _ h => h.2)
            have hsum := h1.add (h2.mul_const x)
            simp only [zero_mul, add_zero] at hsum
            refine hsum.congr' (Filter.Eventually.of_forall fun n => by ring)
          have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp h_inner
          rw [Real.sqrt_one] at hsq
          refine hsq.congr' ?_
          filter_upwards [hm_pos] with n ⟨hn, hpos⟩
          dsimp only [Function.comp_apply]
          rw [max_eq_right (le_of_lt hpos), Real.sqrt_div (le_of_lt hpos)]
        have h_diff : Tendsto (fun n : ℕ =>
            Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) -
              Real.sqrt (n : ℝ)) atTop (𝓝 (x / Real.sqrt 2)) := by
          have h_num : Tendsto (fun n : ℕ =>
              (Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x - 1) / Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt 2 * x)) := by
            have h1 : Tendsto (fun n : ℕ => Real.sqrt (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (Real.sqrt 2)) := by
              have h_in : Tendsto (fun n : ℕ => 2 * (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 2) := by
                have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
                have hrat : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
                  have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
                    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_inv
                  refine hsub.congr' ?_
                  filter_upwards [eventually_ge_atTop 1] with n hn
                  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                  rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn'.ne']
                simpa using hrat.const_mul 2
              refine (Real.continuous_sqrt.continuousAt.tendsto.comp h_in).congr'
                (Filter.Eventually.of_forall fun n => by dsimp only [Function.comp_apply]; rw [mul_div_assoc])
            have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
            have hsub := (h1.mul_const x).sub h2
            rw [sub_zero] at hsub
            refine hsub.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [Real.sqrt_div (by positivity)]; ring
          have h_den : Tendsto (fun n : ℕ =>
              Real.sqrt (max 0 (((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x)) /
                Real.sqrt (n : ℝ) + 1) atTop (𝓝 2) := by
            have h := h_ratio.add (tendsto_const_nhds (x := (1 : ℝ)))
            rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
            exact h
          have hquot := h_num.div h_den (by norm_num)
          have hval : Real.sqrt 2 * x / 2 = x / Real.sqrt 2 := by
            field_simp [(Real.sqrt_pos.mpr two_pos).ne']
            rw [Real.sq_sqrt (by norm_num)]; ring
          rw [hval] at hquot
          refine hquot.congr' ?_
          filter_upwards [hm_pos] with n ⟨hn, hpos⟩
          have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
          set H := ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x
          dsimp only [Pi.div_apply]
          rw [max_eq_right (le_of_lt hpos)]
          have hH_sub : H - (n : ℝ) = Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * x - 1 := by
            dsimp only [H]
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
          have hden_pos : 0 < Real.sqrt H + Real.sqrt (n : ℝ) := by positivity
          have hdiff_sq : (Real.sqrt H - Real.sqrt (n : ℝ)) * (Real.sqrt H + Real.sqrt (n : ℝ)) = H - (n : ℝ) := by
            nlinarith [Real.sq_sqrt (le_of_lt hpos), Real.sq_sqrt (le_of_lt hn')]
          field_simp [hsqn.ne', hden_pos.ne']
          linarith [hH_sub, hdiff_sq]
        have hcomb := (h_diff.const_mul (Real.sqrt P)).add (h_ratio.const_mul u)
        have hlim_eq : Real.sqrt P * (x / Real.sqrt 2) + u * 1 = u + σ * x := by
          dsimp only [σ]
          rw [Real.sqrt_div (le_of_lt hP)]; ring
        rw [hlim_eq] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [Real.sqrt_mul (le_of_lt hn')]
        ring
      exact (Phi_continuous.continuousAt.tendsto.comp harg).mul_const (phi x)
  -- Compare F_W with Gaussian integral via ibp_density_diff_bound + chiSq_clt
  rw [Metric.tendsto_atTop] at h_gauss ⊢
  intro η hη
  obtain ⟨N₁, hN₁⟩ := h_gauss (η / 2) (by linarith)
  have hclt := chiSq_clt hF (η / 2) (by linarith)
  rw [Filter.eventually_atTop] at hclt
  obtain ⟨N₂, hN₂⟩ := hclt
  -- Eventually √P + u / √n > 0
  have hw_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt P + u / Real.sqrt (n : ℝ) := by
    have ht : Tendsto (fun n : ℕ => Real.sqrt P + u / Real.sqrt (n : ℝ)) atTop (𝓝 (Real.sqrt P)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    exact ht.eventually (Ioi_mem_nhds (Real.sqrt_pos.mpr hP))
  rw [Filter.eventually_atTop] at hw_pos
  obtain ⟨N₃, hN₃⟩ := hw_pos
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ge2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set w := Real.sqrt P + u / Real.sqrt (n : ℝ)
  have hw : 0 < w := hN₃ n hn3
  have hm1 : 1 ≤ n - 1 := by omega
  -- Rewrite F_W P n w as ∫ hPhi * chiSqNormPDF
  have hFW_eq : F_W P n w = ∫ x, hPhi P n w x * chiSqNormPDF (n - 1) x := by
    rw [integral_mul_chiSqNormPDF hm1]
    unfold F_W hPhi
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hm' : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hs' : 0 < Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hsimp : ((n - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) *
        ((y - ((n - 1 : ℕ) : ℝ)) / Real.sqrt (2 * ((n - 1 : ℕ) : ℝ))) = y := by
      field_simp [hs'.ne']; ring
    rw [hsimp, max_eq_right (le_of_lt hy.out)]
  have ⟨hh'_int, hh_eq, htv⟩ := hPhi_eq_const_add_integral (P := P) hn_ge2 hw
  have h_ibp := ibp_density_diff_bound
    (integrable_chiSqNormPDF hm1) (integral_chiSqNormPDF_eq_one hm1)
    integrable_phi integral_phi_eq_one
    hh'_int hh_eq
    (fun x => by
      rw [integral_Iic_chiSqNormPDF hm1 x]
      exact hN₂ n hn2 x)
  rw [← hFW_eq] at h_ibp
  have h_ibp_le : |F_W P n w - ∫ x, hPhi P n w x * phi x| ≤ η / 2 :=
    h_ibp.trans (mul_le_of_le_one_right (by linarith) htv)
  have h_g := hN₁ n hn1
  rw [Real.dist_eq] at h_g ⊢
  calc
    |F_W P n w - Phi (u / B_scale P)|
      ≤ |F_W P n w - ∫ x, hPhi P n w x * phi x| +
          |(∫ x, hPhi P n w x * phi x) - Phi (u / B_scale P)| := abs_sub_le _ _ _
    _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt h_ibp_le h_g
    _ = η := by ring

/-- `u ↦ f_W P n (√P + u / √n) / √n` is 1-Lipschitz for `n ≥ 2`. -/
lemma f_W_div_sqrt_lipschitz {P : ℝ} {n : ℕ} (hn : 2 ≤ n) (u₁ u₂ : ℝ) :
    |f_W P n (Real.sqrt P + u₁ / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) -
      f_W P n (Real.sqrt P + u₂ / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)| ≤ |u₁ - u₂| := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  set w₁ := Real.sqrt P + u₁ / Real.sqrt (n : ℝ)
  set w₂ := Real.sqrt P + u₂ / Real.sqrt (n : ℝ)
  have hint_f : ∀ w : ℝ, IntegrableOn
      (fun h : ℝ => Real.sqrt h * phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h)
      (Ioi 0) volume := fun w => by
    refine (integrableOn_sqrt_mul_chiSqPDF (k := n - 1) (by omega)).mono' ?_ ?_
    · exact ((Real.continuous_sqrt.mul (phi_continuous.comp
        ((continuous_const.mul Real.continuous_sqrt).sub continuous_const))).aestronglyMeasurable.restrict).mul
        (integrableOn_chiSqPDF (k := n - 1) (by omega)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      have hnn := chiSqPDF_nonneg (k := n - 1) (by omega) h
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (phi_pos _))) hnn)]
      have hphi_le1 : phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) ≤ 1 := by
        unfold phi
        have h1 : Real.exp (-((w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
        nlinarith [Real.exp_pos (-((w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) ^ 2) / 2)]
      calc
        Real.sqrt h * phi (w * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) * chiSqPDF (n - 1) h
          ≤ Real.sqrt h * 1 * chiSqPDF (n - 1) h := by gcongr
        _ = Real.sqrt h * chiSqPDF (n - 1) h := by ring
  have hsub : f_W P n w₁ / Real.sqrt (n : ℝ) - f_W P n w₂ / Real.sqrt (n : ℝ) =
      (Real.sqrt (n : ℝ))⁻¹ * ∫ h in Ioi (0 : ℝ),
        Real.sqrt h * (phi (w₁ * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) -
          phi (w₂ * Real.sqrt h - Real.sqrt ((n : ℝ) * P))) * chiSqPDF (n - 1) h := by
    unfold f_W
    rw [← sub_div, div_eq_inv_mul, ← integral_sub (hint_f w₁) (hint_f w₂)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun h _ => by ring
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hsqn)]
  have hint_h : IntegrableOn (fun h : ℝ => (|u₁ - u₂| / Real.sqrt (n : ℝ)) * (h * chiSqPDF (n - 1) h))
      (Ioi 0) volume := by
    have h_eq : EqOn (fun h : ℝ => h * chiSqPDF (n - 1) h)
        (fun h => ((n - 1 : ℕ) : ℝ) * chiSqPDF (n - 1 + 2) h) (Ioi 0) := by
      intro h hh
      unfold chiSqPDF
      simp only [hh.out, ↓reduceIte]
      have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hcast : ((n - 1 + 2 : ℕ) : ℝ) / 2 = ((n - 1 : ℕ) : ℝ) / 2 + 1 := by push_cast; ring
      rw [hcast, Real.Gamma_add_one (by positivity), Real.rpow_add two_pos, Real.rpow_one,
        show ((n - 1 : ℕ) : ℝ) / 2 + 1 - 1 = ((n - 1 : ℕ) : ℝ) / 2 - 1 + 1 by ring,
        Real.rpow_add hh.out, Real.rpow_one]
      have h2ne : (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have hgne : Real.Gamma (((n - 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      field_simp [h2ne, hgne, hm_pos.ne']
    have hint_hh : IntegrableOn (fun h : ℝ => h * chiSqPDF (n - 1) h) (Ioi 0) volume :=
      IntegrableOn.congr_fun ((integrableOn_chiSqPDF (k := n - 1 + 2) (by omega)).const_mul _)
        (fun h hh => (h_eq hh).symm) measurableSet_Ioi
    exact hint_hh.const_mul _
  have h_le : |∫ h in Ioi (0 : ℝ),
        Real.sqrt h * (phi (w₁ * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) -
          phi (w₂ * Real.sqrt h - Real.sqrt ((n : ℝ) * P))) * chiSqPDF (n - 1) h| ≤
      ∫ h in Ioi (0 : ℝ), (|u₁ - u₂| / Real.sqrt (n : ℝ)) * (h * chiSqPDF (n - 1) h) := by
    calc
      |∫ h in Ioi (0 : ℝ),
          Real.sqrt h * (phi (w₁ * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) -
            phi (w₂ * Real.sqrt h - Real.sqrt ((n : ℝ) * P))) * chiSqPDF (n - 1) h|
        ≤ ∫ h in Ioi (0 : ℝ),
          |Real.sqrt h * (phi (w₁ * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) -
            phi (w₂ * Real.sqrt h - Real.sqrt ((n : ℝ) * P))) * chiSqPDF (n - 1) h| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict (Ioi (0 : ℝ)))
              (fun h => Real.sqrt h * (phi (w₁ * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) -
                phi (w₂ * Real.sqrt h - Real.sqrt ((n : ℝ) * P))) * chiSqPDF (n - 1) h)
      _ ≤ ∫ h in Ioi (0 : ℝ), (|u₁ - u₂| / Real.sqrt (n : ℝ)) * (h * chiSqPDF (n - 1) h) := by
            refine setIntegral_mono_on ?_ hint_h measurableSet_Ioi fun h hh => ?_
            · exact IntegrableOn.congr_fun (((hint_f w₁).sub (hint_f w₂)).abs)
                (fun h _ => by simp only [Pi.sub_apply]; congr 1; ring) measurableSet_Ioi
            · have hnn := chiSqPDF_nonneg (k := n - 1) (by omega) h
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg h), abs_of_nonneg hnn]
              have hlip := phi_lipschitz (w₁ * Real.sqrt h - Real.sqrt ((n : ℝ) * P))
                (w₂ * Real.sqrt h - Real.sqrt ((n : ℝ) * P))
              have harg_eq : (w₁ * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) -
                  (w₂ * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) =
                  (u₁ - u₂) / Real.sqrt (n : ℝ) * Real.sqrt h := by
                dsimp only [w₁, w₂]; ring
              rw [harg_eq, abs_mul, abs_div, abs_of_pos hsqn, abs_of_nonneg (Real.sqrt_nonneg h)] at hlip
              calc
                Real.sqrt h * |phi (w₁ * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) -
                    phi (w₂ * Real.sqrt h - Real.sqrt ((n : ℝ) * P))| * chiSqPDF (n - 1) h
                  ≤ Real.sqrt h * (|u₁ - u₂| / Real.sqrt (n : ℝ) * Real.sqrt h) * chiSqPDF (n - 1) h := by
                      gcongr
                _ = (|u₁ - u₂| / Real.sqrt (n : ℝ)) * ((Real.sqrt h * Real.sqrt h) * chiSqPDF (n - 1) h) := by
                      ring
                _ = (|u₁ - u₂| / Real.sqrt (n : ℝ)) * (h * chiSqPDF (n - 1) h) := by
                      rw [Real.mul_self_sqrt (le_of_lt hh.out)]
  rw [integral_const_mul, integral_mul_chiSqPDF (k := n - 1) (by omega)] at h_le
  calc
    (Real.sqrt (n : ℝ))⁻¹ * |∫ h in Ioi (0 : ℝ),
        Real.sqrt h * (phi (w₁ * Real.sqrt h - Real.sqrt ((n : ℝ) * P)) -
          phi (w₂ * Real.sqrt h - Real.sqrt ((n : ℝ) * P))) * chiSqPDF (n - 1) h|
      ≤ (Real.sqrt (n : ℝ))⁻¹ * ((|u₁ - u₂| / Real.sqrt (n : ℝ)) * ((n - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h_le (by positivity)
    _ = |u₁ - u₂| * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
          field_simp [hsqn.ne', hn'.ne']
          rw [Real.sq_sqrt (le_of_lt hn')]; ring
    _ ≤ |u₁ - u₂| * 1 := by
          gcongr
          rw [div_le_one hn']; exact_mod_cast Nat.sub_le n 1
    _ = |u₁ - u₂| := mul_one _

/-- **Appendix B, Step 1 (pointwise density limit)**:
`f_W P n (√P + u / √n) / √n → φ(u / B_scale P) / B_scale P` for every `u : ℝ`. -/
lemma f_W_limit (hF : FellerEdgeworthInput) {P : ℝ} (hP : 0 < P) (u : ℝ) :
    Tendsto (fun n : ℕ => f_W P n (Real.sqrt P + u / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 (phi (u / B_scale P) / B_scale P)) := by
  have hB_ge1 : 1 ≤ B_scale P := by
    unfold B_scale; rw [Real.one_le_sqrt]; linarith
  have hB_pos : 0 < B_scale P := by linarith
  rw [Metric.tendsto_atTop]
  intro η hη
  set δ : ℝ := η / 4
  have hδ : 0 < δ := by positivity
  have h1 := (Metric.tendsto_atTop.mp (F_W_limit hF hP (u + δ))) (δ * η / 4) (by positivity)
  have h2 := (Metric.tendsto_atTop.mp (F_W_limit hF hP u)) (δ * η / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  refine ⟨max (max N₁ N₂) 2, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_ge2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  set G_n : ℝ → ℝ := fun v => F_W P n (Real.sqrt P + v / Real.sqrt (n : ℝ))
  set G_n' : ℝ → ℝ := fun v => f_W P n (Real.sqrt P + v / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)
  set G : ℝ → ℝ := fun v => Phi (v / B_scale P)
  set G' : ℝ → ℝ := fun v => phi (v / B_scale P) / B_scale P
  have hGn_deriv : ∀ v : ℝ, HasDerivAt G_n (G_n' v) v := fun v => by
    have hlin : HasDerivAt (fun t : ℝ => Real.sqrt P + t / Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))⁻¹ v := by
      have h := ((hasDerivAt_id' v).div_const (Real.sqrt (n : ℝ))).const_add (Real.sqrt P)
      convert h using 1; ring
    have hcomp := (hasDerivAt_F_W (P := P) hn_ge2 _).comp v hlin
    convert hcomp using 1
    · ext t; rfl
    · dsimp only [G_n']; ring
  have hG_deriv : ∀ v : ℝ, HasDerivAt G (G' v) v := fun v => by
    have hcomp := (hasDerivAt_Phi (v / B_scale P)).comp v ((hasDerivAt_id' v).div_const (B_scale P))
    convert hcomp using 1
    · ext t; rfl
    · dsimp only [G']; ring
  -- MVT on [u, u + δ] for G_n and G
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope G_n G_n' (by linarith : u < u + δ)
    (fun v _ => (hGn_deriv v).continuousAt.continuousWithinAt) (fun v _ => hGn_deriv v)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope G G' (by linarith : u < u + δ)
    (fun v _ => (hG_deriv v).continuousAt.continuousWithinAt) (fun v _ => hG_deriv v)
  have hsub_eq : u + δ - u = δ := by ring
  rw [hsub_eq] at hξ₁_eq hξ₂_eq
  -- |G_n'(u) - G_n'(ξ₁)| ≤ δ
  have hlip1 : |G_n' u - G_n' ξ₁| ≤ δ := by
    refine (f_W_div_sqrt_lipschitz hn_ge2 u ξ₁).trans ?_
    rw [abs_le]; constructor <;> linarith [hξ₁_mem.1, hξ₁_mem.2]
  -- |G'(u) - G'(ξ₂)| ≤ δ
  have hlip2 : |G' u - G' ξ₂| ≤ δ := by
    dsimp only [G']
    rw [← sub_div, abs_div, abs_of_pos hB_pos]
    have h1 := phi_lipschitz (u / B_scale P) (ξ₂ / B_scale P)
    rw [← sub_div, abs_div, abs_of_pos hB_pos] at h1
    have hle_d : |u - ξ₂| ≤ δ := by rw [abs_le]; constructor <;> linarith [hξ₂_mem.1, hξ₂_mem.2]
    calc
      |phi (u / B_scale P) - phi (ξ₂ / B_scale P)| / B_scale P
        ≤ (|u - ξ₂| / B_scale P) / B_scale P := div_le_div_of_nonneg_right h1 (le_of_lt hB_pos)
      _ ≤ (δ / 1) / 1 := by gcongr
      _ = δ := by ring
  -- |G_n'(ξ₁) - G'(ξ₂)| = |(G_n(u+δ) - G(u+δ)) - (G_n(u) - G(u))| / δ < η / 2
  have h_mid : |G_n' ξ₁ - G' ξ₂| < η / 2 := by
    rw [hξ₁_eq, hξ₂_eq, ← sub_div, abs_div, abs_of_pos hδ]
    have h_u1 := hN₁ n hn1
    have h_u2 := hN₂ n hn2
    rw [Real.dist_eq] at h_u1 h_u2
    have hnum : |(G_n (u + δ) - G_n u) - (G (u + δ) - G u)| < δ * η / 2 := by
      have heq : (G_n (u + δ) - G_n u) - (G (u + δ) - G u) =
          (G_n (u + δ) - G (u + δ)) - (G_n u - G u) := by ring
      rw [heq]
      calc
        |(G_n (u + δ) - G (u + δ)) - (G_n u - G u)|
          ≤ |G_n (u + δ) - G (u + δ)| + |G_n u - G u| := abs_sub _ _
        _ < δ * η / 4 + δ * η / 4 := add_lt_add h_u1 h_u2
        _ = δ * η / 2 := by ring
    rw [div_lt_iff₀ hδ]
    linarith
  rw [Real.dist_eq]
  calc
    |G_n' u - G' u|
      ≤ |G_n' u - G_n' ξ₁| + |G_n' ξ₁ - G' u| := abs_sub_le _ _ _
    _ ≤ |G_n' u - G_n' ξ₁| + (|G_n' ξ₁ - G' ξ₂| + |G' ξ₂ - G' u|) := by
          gcongr; exact abs_sub_le _ _ _
    _ < δ + (η / 2 + δ) := by
          rw [abs_sub_comm (G' ξ₂)]
          linarith [hlip1, hlip2, h_mid]
    _ = η := by dsimp only [δ]; ring

/-- **Appendix B, Step 1 (uniform density limit on compacts)**:
For any `M > 0`, `f_W P n (√P + u / √n) / √n → φ(u / B_scale P) / B_scale P`
uniformly for `u ∈ [-M, M]`. -/
lemma f_W_limit_uniform (hF : FellerEdgeworthInput) {P : ℝ} (hP : 0 < P) {M : ℝ} (hM : 0 < M) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc (-M) M,
      |f_W P n (Real.sqrt P + u / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) -
        phi (u / B_scale P) / B_scale P| ≤ η := by
  intro η hη
  have hB_ge1 : 1 ≤ B_scale P := by unfold B_scale; rw [Real.one_le_sqrt]; linarith
  have hB_pos : 0 < B_scale P := by linarith
  -- Choose K ∈ ℕ large enough that 2 M / K ≤ η / 4
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * M / η)
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
  set step : ℝ := 2 * M / (K : ℝ)
  have hstep_le : step ≤ η / 4 := by
    dsimp only [step]
    rw [div_le_iff₀ hK_pos]
    have h1 := (div_lt_iff₀ hη).mp hK
    linarith
  -- Grid points g_j = -M + j * step for j : Fin (K + 1)
  let g : Fin (K + 1) → ℝ := fun j => -M + (j : ℝ) * step
  have h_grid : ∀ j : Fin (K + 1), ∀ᶠ n : ℕ in atTop,
      |f_W P n (Real.sqrt P + g j / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) -
        phi (g j / B_scale P) / B_scale P| ≤ η / 2 := fun j =>
    (f_W_limit hF hP (g j)).eventually (Metric.closedBall_mem_nhds _ (by linarith : 0 < η / 2))
  have h_all_grid : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (K + 1),
      |f_W P n (Real.sqrt P + g j / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) -
        phi (g j / B_scale P) / B_scale P| ≤ η / 2 :=
    Filter.eventually_all.mpr h_grid
  filter_upwards [eventually_ge_atTop 2, h_all_grid] with n hn hgrid u hu
  -- Pick nearest grid point j = ⌊(u + M) / step⌋
  have hstep_pos : 0 < step := by positivity
  set idx : ℕ := min K (Nat.floor ((u + M) / step))
  have hidx_lt : idx < K + 1 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
  let j : Fin (K + 1) := ⟨idx, hidx_lt⟩
  have hdist : |u - g j| ≤ step := by
    have hnn : 0 ≤ (u + M) / step := div_nonneg (by linarith [hu.1]) (le_of_lt hstep_pos)
    have hleK : (u + M) / step ≤ (K : ℝ) := by
      rw [div_le_iff₀ hstep_pos]; dsimp only [step]
      have : (K : ℝ) * (2 * M / (K : ℝ)) = 2 * M := by field_simp [hK_pos.ne']
      linarith [hu.2]
    have hfl_le : (Nat.floor ((u + M) / step) : ℝ) ≤ (u + M) / step := Nat.floor_le hnn
    have hlt_fl : (u + M) / step < (Nat.floor ((u + M) / step) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_leK : Nat.floor ((u + M) / step) ≤ K := Nat.floor_le_of_le hleK
    have hidx_eq : idx = Nat.floor ((u + M) / step) := Nat.min_eq_right hfl_leK
    have hj_val : (j : ℝ) = (Nat.floor ((u + M) / step) : ℝ) := by
      change (idx : ℝ) = _; rw [hidx_eq]
    dsimp only [g]
    rw [hj_val, abs_le]
    have h1 : (Nat.floor ((u + M) / step) : ℝ) * step ≤ u + M :=
      (le_div_iff₀ hstep_pos).mp hfl_le
    have h2 : u + M < ((Nat.floor ((u + M) / step) : ℝ) + 1) * step :=
      (div_lt_iff₀ hstep_pos).mp hlt_fl
    constructor <;> linarith
  have hlip_n := (f_W_div_sqrt_lipschitz (P := P) hn u (g j)).trans (hdist.trans hstep_le)
  have hlip_lim : |phi (u / B_scale P) / B_scale P - phi (g j / B_scale P) / B_scale P| ≤ η / 4 := by
    rw [← sub_div, abs_div, abs_of_pos hB_pos]
    have h1 := phi_lipschitz (u / B_scale P) (g j / B_scale P)
    rw [← sub_div, abs_div, abs_of_pos hB_pos] at h1
    calc
      |phi (u / B_scale P) - phi (g j / B_scale P)| / B_scale P
        ≤ (|u - g j| / B_scale P) / B_scale P := div_le_div_of_nonneg_right h1 (le_of_lt hB_pos)
      _ ≤ (step / 1) / 1 := by gcongr
      _ ≤ η / 4 := by simpa using hstep_le
  have hgj := hgrid j
  calc
    |f_W P n (Real.sqrt P + u / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) -
        phi (u / B_scale P) / B_scale P|
      ≤ |f_W P n (Real.sqrt P + u / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) -
          f_W P n (Real.sqrt P + g j / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)| +
        |f_W P n (Real.sqrt P + g j / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) -
          phi (u / B_scale P) / B_scale P| := abs_sub_le _ _ _
    _ ≤ η / 4 + (|f_W P n (Real.sqrt P + g j / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) -
          phi (g j / B_scale P) / B_scale P| +
        |phi (g j / B_scale P) / B_scale P - phi (u / B_scale P) / B_scale P|) := by
          gcongr; exact abs_sub_le _ _ _
    _ ≤ η / 4 + (η / 2 + η / 4) := by
          rw [abs_sub_comm (phi (g j / B_scale P) / B_scale P)]
          linarith
    _ = η := by ring

/-! ### 3. Step 2: Quantile Asymptotics (Lemma 3(a)) -/

/-- `w_n = ς⁻¹(q_n)` satisfies `F_W P n w_n = ε` for `n ≥ 4`. -/
lemma F_W_varsigma_inv_q_n (sph : SphericalDisintegrationInput) {P ε : ℝ} {n : ℕ}
    (hn : 4 ≤ n) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    q_n P ε n ∈ Ioo (-1 : ℝ) 1 ∧ F_W P n (varsigma_inv (q_n P ε n)) = ε := by
  have ⟨hj_pos, hFj⟩ := F_n_j_n sph (P := P) hn hε.1 hε.2
  have hq_mem : q_n P ε n ∈ Ioo (-1 : ℝ) 1 := r_n_mem_Ioo sph hn hj_pos
  refine ⟨hq_mem, ?_⟩
  unfold F_n F_S at hFj
  unfold q_n
  have hq_mem' : r_n n (j_n P ε n) ∈ Ioo (-1 : ℝ) 1 := hq_mem
  simp only [not_le.mpr hj_pos, ↓reduceIte] at hFj
  simp only [not_le.mpr hq_mem'.1, not_le.mpr hq_mem'.2, ↓reduceIte] at hFj
  exact hFj

/-- Asymptotic expansion of `w_n = ς⁻¹(q_n)`: `√n (w_n - √P) → B_scale P * z_eps ε`. -/
lemma w_n_asymptotic (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (varsigma_inv (q_n P ε n) - Real.sqrt P))
      atTop (𝓝 (B_scale P * z_eps ε)) := by
  have hB_pos : 0 < B_scale P := B_scale_pos hP
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hplus_lim := F_W_limit hF hP (B_scale P * z_eps ε + δ / 2)
  have hminus_lim := F_W_limit hF hP (B_scale P * z_eps ε - δ / 2)
  have hplus_gt : ε < Phi ((B_scale P * z_eps ε + δ / 2) / B_scale P) := by
    conv_lhs => rw [← Phi_z_eps hε.1 hε.2]
    apply Phi_strictMono
    rw [add_div, mul_div_cancel_left₀ _ hB_pos.ne']
    linarith [div_pos (by linarith : 0 < δ / 2) hB_pos]
  have hminus_lt : Phi ((B_scale P * z_eps ε - δ / 2) / B_scale P) < ε := by
    conv_rhs => rw [← Phi_z_eps hε.1 hε.2]
    apply Phi_strictMono
    rw [sub_div, mul_div_cancel_left₀ _ hB_pos.ne']
    linarith [div_pos (by linarith : 0 < δ / 2) hB_pos]
  have hev_plus := hplus_lim.eventually (Ioi_mem_nhds hplus_gt)
  have hev_minus := hminus_lim.eventually (Iio_mem_nhds hminus_lt)
  have hev : ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧
      ε < F_W P n (Real.sqrt P + (B_scale P * z_eps ε + δ / 2) / Real.sqrt (n : ℝ)) ∧
      F_W P n (Real.sqrt P + (B_scale P * z_eps ε - δ / 2) / Real.sqrt (n : ℝ)) < ε := by
    filter_upwards [eventually_ge_atTop 4, hev_plus, hev_minus] with n hn hp hm
    exact ⟨hn, hp, hm⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn4, hgt, hlt⟩ := hN n hn
  have hFW := (F_W_varsigma_inv_q_n sph (P := P) hn4 hε).2
  have hmono := F_W_strictMono (P := P) (n := n) (by omega)
  have hlt1 : Real.sqrt P + (B_scale P * z_eps ε - δ / 2) / Real.sqrt (n : ℝ) <
      varsigma_inv (q_n P ε n) := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (hmono.monotone hle) (by rw [hFW]; exact hlt)
  have hlt2 : varsigma_inv (q_n P ε n) <
      Real.sqrt P + (B_scale P * z_eps ε + δ / 2) / Real.sqrt (n : ℝ) := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (hmono.monotone hle) (by rw [hFW]; exact hgt)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  rw [Real.dist_eq, abs_lt]
  have h1 : B_scale P * z_eps ε - δ / 2 < Real.sqrt (n : ℝ) * (varsigma_inv (q_n P ε n) - Real.sqrt P) := by
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right hlt1 (Real.sqrt P)) hsqn
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hsqn.ne'] at this
    exact this
  have h2 : Real.sqrt (n : ℝ) * (varsigma_inv (q_n P ε n) - Real.sqrt P) < B_scale P * z_eps ε + δ / 2 := by
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right hlt2 (Real.sqrt P)) hsqn
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hsqn.ne'] at this
    exact this
  constructor <;> linarith

/-- **Lemma 3(a)**: `√n (q_n - c_star P) → tau_scale P * z_eps ε`. -/
theorem lemma3_part_a (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (q_n P ε n - c_star P))
      atTop (𝓝 (tau_scale P * z_eps ε)) := by
  have hw := w_n_asymptotic hF sph hP hε
  have hw_tendsto : Tendsto (fun n : ℕ => varsigma_inv (q_n P ε n)) atTop (𝓝 (Real.sqrt P)) := by
    have hdiv : Tendsto (fun n : ℕ =>
        (Real.sqrt (n : ℝ) * (varsigma_inv (q_n P ε n) - Real.sqrt P)) / Real.sqrt (n : ℝ))
        atTop (𝓝 0) :=
      hw.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hadd := hdiv.const_add (Real.sqrt P)
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    field_simp [hsqn]; ring
  -- Use slope of varsigma at √P
  have hd := hasDerivAt_varsigma (Real.sqrt P)
  have hsqP : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt (le_of_lt hP)
  have hslope := hd.tendsto_slope_zero_right -- wait: we need two-sided slope!
  -- Actually, use MVT directly on varsigma between √P and w_n!
  have h_vars_cont : Continuous (fun w : ℝ => (1 + w ^ 2) ^ (-(3 / 2 : ℝ))) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun w => Or.inl (by positivity : 1 + w ^ 2 ≠ 0)
  have h_tau : (1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ)) * (B_scale P * z_eps ε) =
      tau_scale P * z_eps ε := by
    rw [hsqP]; unfold tau_scale; ring
  rw [← h_tau, Metric.tendsto_atTop]
  intro η hη
  -- For each n ≥ 4, q_n = varsigma (w_n), c_star P = varsigma (√P)
  -- By MVT, q_n - c_star P = (1 + ξ_n^2)^{-3/2} * (w_n - √P) with ξ_n between √P and w_n
  have h_ev : ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧
      |(1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ)) *
          (Real.sqrt (n : ℝ) * (varsigma_inv (q_n P ε n) - Real.sqrt P)) -
        (1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ)) * (B_scale P * z_eps ε)| < η / 2 ∧
      |Real.sqrt (n : ℝ) * (varsigma_inv (q_n P ε n) - Real.sqrt P)| ≤ |B_scale P * z_eps ε| + 1 := by
    have hmul := hw.const_mul ((1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ)))
    have hbd : ∀ᶠ n : ℕ in atTop,
        |Real.sqrt (n : ℝ) * (varsigma_inv (q_n P ε n) - Real.sqrt P) - B_scale P * z_eps ε| < 1 :=
      hw.eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [eventually_ge_atTop 4, hmul.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < η / 2)), hbd] with n hn h1 h2
    refine ⟨hn, h1, ?_⟩
    have := abs_sub_abs_le_abs_sub (Real.sqrt (n : ℝ) * (varsigma_inv (q_n P ε n) - Real.sqrt P)) (B_scale P * z_eps ε)
    linarith
  -- Continuity of (1 + w²)^{-3/2} at √P
  have h_cont_at := Metric.continuousAt_iff.mp (h_vars_cont.continuousAt (x := Real.sqrt P))
    (η / (2 * (|B_scale P * z_eps ε| + 1))) (by positivity)
  obtain ⟨δ, hδ, hδ_cont⟩ := h_cont_at
  have hw_close := hw_tendsto.eventually (Metric.ball_mem_nhds (Real.sqrt P) hδ)
  have hall := h_ev.and hw_close
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hn4, hmain, hbd⟩, hw_d⟩ := hN n hn
  have hq_mem := (F_W_varsigma_inv_q_n sph (P := P) hn4 hε).1
  have hq_eq : q_n P ε n = varsigma (varsigma_inv (q_n P ε n)) := (varsigma_varsigma_inv hq_mem).symm
  have hc_eq : c_star P = varsigma (Real.sqrt P) := (varsigma_sqrt_P hP).symm
  rw [Real.dist_eq, hq_eq, hc_eq]
  set wn := varsigma_inv (q_n P ε n)
  -- Apply MVT on varsigma between √P and wn
  have hmvt : ∃ ξ : ℝ, |ξ - Real.sqrt P| < δ ∧
      varsigma wn - varsigma (Real.sqrt P) = (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (wn - Real.sqrt P) := by
    rcases lt_trichotomy (Real.sqrt P) wn with hlt | heq | hgt
    · obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope varsigma
        (fun w => (1 + w ^ 2) ^ (-(3 / 2 : ℝ))) hlt
        (fun w _ => (hasDerivAt_varsigma w).continuousAt.continuousWithinAt)
        (fun w _ => hasDerivAt_varsigma w)
      refine ⟨ξ, ?_, ?_⟩
      · rw [Real.dist_eq] at hw_d
        rw [abs_lt]; constructor <;> linarith [hξ.1, hξ.2, (abs_lt.mp hw_d).1, (abs_lt.mp hw_d).2]
      · exact ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope_eq).symm
    · exact ⟨Real.sqrt P, by simp [hδ], by rw [heq]; ring⟩
    · obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope varsigma
        (fun w => (1 + w ^ 2) ^ (-(3 / 2 : ℝ))) hgt
        (fun w _ => (hasDerivAt_varsigma w).continuousAt.continuousWithinAt)
        (fun w _ => hasDerivAt_varsigma w)
      refine ⟨ξ, ?_, ?_⟩
      · rw [Real.dist_eq] at hw_d
        rw [abs_lt]; constructor <;> linarith [hξ.1, hξ.2, (abs_lt.mp hw_d).1, (abs_lt.mp hw_d).2]
      · have h1 := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope_eq
        linarith
  obtain ⟨ξ, hξ_d, hξ_eq⟩ := hmvt
  rw [hξ_eq, show Real.sqrt (n : ℝ) * ((1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (wn - Real.sqrt P)) =
      (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (wn - Real.sqrt P)) by ring]
  have hdiff_d := hδ_cont (show dist ξ (Real.sqrt P) < δ by rw [Real.dist_eq]; exact hξ_d)
  rw [Real.dist_eq] at hdiff_d
  have h_err1 : |(1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (wn - Real.sqrt P)) -
      (1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (wn - Real.sqrt P))| < η / 2 := by
    rw [← sub_mul, abs_mul]
    calc
      |(1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) - (1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ))| *
          |Real.sqrt (n : ℝ) * (wn - Real.sqrt P)|
        ≤ |(1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) - (1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ))| *
            (|B_scale P * z_eps ε| + 1) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ < (η / (2 * (|B_scale P * z_eps ε| + 1))) * (|B_scale P * z_eps ε| + 1) :=
            mul_lt_mul_of_pos_right hdiff_d (by positivity)
      _ = η / 2 := by field_simp [(by positivity : |B_scale P * z_eps ε| + 1 ≠ 0)]
  calc
    |(1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (wn - Real.sqrt P)) -
        (1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ)) * (B_scale P * z_eps ε)|
      ≤ |(1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (wn - Real.sqrt P)) -
          (1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (wn - Real.sqrt P))| +
        |(1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (wn - Real.sqrt P)) -
          (1 + (Real.sqrt P) ^ 2) ^ (-(3 / 2 : ℝ)) * (B_scale P * z_eps ε)| := abs_sub_le _ _ _
    _ < η / 2 + η / 2 := add_lt_add h_err1 hmain
    _ = η := by ring

/-- Corollary of Lemma 3(a): `q_n P ε n → c_star P`. -/
lemma q_n_tendsto (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => q_n P ε n) atTop (𝓝 (c_star P)) := by
  have h := lemma3_part_a hF sph hP hε
  have hdiv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ) * (q_n P ε n - c_star P)) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) :=
    h.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hadd := hdiv.const_add (c_star P)
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  field_simp [hsqn]; ring

/-! ### 4. Step 3: Threshold Stability (Lemma 3(b), first part) -/

/-- **Lemma 3(b) (threshold stability)**:
For any `β_n ≥ 0` with `β_n / √n → 0`, eventually `j_n - β_n > 0` and
`sup_{|b| ≤ β_n} √n |r_n(j_n + b) - q_n| → 0`. -/
theorem lemma3_part_b_threshold (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hβ_lim : Tendsto (fun n : ℕ => β n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, 0 < j_n P ε n - β n ∧
      ∀ b : ℝ, |b| ≤ β n → r_n n (j_n P ε n + b) ∈ Ioo (c_star P / 2) 1) ∧
    (∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ β n →
      Real.sqrt (n : ℝ) * |r_n n (j_n P ε n + b) - q_n P ε n| ≤ η) := by
  have hc_pos : 0 < c_star P := c_star_pos hP
  have hq_lim := q_n_tendsto hF sph hP hε
  -- Bound on 2 * β_n / ((n - 3) * c_star P)
  have h_bound_lim : Tendsto (fun n : ℕ =>
      Real.sqrt (n : ℝ) * (2 * β n / (((n : ℝ) - 3) * c_star P))) atTop (𝓝 0) := by
    have hrat : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 3)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 3 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have hinv := h1.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn3 : (n : ℝ) - 3 ≠ 0 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hn'.ne', hn3]
    have hprod := (hβ_lim.const_mul (2 / c_star P)).mul hrat
    simp only [mul_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn3 : (n : ℝ) - 3 ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [(Real.sqrt_pos.mpr hn').ne', hn3, hc_pos.ne']
    rw [Real.sq_sqrt (le_of_lt hn')]
  -- Key deterministic lemma for large n
  have h_step : ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧ 3 * c_star P / 4 ≤ q_n P ε n ∧
      2 * β n / (((n : ℝ) - 3) * c_star P) < c_star P / 4 := by
    have hq_ge := hq_lim.eventually (Ici_mem_nhds (by linarith : 3 * c_star P / 4 < c_star P))
    have hbd_small : Tendsto (fun n : ℕ => 2 * β n / (((n : ℝ) - 3) * c_star P)) atTop (𝓝 0) := by
      have hdiv := h_bound_lim.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
      dsimp only [Function.comp_apply]
      field_simp [hsqn]
    filter_upwards [eventually_ge_atTop 4, hq_ge, hbd_small.eventually (Iio_mem_nhds (by linarith : 0 < c_star P / 4))] with n hn hq hbd
    exact ⟨hn, hq, hbd⟩
  have h_main_bound : ∀ᶠ n : ℕ in atTop,
      0 < j_n P ε n - β n ∧
      (∀ b : ℝ, |b| ≤ β n → r_n n (j_n P ε n + b) ∈ Ioo (c_star P / 2) 1) ∧
      (∀ b : ℝ, |b| ≤ β n → |r_n n (j_n P ε n + b) - q_n P ε n| ≤ 2 * β n / (((n : ℝ) - 3) * c_star P)) := by
    filter_upwards [h_step] with n ⟨hn4, hq_ge, hbd_lt⟩
    have hj_pos : 0 < j_n P ε n := (F_n_j_n sph (P := P) hn4 hε.1 hε.2).1
    have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    -- On any x > 0 with r_n n x ≥ c_star P / 2, r_n'(x) ≤ 2 / ((n - 3) * c_star P)
    have hr'_le : ∀ x : ℝ, 0 < x → c_star P / 2 ≤ r_n n x →
        deriv (r_n n) x ≤ 2 / (((n : ℝ) - 3) * c_star P) := by
      intro x hx hr_ge
      have hrmem := r_n_mem_Ioo sph hn4 hx
      have hd := hasDerivAt_r_n sph hn4 hx
      rw [hd.deriv]
      have h1 := lemma1_part_c (n := n) (by omega) (by linarith) hrmem.2
      have hfn_pos : 0 < f_n n (r_n n x) := f_n_pos (n := n) (by omega) (abs_lt.mpr hrmem)
      rw [div_le_iff₀ hfn_pos]
      have h2 : (1 - (r_n n x) ^ 2) / (((n : ℝ) - 3) * r_n n x) ≤ 2 / (((n : ℝ) - 3) * c_star P) := by
        have hnum : 1 - (r_n n x) ^ 2 ≤ 1 := by nlinarith
        have hden : ((n : ℝ) - 3) * (c_star P / 2) ≤ ((n : ℝ) - 3) * r_n n x := by nlinarith
        calc
          (1 - (r_n n x) ^ 2) / (((n : ℝ) - 3) * r_n n x)
            ≤ 1 / (((n : ℝ) - 3) * (c_star P / 2)) :=
                div_le_div₀ zero_le_one hnum (by positivity) hden
          _ = 2 / (((n : ℝ) - 3) * c_star P) := by field_simp [hn3_pos.ne', hc_pos.ne']
      calc
        v_n n (r_n n x) ≤ f_n n (r_n n x) * (1 - (r_n n x) ^ 2) / (((n : ℝ) - 3) * r_n n x) := h1
        _ = (1 - (r_n n x) ^ 2) / (((n : ℝ) - 3) * r_n n x) * f_n n (r_n n x) := by ring
        _ ≤ 2 / (((n : ℝ) - 3) * c_star P) * f_n n (r_n n x) := by gcongr
    -- First prove j_n - β_n > 0 and r_n(j_n - β_n) > c_star P / 2
    have h_left : 0 < j_n P ε n - β n ∧ c_star P / 2 < r_n n (j_n P ε n - β n) := by
      -- Consider the set S = {x ∈ (0, j_n] | r_n n x ≤ c_star P / 2}
      -- If j_n - β_n ≤ 0 or r_n(j_n - β_n) ≤ c_star P / 2, find x₀ ∈ (max 0 (j_n - β_n), j_n) with r_n n x₀ = c_star P / 2
      by_contra hneg
      have h_exists_cross : ∃ x₀ ∈ Ioo (max 0 (j_n P ε n - β n)) (j_n P ε n),
          r_n n x₀ = c_star P / 2 := by
        -- r_n is continuous on (0, j_n], r_n(j_n) = q_n ≥ 3 c*/4 > c*/2
        by_cases hpos_l : 0 < j_n P ε n - β n
        · have hle : r_n n (j_n P ε n - β n) ≤ c_star P / 2 := by
            by_contra hgt; push Not at hgt; exact hneg ⟨hpos_l, hgt⟩
          have hcont_on : ContinuousOn (r_n n) (Icc (j_n P ε n - β n) (j_n P ε n)) := fun x hx =>
            (hasDerivAt_r_n sph hn4 (lt_of_lt_of_le hpos_l hx.1)).continuousAt.continuousWithinAt
          have hivt := intermediate_value_Icc (show j_n P ε n - β n ≤ j_n P ε n by linarith [hβ_nn n]) hcont_on
          have hmem : c_star P / 2 ∈ Icc (r_n n (j_n P ε n - β n)) (r_n n (j_n P ε n)) :=
            ⟨hle, by unfold q_n at hq_ge; linarith⟩
          obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := hivt hmem
          have hx₀_lt : x₀ < j_n P ε n := lt_of_le_of_ne hx₀_mem.2 fun heq => by
            rw [heq] at hx₀_eq; unfold q_n at hq_ge; linarith
          rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hx₀_gt
          · -- x₀ = j_n - β_n; use MVT on [j_n - β_n, j_n] directly!
            -- Wait: we can allow x₀ ∈ Ico instead! Let's handle it directly below.
            exfalso
            obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (r_n n) (deriv (r_n n)) hx₀_lt
              (fun x hx => (hasDerivAt_r_n sph hn4 (lt_of_lt_of_le hpos_l hx.1)).continuousAt.continuousWithinAt)
              (fun x hx => (hasDerivAt_r_n sph hn4 (lt_trans hpos_l hx.1)).differentiableAt.hasDerivAt)
            have hrξ_ge : c_star P / 2 ≤ r_n n ξ := by
              rw [← hx₀_eq]
              exact (r_n_strictMonoOn sph hn4).monotoneOn hpos_l (lt_trans hpos_l hξ_mem.1) (le_of_lt hξ_mem.1)
            have hder := hr'_le ξ (lt_trans hpos_l hξ_mem.1) hrξ_ge
            rw [hξ_eq, hx₀_eq, show j_n P ε n - (j_n P ε n - β n) = β n by ring] at hder
            have hβ_pos : 0 < β n := by linarith
            rw [div_le_iff₀ hβ_pos] at hder
            unfold q_n at hq_ge
            have h1 : c_star P / 4 ≤ r_n n (j_n P ε n) - c_star P / 2 := by linarith
            have h2 : 2 / (((n : ℝ) - 3) * c_star P) * β n = 2 * β n / (((n : ℝ) - 3) * c_star P) := by ring
            linarith
          · exact ⟨x₀, ⟨max_lt (lt_trans hpos_l hx₀_gt) hx₀_gt, hx₀_lt⟩, hx₀_eq⟩
        · push Not at hpos_l
          -- Since r_n(x) → -1 as x ↓ 0, pick δ ∈ (0, j_n) with r_n(δ) < c*/2
          have hlim := r_n_tendsto_neg_one sph hn4
          have hev_d := (hlim.eventually (Iio_mem_nhds (by linarith : -1 < c_star P / 2))).and
            (Ioo_mem_nhdsGT hj_pos)
          obtain ⟨δ, hδ_lt, hδ_mem⟩ := hev_d.exists
          have hcont_on : ContinuousOn (r_n n) (Icc δ (j_n P ε n)) := fun x hx =>
            (hasDerivAt_r_n sph hn4 (lt_of_lt_of_le hδ_mem.1 hx.1)).continuousAt.continuousWithinAt
          have hivt := intermediate_value_Icc (le_of_lt hδ_mem.2) hcont_on
          obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := hivt ⟨le_of_lt hδ_lt, by unfold q_n at hq_ge; linarith⟩
          have hx₀_gt : δ < x₀ := lt_of_le_of_ne hx₀_mem.1 fun heq => by rw [← heq] at hx₀_eq; linarith
          have hx₀_lt : x₀ < j_n P ε n := lt_of_le_of_ne hx₀_mem.2 fun heq => by
            rw [heq] at hx₀_eq; unfold q_n at hq_ge; linarith
          exact ⟨x₀, ⟨max_lt (lt_trans hδ_mem.1 hx₀_gt) (lt_of_le_of_lt hpos_l (lt_trans hδ_mem.1 hx₀_gt)), hx₀_lt⟩, hx₀_eq⟩
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := h_exists_cross
      have hx₀_pos : 0 < x₀ := lt_of_le_of_lt (le_max_left _ _) hx₀_mem.1
      have hx₀_dist : j_n P ε n - x₀ < β n := by
        have := lt_of_le_of_lt (le_max_right _ _) hx₀_mem.1; linarith
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (r_n n) (deriv (r_n n)) hx₀_mem.2
        (fun x hx => (hasDerivAt_r_n sph hn4 (lt_of_lt_of_le hx₀_pos hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hasDerivAt_r_n sph hn4 (lt_trans hx₀_pos hx.1)).differentiableAt.hasDerivAt)
      have hrξ_ge : c_star P / 2 ≤ r_n n ξ := by
        rw [← hx₀_eq]
        exact (r_n_strictMonoOn sph hn4).monotoneOn hx₀_pos (lt_trans hx₀_pos hξ_mem.1) (le_of_lt hξ_mem.1)
      have hder := hr'_le ξ (lt_trans hx₀_pos hξ_mem.1) hrξ_ge
      rw [hξ_eq, hx₀_eq, div_le_iff₀ (by linarith [hx₀_mem.2])] at hder
      unfold q_n at hq_ge
      have h1 : 2 / (((n : ℝ) - 3) * c_star P) * (j_n P ε n - x₀) ≤ 2 * β n / (((n : ℝ) - 3) * c_star P) := by
        rw [show 2 * β n / (((n : ℝ) - 3) * c_star P) = 2 / (((n : ℝ) - 3) * c_star P) * β n by ring]
        exact mul_le_mul_of_nonneg_left (le_of_lt hx₀_dist) (by positivity)
      linarith
    -- Now for any |b| ≤ β n, j_n + b ≥ j_n - β n > 0 and r_n(j_n + b) ∈ (c*/2, 1)
    have h_in_Ioo : ∀ b : ℝ, |b| ≤ β n → r_n n (j_n P ε n + b) ∈ Ioo (c_star P / 2) 1 := by
      intro b hb
      have hjb_ge : j_n P ε n - β n ≤ j_n P ε n + b := by linarith [(abs_le.mp hb).1]
      have hjb_pos : 0 < j_n P ε n + b := lt_of_lt_of_le h_left.1 hjb_ge
      refine ⟨lt_of_lt_of_le h_left.2 ((r_n_strictMonoOn sph hn4).monotoneOn h_left.1 hjb_pos hjb_ge),
        (r_n_mem_Ioo sph hn4 hjb_pos).2⟩
    refine ⟨h_left.1, h_in_Ioo, fun b hb => ?_⟩
    unfold q_n
    rcases lt_trichotomy b 0 with hlt | rfl | hgt
    · have hjb_pos : 0 < j_n P ε n + b := lt_of_lt_of_le h_left.1 (by linarith [(abs_le.mp hb).1])
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (r_n n) (deriv (r_n n)) (by linarith : j_n P ε n + b < j_n P ε n)
        (fun x hx => (hasDerivAt_r_n sph hn4 (lt_of_lt_of_le hjb_pos hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hasDerivAt_r_n sph hn4 (lt_trans hjb_pos hx.1)).differentiableAt.hasDerivAt)
      have hξ_pos : 0 < ξ := lt_trans hjb_pos hξ_mem.1
      have hξ_ge : j_n P ε n - β n ≤ ξ := by linarith [hξ_mem.1, (abs_le.mp hb).1]
      have hrξ_ge : c_star P / 2 ≤ r_n n ξ :=
        le_of_lt (lt_of_lt_of_le h_left.2 ((r_n_strictMonoOn sph hn4).monotoneOn h_left.1 hξ_pos hξ_ge))
      have hder := hr'_le ξ hξ_pos hrξ_ge
      have hsub_pos : 0 < j_n P ε n - (j_n P ε n + b) := by linarith
      rw [hξ_eq, div_le_iff₀ hsub_pos] at hder
      have hmon : r_n n (j_n P ε n + b) ≤ r_n n (j_n P ε n) :=
        (r_n_strictMonoOn sph hn4).monotoneOn hjb_pos hj_pos (le_of_lt (add_lt_of_neg_right _ hlt))
      rw [abs_of_nonpos (sub_nonpos.mpr hmon)]
      have hb_le : -b ≤ β n := by linarith [(abs_le.mp hb).1]
      calc
        -(r_n n (j_n P ε n + b) - r_n n (j_n P ε n))
          = r_n n (j_n P ε n) - r_n n (j_n P ε n + b) := by ring
        _ ≤ 2 / (((n : ℝ) - 3) * c_star P) * (j_n P ε n - (j_n P ε n + b)) := hder
        _ = 2 / (((n : ℝ) - 3) * c_star P) * (-b) := by ring
        _ ≤ 2 / (((n : ℝ) - 3) * c_star P) * β n := mul_le_mul_of_nonneg_left hb_le (by positivity)
        _ = 2 * β n / (((n : ℝ) - 3) * c_star P) := by ring
    · simp only [add_zero, sub_self, abs_zero]; positivity
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (r_n n) (deriv (r_n n)) (by linarith : j_n P ε n < j_n P ε n + b)
        (fun x hx => (hasDerivAt_r_n sph hn4 (lt_of_lt_of_le hj_pos hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hasDerivAt_r_n sph hn4 (lt_trans hj_pos hx.1)).differentiableAt.hasDerivAt)
      have hξ_pos : 0 < ξ := lt_trans hj_pos hξ_mem.1
      have hξ_ge : j_n P ε n - β n ≤ ξ := by linarith [hξ_mem.1, hβ_nn n]
      have hrξ_ge : c_star P / 2 ≤ r_n n ξ :=
        le_of_lt (lt_of_lt_of_le h_left.2 ((r_n_strictMonoOn sph hn4).monotoneOn h_left.1 hξ_pos hξ_ge))
      have hder := hr'_le ξ hξ_pos hrξ_ge
      rw [hξ_eq, add_sub_cancel_left, div_le_iff₀ hgt] at hder
      have hmon : r_n n (j_n P ε n) ≤ r_n n (j_n P ε n + b) :=
        (r_n_strictMonoOn sph hn4).monotoneOn hj_pos (add_pos hj_pos hgt) (le_of_lt (lt_add_of_pos_right _ hgt))
      rw [abs_of_nonneg (sub_nonneg.mpr hmon)]
      calc
        r_n n (j_n P ε n + b) - r_n n (j_n P ε n)
          ≤ 2 / (((n : ℝ) - 3) * c_star P) * b := hder
        _ ≤ 2 / (((n : ℝ) - 3) * c_star P) * β n := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (by positivity)
        _ = 2 * β n / (((n : ℝ) - 3) * c_star P) := by ring
  refine ⟨h_main_bound.mono fun _ h => ⟨h.1, h.2.1⟩, fun η hη => ?_⟩
  filter_upwards [h_main_bound, h_bound_lim.eventually (Iic_mem_nhds hη)] with n ⟨_, _, hbd⟩ hlim b hb
  calc
    Real.sqrt (n : ℝ) * |r_n n (j_n P ε n + b) - q_n P ε n|
      ≤ Real.sqrt (n : ℝ) * (2 * β n / (((n : ℝ) - 3) * c_star P)) :=
          mul_le_mul_of_nonneg_left (hbd b hb) (Real.sqrt_nonneg _)
    _ ≤ η := hlim

/-! ### 5. Step 4: Local Density Limit (Lemma 3(b), second part) -/

/-- Uniform version of Lemma 1(b) with `d = 0`: for any `δ_n → 0`,
`sup_{|s - c| ≤ δ_n} |n v_n(s) / f_n(s) - 1 / lam c| → 0`. -/
lemma lemma1_part_b_uniform {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {δ : ℕ → ℝ} (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s - c| ≤ δ n →
      |(n : ℝ) * v_n n s / f_n n s - 1 / lam c| ≤ η := by
  classical
  intro η hη
  by_contra hnot
  -- Extract a strictly increasing subsequence φ and bad points s_k with |s_k - c| ≤ δ (φ k)
  rw [Filter.not_eventually] at hnot
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, ∃ s : ℝ, |s - c| ≤ δ n ∧
      η < |(n : ℝ) * v_n n s / f_n n s - 1 / lam c| := by
    intro N
    have := Filter.frequently_atTop.mp hnot N
    obtain ⟨n, hn, hbad⟩ := this
    push Not at hbad
    exact ⟨n, hn, hbad⟩
  -- Build a full sequence c_n → c that agrees with s at the bad indices and equals c elsewhere
  let cn : ℕ → ℝ := fun n =>
    if h : ∃ s : ℝ, |s - c| ≤ δ n ∧ η < |(n : ℝ) * v_n n s / f_n n s - 1 / lam c|
    then Classical.choose h else c
  have hcn_lim : Tendsto cn atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδ_lim) ε hε
    refine ⟨N, fun n hn => ?_⟩
    dsimp only [cn]
    split_ifs with h
    · rw [Real.dist_eq]
      have hspec := (Classical.choose_spec h).1
      have hδn := hN n hn
      rw [Real.dist_eq, sub_zero] at hδn
      exact hspec.trans_lt (lt_of_le_of_lt (le_abs_self _) hδn)
    · simp [hε]
  have h_lim := lemma1_part_b hc.1 hc.2 hcn_lim 0
  simp only [zero_div, add_zero, mul_zero, Real.exp_zero] at h_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_lim) η hη
  obtain ⟨n, hn, s, hs1, hs2⟩ := hfreq N
  have hex : ∃ s : ℝ, |s - c| ≤ δ n ∧ η < |(n : ℝ) * v_n n s / f_n n s - 1 / lam c| := ⟨s, hs1, hs2⟩
  have hcn_bad : η < |(n : ℝ) * v_n n (cn n) / f_n n (cn n) - 1 / lam c| := by
    dsimp only [cn]; simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).2
  have hcn_good := hN n hn
  rw [Real.dist_eq] at hcn_good
  linarith

/-- **Lemma 3(b) (uniform local density limit)**:
For any `β_n ≥ 0` with `β_n / √n → 0`,
`sup_{|b| ≤ β_n} |√n deriv (F_n P n) (j_n + b) - kappa P ε| → 0`. -/
theorem lemma3_part_b_density (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hβ_lim : Tendsto (fun n : ℕ => β n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ β n →
      |Real.sqrt (n : ℝ) * deriv (F_n P n) (j_n P ε n + b) - kappa P ε| ≤ η := by
  intro η hη
  have hc_mem : c_star P ∈ Ioo (0 : ℝ) 1 := ⟨c_star_pos hP, c_star_lt_one hP⟩
  have hB_pos : 0 < B_scale P := B_scale_pos hP
  have hlam_pos : 0 < lam_star P := lam_star_pos hP
  have h1P_pos : 0 < 1 + P := by linarith
  -- Target factorization: kappa P ε = (phi (z_eps ε) / B_scale P) * (1 + P)^{3/2} * (1 / lam_star P)
  have hkappa_eq : kappa P ε =
      ((phi (z_eps ε) / B_scale P) * (1 + P) ^ (3 / 2 : ℝ)) * (1 / lam_star P) := by
    unfold kappa
    have h1 := tau_mul_lam_star hP
    have hV_pos : 0 < Real.sqrt (V_awgn P) := Real.sqrt_pos.mpr (V_awgn_pos hP)
    have htau_pos : 0 < tau_scale P := tau_scale_pos hP
    rw [← h1]
    unfold tau_scale
    have hpow_ne : (1 + P) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1P_pos _).ne'
    have hcancel : (1 + P) ^ (-(3 / 2 : ℝ)) * (1 + P) ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add h1P_pos, neg_add_cancel, Real.rpow_zero]
    field_simp [hB_pos.ne', hlam_pos.ne', hpow_ne]
    rw [mul_assoc, hcancel, mul_one]
  -- Threshold stability gives s = r_n(j_n + b) satisfies √n (s - c*) → τ z uniformly
  have ⟨h_in_Ioo, h_thresh⟩ := lemma3_part_b_threshold hF sph hP hε hβ_nn hβ_lim
  have hq_asym := lemma3_part_a hF sph hP hε
  -- Uniform convergence of u_n(b) = √n (ς⁻¹(s) - √P) to B z
  have h_u_unif : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ β n →
      |Real.sqrt (n : ℝ) * (varsigma_inv (r_n n (j_n P ε n + b)) - Real.sqrt P) -
        B_scale P * z_eps ε| ≤ δ := by
    intro δ hδ
    -- Continuity of (1 - s²)^{-3/2} at c*
    have h_deriv_cont : ContinuousAt (fun s : ℝ => (1 - s ^ 2) ^ (-(3 / 2 : ℝ))) (c_star P) := by
      have h1 : 0 < 1 - (c_star P) ^ 2 := by nlinarith [hc_mem.1, hc_mem.2]
      exact (ContinuousAt.rpow_const (continuousAt_const.sub ((continuous_pow 2).continuousAt)) (Or.inl h1.ne'))
    have h_c_val : (1 - (c_star P) ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + P) ^ (3 / 2 : ℝ) := by
      have h1 : 1 - (c_star P) ^ 2 = (1 + P)⁻¹ := by
        unfold c_star; rw [Real.sq_sqrt (div_nonneg (le_of_lt hP) (le_of_lt h1P_pos))]
        field_simp [h1P_pos.ne']; ring
      rw [h1, Real.inv_rpow (le_of_lt h1P_pos), Real.rpow_neg (le_of_lt h1P_pos), inv_inv]
    have h_prod_eq : (1 + P) ^ (3 / 2 : ℝ) * (tau_scale P * z_eps ε) = B_scale P * z_eps ε := by
      unfold tau_scale
      have hcancel : (1 + P) ^ (3 / 2 : ℝ) * (1 + P) ^ (-(3 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add h1P_pos, add_neg_cancel, Real.rpow_zero]
      calc
        (1 + P) ^ (3 / 2 : ℝ) * (B_scale P * (1 + P) ^ (-(3 / 2 : ℝ)) * z_eps ε)
          = ((1 + P) ^ (3 / 2 : ℝ) * (1 + P) ^ (-(3 / 2 : ℝ))) * (B_scale P * z_eps ε) := by ring
        _ = B_scale P * z_eps ε := by rw [hcancel, one_mul]
    set M_s : ℝ := |tau_scale P * z_eps ε| + 1
    have hMs_pos : 0 < M_s := by positivity
    obtain ⟨ρ, hρ_pos, hρ_cont⟩ := Metric.continuousAt_iff.mp h_deriv_cont (δ / (2 * M_s)) (by positivity)
    set ρ' : ℝ := min ρ ((1 - c_star P) / 2)
    have hρ'_pos : 0 < ρ' := lt_min hρ_pos (by linarith [hc_mem.2])
    set δ_s : ℝ := min 1 (δ / (2 * (1 + P) ^ (3 / 2 : ℝ)))
    have hδs_pos : 0 < δ_s := lt_min one_pos (by positivity)
    have h1 := h_thresh (δ_s / 2) (by linarith)
    have h2 := hq_asym.eventually (Metric.closedBall_mem_nhds _ (by linarith : 0 < δ_s / 2))
    have h3 : ∀ᶠ n : ℕ in atTop, M_s / Real.sqrt (n : ℝ) < ρ' := by
      have ht : Tendsto (fun n : ℕ => M_s / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact ht.eventually (Iio_mem_nhds hρ'_pos)
    filter_upwards [eventually_ge_atTop 4, h_in_Ioo, h1, h2, h3] with n hn4 ⟨_, hs_Ioo⟩ hth hqa hsmall b hb
    set s := r_n n (j_n P ε n + b)
    have hs_mem : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [(hs_Ioo b hb).1, hc_mem.1], (hs_Ioo b hb).2⟩
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have h_s_close : |Real.sqrt (n : ℝ) * (s - c_star P) - tau_scale P * z_eps ε| ≤ δ_s := by
      have htri : Real.sqrt (n : ℝ) * (s - c_star P) - tau_scale P * z_eps ε =
          Real.sqrt (n : ℝ) * (s - q_n P ε n) + (Real.sqrt (n : ℝ) * (q_n P ε n - c_star P) - tau_scale P * z_eps ε) := by
        ring
      rw [htri]
      have hth_b := hth b hb
      rw [Real.dist_eq] at hqa
      calc
        |Real.sqrt (n : ℝ) * (s - q_n P ε n) +
            (Real.sqrt (n : ℝ) * (q_n P ε n - c_star P) - tau_scale P * z_eps ε)|
          ≤ |Real.sqrt (n : ℝ) * (s - q_n P ε n)| +
            |Real.sqrt (n : ℝ) * (q_n P ε n - c_star P) - tau_scale P * z_eps ε| := abs_add_le _ _
        _ = Real.sqrt (n : ℝ) * |s - q_n P ε n| +
            |Real.sqrt (n : ℝ) * (q_n P ε n - c_star P) - tau_scale P * z_eps ε| := by
            rw [abs_mul, abs_of_pos hsqn_pos]
        _ ≤ δ_s / 2 + δ_s / 2 := add_le_add hth_b hqa
        _ = δ_s := by ring
    have h_s_bd : |Real.sqrt (n : ℝ) * (s - c_star P)| ≤ M_s := by
      have := abs_sub_abs_le_abs_sub (Real.sqrt (n : ℝ) * (s - c_star P)) (tau_scale P * z_eps ε)
      have hds1 : δ_s ≤ 1 := min_le_left _ _
      linarith
    have h_s_dist : |s - c_star P| < ρ' := by
      rw [abs_mul, abs_of_pos hsqn_pos] at h_s_bd
      have := (le_div_iff₀' hsqn_pos).mpr h_s_bd
      linarith
    -- MVT for varsigma_inv between c* and s
    have h_c_vars : varsigma_inv (c_star P) = Real.sqrt P := by
      rw [← varsigma_sqrt_P hP, varsigma_inv_varsigma]
    rw [← h_c_vars]
    have hmvt : ∃ ξ : ℝ, |ξ - c_star P| < ρ ∧
        varsigma_inv s - varsigma_inv (c_star P) = (1 - ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (s - c_star P) := by
      have h_interval_sub : ∀ x : ℝ, |x - c_star P| < ρ' → x ∈ Ioo (-1 : ℝ) 1 := by
        intro x hx
        have h1 : ρ' ≤ (1 - c_star P) / 2 := min_le_right _ _
        constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2, hc_mem.1, hc_mem.2]
      rcases lt_trichotomy (c_star P) s with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope varsigma_inv
          (fun x => (1 - x ^ 2) ^ (-(3 / 2 : ℝ))) hlt
          (fun x hx => (hasDerivAt_varsigma_inv (h_interval_sub x (by
            rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, (abs_lt.mp h_s_dist).1, (abs_lt.mp h_s_dist).2]))).continuousAt.continuousWithinAt)
          (fun x hx => hasDerivAt_varsigma_inv (h_interval_sub x (by
            rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, (abs_lt.mp h_s_dist).1, (abs_lt.mp h_s_dist).2])))
        refine ⟨ξ, ?_, ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm⟩
        have h1 : ρ' ≤ ρ := min_le_left _ _
        rw [abs_lt]; constructor <;> linarith [hξ.1, hξ.2, (abs_lt.mp h_s_dist).1, (abs_lt.mp h_s_dist).2]
      · exact ⟨c_star P, by simp [hρ_pos], by rw [heq]; ring⟩
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope varsigma_inv
          (fun x => (1 - x ^ 2) ^ (-(3 / 2 : ℝ))) hgt
          (fun x hx => (hasDerivAt_varsigma_inv (h_interval_sub x (by
            rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, (abs_lt.mp h_s_dist).1, (abs_lt.mp h_s_dist).2]))).continuousAt.continuousWithinAt)
          (fun x hx => hasDerivAt_varsigma_inv (h_interval_sub x (by
            rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, (abs_lt.mp h_s_dist).1, (abs_lt.mp h_s_dist).2])))
        refine ⟨ξ, ?_, ?_⟩
        · have h1 : ρ' ≤ ρ := min_le_left _ _
          rw [abs_lt]; constructor <;> linarith [hξ.1, hξ.2, (abs_lt.mp h_s_dist).1, (abs_lt.mp h_s_dist).2]
        · have h1 := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
          linarith
    obtain ⟨ξ, hξ_d, hξ_eq⟩ := hmvt
    rw [hξ_eq, ← h_prod_eq,
      show Real.sqrt (n : ℝ) * ((1 - ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (s - c_star P)) =
        (1 - ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (s - c_star P)) by ring]
    have hdiff_d := hρ_cont (show dist ξ (c_star P) < ρ by rw [Real.dist_eq]; exact hξ_d)
    rw [Real.dist_eq, h_c_val] at hdiff_d
    have h_e1 : |(1 - ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (s - c_star P)) -
        (1 + P) ^ (3 / 2 : ℝ) * (Real.sqrt (n : ℝ) * (s - c_star P))| ≤ δ / 2 := by
      rw [← sub_mul, abs_mul]
      calc
        |(1 - ξ ^ 2) ^ (-(3 / 2 : ℝ)) - (1 + P) ^ (3 / 2 : ℝ)| * |Real.sqrt (n : ℝ) * (s - c_star P)|
          ≤ (δ / (2 * M_s)) * M_s := mul_le_mul (le_of_lt hdiff_d) h_s_bd (abs_nonneg _) (by positivity)
        _ = δ / 2 := by field_simp [hMs_pos.ne']
    have h_e2 : |(1 + P) ^ (3 / 2 : ℝ) * (Real.sqrt (n : ℝ) * (s - c_star P)) -
        (1 + P) ^ (3 / 2 : ℝ) * (tau_scale P * z_eps ε)| ≤ δ / 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1P_pos _)]
      have hds2 : δ_s ≤ δ / (2 * (1 + P) ^ (3 / 2 : ℝ)) := min_le_right _ _
      calc
        (1 + P) ^ (3 / 2 : ℝ) * |Real.sqrt (n : ℝ) * (s - c_star P) - tau_scale P * z_eps ε|
          ≤ (1 + P) ^ (3 / 2 : ℝ) * (δ / (2 * (1 + P) ^ (3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (h_s_close.trans hds2) (by positivity)
        _ = δ / 2 := by field_simp [(Real.rpow_pos_of_pos h1P_pos _).ne']
    calc
      |(1 - ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (s - c_star P)) -
          (1 + P) ^ (3 / 2 : ℝ) * (tau_scale P * z_eps ε)|
        ≤ |(1 - ξ ^ 2) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (n : ℝ) * (s - c_star P)) -
            (1 + P) ^ (3 / 2 : ℝ) * (Real.sqrt (n : ℝ) * (s - c_star P))| +
          |(1 + P) ^ (3 / 2 : ℝ) * (Real.sqrt (n : ℝ) * (s - c_star P)) -
            (1 + P) ^ (3 / 2 : ℝ) * (tau_scale P * z_eps ε)| := abs_sub_le _ _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add h_e1 h_e2
      _ = δ := by ring
  -- Combine all three factors uniformly:
  -- A_n(b) = f_W(ς⁻¹(s)) / √n → A = φ(z) / B
  -- B_n(b) = (1 - s²)^{-3/2} → B_lim = (1 + P)^{3/2}
  -- C_n(b) = n v_n(s) / f_n(s) → C_lim = 1 / λ*
  set A_lim := phi (z_eps ε) / B_scale P
  set B_lim := (1 + P) ^ (3 / 2 : ℝ)
  set C_lim := 1 / lam_star P
  have hAlim_pos : 0 < A_lim := div_pos (phi_pos _) hB_pos
  have hBlim_pos : 0 < B_lim := Real.rpow_pos_of_pos h1P_pos _
  have hClim_pos : 0 < C_lim := by positivity
  -- Choose tolerance ε₁ small enough for 3-factor product bound
  set M_prod : ℝ := (A_lim + 1) * (B_lim + 1) + (B_lim + 1) * (C_lim + 1) + (A_lim + 1) * (C_lim + 1)
  have hMp_pos : 0 < M_prod := by positivity
  set ε₁ : ℝ := min 1 (η / (3 * M_prod))
  have hε₁_pos : 0 < ε₁ := lt_min one_pos (by positivity)
  -- Factor A: f_W(ς⁻¹(s)) / √n → φ(z) / B uniformly
  have hA_unif : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ β n →
      |f_W P n (varsigma_inv (r_n n (j_n P ε n + b))) / Real.sqrt (n : ℝ) - A_lim| ≤ ε₁ := by
    set M_u : ℝ := |B_scale P * z_eps ε| + 1
    have hMu_pos : 0 < M_u := by positivity
    have h_fW := f_W_limit_uniform hF hP hMu_pos (ε₁ / 2) (by linarith)
    -- Continuity of u ↦ φ(u / B) / B at B z
    have h_phi_cont : ContinuousAt (fun u : ℝ => phi (u / B_scale P) / B_scale P) (B_scale P * z_eps ε) :=
      (phi_continuous.comp (continuous_id.div_const _)).div_const _ |>.continuousAt
    obtain ⟨δ_u, hδu_pos, hδu_cont⟩ := Metric.continuousAt_iff.mp h_phi_cont (ε₁ / 2) (by linarith)
    have hu_ev := h_u_unif (min 1 (δ_u / 2)) (lt_min one_pos (by linarith))
    filter_upwards [eventually_ge_atTop 1, h_fW, hu_ev] with n hn1 hfW hu b hb
    set s := r_n n (j_n P ε n + b)
    set u_val := Real.sqrt (n : ℝ) * (varsigma_inv s - Real.sqrt P)
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
    have hw_eq : varsigma_inv s = Real.sqrt P + u_val / Real.sqrt (n : ℝ) := by
      dsimp only [u_val]; field_simp [hsqn_pos.ne']; ring
    have hu_b := hu b hb
    have hu_mem : u_val ∈ Icc (-M_u) M_u := by
      have h1 : |u_val - B_scale P * z_eps ε| ≤ 1 := hu_b.trans (min_le_left _ _)
      have h2 := abs_sub_abs_le_abs_sub u_val (B_scale P * z_eps ε)
      exact abs_le.mp (by dsimp only [M_u]; linarith)
    have h_e1 := hfW u_val hu_mem
    rw [← hw_eq] at h_e1
    have h_e2 := hδu_cont (show dist u_val (B_scale P * z_eps ε) < δ_u by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hu_b.trans (min_le_right _ _)) (by linarith))
    rw [Real.dist_eq, mul_div_cancel_left₀ _ hB_pos.ne'] at h_e2
    calc
      |f_W P n (varsigma_inv s) / Real.sqrt (n : ℝ) - A_lim|
        ≤ |f_W P n (varsigma_inv s) / Real.sqrt (n : ℝ) - phi (u_val / B_scale P) / B_scale P| +
          |phi (u_val / B_scale P) / B_scale P - A_lim| := abs_sub_le _ _ _
      _ ≤ ε₁ / 2 + ε₁ / 2 := add_le_add h_e1 (le_of_lt h_e2)
      _ = ε₁ := by ring
  -- Factor B and C: s → c* uniformly
  set δ_s_seq : ℕ → ℝ := fun n => (|tau_scale P * z_eps ε| + 2) / Real.sqrt (n : ℝ)
  have hδs_lim : Tendsto δ_s_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hs_close_ev : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ β n → |r_n n (j_n P ε n + b) - c_star P| ≤ δ_s_seq n := by
    have h1 := h_thresh 1 one_pos
    have h2 := hq_asym.eventually (Metric.closedBall_mem_nhds _ one_pos)
    filter_upwards [eventually_ge_atTop 1, h1, h2] with n hn1 hth hqa b hb
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
    dsimp only [δ_s_seq]
    rw [le_div_iff₀' hsqn_pos]
    have hth_b := hth b hb
    rw [Real.dist_eq] at hqa
    have hqa_bd : Real.sqrt (n : ℝ) * |q_n P ε n - c_star P| ≤ |tau_scale P * z_eps ε| + 1 := by
      have := abs_sub_abs_le_abs_sub (Real.sqrt (n : ℝ) * (q_n P ε n - c_star P)) (tau_scale P * z_eps ε)
      rw [abs_mul, abs_of_pos hsqn_pos] at this
      linarith
    calc
      Real.sqrt (n : ℝ) * |r_n n (j_n P ε n + b) - c_star P|
        ≤ Real.sqrt (n : ℝ) * (|r_n n (j_n P ε n + b) - q_n P ε n| + |q_n P ε n - c_star P|) :=
            mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (le_of_lt hsqn_pos)
      _ = Real.sqrt (n : ℝ) * |r_n n (j_n P ε n + b) - q_n P ε n| +
          Real.sqrt (n : ℝ) * |q_n P ε n - c_star P| := by ring
      _ ≤ 1 + (|tau_scale P * z_eps ε| + 1) := add_le_add hth_b hqa_bd
      _ = |tau_scale P * z_eps ε| + 2 := by ring
  have hB_unif : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ β n →
      |(1 - (r_n n (j_n P ε n + b)) ^ 2) ^ (-(3 / 2 : ℝ)) - B_lim| ≤ ε₁ := by
    have h_cont : ContinuousAt (fun s : ℝ => (1 - s ^ 2) ^ (-(3 / 2 : ℝ))) (c_star P) :=
      (ContinuousAt.rpow_const (continuousAt_const.sub ((continuous_pow 2).continuousAt))
        (Or.inl (by nlinarith [hc_mem.1, hc_mem.2])))
    have h_val : (1 - (c_star P) ^ 2) ^ (-(3 / 2 : ℝ)) = B_lim := by
      have h1 : 1 - (c_star P) ^ 2 = (1 + P)⁻¹ := by
        unfold c_star; rw [Real.sq_sqrt (div_nonneg (le_of_lt hP) (le_of_lt h1P_pos))]
        field_simp [h1P_pos.ne']; ring
      rw [h1, Real.inv_rpow (le_of_lt h1P_pos), Real.rpow_neg (le_of_lt h1P_pos), inv_inv]
    obtain ⟨ρ, hρ, hρ_c⟩ := Metric.continuousAt_iff.mp h_cont ε₁ hε₁_pos
    filter_upwards [hs_close_ev, hδs_lim.eventually (Iio_mem_nhds hρ)] with n hs hδ_lt b hb
    have h1 := hρ_c (show dist (r_n n (j_n P ε n + b)) (c_star P) < ρ by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hs b hb) hδ_lt)
    rw [Real.dist_eq, h_val] at h1
    exact le_of_lt h1
  have hC_unif : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ β n →
      |(n : ℝ) * v_n n (r_n n (j_n P ε n + b)) / f_n n (r_n n (j_n P ε n + b)) - C_lim| ≤ ε₁ := by
    have h1 := lemma1_part_b_uniform hc_mem hδs_lim ε₁ hε₁_pos
    filter_upwards [hs_close_ev, h1] with n hs hlam b hb
    exact hlam (r_n n (j_n P ε n + b)) (hs b hb)
  -- Combine A, B, C using the exact formula √n * deriv (F_n P n) (j_n + b) = A_n * B_n * C_n
  filter_upwards [eventually_ge_atTop 4, h_in_Ioo, hA_unif, hB_unif, hC_unif] with n hn4 ⟨hj_pos, hs_Ioo⟩ hA hB hC b hb
  have hjb_pos : 0 < j_n P ε n + b := by linarith [(abs_le.mp hb).1]
  set s := r_n n (j_n P ε n + b)
  have hs_mem : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [(hs_Ioo b hb).1, hc_mem.1], (hs_Ioo b hb).2⟩
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hderiv_eq : Real.sqrt (n : ℝ) * deriv (F_n P n) (j_n P ε n + b) =
      (f_W P n (varsigma_inv s) / Real.sqrt (n : ℝ)) *
      (1 - s ^ 2) ^ (-(3 / 2 : ℝ)) *
      ((n : ℝ) * v_n n s / f_n n s) := by
    rw [(hasDerivAt_F_n sph (P := P) hn4 hjb_pos).deriv]
    change Real.sqrt (n : ℝ) * (f_S P n s * (v_n n s / f_n n s)) = _
    unfold f_S
    simp only [abs_lt.mpr hs_mem, ↓reduceIte]
    have hfn_ne : f_n n s ≠ 0 := (f_n_pos (n := n) (by omega) (abs_lt.mpr hs_mem)).ne'
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    field_simp [hsqn_pos.ne', hfn_ne]
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [hderiv_eq, hkappa_eq]
  set An := f_W P n (varsigma_inv s) / Real.sqrt (n : ℝ)
  set Bn := (1 - s ^ 2) ^ (-(3 / 2 : ℝ))
  set Cn := (n : ℝ) * v_n n s / f_n n s
  have hAn_b := hA b hb
  have hBn_b := hB b hb
  have hCn_b := hC b hb
  have hε1 : ε₁ ≤ 1 := min_le_left _ _
  have hε2 : ε₁ ≤ η / (3 * M_prod) := min_le_right _ _
  have hAn_le : |An| ≤ A_lim + 1 := by
    have := abs_sub_abs_le_abs_sub An A_lim
    rw [abs_of_pos hAlim_pos] at this; linarith
  have hBn_le : |Bn| ≤ B_lim + 1 := by
    have := abs_sub_abs_le_abs_sub Bn B_lim
    rw [abs_of_pos hBlim_pos] at this; linarith
  have hCn_le : |Cn| ≤ C_lim + 1 := by
    have := abs_sub_abs_le_abs_sub Cn C_lim
    rw [abs_of_pos hClim_pos] at this; linarith
  have hdecomp : An * Bn * Cn - A_lim * B_lim * C_lim =
      (An - A_lim) * Bn * Cn + A_lim * (Bn - B_lim) * Cn + A_lim * B_lim * (Cn - C_lim) := by ring
  rw [hdecomp]
  calc
    |(An - A_lim) * Bn * Cn + A_lim * (Bn - B_lim) * Cn + A_lim * B_lim * (Cn - C_lim)|
      ≤ |(An - A_lim) * Bn * Cn + A_lim * (Bn - B_lim) * Cn| + |A_lim * B_lim * (Cn - C_lim)| := abs_add_le _ _
    _ ≤ |(An - A_lim) * Bn * Cn| + |A_lim * (Bn - B_lim) * Cn| + |A_lim * B_lim * (Cn - C_lim)| := by
          gcongr; exact abs_add_le _ _
    _ = |An - A_lim| * |Bn| * |Cn| + |A_lim| * |Bn - B_lim| * |Cn| + |A_lim| * |B_lim| * |Cn - C_lim| := by
          simp only [abs_mul]
    _ ≤ ε₁ * (B_lim + 1) * (C_lim + 1) + (A_lim + 1) * ε₁ * (C_lim + 1) + (A_lim + 1) * (B_lim + 1) * ε₁ := by
          rw [abs_of_pos hAlim_pos, abs_of_pos hBlim_pos]
          gcongr <;> linarith
    _ = ε₁ * M_prod := by dsimp only [M_prod]; ring
    _ ≤ (η / (3 * M_prod)) * M_prod := mul_le_mul_of_nonneg_right hε2 (le_of_lt hMp_pos)
    _ ≤ η := by
          have : η / (3 * M_prod) * M_prod = η / 3 := by field_simp [hMp_pos.ne']
          linarith

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
