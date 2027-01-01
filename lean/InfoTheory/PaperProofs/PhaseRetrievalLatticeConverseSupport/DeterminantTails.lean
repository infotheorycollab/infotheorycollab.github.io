import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianConcentration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! Lemma 3 (`lem:det-tails`): Inverse-moment bounds and Markov determinant tails
    for the real and complex Gaussian Gram--Schmidt product laws. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal

/-- Key convexity inequality for `Gamma`: for `u ≥ 1` and `a ∈ (0, 1)`,
    `Gamma (u - a) / Gamma u ≤ u ^ (-a) * exp ((1 + a) * a / (u - a))`. -/
theorem gamma_sub_div_gamma_le {u a : ℝ} (hu : 1 ≤ u) (ha0 : 0 < a) (ha1 : a < 1) :
    Gamma (u - a) / Gamma u ≤ u ^ (-a) * Real.exp ((1 + a) * a / (u - a)) := by
  have hu_pos : 0 < u := by linarith
  have huma : 0 < u - a := by linarith
  have h1 : u - a < u - a + 1 := by linarith
  have h2 : u - a + 1 < u + 1 := by linarith
  have hslope := convexOn_log_Gamma.slope_mono_adjacent (x := u - a) (y := u - a + 1) (z := u + 1)
    (show u - a ∈ Set.Ioi (0 : ℝ) from huma)
    (show u + 1 ∈ Set.Ioi (0 : ℝ) by change 0 < u + 1; linarith)
    h1 h2
  simp only [Function.comp_apply, Gamma_add_one huma.ne', Gamma_add_one hu_pos.ne',
    log_mul huma.ne' (Gamma_pos_of_pos huma).ne', log_mul hu_pos.ne' (Gamma_pos_of_pos hu_pos).ne'] at hslope
  rw [show u - a + 1 - (u - a) = 1 by ring, show u + 1 - (u - a + 1) = a by ring,
    div_one, add_sub_cancel_right] at hslope
  have hmul := (le_div_iff₀ ha0).mp hslope
  have hlog_ratio : Real.log u - Real.log (u - a) ≤ a / (u - a) := by
    rw [← Real.log_div hu_pos.ne' huma.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hu_pos huma)
    calc
      Real.log (u / (u - a)) ≤ u / (u - a) - 1 := h
      _ = a / (u - a) := by field_simp [huma.ne']; ring
  have hlog_bound : Real.log (Gamma (u - a) / Gamma u) ≤
      -a * Real.log u + (1 + a) * a / (u - a) := by
    rw [Real.log_div (Gamma_pos_of_pos huma).ne' (Gamma_pos_of_pos hu_pos).ne']
    have h1' : a * Real.log (u - a) ≤
        (Real.log u + Real.log (Gamma u)) - (Real.log (u - a) + Real.log (Gamma (u - a))) := by
      linarith [hmul, mul_comm a (Real.log (u - a))]
    have h2' : (1 + a) * (Real.log u - Real.log (u - a)) ≤ (1 + a) * (a / (u - a)) :=
      mul_le_mul_of_nonneg_left hlog_ratio (by linarith)
    have h3' : (1 + a) * (a / (u - a)) = (1 + a) * a / (u - a) := by ring
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log (div_pos (Gamma_pos_of_pos huma) (Gamma_pos_of_pos hu_pos)),
    Real.exp_add] at hexp
  have hrpow : Real.exp (-a * Real.log u) = u ^ (-a) := by
    rw [Real.rpow_def_of_pos hu_pos, mul_comm]
  rwa [hrpow] at hexp

/-- Exact negative-power moment of `gammaMeasure a r` for `0 < s < a`:
    `∫⁻ x, ENNReal.ofReal (x ^ (-s)) ∂(gammaMeasure a r) = ENNReal.ofReal (r ^ s * Gamma (a - s) / Gamma a)`. -/
theorem lintegral_rpow_neg_gammaMeasure {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : s < a) :
    ∫⁻ x, ENNReal.ofReal (x ^ (-s)) ∂(gammaMeasure a r) =
      ENNReal.ofReal (r ^ s * Gamma (a - s) / Gamma a) := by
  have has : 0 < a - s := sub_pos.mpr hs
  have hmeas_g : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_g (by fun_prop)]
  simp only [Pi.mul_apply]
  have hae : (fun x : ℝ => gammaPDF a r x * ENNReal.ofReal (x ^ (-s))) =ᵐ[volume]
      (fun x : ℝ => ENNReal.ofReal (r ^ s * Gamma (a - s) / Gamma a) * gammaPDF (a - s) r x) := by
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with x hx0
    by_cases hpos : 0 < x
    · rw [gammaPDF_of_nonneg hpos.le, gammaPDF_of_nonneg hpos.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hxp : x ^ (a - 1) * x ^ (-s) = x ^ (a - s - 1) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      have hrp : r ^ a = r ^ s * r ^ (a - s) := by
        rw [← Real.rpow_add hr]; congr 1; ring
      calc
        r ^ a / Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * x ^ (-s)
          = r ^ a / Gamma a * (x ^ (a - 1) * x ^ (-s)) * Real.exp (-(r * x)) := by ring
        _ = (r ^ s * r ^ (a - s)) / Gamma a * x ^ (a - s - 1) * Real.exp (-(r * x)) := by
            rw [hxp, hrp]
        _ = r ^ s * Gamma (a - s) / Gamma a *
              (r ^ (a - s) / Gamma (a - s) * x ^ (a - s - 1) * Real.exp (-(r * x))) := by
            field_simp [(Gamma_pos_of_pos has).ne', (Gamma_pos_of_pos ha).ne']
    · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hx0
      rw [gammaPDF_of_neg hxneg, gammaPDF_of_neg hxneg, zero_mul, mul_zero]
  rw [lintegral_congr_ae hae]
  have hmeas_g' : Measurable (gammaPDF (a - s) r) :=
    (measurable_gammaPDFReal (a - s) r).ennreal_ofReal
  rw [lintegral_const_mul _ hmeas_g', lintegral_gammaPDF_eq_one has hr, mul_one]

/-- Helper: product of `rpow` over a `Finset` of nonnegative reals. -/
theorem finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

/-- Helper: Lebesgue integral of a product function under a finite product measure `Measure.pi`. -/
theorem lintegral_pi_prod_fin {d : ℕ} (μ : Fin d → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin d → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, ∏ i : Fin d, f i (w i) ∂(Measure.pi μ)) = ∏ i : Fin d, ∫⁻ x, f i x ∂(μ i) := by
  induction d with
  | zero =>
    have h1 : (Measure.pi μ) Set.univ = 1 := by simp
    simp [h1]
  | succ n ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
    have hmeas : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun i _ => (hf i.succ).comp ((measurable_pi_apply i).comp measurable_snd))
    have hcomp : ∀ w : Fin (n + 1) → ℝ, (∏ i : Fin (n + 1), f i (w i)) =
        (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
          ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) w) := by
      intro w; simp [Fin.prod_univ_succ, Fin.tail]
    have hchange := hmp.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).measurableEmbedding
      (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
    have hlhs : (∫⁻ w, ∏ i : Fin (n + 1), f i (w i) ∂(Measure.pi μ)) =
        ∫⁻ p, (f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
          ∂((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) := by
      rw [← hchange]
      refine lintegral_congr fun w => hcomp w
    rw [hlhs, lintegral_prod _ hmeas.aemeasurable]
    have hinner : ∀ x : ℝ, (∫⁻ y, f 0 x * ∏ i : Fin n, f i.succ (y i)
        ∂(Measure.pi fun j => μ (Fin.succAbove 0 j))) =
        f 0 x * ∫⁻ y, ∏ i : Fin n, f i.succ (y i)
          ∂(Measure.pi fun j => μ (Fin.succAbove 0 j)) := fun x =>
      lintegral_const_mul (f 0 x) (Finset.measurable_prod Finset.univ fun (i : Fin n) _ =>
        (hf i.succ).comp (measurable_pi_apply i))
    simp_rw [hinner, Fin.succAbove_zero]
    rw [lintegral_mul_const _ (hf 0), ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ),
      Fin.prod_univ_succ]

/-- Lemma 3(a), `j = 1` factor: `E[χ_1^{-1/2}] = (1/2)^{1/4} Γ(1/4) / Γ(1/2) < 2`. -/
theorem chiSq_inv_fourth_moment_one_le :
    ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 4 : ℝ))) ∂(gammaMeasure (1 / 2) (1 / 2)) ≤ ENNReal.ofReal 2 := by
  rw [lintegral_rpow_neg_gammaMeasure (by norm_num) (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, Real.Gamma_one_half_eq]
  -- Gamma (1/4) = 4 * Gamma (5/4) ≤ 4 since log Gamma is convex and log Gamma 1 = log Gamma 2 = 0
  have hG54 : Gamma (5 / 4 : ℝ) ≤ 1 := by
    have hconv := convexOn_log_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num : (3 / 4 : ℝ) + 1 / 4 = 1)
    simp only [smul_eq_mul, Function.comp_apply, Gamma_one, Gamma_two, Real.log_one, mul_zero,
      add_zero, show (3 / 4 : ℝ) * 1 + 1 / 4 * 2 = 5 / 4 by norm_num] at hconv
    have hexp := Real.exp_le_exp.mpr hconv
    rwa [Real.exp_log (Gamma_pos_of_pos (by norm_num)), Real.exp_zero] at hexp
  have hG14 : Gamma (1 / 4 : ℝ) ≤ 4 := by
    have hrec := Gamma_add_one (show (1 / 4 : ℝ) ≠ 0 by norm_num)
    rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hrec
    linarith
  -- (1/2)^{1/4} * 4 / √π ≤ 2 ↔ 8 ≤ π^2 (true since π > 3)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr (by linarith)
  have h2pow : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hkey : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * 4 / Real.sqrt Real.pi ≤ 2 := by
    rw [div_le_iff₀ hsqrt_pi, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← div_eq_inv_mul, div_le_iff₀ h2pow]
    have h4 : (2 : ℝ) ^ 4 ≤ (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [mul_pow, show (Real.sqrt Real.pi) ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ Real.pi),
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      nlinarith
    have hle : (2 : ℝ) ≤ Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hlt4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
      linarith
    linarith
  calc
    (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * Gamma (1 / 4) / Real.sqrt Real.pi
      ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * 4 / Real.sqrt Real.pi := by gcongr
    _ ≤ 2 := hkey

/-- Lemma 3(a), single-factor inverse moment bound for `j ≥ 2`:
    `E[χ_j^{-1/2}] = (1/2)^{1/4} Γ(j/2 - 1/4) / Γ(j/2) ≤ j^{-1/4} exp(5 / (4 j))`. -/
theorem chiSq_inv_fourth_moment_le {j : ℕ} (hj : 2 ≤ j) :
    ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 4 : ℝ))) ∂(gammaMeasure ((j : ℝ) / 2) (1 / 2)) ≤
      ENNReal.ofReal ((j : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (5 / (4 * (j : ℝ)))) := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rw [lintegral_rpow_neg_gammaMeasure (by positivity) (by norm_num) (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  have hgam := gamma_sub_div_gamma_le (u := (j : ℝ) / 2) (a := 1 / 4) (by linarith)
    (by norm_num) (by norm_num)
  have hpow : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * ((j : ℝ) / 2) ^ (-(1 / 4 : ℝ)) =
      (j : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [div_rpow hj_pos.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
    field_simp [h2pos.ne']
  have hexp_le : (1 + (1 / 4 : ℝ)) * (1 / 4) / ((j : ℝ) / 2 - 1 / 4) ≤ 5 / (4 * (j : ℝ)) := by
    have hden : 0 < (j : ℝ) / 2 - 1 / 4 := by linarith
    rw [div_le_div_iff₀ hden (by positivity)]
    linarith
  calc
    (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * Gamma ((j : ℝ) / 2 - 1 / 4) / Gamma ((j : ℝ) / 2)
      = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (Gamma ((j : ℝ) / 2 - 1 / 4) / Gamma ((j : ℝ) / 2)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (((j : ℝ) / 2) ^ (-(1 / 4 : ℝ)) *
          Real.exp ((1 + 1 / 4) * (1 / 4) / ((j : ℝ) / 2 - 1 / 4))) :=
        mul_le_mul_of_nonneg_left hgam (by positivity)
    _ = ((1 / 2 : ℝ) ^ (1 / 4 : ℝ) * ((j : ℝ) / 2) ^ (-(1 / 4 : ℝ))) *
          Real.exp ((1 + 1 / 4) * (1 / 4) / ((j : ℝ) / 2 - 1 / 4)) := by ring
    _ = (j : ℝ) ^ (-(1 / 4 : ℝ)) *
          Real.exp ((1 + 1 / 4) * (1 / 4) / ((j : ℝ) / 2 - 1 / 4)) := by rw [hpow]
    _ ≤ (j : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (5 / (4 * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)

/-- Lemma 3(b), single-factor inverse moment bound for `j ≥ 2`:
    `E[W_j^{-1/2}] = Γ(j - 1/2) / Γ(j) ≤ j^{-1/2} exp(3 / (2 j))`. -/
theorem gamma_inv_half_moment_le {j : ℕ} (hj : 2 ≤ j) :
    ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) ∂(gammaMeasure (j : ℝ) 1) ≤
      ENNReal.ofReal ((j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (3 / (2 * (j : ℝ)))) := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rw [lintegral_rpow_neg_gammaMeasure (by positivity) zero_lt_one (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.one_rpow, one_mul]
  have hgam := gamma_sub_div_gamma_le (u := (j : ℝ)) (a := 1 / 2) (by linarith)
    (by norm_num) (by norm_num)
  have hexp_le : (1 + (1 / 2 : ℝ)) * (1 / 2) / ((j : ℝ) - 1 / 2) ≤ 3 / (2 * (j : ℝ)) := by
    have hden : 0 < (j : ℝ) - 1 / 2 := by linarith
    rw [div_le_div_iff₀ hden (by positivity)]
    linarith
  exact hgam.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

/-- Lemma 3(b), `j = 1` factor: `E[W_1^{-1/2}] = Γ(1/2) / Γ(1) = √π < 2`. -/
theorem gamma_inv_half_moment_one_le :
    ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) ∂(gammaMeasure 1 1) ≤ ENNReal.ofReal 2 := by
  rw [lintegral_rpow_neg_gammaMeasure zero_lt_one zero_lt_one (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.one_rpow, one_mul, Gamma_one, div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.Gamma_one_half_eq]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h := Real.sqrt_le_sqrt hpi.le
  rwa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

/-- Harmonic sum bound `∑_{j=2}^d 1/j ≤ log d` for `d ≥ 1`. -/
theorem sum_inv_Icc_two_le_log (d : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.Icc 2 d, ((j : ℝ))⁻¹ ≤ Real.log d := by
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hlog : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (n + 1 : ℕ) - Real.log n := by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        have hneg : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
            -Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg] at h
        have halg : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        linarith
      linarith [ih hn1]

/-- Lemma 3(a) full product inverse-moment and Markov determinant tail:
    for independent `X_j ~ χ²_j` (`j = 1, ..., d`, so `|det A|² = ∏ X_j`),
    `E[(∏ X_j)^{-1/4}] ≤ 2 (d!)^{-1/4} d^{5/4}` and
    `Pr(∏ X_j < d! * e^{-η d}) ≤ 2 d^{5/4} e^{-η d / 4}`. -/
theorem real_det_product_tail {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    let μ : Measure (Fin d → ℝ) := Measure.pi (fun j : Fin d => gammaMeasure (((j.1 + 1 : ℕ) : ℝ) / 2) (1 / 2))
    (∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 4 : ℝ))) ∂μ) ≤
      ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ))) * (d : ℝ) ^ (5 / 4 : ℝ)) ∧
    μ {w : Fin d → ℝ | (∀ j, 0 < w j) ∧ ∏ j : Fin d, w j < (Nat.factorial d : ℝ) * Real.exp (-(η * d))} ≤
      ENNReal.ofReal (2 * (d : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(η * d / 4))) := by
  intro μ
  haveI : ∀ j : Fin d, IsProbabilityMeasure (gammaMeasure (((j.1 + 1 : ℕ) : ℝ) / 2) (1 / 2)) :=
    fun j => isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hfact_pos : (0 : ℝ) < Nat.factorial d := by exact_mod_cast Nat.factorial_pos d
  have hprod_int : (∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 4 : ℝ))) ∂μ) =
      ∏ j : Fin d, ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 4 : ℝ))) ∂(gammaMeasure (((j.1 + 1 : ℕ) : ℝ) / 2) (1 / 2)) := by
    have hae : (fun w : Fin d → ℝ => ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 4 : ℝ)))) =ᵐ[μ]
        (fun w : Fin d → ℝ => ∏ j : Fin d, ENNReal.ofReal ((w j) ^ (-(1 / 4 : ℝ)))) := by
      have hpos_ae : ∀ᵐ w ∂μ, ∀ j : Fin d, 0 < w j := by
        rw [ae_all_iff]
        intro j
        have heval := (MeasureTheory.measurePreserving_eval
          (fun i : Fin d => gammaMeasure (((i.1 + 1 : ℕ) : ℝ) / 2) (1 / 2)) j).map_eq
        have hzero : gammaMeasure (((j.1 + 1 : ℕ) : ℝ) / 2) (1 / 2) (Iic 0) = 0 := by
          rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
            Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
            setLIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) => gammaPDF_of_neg hx,
            lintegral_zero]
        have hset : {w : Fin d → ℝ | ¬ 0 < w j} = (fun w : Fin d → ℝ => w j) ⁻¹' Iic 0 := by
          ext w; simp [not_lt]
        rw [ae_iff, hset, ← Measure.map_apply (measurable_pi_apply j) measurableSet_Iic, heval, hzero]
      filter_upwards [hpos_ae] with w hw
      rw [finset_prod_rpow_nonneg Finset.univ (fun j => w j) (fun j _ => (hw j).le),
        ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.rpow_nonneg (hw j).le _)]
    rw [lintegral_congr_ae hae]
    exact lintegral_pi_prod_fin (fun j => gammaMeasure (((j.1 + 1 : ℕ) : ℝ) / 2) (1 / 2))
      (fun _ x => ENNReal.ofReal (x ^ (-(1 / 4 : ℝ)))) (fun _ => by fun_prop)
  have hmoment : (∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 4 : ℝ))) ∂μ) ≤
      ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ))) * (d : ℝ) ^ (5 / 4 : ℝ)) := by
    rw [hprod_int]
    let f : Fin d → ℝ := fun j =>
      if j.1 = 0 then 2 else ((j.1 + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (5 / (4 * ((j.1 + 1 : ℕ) : ℝ)))
    have hf_nn : ∀ j : Fin d, 0 ≤ f j := fun j => by
      dsimp [f]; split_ifs <;> positivity
    have hle_j : ∀ j : Fin d,
        (∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 4 : ℝ))) ∂(gammaMeasure (((j.1 + 1 : ℕ) : ℝ) / 2) (1 / 2))) ≤
          ENNReal.ofReal (f j) := by
      intro j
      dsimp [f]
      split_ifs with h0
      · simp only [h0, zero_add, Nat.cast_one]
        exact chiSq_inv_fourth_moment_one_le
      · exact chiSq_inv_fourth_moment_le (by omega)
    calc
      ∏ j : Fin d, ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 4 : ℝ))) ∂(gammaMeasure (((j.1 + 1 : ℕ) : ℝ) / 2) (1 / 2))
        ≤ ∏ j : Fin d, ENNReal.ofReal (f j) := Finset.prod_le_prod fun j _ => hle_j j
      _ = ENNReal.ofReal (∏ j : Fin d, f j) :=
          (ENNReal.ofReal_prod_of_nonneg fun j _ => hf_nn j).symm
      _ ≤ ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ))) * (d : ℝ) ^ (5 / 4 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hprod_eq : ∏ j : Fin d, f j =
              2 * ((Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ))) *
                Real.exp ((5 / 4 : ℝ) * ∑ k ∈ Finset.Icc 2 d, ((k : ℝ))⁻¹) := by
            have h1 : ∏ j : Fin d, f j =
                2 * ∏ k ∈ Finset.Icc 2 d, ((k : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (5 / (4 * (k : ℝ)))) := by
              have h0mem : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
              rw [← Finset.mul_prod_erase Finset.univ f h0mem]
              have hf0 : f ⟨0, by omega⟩ = 2 := by simp [f]
              rw [hf0]
              congr 1
              refine Finset.prod_bij (fun j _ => j.1 + 1) ?_ ?_ ?_ ?_
              · intro j hj
                have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                simp only [Finset.mem_Icc]; omega
              · intro j₁ _ j₂ _ h; ext; omega
              · intro k hk
                simp only [Finset.mem_Icc] at hk
                refine ⟨⟨k - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by dsimp; omega⟩
                intro heq; have := congrArg Fin.val heq; simp at this; omega
              · intro j hj
                have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                dsimp [f]; rw [ite_eq_right hj0]
            rw [h1, Finset.prod_mul_distrib, ← Real.exp_sum]
            have hfact : ∏ k ∈ Finset.Icc 2 d, ((k : ℝ) ^ (-(1 / 4 : ℝ))) =
                (Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [← finset_prod_rpow_nonneg (Finset.Icc 2 d) (fun k => (k : ℝ))
                (fun k _ => Nat.cast_nonneg k)]
              congr 1
              have hprod_nat : ∏ k ∈ Finset.Icc 2 d, k = Nat.factorial d := by
                have hIcc : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have := Finset.prod_Ico_id_eq_factorial d
                rw [show Finset.Ico 1 (d + 1) = Finset.Icc 1 d from rfl, hIcc,
                  Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), one_mul] at this
                exact this
              rw [← Nat.cast_prod, hprod_nat]
            have hsum : ∑ k ∈ Finset.Icc 2 d, 5 / (4 * (k : ℝ)) =
                (5 / 4 : ℝ) * ∑ k ∈ Finset.Icc 2 d, ((k : ℝ))⁻¹ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            rw [hfact, hsum]; ring
          rw [hprod_eq]
          have hharm := sum_inv_Icc_two_le_log d hd
          have hexp_d : Real.exp ((5 / 4 : ℝ) * ∑ k ∈ Finset.Icc 2 d, ((k : ℝ))⁻¹) ≤
              (d : ℝ) ^ (5 / 4 : ℝ) := by
            rw [Real.rpow_def_of_pos hd_pos, mul_comm (Real.log d)]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hharm (by norm_num))
          exact mul_le_mul_of_nonneg_left hexp_d (by positivity)
  refine ⟨hmoment, ?_⟩
  let S := {w : Fin d → ℝ | (∀ j, 0 < w j) ∧ ∏ j : Fin d, w j < (Nat.factorial d : ℝ) * Real.exp (-(η * d))}
  let thresh : ℝ := ((Nat.factorial d : ℝ) * Real.exp (-(η * d))) ^ (-(1 / 4 : ℝ))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by positivity) _
  have hmarkov : ENNReal.ofReal thresh * μ S ≤
      ∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 4 : ℝ))) ∂μ := by
    calc
      ENNReal.ofReal thresh * μ S
        = ∫⁻ _ in S, ENNReal.ofReal thresh ∂μ := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ w in S, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 4 : ℝ))) ∂μ := by
          refine setLIntegral_mono_ae' ?_ (ae_of_all _ fun w hw => ?_)
          · have h1 : MeasurableSet {w : Fin d → ℝ | ∀ j, 0 < w j} := by
              rw [show {w : Fin d → ℝ | ∀ j, 0 < w j} = ⋂ j : Fin d, (fun w => w j) ⁻¹' Ioi 0 by
                ext w; simp]
              exact MeasurableSet.iInter fun j => measurableSet_Ioi.preimage (measurable_pi_apply j)
            have h2 : MeasurableSet {w : Fin d → ℝ | ∏ j : Fin d, w j < (Nat.factorial d : ℝ) * Real.exp (-(η * d))} :=
              measurableSet_Iio.preimage (Finset.measurable_prod Finset.univ fun j _ => measurable_pi_apply j)
            exact h1.inter h2
          · apply ENNReal.ofReal_le_ofReal
            have hw_prod_pos : 0 < ∏ j : Fin d, w j := Finset.prod_pos fun j _ => hw.1 j
            exact Real.rpow_le_rpow_of_nonpos hw_prod_pos hw.2.le (by norm_num)
      _ ≤ ∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 4 : ℝ))) ∂μ :=
          setLIntegral_le_lintegral _ _
  have hle := hmarkov.trans hmoment
  have hmul : ENNReal.ofReal thresh⁻¹ * (ENNReal.ofReal thresh * μ S) ≤
      ENNReal.ofReal thresh⁻¹ *
        ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ))) * (d : ℝ) ^ (5 / 4 : ℝ)) := by
    gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hthresh_pos.le),
    inv_mul_cancel₀ hthresh_pos.ne', ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hthresh_pos.le)] at hmul
  refine hmul.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  dsimp [thresh]
  rw [Real.mul_rpow hfact_pos.le (Real.exp_pos _).le, mul_inv,
    ← Real.rpow_neg hfact_pos.le, neg_neg, ← Real.exp_mul, ← Real.exp_neg]
  have hcancel : (Nat.factorial d : ℝ) ^ (1 / 4 : ℝ) * (Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hfact_pos, add_neg_cancel, Real.rpow_zero]
  have hexp_eq : -(-(η * (d : ℝ)) * -(1 / 4 : ℝ)) = -(η * (d : ℝ) / 4) := by ring
  rw [hexp_eq]
  calc
    (Nat.factorial d : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(η * (d : ℝ) / 4)) *
        (2 * (Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ)) * (d : ℝ) ^ (5 / 4 : ℝ))
      = 2 * ((Nat.factorial d : ℝ) ^ (1 / 4 : ℝ) * (Nat.factorial d : ℝ) ^ (-(1 / 4 : ℝ))) *
          (d : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(η * (d : ℝ) / 4)) := by ring
    _ = 2 * (d : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(η * (d : ℝ) / 4)) := by rw [hcancel, mul_one]

/-- Lemma 3(b) full product inverse-moment and Markov determinant tail:
    for independent `W_j ~ Gamma(j, 1)` (`j = 1, ..., d`),
    `E[(∏ W_j)^{-1/2}] ≤ 2 (d!)^{-1/2} d^{3/2}` and
    `Pr(∏ W_j < d! * e^{-η d}) ≤ 2 d^{3/2} e^{-η d / 2}`. -/
theorem complex_det_product_tail {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    let μ : Measure (Fin d → ℝ) := Measure.pi (fun j : Fin d => gammaMeasure ((j.1 + 1 : ℕ) : ℝ) 1)
    (∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 2 : ℝ))) ∂μ) ≤
      ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ))) * (d : ℝ) ^ (3 / 2 : ℝ)) ∧
    μ {w : Fin d → ℝ | (∀ j, 0 < w j) ∧ ∏ j : Fin d, w j < (Nat.factorial d : ℝ) * Real.exp (-(η * d))} ≤
      ENNReal.ofReal (2 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(η * d / 2))) := by
  intro μ
  haveI : ∀ j : Fin d, IsProbabilityMeasure (gammaMeasure ((j.1 + 1 : ℕ) : ℝ) 1) :=
    fun j => isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hfact_pos : (0 : ℝ) < Nat.factorial d := by exact_mod_cast Nat.factorial_pos d
  have hprod_int : (∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 2 : ℝ))) ∂μ) =
      ∏ j : Fin d, ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) ∂(gammaMeasure ((j.1 + 1 : ℕ) : ℝ) 1) := by
    have hae : (fun w : Fin d → ℝ => ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 2 : ℝ)))) =ᵐ[μ]
        (fun w : Fin d → ℝ => ∏ j : Fin d, ENNReal.ofReal ((w j) ^ (-(1 / 2 : ℝ)))) := by
      have hpos_ae : ∀ᵐ w ∂μ, ∀ j : Fin d, 0 < w j := by
        rw [ae_all_iff]
        intro j
        have heval := (MeasureTheory.measurePreserving_eval
          (fun i : Fin d => gammaMeasure ((i.1 + 1 : ℕ) : ℝ) 1) j).map_eq
        have hzero : gammaMeasure ((j.1 + 1 : ℕ) : ℝ) 1 (Iic 0) = 0 := by
          rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
            Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
            setLIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) => gammaPDF_of_neg hx,
            lintegral_zero]
        have hset : {w : Fin d → ℝ | ¬ 0 < w j} = (fun w : Fin d → ℝ => w j) ⁻¹' Iic 0 := by
          ext w; simp [not_lt]
        rw [ae_iff, hset, ← Measure.map_apply (measurable_pi_apply j) measurableSet_Iic, heval, hzero]
      filter_upwards [hpos_ae] with w hw
      rw [finset_prod_rpow_nonneg Finset.univ (fun j => w j) (fun j _ => (hw j).le),
        ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.rpow_nonneg (hw j).le _)]
    rw [lintegral_congr_ae hae]
    exact lintegral_pi_prod_fin (fun j => gammaMeasure ((j.1 + 1 : ℕ) : ℝ) 1)
      (fun _ x => ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)))) (fun _ => by fun_prop)
  have hmoment : (∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 2 : ℝ))) ∂μ) ≤
      ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ))) * (d : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [hprod_int]
    let f : Fin d → ℝ := fun j =>
      if j.1 = 0 then 2 else ((j.1 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (3 / (2 * ((j.1 + 1 : ℕ) : ℝ)))
    have hf_nn : ∀ j : Fin d, 0 ≤ f j := fun j => by
      dsimp [f]; split_ifs <;> positivity
    have hle_j : ∀ j : Fin d,
        (∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) ∂(gammaMeasure ((j.1 + 1 : ℕ) : ℝ) 1)) ≤
          ENNReal.ofReal (f j) := by
      intro j
      dsimp [f]
      split_ifs with h0
      · simp only [h0, zero_add, Nat.cast_one]
        exact gamma_inv_half_moment_one_le
      · exact gamma_inv_half_moment_le (by omega)
    calc
      ∏ j : Fin d, ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) ∂(gammaMeasure ((j.1 + 1 : ℕ) : ℝ) 1)
        ≤ ∏ j : Fin d, ENNReal.ofReal (f j) := Finset.prod_le_prod fun j _ => hle_j j
      _ = ENNReal.ofReal (∏ j : Fin d, f j) :=
          (ENNReal.ofReal_prod_of_nonneg fun j _ => hf_nn j).symm
      _ ≤ ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ))) * (d : ℝ) ^ (3 / 2 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hprod_eq : ∏ j : Fin d, f j =
              2 * ((Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ))) *
                Real.exp ((3 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 d, ((k : ℝ))⁻¹) := by
            have h1 : ∏ j : Fin d, f j =
                2 * ∏ k ∈ Finset.Icc 2 d, ((k : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (3 / (2 * (k : ℝ)))) := by
              have h0mem : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
              rw [← Finset.mul_prod_erase Finset.univ f h0mem]
              have hf0 : f ⟨0, by omega⟩ = 2 := by simp [f]
              rw [hf0]
              congr 1
              refine Finset.prod_bij (fun j _ => j.1 + 1) ?_ ?_ ?_ ?_
              · intro j hj
                have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                simp only [Finset.mem_Icc]; omega
              · intro j₁ _ j₂ _ h; ext; omega
              · intro k hk
                simp only [Finset.mem_Icc] at hk
                refine ⟨⟨k - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by dsimp; omega⟩
                intro heq; have := congrArg Fin.val heq; simp at this; omega
              · intro j hj
                have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
                dsimp [f]; rw [ite_eq_right hj0]
            rw [h1, Finset.prod_mul_distrib, ← Real.exp_sum]
            have hfact : ∏ k ∈ Finset.Icc 2 d, ((k : ℝ) ^ (-(1 / 2 : ℝ))) =
                (Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [← finset_prod_rpow_nonneg (Finset.Icc 2 d) (fun k => (k : ℝ))
                (fun k _ => Nat.cast_nonneg k)]
              congr 1
              have hprod_nat : ∏ k ∈ Finset.Icc 2 d, k = Nat.factorial d := by
                have hIcc : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have := Finset.prod_Ico_id_eq_factorial d
                rw [show Finset.Ico 1 (d + 1) = Finset.Icc 1 d from rfl, hIcc,
                  Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), one_mul] at this
                exact this
              rw [← Nat.cast_prod, hprod_nat]
            have hsum : ∑ k ∈ Finset.Icc 2 d, 3 / (2 * (k : ℝ)) =
                (3 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 d, ((k : ℝ))⁻¹ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            rw [hfact, hsum]; ring
          rw [hprod_eq]
          have hharm := sum_inv_Icc_two_le_log d hd
          have hexp_d : Real.exp ((3 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 d, ((k : ℝ))⁻¹) ≤
              (d : ℝ) ^ (3 / 2 : ℝ) := by
            rw [Real.rpow_def_of_pos hd_pos, mul_comm (Real.log d)]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hharm (by norm_num))
          exact mul_le_mul_of_nonneg_left hexp_d (by positivity)
  refine ⟨hmoment, ?_⟩
  let S := {w : Fin d → ℝ | (∀ j, 0 < w j) ∧ ∏ j : Fin d, w j < (Nat.factorial d : ℝ) * Real.exp (-(η * d))}
  let thresh : ℝ := ((Nat.factorial d : ℝ) * Real.exp (-(η * d))) ^ (-(1 / 2 : ℝ))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by positivity) _
  have hmarkov : ENNReal.ofReal thresh * μ S ≤
      ∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 2 : ℝ))) ∂μ := by
    calc
      ENNReal.ofReal thresh * μ S
        = ∫⁻ _ in S, ENNReal.ofReal thresh ∂μ := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ w in S, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 2 : ℝ))) ∂μ := by
          refine setLIntegral_mono_ae' ?_ (ae_of_all _ fun w hw => ?_)
          · have h1 : MeasurableSet {w : Fin d → ℝ | ∀ j, 0 < w j} := by
              rw [show {w : Fin d → ℝ | ∀ j, 0 < w j} = ⋂ j : Fin d, (fun w => w j) ⁻¹' Ioi 0 by
                ext w; simp]
              exact MeasurableSet.iInter fun j => measurableSet_Ioi.preimage (measurable_pi_apply j)
            have h2 : MeasurableSet {w : Fin d → ℝ | ∏ j : Fin d, w j < (Nat.factorial d : ℝ) * Real.exp (-(η * d))} :=
              measurableSet_Iio.preimage (Finset.measurable_prod Finset.univ fun j _ => measurable_pi_apply j)
            exact h1.inter h2
          · apply ENNReal.ofReal_le_ofReal
            have hw_prod_pos : 0 < ∏ j : Fin d, w j := Finset.prod_pos fun j _ => hw.1 j
            exact Real.rpow_le_rpow_of_nonpos hw_prod_pos hw.2.le (by norm_num)
      _ ≤ ∫⁻ w, ENNReal.ofReal ((∏ j : Fin d, w j) ^ (-(1 / 2 : ℝ))) ∂μ :=
          setLIntegral_le_lintegral _ _
  have hle := hmarkov.trans hmoment
  have hmul : ENNReal.ofReal thresh⁻¹ * (ENNReal.ofReal thresh * μ S) ≤
      ENNReal.ofReal thresh⁻¹ *
        ENNReal.ofReal (2 * ((Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ))) * (d : ℝ) ^ (3 / 2 : ℝ)) := by
    gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hthresh_pos.le),
    inv_mul_cancel₀ hthresh_pos.ne', ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hthresh_pos.le)] at hmul
  refine hmul.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  dsimp [thresh]
  rw [Real.mul_rpow hfact_pos.le (Real.exp_pos _).le, mul_inv,
    ← Real.rpow_neg hfact_pos.le, neg_neg, ← Real.exp_mul, ← Real.exp_neg]
  have hcancel : (Nat.factorial d : ℝ) ^ (1 / 2 : ℝ) * (Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hfact_pos, add_neg_cancel, Real.rpow_zero]
  have hexp_eq : -(-(η * (d : ℝ)) * -(1 / 2 : ℝ)) = -(η * (d : ℝ) / 2) := by ring
  rw [hexp_eq]
  calc
    (Nat.factorial d : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(η * (d : ℝ) / 2)) *
        (2 * (Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (3 / 2 : ℝ))
      = 2 * ((Nat.factorial d : ℝ) ^ (1 / 2 : ℝ) * (Nat.factorial d : ℝ) ^ (-(1 / 2 : ℝ))) *
          (d : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(η * (d : ℝ) / 2)) := by ring
    _ = 2 * (d : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(η * (d : ℝ) / 2)) := by rw [hcancel, mul_one]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
