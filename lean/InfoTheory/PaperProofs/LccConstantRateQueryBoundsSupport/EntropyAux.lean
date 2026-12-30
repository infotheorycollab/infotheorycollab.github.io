import InfoTheory.Known.Entropy
import InfoTheory.Known.Coding
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Elementary Entropy and Variational Inequalities (Appendix A, Lemma 5)

Formalizes Appendix A (`lem:entropy-aux`) and auxiliary analytic inequalities for
`paper/lcc-constant-rate-query-bounds/main.tex`:
- `four_mul_lt_binaryEntropy`: `4 p (1 - p) < h₂(p)` for `p ∈ (0, 1/2)`
- `binaryEntropy_lt_two_sqrt`: `h₂(p) < 2 √(p (1 - p))` for `p ∈ (0, 1/2)`
- `one_sub_binaryEntropy_lt_chain`: `1 - h₂(δ) < (1 - 2δ)² < (1 - 2δ)/(1 - δ) < 1 - δ`
- `bernoulliKL`, `bhattExp`, `h2Inv`, `varDenom`, `varSup`
- `variational_strict_improvement`: for `0 < R < θ < 1`, the variational supremum strictly exceeds
  `2 / (θ * Γ(h₂⁻¹(R/θ))) > 2 / (θ * ln(θ/R)) > 2 / (θ * ln(1/R))`
- `one_sub_abs_le_binaryEntropy`: `1 - |1 - 2u| ≤ h₂(u)` for `u ∈ [0, 1]`
-/

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Real Set

/-- Bernoulli KL divergence in nats: `D(s ‖ t) = s ln(s/t) + (1 - s) ln((1 - s)/(1 - t))`. -/
noncomputable def bernoulliKL (s t : ℝ) : ℝ :=
  s * Real.log (s / t) + (1 - s) * Real.log ((1 - s) / (1 - t))

/-- Bhattacharyya exponent in nats: `Γ(p) = -ln(2 √(p (1 - p)))`. -/
noncomputable def bhattExp (p : ℝ) : ℝ :=
  -Real.log (2 * Real.sqrt (p * (1 - p)))

/-- Lower-branch inverse of binary entropy `h₂ : [0, 1/2] → [0, 1]`. -/
noncomputable def h2Inv (y : ℝ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ InfoTheory.binaryEntropy p ≤ y}

/-- Denominator `E(θ, t, p) = D(θ ‖ t) + (θ / 2) Γ(p)` in the variational bound. -/
noncomputable def varDenom (θ t p : ℝ) : ℝ :=
  bernoulliKL θ t + (θ / 2) * bhattExp p

/-- Variational supremum in Theorem 2:
`sup { 1 / (D(θ ‖ t) + (θ/2) Γ(p)) | 0 < t < 1, 0 < p ≤ 1/2, t * h₂(p) < R }`. -/
noncomputable def varSup (R θ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ t p : ℝ, 0 < t ∧ t < 1 ∧ 0 < p ∧ p ≤ 1 / 2 ∧
    t * InfoTheory.binaryEntropy p < R ∧ v = (varDenom θ t p)⁻¹}

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma binaryEntropy_zero : InfoTheory.binaryEntropy 0 = 0 := by
  simp [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2]

lemma binaryEntropy_one : InfoTheory.binaryEntropy 1 = 0 := by
  simp [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2]

/-- `1/2 < ln 2` (from `1/2 = 1 + (-1/2) < exp(-1/2)`). -/
lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right h1 hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have := Real.log_lt_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at this

/-- `ln 2 < 1` (from `2 = 1 + 1 < exp 1`). -/
lemma log_two_lt_one : Real.log 2 < 1 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have := Real.log_lt_log (by norm_num) h1
  rwa [Real.log_exp] at this

lemma binaryEntropy_eq_neg_div_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    InfoTheory.binaryEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := by
  have h := InfoTheory.Known.binaryEntropy_mul_log_two hp0 hp1
  exact (eq_div_iff log_two_pos.ne').mpr h

lemma hasDerivAt_one_sub (p : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
  have := (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  simpa using this

lemma hasDerivAt_binaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt InfoTheory.binaryEntropy (Real.log ((1 - p) / p) / Real.log 2) p := by
  have h1 : 0 < 1 - p := by linarith
  have hcongr : ∀ᶠ x in nhds p,
      InfoTheory.binaryEntropy x = -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    exact binaryEntropy_eq_neg_div_log_two hx.1 hx.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
  have hd1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log p + p * p⁻¹) p :=
    (hasDerivAt_id' p).fun_mul (Real.hasDerivAt_log hp0.ne')
  have hsub := hasDerivAt_one_sub p
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1))) p :=
    hsub.fun_mul ((Real.hasDerivAt_log h1.ne').comp p hsub)
  refine ((hd1.fun_add hd2).fun_neg.div_const (Real.log 2)).congr_deriv ?_
  rw [Real.log_div h1.ne' hp0.ne']
  field_simp [hp0.ne', h1.ne', log_two_pos.ne']
  ring

lemma hasDerivAt_binaryEntropy_deriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x : ℝ => Real.log ((1 - x) / x) / Real.log 2)
      (-1 / (p * (1 - p) * Real.log 2)) p := by
  have h1 : 0 < 1 - p := by linarith
  have hcongr : ∀ᶠ x in nhds p,
      Real.log ((1 - x) / x) / Real.log 2 = (Real.log (1 - x) - Real.log x) / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    rw [Real.log_div (by linarith [hx.2]) hx.1.ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
  have hsub := hasDerivAt_one_sub p
  refine ((((Real.hasDerivAt_log h1.ne').comp p hsub).fun_sub
    (Real.hasDerivAt_log hp0.ne')).div_const (Real.log 2)).congr_deriv ?_
  field_simp [hp0.ne', h1.ne', log_two_pos.ne']
  ring

lemma binaryEntropy_continuousOn : ContinuousOn InfoTheory.binaryEntropy (Icc 0 1) := by
  have hcongr : Set.EqOn InfoTheory.binaryEntropy
      (fun p => (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2) (Icc 0 1) := by
    intro p hp
    rw [InfoTheory.Known.binaryEntropy_eq_binEntropy hp.1 hp.2,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hcont : Continuous (fun p : ℝ => (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2) :=
    (Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const (Real.log 2)
  exact hcont.continuousOn.congr hcongr

lemma binaryEntropy_strictMonoOn : StrictMonoOn InfoTheory.binaryEntropy (Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) ?_ ?_
  · exact binaryEntropy_continuousOn.mono (Icc_subset_Icc_right (by norm_num))
  · intro x hx
    rw [interior_Icc] at hx
    have hd := hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])
    rw [hd.deriv]
    apply div_pos _ log_two_pos
    apply Real.log_pos
    rw [one_lt_div hx.1]
    linarith [hx.2]

/-- Helper: if `f` is continuous on `[0, 1/2]`, `f(0) = 0`, `f(1/2) = 0`, `f'` exists on `(0, 1/2]`,
`f'(1/2) = 0`, `f''` exists on `(0, 1/2)` and changes sign once from `< 0` on `(0, c)` to `> 0` on
`(c, 1/2)`, then `f(p) > 0` for all `p ∈ (0, 1/2)`. -/
private lemma pos_on_Ioo_of_second_deriv_sign_change
    (f f' f'' : ℝ → ℝ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hf_cont : ContinuousOn f (Icc 0 (1 / 2)))
    (hf0 : f 0 = 0) (hfhalf : f (1 / 2) = 0)
    (hfd : ∀ x ∈ Ioc 0 (1 / 2), HasDerivAt f (f' x) x)
    (hf'half : f' (1 / 2) = 0)
    (hf'd : ∀ x ∈ Ioo 0 (1 / 2), HasDerivAt f' (f'' x) x)
    (hf''_neg : ∀ x ∈ Ioo 0 c, f'' x < 0)
    (hf''_pos : ∀ x ∈ Ioo c (1 / 2), 0 < f'' x)
    (hf'_cont : ContinuousOn f' (Icc c (1 / 2))) :
    ∀ p ∈ Ioo 0 (1 / 2), 0 < f p := by
  have hf'_mono : StrictMonoOn f' (Icc c (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc c (1 / 2)) hf'_cont ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hf'd x ⟨lt_trans hc0 hx.1, hx.2⟩).deriv]
    exact hf''_pos x hx
  have hf'_neg_right : ∀ x ∈ Ico c (1 / 2), f' x < 0 := by
    intro x hx
    rw [← hf'half]
    exact hf'_mono ⟨hx.1, hx.2.le⟩ ⟨hc1.le, le_rfl⟩ hx.2
  have hf_anti_right : StrictAntiOn f (Icc c (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc c (1 / 2))
      (hf_cont.mono (Icc_subset_Icc_left hc0.le)) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hfd x ⟨lt_trans hc0 hx.1, hx.2.le⟩).deriv]
    exact hf'_neg_right x ⟨hx.1.le, hx.2⟩
  have hf_pos_right : ∀ x ∈ Ico c (1 / 2), 0 < f x := by
    intro x hx
    rw [← hfhalf]
    exact hf_anti_right ⟨hx.1, hx.2.le⟩ ⟨hc1.le, le_rfl⟩ hx.2
  have hf'_anti_left : StrictAntiOn f' (Ioo 0 c) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 c) ?_ ?_
    · intro x hx
      exact (hf'd x ⟨hx.1, lt_trans hx.2 hc1⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hf'd x ⟨hx.1, lt_trans hx.2 hc1⟩).deriv]
      exact hf''_neg x hx
  intro p hp
  by_cases hpc : c ≤ p
  · exact hf_pos_right p ⟨hpc, hp.2⟩
  · push Not at hpc
    by_contra hle
    push Not at hle
    have hmvt1 := exists_hasDerivAt_eq_slope f f' hp.1
      (hf_cont.mono (Icc_subset_Icc_right hp.2.le))
      (fun x hx => hfd x ⟨hx.1, (lt_trans hx.2 hp.2).le⟩)
    obtain ⟨x₁, hx₁, hx₁_eq⟩ := hmvt1
    have hfx1 : f' x₁ ≤ 0 := by
      rw [hx₁_eq, hf0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg hle hp.1.le
    have hmvt2 := exists_hasDerivAt_eq_slope f f' hpc
      (hf_cont.mono (Icc_subset_Icc hp.1.le hc1.le))
      (fun x hx => hfd x ⟨lt_trans hp.1 hx.1, (lt_trans hx.2 hc1).le⟩)
    obtain ⟨x₂, hx₂, hx₂_eq⟩ := hmvt2
    have hfc : 0 < f c := hf_pos_right c ⟨le_rfl, hc1⟩
    have hfx2 : 0 < f' x₂ := by
      rw [hx₂_eq]
      exact div_pos (by linarith) (by linarith)
    have hlt := hf'_anti_left ⟨hx₁.1, lt_trans hx₁.2 hpc⟩ ⟨lt_trans hp.1 hx₂.1, hx₂.2⟩
      (lt_trans hx₁.2 hx₂.1)
    linarith

/-- **Lemma 5, Part 1a:** `4 p (1 - p) < h₂(p)` for all `p ∈ (0, 1/2)`. -/
theorem four_mul_lt_binaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    4 * p * (1 - p) < InfoTheory.binaryEntropy p := by
  let f : ℝ → ℝ := fun x => InfoTheory.binaryEntropy x - 4 * x * (1 - x)
  let f' : ℝ → ℝ := fun x => Real.log ((1 - x) / x) / Real.log 2 - 4 * (1 - 2 * x)
  let f'' : ℝ → ℝ := fun x => -1 / (x * (1 - x) * Real.log 2) + 8
  have hdisc : 0 < 1 - 1 / (2 * Real.log 2) := by
    have : 1 / (2 * Real.log 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [half_lt_log_two]
    linarith
  set s := Real.sqrt (1 - 1 / (2 * Real.log 2))
  have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs1 : s < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have : 0 < 1 / (2 * Real.log 2) := by positivity
    linarith
  set c := (1 - s) / 2
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 / 2 := by dsimp [c]; linarith
  have hc_prod : c * (1 - c) = 1 / (8 * Real.log 2) := by
    have hsq : s ^ 2 = 1 - 1 / (2 * Real.log 2) := Real.sq_sqrt hdisc.le
    have : c * (1 - c) = (1 - s ^ 2) / 4 := by dsimp [c]; ring
    rw [this, hsq]
    field_simp [log_two_pos.ne']
    ring
  have hf_cont : ContinuousOn f (Icc 0 (1 / 2)) := by
    refine (binaryEntropy_continuousOn.mono (Icc_subset_Icc_right (by norm_num))).sub ?_
    exact (by fun_prop : Continuous (fun x : ℝ => 4 * x * (1 - x))).continuousOn
  have hf'd : ∀ x ∈ Ioo 0 1, HasDerivAt f' (f'' x) x := by
    intro x hx
    have hd1 := hasDerivAt_binaryEntropy_deriv hx.1 hx.2
    have hd2 : HasDerivAt (fun t : ℝ => 4 * (1 - 2 * t)) (-8) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul (2 : ℝ))).congr_deriv (by ring)
      exact (h1.const_mul (4 : ℝ)).congr_deriv (by ring)
    exact (hd1.fun_sub hd2).congr_deriv (by dsimp [f'']; ring)
  have hpos := pos_on_Ioo_of_second_deriv_sign_change f f' f'' c hc0 hc1
    hf_cont
    (by dsimp [f]; rw [binaryEntropy_zero]; simp)
    (by dsimp [f]; rw [InfoTheory.Known.binaryEntropy_half]; norm_num)
    (fun x hx => by
      have hd1 := hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])
      have hd2 : HasDerivAt (fun t : ℝ => 4 * t * (1 - t)) (4 * (1 - 2 * x)) x :=
        ((((hasDerivAt_id' x).const_mul (4 : ℝ)).fun_mul (hasDerivAt_one_sub x))).congr_deriv (by ring)
      exact hd1.fun_sub hd2)
    (by dsimp [f']; norm_num)
    (fun x hx => hf'd x ⟨hx.1, by linarith [hx.2]⟩)
    (fun x hx => by
      dsimp [f'']
      have hx1 : 0 < 1 - x := by linarith [hx.2, hc1]
      have hprod_lt : x * (1 - x) < c * (1 - c) := by
        have h1 : 0 < c - x := by linarith [hx.2]
        have h2 : 0 < 1 - c - x := by linarith [hx.2, hc1]
        nlinarith
      rw [hc_prod] at hprod_lt
      have hden : 0 < x * (1 - x) * Real.log 2 := mul_pos (mul_pos hx.1 hx1) log_two_pos
      have h8 : 8 * (x * (1 - x) * Real.log 2) < 1 := by
        have := (lt_div_iff₀ (show 0 < 8 * Real.log 2 by positivity)).mp hprod_lt
        linarith
      have hdiv : 8 < 1 / (x * (1 - x) * Real.log 2) := by
        rw [lt_div_iff₀ hden]; linarith
      linarith [show -1 / (x * (1 - x) * Real.log 2) = -(1 / (x * (1 - x) * Real.log 2)) by ring])
    (fun x hx => by
      dsimp [f'']
      have hx0 : 0 < x := lt_trans hc0 hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hprod_gt : c * (1 - c) < x * (1 - x) := by
        have h1 : 0 < x - c := by linarith [hx.1]
        have h2 : 0 < 1 - x - c := by linarith [hx.2, hc1]
        nlinarith
      rw [hc_prod] at hprod_gt
      have hden : 0 < x * (1 - x) * Real.log 2 := mul_pos (mul_pos hx0 hx1) log_two_pos
      have h8 : 1 < 8 * (x * (1 - x) * Real.log 2) := by
        have := (div_lt_iff₀ (show 0 < 8 * Real.log 2 by positivity)).mp hprod_gt
        linarith
      have hdiv : 1 / (x * (1 - x) * Real.log 2) < 8 := by
        rw [div_lt_iff₀ hden]; linarith
      linarith [show -1 / (x * (1 - x) * Real.log 2) = -(1 / (x * (1 - x) * Real.log 2)) by ring])
    (fun x hx => (hf'd x ⟨lt_of_lt_of_le hc0 hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
  have hp_pos := hpos p ⟨hp0, hp1⟩
  dsimp [f] at hp_pos
  linarith

/-- **Lemma 5, Part 1b:** `h₂(p) < 2 √(p (1 - p))` for all `p ∈ (0, 1/2)`. -/
theorem binaryEntropy_lt_two_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    InfoTheory.binaryEntropy p < 2 * Real.sqrt (p * (1 - p)) := by
  let f : ℝ → ℝ := fun x => 2 * Real.sqrt (x * (1 - x)) - InfoTheory.binaryEntropy x
  let f' : ℝ → ℝ := fun x => (1 - 2 * x) / Real.sqrt (x * (1 - x)) - Real.log ((1 - x) / x) / Real.log 2
  let f'' : ℝ → ℝ := fun x => (1 / Real.log 2 - 1 / (2 * Real.sqrt (x * (1 - x)))) / (x * (1 - x))
  have hdisc : 0 < 1 - (Real.log 2) ^ 2 := by
    have := log_two_lt_one
    have := log_two_pos
    nlinarith
  set s := Real.sqrt (1 - (Real.log 2) ^ 2)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs1 : s < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have := log_two_pos
    nlinarith
  set c := (1 - s) / 2
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 / 2 := by dsimp [c]; linarith
  have hc_prod : c * (1 - c) = (Real.log 2) ^ 2 / 4 := by
    have hsq : s ^ 2 = 1 - (Real.log 2) ^ 2 := Real.sq_sqrt hdisc.le
    have : c * (1 - c) = (1 - s ^ 2) / 4 := by dsimp [c]; ring
    rw [this, hsq]; ring
  have hc_sqrt : 2 * Real.sqrt (c * (1 - c)) = Real.log 2 := by
    rw [hc_prod, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq log_two_pos.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hf_cont : ContinuousOn f (Icc 0 (1 / 2)) := by
    refine ContinuousOn.sub ?_ (binaryEntropy_continuousOn.mono (Icc_subset_Icc_right (by norm_num)))
    exact (by fun_prop : Continuous (fun x : ℝ => 2 * Real.sqrt (x * (1 - x)))).continuousOn
  have hf'd : ∀ x ∈ Ioo 0 1, HasDerivAt f' (f'' x) x := by
    intro x hx
    have hprod : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
    have hsq_pos : 0 < Real.sqrt (x * (1 - x)) := Real.sqrt_pos.mpr hprod
    have hd_poly : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x :=
      ((hasDerivAt_id' x).fun_mul (hasDerivAt_one_sub x)).congr_deriv (by ring)
    have hd_num : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul (2 : ℝ))).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ => Real.sqrt (t * (1 - t)))
        ((1 - 2 * x) / (2 * Real.sqrt (x * (1 - x)))) x :=
      ((Real.hasDerivAt_sqrt hprod.ne').comp x hd_poly).congr_deriv (by ring)
    refine ((hd_num.fun_div hd_den hsq_pos.ne').fun_sub
      (hasDerivAt_binaryEntropy_deriv hx.1 hx.2)).congr_deriv ?_
    dsimp [f'']
    set r := Real.sqrt (x * (1 - x))
    have hr2 : x * (1 - x) = r ^ 2 := (Real.sq_sqrt hprod.le).symm
    have hmul : x * (1 - x) * Real.log 2 = r ^ 2 * Real.log 2 := by rw [hr2]
    rw [hmul, hr2]
    field_simp [hsq_pos.ne', log_two_pos.ne']
    rw [← hr2]
    ring
  have hpos := pos_on_Ioo_of_second_deriv_sign_change f f' f'' c hc0 hc1
    hf_cont
    (by dsimp [f]; rw [binaryEntropy_zero]; simp)
    (by
      dsimp [f]
      rw [InfoTheory.Known.binaryEntropy_half]
      have : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
      norm_num)
    (fun x hx => by
      have hprod : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
      have hd_poly : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x :=
        ((hasDerivAt_id' x).fun_mul (hasDerivAt_one_sub x)).congr_deriv (by ring)
      have hd_sqrt : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (t * (1 - t)))
          ((1 - 2 * x) / Real.sqrt (x * (1 - x))) x := by
        refine (((Real.hasDerivAt_sqrt hprod.ne').comp x hd_poly).const_mul (2 : ℝ)).congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr hprod).ne']
      exact hd_sqrt.fun_sub (hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])))
    (by dsimp [f']; norm_num)
    (fun x hx => hf'd x ⟨hx.1, by linarith [hx.2]⟩)
    (fun x hx => by
      dsimp [f'']
      have hx1 : 0 < 1 - x := by linarith [hx.2, hc1]
      have hprod : 0 < x * (1 - x) := mul_pos hx.1 hx1
      have hprod_lt : x * (1 - x) < c * (1 - c) := by
        have h1 : 0 < c - x := by linarith [hx.2]
        have h2 : 0 < 1 - c - x := by linarith [hx.2, hc1]
        nlinarith
      have hsq_lt : 2 * Real.sqrt (x * (1 - x)) < Real.log 2 := by
        rw [← hc_sqrt]
        exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hprod.le hprod_lt) (by norm_num)
      apply div_neg_of_neg_of_pos _ hprod
      have h2sq : 0 < 2 * Real.sqrt (x * (1 - x)) := mul_pos (by norm_num) (Real.sqrt_pos.mpr hprod)
      rw [sub_neg, div_lt_div_iff₀ log_two_pos h2sq]
      linarith)
    (fun x hx => by
      dsimp [f'']
      have hx0 : 0 < x := lt_trans hc0 hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hprod : 0 < x * (1 - x) := mul_pos hx0 hx1
      have hprod_gt : c * (1 - c) < x * (1 - x) := by
        have h1 : 0 < x - c := by linarith [hx.1]
        have h2 : 0 < 1 - x - c := by linarith [hx.2, hc1]
        nlinarith
      have hsq_gt : Real.log 2 < 2 * Real.sqrt (x * (1 - x)) := by
        rw [← hc_sqrt]
        exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (mul_pos hc0 (by linarith)).le hprod_gt) (by norm_num)
      apply div_pos _ hprod
      have h2sq : 0 < 2 * Real.sqrt (x * (1 - x)) := mul_pos (by norm_num) (Real.sqrt_pos.mpr hprod)
      rw [sub_pos, div_lt_div_iff₀ h2sq log_two_pos]
      linarith)
    (fun x hx => (hf'd x ⟨lt_of_lt_of_le hc0 hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
  have hp_pos := hpos p ⟨hp0, hp1⟩
  dsimp [f] at hp_pos
  linarith

/-- **Lemma 5, Part 1c:** `1 - h₂(δ) < (1 - 2δ)² < (1 - 2δ)/(1 - δ) < 1 - δ` for `δ ∈ (0, 1/2)`. -/
theorem one_sub_binaryEntropy_lt_chain {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    1 - InfoTheory.binaryEntropy δ < (1 - 2 * δ) ^ 2 ∧
      (1 - 2 * δ) ^ 2 < (1 - 2 * δ) / (1 - δ) ∧
      (1 - 2 * δ) / (1 - δ) < 1 - δ := by
  have h1m : 0 < 1 - δ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := four_mul_lt_binaryEntropy h0 h1
    nlinarith
  · rw [lt_div_iff₀ h1m]
    nlinarith
  · rw [div_lt_iff₀ h1m]
    nlinarith

/-- Concavity lower bound: `1 - |1 - 2u| ≤ h₂(u)` for `u ∈ [0, 1]`. -/
theorem one_sub_abs_le_binaryEntropy {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - |1 - 2 * u| ≤ InfoTheory.binaryEntropy u := by
  have hhalf : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 → 2 * v ≤ InfoTheory.binaryEntropy v := by
    intro v hv0 hv1
    rcases eq_or_lt_of_le hv0 with rfl | hv0'
    · rw [binaryEntropy_zero]; norm_num
    rcases eq_or_lt_of_le hv1 with rfl | hv1'
    · rw [InfoTheory.Known.binaryEntropy_half]; norm_num
    have h4 := four_mul_lt_binaryEntropy hv0' hv1'
    nlinarith
  by_cases hu : u ≤ 1 / 2
  · rw [abs_of_nonneg (by linarith)]
    have := hhalf u hu0 hu
    linarith
  · push Not at hu
    rw [abs_of_neg (by linarith), InfoTheory.Known.binaryEntropy_symm]
    have := hhalf (1 - u) (by linarith) (by linarith)
    linarith

lemma bernoulliKL_nonneg {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ bernoulliKL s t := by
  unfold bernoulliKL
  have h1 : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
  have h2 : Real.log ((1 - t) / (1 - s)) ≤ (1 - t) / (1 - s) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hlog1 : Real.log (s / t) = -Real.log (t / s) := by rw [← Real.log_inv, inv_div]
  have hlog2 : Real.log ((1 - s) / (1 - t)) = -Real.log ((1 - t) / (1 - s)) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog1, hlog2]
  have h1' : s * (1 - t / s) ≤ s * (-Real.log (t / s)) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have h2' : (1 - s) * (1 - (1 - t) / (1 - s)) ≤ (1 - s) * (-Real.log ((1 - t) / (1 - s))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsum : s * (1 - t / s) + (1 - s) * (1 - (1 - t) / (1 - s)) = 0 := by
    field_simp [hs0.ne', (show 1 - s ≠ 0 by linarith)]; ring
  linarith

lemma bernoulliKL_self {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : bernoulliKL s s = 0 := by
  unfold bernoulliKL
  rw [div_self hs0.ne', div_self (by linarith : 1 - s ≠ 0)]
  simp

lemma bhattExp_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) : 0 ≤ bhattExp p := by
  unfold bhattExp
  rw [neg_nonneg]
  have hprod : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  apply Real.log_nonpos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hprod)).le
  have : p * (1 - p) ≤ (1 / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt (p * (1 - p)) ≤ 1 / 2 := by
    calc Real.sqrt (p * (1 - p)) ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt this
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  linarith

lemma bhattExp_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < bhattExp p := by
  unfold bhattExp
  rw [neg_pos]
  have hprod : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  apply Real.log_neg (mul_pos (by norm_num) (Real.sqrt_pos.mpr hprod))
  have : p * (1 - p) < (1 / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt (p * (1 - p)) < 1 / 2 := by
    calc Real.sqrt (p * (1 - p)) < Real.sqrt ((1 / 2) ^ 2) :=
          Real.sqrt_lt_sqrt hprod.le this
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  linarith

lemma bhattExp_strictAntiOn : StrictAntiOn bhattExp (Ioc 0 (1 / 2)) := by
  intro x hx y hy hxy
  unfold bhattExp
  rw [neg_lt_neg_iff]
  have hxprod : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  apply Real.log_lt_log (mul_pos (by norm_num) (Real.sqrt_pos.mpr hxprod))
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.sqrt_lt_sqrt hxprod.le
  have : 0 < 1 - x - y := by linarith [hx.2, hy.2, hxy]
  nlinarith

lemma binaryEntropy_h2Inv {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    InfoTheory.binaryEntropy (h2Inv y) = y ∧ 0 ≤ h2Inv y ∧ h2Inv y ≤ 1 / 2 := by
  have hmem : y ∈ InfoTheory.binaryEntropy '' Icc 0 (1 / 2) := by
    have hivt := intermediate_value_Icc (a := (0 : ℝ)) (b := 1 / 2) (by norm_num)
      (binaryEntropy_continuousOn.mono (Icc_subset_Icc_right (by norm_num)))
    rw [binaryEntropy_zero, InfoTheory.Known.binaryEntropy_half] at hivt
    exact hivt ⟨hy0, hy1⟩
  obtain ⟨p₀, hp₀, hfp₀⟩ := hmem
  have hset : {p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ InfoTheory.binaryEntropy p ≤ y} = Icc 0 p₀ := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hp0, hp1, hle⟩
      refine ⟨hp0, ?_⟩
      by_contra hgt
      push Not at hgt
      have := binaryEntropy_strictMonoOn hp₀ ⟨hp0, hp1⟩ hgt
      linarith
    · rintro ⟨hp0, hle⟩
      refine ⟨hp0, le_trans hle hp₀.2, ?_⟩
      rw [← hfp₀]
      exact binaryEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hle hp₀.2⟩ hp₀ hle
  have heq : h2Inv y = p₀ := by
    unfold h2Inv
    rw [hset, csSup_Icc hp₀.1]
  rw [heq]
  exact ⟨hfp₀, hp₀.1, hp₀.2⟩

lemma h2Inv_pos_and_lt_half {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < h2Inv y ∧ h2Inv y < 1 / 2 := by
  obtain ⟨heq, hge, hle⟩ := binaryEntropy_h2Inv hy0.le hy1.le
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hge with h | h
    · rw [← h, binaryEntropy_zero] at heq
      linarith
    · exact h
  · rcases eq_or_lt_of_le hle with h | h
    · rw [h, InfoTheory.Known.binaryEntropy_half] at heq
      linarith
    · exact h

private lemma bernoulliKL_antitoneOn_left {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    AntitoneOn (fun x => bernoulliKL θ x) (Ioc 0 θ) := by
  have hd : ∀ x ∈ Ioo 0 1, HasDerivAt (fun t => bernoulliKL θ t) ((x - θ) / (x * (1 - x))) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hcongr : ∀ᶠ t in nhds x,
        bernoulliKL θ t = θ * (Real.log θ - Real.log t) + (1 - θ) * (Real.log (1 - θ) - Real.log (1 - t)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      unfold bernoulliKL
      rw [Real.log_div hθ0.ne' ht.1.ne', Real.log_div (by linarith) (by linarith [ht.2])]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
    have hd1 := ((hasDerivAt_const x (Real.log θ)).fun_sub (Real.hasDerivAt_log hx.1.ne')).const_mul θ
    have hd2 := ((hasDerivAt_const x (Real.log (1 - θ))).fun_sub
      ((Real.hasDerivAt_log hx1.ne').comp x (hasDerivAt_one_sub x))).const_mul (1 - θ)
    refine (hd1.fun_add hd2).congr_deriv ?_
    field_simp [hx.1.ne', hx1.ne']
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 θ) ?_ ?_ ?_
  · intro x hx
    exact (hd x ⟨hx.1, lt_of_le_of_lt hx.2 hθ1⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hd x ⟨hx.1, lt_trans hx.2 hθ1⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hd x ⟨hx.1, lt_trans hx.2 hθ1⟩).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (mul_pos hx.1 (by linarith [hx.2])).le

private lemma varSup_bddAbove {R θ : ℝ} (hR : 0 < R) (hRθ : R < θ) (hθ : θ < 1) :
    BddAbove {v : ℝ | ∃ t p : ℝ, 0 < t ∧ t < 1 ∧ 0 < p ∧ p ≤ 1 / 2 ∧
      t * InfoTheory.binaryEntropy p < R ∧ v = (varDenom θ t p)⁻¹} := by
  have hθ0 : 0 < θ := lt_trans hR hRθ
  set t_mid := (R + θ) / 2
  have htm0 : 0 < t_mid := by dsimp [t_mid]; linarith
  have htm_lt : t_mid < θ := by dsimp [t_mid]; linarith
  have hR_lt_tm : R < t_mid := by dsimp [t_mid]; linarith
  have hRt_lt : R / t_mid < 1 := (div_lt_one htm0).mpr hR_lt_tm
  set p_hi := h2Inv (R / t_mid)
  have ⟨hp_hi_eq, _, _⟩ := binaryEntropy_h2Inv (div_pos hR htm0).le hRt_lt.le
  have ⟨hp_hi_pos, hp_hi_lt⟩ := h2Inv_pos_and_lt_half (div_pos hR htm0) hRt_lt
  have hD_mid_pos : 0 < bernoulliKL θ t_mid := by
    unfold bernoulliKL
    have hx1 : t_mid / θ ≠ 1 := ((div_lt_one hθ0).mpr htm_lt).ne
    have h1 : Real.log (t_mid / θ) < t_mid / θ - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos htm0 hθ0) hx1
    have h2 : Real.log ((1 - t_mid) / (1 - θ)) ≤ (1 - t_mid) / (1 - θ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have hlog1 : Real.log (θ / t_mid) = -Real.log (t_mid / θ) := by rw [← Real.log_inv, inv_div]
    have hlog2 : Real.log ((1 - θ) / (1 - t_mid)) = -Real.log ((1 - t_mid) / (1 - θ)) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog1, hlog2]
    have h1' : θ * (1 - t_mid / θ) < θ * (-Real.log (t_mid / θ)) :=
      mul_lt_mul_of_pos_left (by linarith) hθ0
    have h2' : (1 - θ) * (1 - (1 - t_mid) / (1 - θ)) ≤
        (1 - θ) * (-Real.log ((1 - t_mid) / (1 - θ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hsum : θ * (1 - t_mid / θ) + (1 - θ) * (1 - (1 - t_mid) / (1 - θ)) = 0 := by
      field_simp [hθ0.ne', (show 1 - θ ≠ 0 by linarith)]; ring
    linarith
  have hG_hi_pos : 0 < (θ / 2) * bhattExp p_hi :=
    mul_pos (half_pos hθ0) (bhattExp_pos hp_hi_pos hp_hi_lt)
  set m_lb := min (bernoulliKL θ t_mid) ((θ / 2) * bhattExp p_hi)
  have hm_lb_pos : 0 < m_lb := lt_min hD_mid_pos hG_hi_pos
  refine ⟨m_lb⁻¹, ?_⟩
  rintro v ⟨t, p, ht0, ht1, hp0, hp1, hth, rfl⟩
  have hge : m_lb ≤ varDenom θ t p := by
    by_cases htle : t ≤ t_mid
    · have hanti : bernoulliKL θ t_mid ≤ bernoulliKL θ t :=
        bernoulliKL_antitoneOn_left hθ0 hθ ⟨ht0, le_trans htle htm_lt.le⟩ ⟨htm0, htm_lt.le⟩ htle
      have hG0 := bhattExp_nonneg hp0 hp1
      unfold varDenom
      exact le_trans (min_le_left _ _) (by linarith [mul_nonneg (half_pos hθ0).le hG0])
    · push Not at htle
      have hhp : InfoTheory.binaryEntropy p < InfoTheory.binaryEntropy p_hi := by
        rw [hp_hi_eq]
        have : InfoTheory.binaryEntropy p < R / t := (lt_div_iff₀ ht0).mpr (by linarith)
        exact lt_trans this (div_lt_div_of_pos_left hR htm0 htle)
      have hple : p ≤ p_hi := by
        by_contra hgt
        push Not at hgt
        have := binaryEntropy_strictMonoOn ⟨hp_hi_pos.le, hp_hi_lt.le⟩ ⟨hp0.le, hp1⟩ hgt
        linarith
      have hGle : bhattExp p_hi ≤ bhattExp p :=
        bhattExp_strictAntiOn.antitoneOn ⟨hp0, hp1⟩ ⟨hp_hi_pos, hp_hi_lt.le⟩ hple
      have hD0 := bernoulliKL_nonneg hθ0 hθ ht0 ht1
      unfold varDenom
      exact le_trans (min_le_right _ _) (by linarith [mul_le_mul_of_nonneg_left hGle (half_pos hθ0).le])
  exact (inv_le_inv₀ (lt_of_lt_of_le hm_lb_pos hge) hm_lb_pos).mpr hge

/-- **Lemma 5, Part 2:** For `0 < R < θ < 1`, the variational supremum strictly exceeds its
`t = θ` specialization `2 / (θ Γ(h₂⁻¹(R/θ)))`, which strictly exceeds `2 / (θ ln(θ/R))`,
which strictly exceeds `2 / (θ ln(1/R))`. -/
theorem variational_strict_improvement {R θ : ℝ} (hR : 0 < R) (hRθ : R < θ) (hθ : θ < 1) :
    let p₀ := h2Inv (R / θ)
    2 / (θ * Real.log (1 / R)) < 2 / (θ * Real.log (θ / R)) ∧
      2 / (θ * Real.log (θ / R)) < 2 / (θ * bhattExp p₀) ∧
      2 / (θ * bhattExp p₀) < varSup R θ := by
  have hθ0 : 0 < θ := lt_trans hR hRθ
  have hRθ0 : 0 < R / θ := div_pos hR hθ0
  have hRθ1 : R / θ < 1 := (div_lt_one hθ0).mpr hRθ
  set p₀ := h2Inv (R / θ)
  have ⟨hp₀_eq, _, _⟩ := binaryEntropy_h2Inv hRθ0.le hRθ1.le
  have ⟨hp₀_pos, hp₀_lt⟩ := h2Inv_pos_and_lt_half hRθ0 hRθ1
  have hγ_pos : 0 < bhattExp p₀ := bhattExp_pos hp₀_pos hp₀_lt
  have hγ_lt : bhattExp p₀ < Real.log (θ / R) := by
    have hlt := binaryEntropy_lt_two_sqrt hp₀_pos hp₀_lt
    rw [hp₀_eq] at hlt
    unfold bhattExp
    rw [neg_lt, ← Real.log_inv, inv_div]
    exact Real.log_lt_log hRθ0 hlt
  have hlog_pos : 0 < Real.log (θ / R) := lt_trans hγ_pos hγ_lt
  have hlog1R_gt : Real.log (θ / R) < Real.log (1 / R) :=
    Real.log_lt_log (div_pos hθ0 hR) (div_lt_div_of_pos_right hθ hR)
  refine ⟨?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_left (by norm_num) (mul_pos hθ0 hlog_pos)
      (mul_lt_mul_of_pos_left hlog1R_gt hθ0)
  · exact div_lt_div_of_pos_left (by norm_num) (mul_pos hθ0 hγ_pos)
      (mul_lt_mul_of_pos_left hγ_lt hθ0)
  · set h'₀ := Real.log ((1 - p₀) / p₀) / Real.log 2
    have hfp₀_deriv : 0 < h'₀ := by
      apply div_pos _ log_two_pos
      apply Real.log_pos
      rw [one_lt_div hp₀_pos]; linarith
    set c₁ := (R / θ) / (2 * θ * h'₀)
    have hc₁_pos : 0 < c₁ := by positivity
    let pfun : ℝ → ℝ := fun t => p₀ + c₁ * (θ - t)
    have hpfun_val : pfun θ = p₀ := by simp [pfun]
    have hpfun_deriv : HasDerivAt pfun (-c₁) θ := by
      have h1 : HasDerivAt (fun t : ℝ => θ - t) (-1) θ := by
        simpa using (hasDerivAt_const θ θ).fun_sub (hasDerivAt_id θ)
      have h2 := (hasDerivAt_const θ p₀).fun_add (h1.const_mul c₁)
      convert h2 using 1; ring
    have hψ1_deriv : HasDerivAt (fun t => t * InfoTheory.binaryEntropy (pfun t))
        (R / (2 * θ)) θ := by
      have hcomp : HasDerivAt (fun t => InfoTheory.binaryEntropy (pfun t)) (h'₀ * (-c₁)) θ := by
        have hd : HasDerivAt InfoTheory.binaryEntropy h'₀ (pfun θ) := by
          rw [hpfun_val]; exact hasDerivAt_binaryEntropy hp₀_pos (by linarith)
        exact hd.comp θ hpfun_deriv
      refine ((hasDerivAt_id' θ).fun_mul hcomp).congr_deriv ?_
      rw [hpfun_val]
      have hp0_val : InfoTheory.binaryEntropy p₀ = R / θ := hp₀_eq
      rw [hp0_val]
      dsimp [c₁]
      field_simp [hθ0.ne', hfp₀_deriv.ne']
      ring
    have hD_deriv : HasDerivAt (fun t => bernoulliKL θ t) 0 θ := by
      have hcongr : ∀ᶠ t in nhds θ,
          bernoulliKL θ t = θ * (Real.log θ - Real.log t) + (1 - θ) * (Real.log (1 - θ) - Real.log (1 - t)) := by
        filter_upwards [Ioo_mem_nhds hθ0 hθ] with t ht
        unfold bernoulliKL
        rw [Real.log_div hθ0.ne' ht.1.ne', Real.log_div (by linarith) (by linarith [ht.2])]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
      have hd1 := ((hasDerivAt_const θ (Real.log θ)).fun_sub (Real.hasDerivAt_log hθ0.ne')).const_mul θ
      have h1θ : 1 - θ ≠ 0 := by linarith
      have hd2 := ((hasDerivAt_const θ (Real.log (1 - θ))).fun_sub
        ((Real.hasDerivAt_log h1θ).comp θ (hasDerivAt_one_sub θ))).const_mul (1 - θ)
      refine (hd1.fun_add hd2).congr_deriv ?_
      field_simp [hθ0.ne', h1θ]
      ring
    have hΓ_deriv : HasDerivAt bhattExp (-(1 - 2 * p₀) / (2 * p₀ * (1 - p₀))) p₀ := by
      have hprod : 0 < p₀ * (1 - p₀) := mul_pos hp₀_pos (by linarith)
      have h2sq : 0 < 2 * Real.sqrt (p₀ * (1 - p₀)) := mul_pos (by norm_num) (Real.sqrt_pos.mpr hprod)
      have hd_poly : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * p₀) p₀ :=
        ((hasDerivAt_id' p₀).fun_mul (hasDerivAt_one_sub p₀)).congr_deriv (by ring)
      have hd_2sq : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (t * (1 - t)))
          ((1 - 2 * p₀) / Real.sqrt (p₀ * (1 - p₀))) p₀ := by
        refine (((Real.hasDerivAt_sqrt hprod.ne').comp p₀ hd_poly).const_mul (2 : ℝ)).congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr hprod).ne']
      have hd_log := ((Real.hasDerivAt_log h2sq.ne').comp p₀ hd_2sq).fun_neg
      refine hd_log.congr_deriv ?_
      set r := Real.sqrt (p₀ * (1 - p₀))
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hprod
      have hr2 : 2 * p₀ * (1 - p₀) = 2 * r ^ 2 := by
        rw [mul_assoc, Real.sq_sqrt hprod.le]
      rw [hr2]
      field_simp [hr_pos.ne']
    set g' := (θ / 2) * ((1 - 2 * p₀) / (2 * p₀ * (1 - p₀))) * c₁
    have hg'_pos : 0 < g' := by
      have : 0 < 1 - 2 * p₀ := by linarith
      have : 0 < 1 - p₀ := by linarith
      positivity
    have hψ2_deriv : HasDerivAt (fun t => varDenom θ t (pfun t)) g' θ := by
      have hcomp : HasDerivAt (fun t => bhattExp (pfun t))
          ((-(1 - 2 * p₀) / (2 * p₀ * (1 - p₀))) * (-c₁)) θ := by
        have hd : HasDerivAt bhattExp (-(1 - 2 * p₀) / (2 * p₀ * (1 - p₀))) (pfun θ) := by
          rw [hpfun_val]; exact hΓ_deriv
        exact hd.comp θ hpfun_deriv
      unfold varDenom
      exact (hD_deriv.fun_add (hcomp.const_mul (θ / 2))).congr_deriv (by dsimp [g']; ring)
    have hev1 : ∀ᶠ b in nhdsWithin (0 : ℝ) (Iio 0),
        (θ + b) * InfoTheory.binaryEntropy (pfun (θ + b)) < R := by
      have hev := (tendsto_order.mp hψ1_deriv.tendsto_slope_zero_left).1 0 (by positivity)
      filter_upwards [hev, self_mem_nhdsWithin] with b hb hblt
      simp only [smul_eq_mul, hpfun_val] at hb
      have hp0_val : InfoTheory.binaryEntropy p₀ = R / θ := hp₀_eq
      rw [hp0_val, mul_div_cancel₀ R hθ0.ne'] at hb
      have hneg : b⁻¹ < 0 := inv_lt_zero.mpr hblt
      nlinarith
    have hev2 : ∀ᶠ b in nhdsWithin (0 : ℝ) (Iio 0),
        varDenom θ (θ + b) (pfun (θ + b)) < (θ / 2) * bhattExp p₀ := by
      have hev := (tendsto_order.mp hψ2_deriv.tendsto_slope_zero_left).1 0 hg'_pos
      filter_upwards [hev, self_mem_nhdsWithin] with b hb hblt
      have hval : varDenom θ θ (pfun θ) = (θ / 2) * bhattExp p₀ := by
        unfold varDenom
        rw [bernoulliKL_self hθ0 hθ, zero_add, hpfun_val]
      simp only [smul_eq_mul, hval] at hb
      have hneg : b⁻¹ < 0 := inv_lt_zero.mpr hblt
      nlinarith
    have hev_dom : ∀ᶠ b in nhdsWithin (0 : ℝ) (Iio 0),
        0 < θ + b ∧ θ + b < 1 ∧ 0 < pfun (θ + b) ∧ pfun (θ + b) < 1 / 2 := by
      have hcont_add : ContinuousAt (fun b : ℝ => θ + b) 0 := continuousAt_const.add continuousAt_id
      have h1 : ∀ᶠ b in nhds (0 : ℝ), 0 < θ + b ∧ θ + b < 1 :=
        hcont_add.eventually (Ioo_mem_nhds (by simpa using hθ0) (by simpa using hθ))
      have hcont_pfun : ContinuousAt (fun b : ℝ => pfun (θ + b)) 0 := by
        have : (fun b : ℝ => pfun (θ + b)) = fun b => p₀ + c₁ * (-b) := by
          funext b; dsimp [pfun]; ring
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul continuousAt_id.neg)
      have h2 : ∀ᶠ b in nhds (0 : ℝ), 0 < pfun (θ + b) ∧ pfun (θ + b) < 1 / 2 :=
        hcont_pfun.eventually
          (Ioo_mem_nhds (by simpa [hpfun_val] using hp₀_pos) (by simpa [hpfun_val] using hp₀_lt))
      filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with b hb
      exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2⟩
    have hne : (nhdsWithin (0 : ℝ) (Iio 0)).NeBot := nhdsLT_neBot 0
    obtain ⟨b₀, hb1, hb2, hb3⟩ := (hev1.and (hev2.and hev_dom)).exists
    set t₀ := θ + b₀
    have hdenom_pos : 0 < varDenom θ t₀ (pfun t₀) := by
      unfold varDenom
      have hD := bernoulliKL_nonneg hθ0 hθ hb3.1 hb3.2.1
      have hG := bhattExp_pos hb3.2.2.1 hb3.2.2.2
      linarith [mul_pos (half_pos hθ0) hG]
    have hmem : (varDenom θ t₀ (pfun t₀))⁻¹ ∈ {v : ℝ | ∃ t p : ℝ, 0 < t ∧ t < 1 ∧ 0 < p ∧ p ≤ 1 / 2 ∧
        t * InfoTheory.binaryEntropy p < R ∧ v = (varDenom θ t p)⁻¹} :=
      ⟨t₀, pfun t₀, hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2.le, hb1, rfl⟩
    have hle_sup := le_csSup (varSup_bddAbove hR hRθ hθ) hmem
    have hlt_inv : 2 / (θ * bhattExp p₀) < (varDenom θ t₀ (pfun t₀))⁻¹ := by
      have heq : 2 / (θ * bhattExp p₀) = ((θ / 2) * bhattExp p₀)⁻¹ := by
        field_simp [hθ0.ne', hγ_pos.ne']
      rw [heq]
      exact (inv_lt_inv₀ (mul_pos (half_pos hθ0) hγ_pos) hdenom_pos).mpr hb2
    exact lt_of_lt_of_le hlt_inv hle_sup

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
