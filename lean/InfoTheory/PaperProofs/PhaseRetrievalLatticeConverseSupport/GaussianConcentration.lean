import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexConverse
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealConverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Lemma 2 (`lem:chi-op`): Chi-square Cramér tails, standard real/complex Gaussian vector
    and matrix measures, orthogonal/unitary invariance, and Gamma-convolution / Beta-ratio laws. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Lemma 2(a): Chi-square Cramér upper, lower, and two-sided tails -/

/-- Exact MGF of `gammaMeasure a r` at `λ < r`: `∫ exp(λ x) d(gammaMeasure a r) = (1 - λ / r)^{-a}`. -/
theorem lintegral_exp_mul_gammaMeasure {a r lam : ℝ} (ha : 0 < a) (hr : 0 < r) (hlam : lam < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂(gammaMeasure a r) =
      ENNReal.ofReal ((1 - lam / r) ^ (-a)) := by
  have hr' : 0 < r - lam := sub_pos.mpr hlam
  have hmeas_g : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_g (by fun_prop)]
  simp only [Pi.mul_apply]
  have hrate : r / (r - lam) = (1 - lam / r)⁻¹ := by
    field_simp [hr.ne', hr'.ne']
  have h1m : 0 < 1 - lam / r := by rw [sub_pos, div_lt_one hr]; exact hlam
  have hconst : (r / (r - lam)) ^ a = (1 - lam / r) ^ (-a) := by
    rw [hrate, Real.inv_rpow h1m.le, ← Real.rpow_neg h1m.le]
  have hpt : ∀ x : ℝ, gammaPDF a r x * ENNReal.ofReal (Real.exp (lam * x)) =
      ENNReal.ofReal ((1 - lam / r) ^ (-a)) * gammaPDF a (r - lam) x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg h1m.le _)]
      congr 1
      rw [← hconst, div_rpow hr.le hr'.le]
      have hexp : Real.exp (-(r * x)) * Real.exp (lam * x) = Real.exp (-((r - lam) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        r ^ a / Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * Real.exp (lam * x)
          = r ^ a / Gamma a * x ^ (a - 1) * (Real.exp (-(r * x)) * Real.exp (lam * x)) := by ring
        _ = r ^ a / Gamma a * x ^ (a - 1) * Real.exp (-((r - lam) * x)) := by rw [hexp]
        _ = r ^ a / (r - lam) ^ a * ((r - lam) ^ a / Gamma a * x ^ (a - 1) *
              Real.exp (-((r - lam) * x))) := by
              field_simp [(rpow_pos_of_pos hr' _).ne']
    · push Not at hx
      rw [gammaPDF_of_neg hx, gammaPDF_of_neg hx, zero_mul, mul_zero]
  simp_rw [hpt]
  have hmeas_g' : Measurable (gammaPDF a (r - lam)) :=
    (measurable_gammaPDFReal a (r - lam)).ennreal_ofReal
  rw [lintegral_const_mul _ hmeas_g', lintegral_gammaPDF_eq_one ha hr', mul_one]

/-- Lemma 2(a), upper tail: for `n ≥ 1` and `t > 0`,
    `Pr(χ²_n ≥ (1 + t) n) ≤ exp(-(n / 2) * (t - log (1 + t)))`. -/
theorem chiSq_upper_tail_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    gammaMeasure ((n : ℝ) / 2) (1 / 2) (Ici ((1 + t) * n)) ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * (t - Real.log (1 + t)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  let lam : ℝ := t / (2 * (1 + t))
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_lt : lam < 1 / 2 := by
    dsimp [lam]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmgf := lintegral_exp_mul_gammaMeasure ha hr hlam_lt
  have hmarkov : ENNReal.ofReal (Real.exp (lam * ((1 + t) * n))) *
      gammaMeasure ((n : ℝ) / 2) (1 / 2) (Ici ((1 + t) * n)) ≤
      ENNReal.ofReal ((1 - lam / (1 / 2)) ^ (-((n : ℝ) / 2))) := by
    rw [← hmgf]
    calc
      ENNReal.ofReal (Real.exp (lam * ((1 + t) * n))) *
          gammaMeasure ((n : ℝ) / 2) (1 / 2) (Ici ((1 + t) * n))
        = ∫⁻ _ in Ici ((1 + t) * n), ENNReal.ofReal (Real.exp (lam * ((1 + t) * n)))
            ∂(gammaMeasure ((n : ℝ) / 2) (1 / 2)) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Ici ((1 + t) * n), ENNReal.ofReal (Real.exp (lam * x))
            ∂(gammaMeasure ((n : ℝ) / 2) (1 / 2)) := by
          refine setLIntegral_mono' measurableSet_Ici fun x (hx : (1 + t) * n ≤ x) => ?_
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam_pos.le))
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x))
            ∂(gammaMeasure ((n : ℝ) / 2) (1 / 2)) := setLIntegral_le_lintegral _ _
  have hmul : ENNReal.ofReal (Real.exp (-(lam * ((1 + t) * n)))) *
      (ENNReal.ofReal (Real.exp (lam * ((1 + t) * n))) *
        gammaMeasure ((n : ℝ) / 2) (1 / 2) (Ici ((1 + t) * n))) ≤
      ENNReal.ofReal (Real.exp (-(lam * ((1 + t) * n)))) *
        ENNReal.ofReal ((1 - lam / (1 / 2)) ^ (-((n : ℝ) / 2))) := by gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hmul
  refine hmul.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  have h1 : lam * ((1 + t) * n) = (n : ℝ) / 2 * t := by
    dsimp [lam]; field_simp [(by linarith : (1 : ℝ) + t ≠ 0)]
  have h2 : 1 - lam / (1 / 2) = (1 + t)⁻¹ := by
    dsimp [lam]; field_simp [(by linarith : (1 : ℝ) + t ≠ 0)]; ring
  rw [h1, h2, Real.inv_rpow (by linarith), Real.rpow_neg (by linarith), inv_inv,
    Real.rpow_def_of_pos (by linarith : 0 < 1 + t), ← Real.exp_add]
  congr 1; ring

/-- Lemma 2(a), lower tail: for `n ≥ 1` and `t ∈ (0, 1)`,
    `Pr(χ²_n ≤ (1 - t) n) ≤ exp(-(n / 2) * (-t - log (1 - t))) ≤ exp(-n t² / 4)`. -/
theorem chiSq_lower_tail_cramer {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    gammaMeasure ((n : ℝ) / 2) (1 / 2) (Iic ((1 - t) * n)) ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * (-t - Real.log (1 - t)))) ∧
    Real.exp (-((n : ℝ) / 2) * (-t - Real.log (1 - t))) ≤
      Real.exp (-((n : ℝ) * t ^ 2 / 4)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  let lam : ℝ := -t / (2 * (1 - t))
  have hlam_neg : lam < 0 := by
    dsimp [lam]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ht0) (by positivity)
  have hlam_lt : lam < 1 / 2 := hlam_neg.trans hr
  have hmgf := lintegral_exp_mul_gammaMeasure ha hr hlam_lt
  have hmarkov : ENNReal.ofReal (Real.exp (lam * ((1 - t) * n))) *
      gammaMeasure ((n : ℝ) / 2) (1 / 2) (Iic ((1 - t) * n)) ≤
      ENNReal.ofReal ((1 - lam / (1 / 2)) ^ (-((n : ℝ) / 2))) := by
    rw [← hmgf]
    calc
      ENNReal.ofReal (Real.exp (lam * ((1 - t) * n))) *
          gammaMeasure ((n : ℝ) / 2) (1 / 2) (Iic ((1 - t) * n))
        = ∫⁻ _ in Iic ((1 - t) * n), ENNReal.ofReal (Real.exp (lam * ((1 - t) * n)))
            ∂(gammaMeasure ((n : ℝ) / 2) (1 / 2)) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Iic ((1 - t) * n), ENNReal.ofReal (Real.exp (lam * x))
            ∂(gammaMeasure ((n : ℝ) / 2) (1 / 2)) := by
          refine setLIntegral_mono' measurableSet_Iic fun x (hx : x ≤ (1 - t) * n) => ?_
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx hlam_neg.le))
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x))
            ∂(gammaMeasure ((n : ℝ) / 2) (1 / 2)) := setLIntegral_le_lintegral _ _
  have hmul : ENNReal.ofReal (Real.exp (-(lam * ((1 - t) * n)))) *
      (ENNReal.ofReal (Real.exp (lam * ((1 - t) * n))) *
        gammaMeasure ((n : ℝ) / 2) (1 / 2) (Iic ((1 - t) * n))) ≤
      ENNReal.ofReal (Real.exp (-(lam * ((1 - t) * n)))) *
        ENNReal.ofReal ((1 - lam / (1 / 2)) ^ (-((n : ℝ) / 2))) := by gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hmul
  constructor
  · refine hmul.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    have h1 : lam * ((1 - t) * n) = -((n : ℝ) / 2 * t) := by
      dsimp [lam]; field_simp [h1mt.ne']
    have h2 : 1 - lam / (1 / 2) = (1 - t)⁻¹ := by
      dsimp [lam]; field_simp [h1mt.ne']; ring
    rw [h1, h2, Real.inv_rpow h1mt.le, Real.rpow_neg h1mt.le, inv_inv,
      Real.rpow_def_of_pos h1mt, ← Real.exp_add]
    congr 1; ring
  · -- Elementary calculus: -t - log (1 - t) ≥ t² / 2 on (0, 1)
    apply Real.exp_le_exp.mpr
    have hcalc : t ^ 2 / 2 ≤ -t - Real.log (1 - t) := by
      let f : ℝ → ℝ := fun s => -s - Real.log (1 - s) - s ^ 2 / 2
      have hf0 : f 0 = 0 := by simp [f]
      have hf_deriv : ∀ s ∈ Ico 0 t, HasDerivAt f (s ^ 2 / (1 - s)) s := by
        intro s hs
        have h1ms : 1 - s ≠ 0 := by linarith [hs.2]
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) s :=
          (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
        have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((0 - 1) / (1 - s)) s :=
          hsub.log h1ms
        have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 : ℕ) * s ^ (2 - 1) / 2) s :=
          (hasDerivAt_pow 2 s).div_const 2
        have hcomb : HasDerivAt f (-1 - (0 - 1) / (1 - s) - (2 : ℕ) * s ^ (2 - 1) / 2) s :=
          ((hasDerivAt_id s).neg.sub hlog).sub hsq
        convert hcomb using 1
        push_cast
        field_simp [h1ms]; ring
      have hf_mono : MonotoneOn f (Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · refine ContinuousOn.sub (ContinuousOn.sub continuousOn_neg ?_) (continuousOn_pow 2 |>.div_const 2)
          exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun s hs => by linarith [hs.2]
        · intro s hs
          rw [interior_Icc] at hs
          exact (hf_deriv s ⟨hs.1.le, hs.2⟩).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hf_deriv s ⟨hs.1.le, hs.2⟩).deriv]
          have h1ms : 0 < 1 - s := by linarith [hs.2]
          positivity
      have hge := hf_mono (left_mem_Icc.mpr ht0.le) (right_mem_Icc.mpr ht0.le) ht0.le
      rw [hf0] at hge
      dsimp [f] at hge
      linarith
    nlinarith

/-- Elementary inequality `t - log (1 + t) ≥ t² / 4` for `t ∈ [0, 1]`. -/
theorem sub_log_one_add_ge_sq_div_four {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 / 4 ≤ t - Real.log (1 + t) := by
  let f : ℝ → ℝ := fun s => s - Real.log (1 + s) - s ^ 2 / 4
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ s ∈ Ico 0 t, HasDerivAt f (s * (1 - s) / (2 * (1 + s))) s := by
    intro s hs
    have h1ps : 1 + s ≠ 0 := by linarith [hs.1]
    have hadd : HasDerivAt (fun u : ℝ => 1 + u) (0 + 1) s :=
      (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 + u)) ((0 + 1) / (1 + s)) s :=
      hadd.log h1ps
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 4) ((2 : ℕ) * s ^ (2 - 1) / 4) s :=
      (hasDerivAt_pow 2 s).div_const 4
    have hcomb : HasDerivAt f (1 - (0 + 1) / (1 + s) - (2 : ℕ) * s ^ (2 - 1) / 4) s :=
      ((hasDerivAt_id s).sub hlog).sub hsq
    convert hcomb using 1
    push_cast
    field_simp [h1ps]; ring
  have hf_mono : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · refine ContinuousOn.sub (ContinuousOn.sub continuousOn_id ?_) (continuousOn_pow 2 |>.div_const 4)
      exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun s hs => by linarith [hs.1]
    · intro s hs
      rw [interior_Icc] at hs
      exact (hf_deriv s ⟨hs.1.le, hs.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hf_deriv s ⟨hs.1.le, hs.2⟩).deriv]
      have hs0 : 0 ≤ s := hs.1.le
      have h1ps : 0 < 1 + s := by linarith [hs.1]
      have h1ms : 0 ≤ 1 - s := by linarith [hs.2]
      positivity
  have hge := hf_mono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  rw [hf0] at hge
  dsimp [f] at hge
  linarith

/-- Lemma 2(a), two-sided tail: for `n ≥ 1` and `ε ∈ (0, 1]`,
    `Pr(|χ²_n - n| > ε n) ≤ 2 exp(-n ε² / 8)`. -/
theorem chiSq_two_sided_tail_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    gammaMeasure ((n : ℝ) / 2) (1 / 2) {x : ℝ | ε * n < |x - n|} ≤
      ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * ε ^ 2 / 8))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsub : {x : ℝ | ε * n < |x - n|} ⊆ Ici ((1 + ε) * n) ∪ Iic ((1 - ε) * n) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, lt_abs] at hx
    rcases hx with h | h
    · left; simp only [Set.mem_Ici]; linarith
    · right; simp only [Set.mem_Iic]; linarith
  have hupper : gammaMeasure ((n : ℝ) / 2) (1 / 2) (Ici ((1 + ε) * n)) ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * ε ^ 2 / 8))) := by
    refine (chiSq_upper_tail_le hn hε0).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have h := sub_log_one_add_ge_sq_div_four hε0.le hε1
    nlinarith
  have hlower : gammaMeasure ((n : ℝ) / 2) (1 / 2) (Iic ((1 - ε) * n)) ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * ε ^ 2 / 8))) := by
    by_cases hε_lt : ε < 1
    · have h := chiSq_lower_tail_cramer hn hε0 hε_lt
      refine h.1.trans (ENNReal.ofReal_le_ofReal (h.2.trans (Real.exp_le_exp.mpr ?_)))
      nlinarith [sq_nonneg ε]
    · have hε_eq : ε = 1 := le_antisymm hε1 (le_of_not_gt hε_lt)
      rw [hε_eq, sub_self, zero_mul]
      have h0 : gammaMeasure ((n : ℝ) / 2) (1 / 2) (Iic 0) = 0 := by
        rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
          Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
          setLIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) => gammaPDF_of_neg hx,
          lintegral_zero]
      rw [h0]
      exact zero_le
  calc
    gammaMeasure ((n : ℝ) / 2) (1 / 2) {x : ℝ | ε * n < |x - n|}
      ≤ gammaMeasure ((n : ℝ) / 2) (1 / 2) (Ici ((1 + ε) * n) ∪ Iic ((1 - ε) * n)) :=
        measure_mono hsub
    _ ≤ gammaMeasure ((n : ℝ) / 2) (1 / 2) (Ici ((1 + ε) * n)) +
          gammaMeasure ((n : ℝ) / 2) (1 / 2) (Iic ((1 - ε) * n)) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * ε ^ 2 / 8))) +
          ENNReal.ofReal (Real.exp (-((n : ℝ) * ε ^ 2 / 8))) := add_le_add hupper hlower
    _ = ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * ε ^ 2 / 8))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-! ### Standard real and complex Gaussian vector and matrix probability measures -/

instance instMeasurableSpaceMatrix {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs (MeasurableSpace (m → n → α))

/-- Standard real Gaussian vector `N(0, I_n)` on `Fin n → ℝ`. -/
noncomputable def stdRealGaussianVec (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

instance isProbabilityMeasure_stdRealGaussianVec (n : ℕ) :
    IsProbabilityMeasure (stdRealGaussianVec n) := by
  unfold stdRealGaussianVec; infer_instance

/-- Standard real Gaussian matrix `A ∈ ℝ^{m × d}` with i.i.d. `N(0, 1)` entries. -/
noncomputable def stdRealGaussianMat (m d : ℕ) : Measure (Matrix (Fin m) (Fin d) ℝ) :=
  Measure.pi (fun _ : Fin m => stdRealGaussianVec d)

instance isProbabilityMeasure_stdRealGaussianMat (m d : ℕ) :
    IsProbabilityMeasure (stdRealGaussianMat m d) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Standard complex Gaussian `CN(0, 1)` on `ℂ` (independent `N(0, 1/2)` real and imaginary parts). -/
noncomputable def stdComplexGaussian : Measure ℂ :=
  Measure.map (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))
    ((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0)))

instance isProbabilityMeasure_stdComplexGaussian : IsProbabilityMeasure stdComplexGaussian :=
  ⟨by
    unfold stdComplexGaussian
    change (Measure.map Complex.equivRealProdCLM.symm _) Set.univ = 1
    rw [Measure.map_apply Complex.equivRealProdCLM.symm.continuous.measurable MeasurableSet.univ]
    simp⟩

/-- Standard complex Gaussian vector `CN(0, I_n)` on `Fin n → ℂ`. -/
noncomputable def stdComplexGaussianVec (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi (fun _ : Fin n => stdComplexGaussian)

instance isProbabilityMeasure_stdComplexGaussianVec (n : ℕ) :
    IsProbabilityMeasure (stdComplexGaussianVec n) := by
  unfold stdComplexGaussianVec; infer_instance

/-- Standard complex Gaussian matrix `A ∈ ℂ^{m × d}` with i.i.d. `CN(0, 1)` entries. -/
noncomputable def stdComplexGaussianMat (m d : ℕ) : Measure (Matrix (Fin m) (Fin d) ℂ) :=
  Measure.pi (fun _ : Fin m => stdComplexGaussianVec d)

instance isProbabilityMeasure_stdComplexGaussianMat (m d : ℕ) :
    IsProbabilityMeasure (stdComplexGaussianMat m d) :=
  Measure.pi.instIsProbabilityMeasure _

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
