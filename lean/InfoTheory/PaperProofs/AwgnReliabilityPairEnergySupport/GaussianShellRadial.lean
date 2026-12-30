import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Finite-dimensional radial normalization estimates for the cone shells. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Pointwise

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- Unnormalized Gaussian radial density after dividing the radius by
the square root of the ambient dimension. -/
def gaussianRadialKernel (n : ℕ) (s : ℝ) : ℝ :=
  s ^ (n - 1) * Real.exp (-(n : ℝ) * s ^ 2 / 2)

private theorem gaussianRadialKernel_eq {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    gaussianRadialKernel n s = Real.exp ((n : ℝ) * (Real.log s - s ^ 2 / 2)) / s := by
  have hPow : s ^ (n - 1) * s = s ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  unfold gaussianRadialKernel
  rw [show (n : ℝ) * (Real.log s - s ^ 2 / 2) =
      (n : ℝ) * Real.log s + (-(n : ℝ) * s ^ 2 / 2) by ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log hs]
  apply (eq_div_iff hs.ne').mpr
  rw [← hPow]
  ring

private theorem gaussianRadialKernel_integrable {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (gaussianRadialKernel n) (Ioi 0) volume := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < (n : ℝ) / 2)
    (show -1 < ((n - 1 : ℕ) : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) (n - 1)])
  convert h using 1
  funext s
  simp only [gaussianRadialKernel, Real.rpow_natCast]
  congr 2
  ring

private theorem gaussianRadialKernel_le_peak {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    gaussianRadialKernel n s ≤ 2 * Real.exp (-(n : ℝ) / 2) := by
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  by_cases hsSmall : s ≤ 1 / 2
  · have hLog : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h
      norm_num at h
      linarith only [h]
    have hHalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      calc
        _ = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hLog)
    have hCasts : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hNonpos : -(n : ℝ) * s ^ 2 / 2 ≤ 0 := by
      nlinarith only [mul_nonneg hn' (sq_nonneg s)]
    unfold gaussianRadialKernel
    calc
      _ ≤ s ^ (n - 1) * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr hNonpos) (pow_nonneg hs _)
      _ ≤ (Real.exp (-(1 / 2))) ^ (n - 1) := by
        rw [mul_one]
        exact pow_le_pow_left₀ hs (hsSmall.trans hHalf) _
      _ = Real.exp (1 / 2) * Real.exp (-(n : ℝ) / 2) := by
        rw [← Real.exp_nat_mul, hCasts, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.exp_le_exp.mpr hLog).trans_eq (Real.exp_log (by norm_num))) (Real.exp_nonneg _)
  · have hLarge : (1 / 2 : ℝ) < s := lt_of_not_ge hsSmall
    have hs' : 0 < s := by linarith
    have hLog := Real.log_le_sub_one_of_pos (sq_pos_of_pos hs' : 0 < s ^ 2)
    rw [Real.log_pow] at hLog
    push_cast at hLog
    have hExp : (n : ℝ) * (Real.log s - s ^ 2 / 2) ≤ -(n : ℝ) / 2 := by
      have h := mul_le_mul_of_nonneg_left (show Real.log s - s ^ 2 / 2 ≤ -(1 / 2) by linarith) hn'
      linarith only [h]
    rw [gaussianRadialKernel_eq hn hs']
    apply (div_le_iff₀ hs').mpr
    have hOne : 1 ≤ 2 * s := by linarith
    calc
      _ ≤ Real.exp (-(n : ℝ) / 2) := Real.exp_le_exp.mpr hExp
      _ ≤ 2 * Real.exp (-(n : ℝ) / 2) * s := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hOne) (Real.exp_nonneg (-(n : ℝ) / 2))]

private theorem gaussianRadialKernel_tail_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 2 ≤ s) :
    gaussianRadialKernel n s ≤ Real.exp (2 - (n : ℝ) / 2) * Real.exp (-s) := by
  have hs' : 0 < s := by linarith
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hBase : Real.log s - s ^ 2 / 2 ≤ -(1 / 2) - (s - 2) := by
    nlinarith only [Real.log_le_sub_one_of_pos hs', sq_nonneg (s - 2)]
  have hScaled := mul_le_mul_of_nonneg_left hBase (by linarith : 0 ≤ (n : ℝ))
  have hPenalty := mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hs)
  have hExp : (n : ℝ) * (Real.log s - s ^ 2 / 2) ≤ 2 - (n : ℝ) / 2 + -s := by
    linarith only [hScaled, hPenalty]
  rw [gaussianRadialKernel_eq hn hs', ← Real.exp_add]
  exact (div_le_self (Real.exp_nonneg _) (by linarith)).trans (Real.exp_le_exp.mpr hExp)

/-- The radial normalization has a uniform constant-factor upper bound;
this avoids a separate degree-dependent Gamma estimate. -/
theorem gaussianRadialKernel_normalizer_le {n : ℕ} (hn : 1 ≤ n) :
    (∫ s in Ioi (0 : ℝ), gaussianRadialKernel n s) ≤ 5 * Real.exp (-(n : ℝ) / 2) := by
  have hInt := gaussianRadialKernel_integrable hn
  have hLo : Ioc (0 : ℝ) 2 ⊆ Ioi 0 := fun _ hs => hs.1
  have hHi : Ioi (2 : ℝ) ⊆ Ioi 0 := fun _ hs => lt_trans (by norm_num : (0 : ℝ) < 2) hs
  have hUnion : Ioc (0 : ℝ) 2 ∪ Ioi 2 = Ioi 0 := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro h
      by_cases hs : s ≤ 2
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr (lt_of_not_ge hs)
  have hDisj : Disjoint (Ioc (0 : ℝ) 2) (Ioi 2) := Set.disjoint_left.mpr (fun _ h k => not_lt_of_ge h.2 k)
  have hUpper₁ : (∫ s in Ioc (0 : ℝ) 2, gaussianRadialKernel n s) ≤
      4 * Real.exp (-(n : ℝ) / 2) := by
    calc
      _ ≤ ∫ _ in Ioc (0 : ℝ) 2, 2 * Real.exp (-(n : ℝ) / 2) :=
        setIntegral_mono_on (hInt.mono_set hLo)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          (fun _ hs => gaussianRadialKernel_le_peak hn hs.1.le)
      _ = _ := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, smul_eq_mul]
        norm_num <;> ring
  have hUpper₂ : (∫ s in Ioi (2 : ℝ), gaussianRadialKernel n s) ≤ Real.exp (-(n : ℝ) / 2) := by
    have hExp : IntegrableOn (fun s : ℝ => Real.exp (2 - (n : ℝ) / 2) * Real.exp (-s))
        (Ioi 2) volume := (integrableOn_exp_neg_Ioi 2).const_mul _
    calc
      _ ≤ ∫ s in Ioi (2 : ℝ), Real.exp (2 - (n : ℝ) / 2) * Real.exp (-s) :=
        setIntegral_mono_on (hInt.mono_set hHi) hExp measurableSet_Ioi
          (fun _ hs => gaussianRadialKernel_tail_le hn hs.le)
      _ = _ := by
        rw [integral_const_mul, integral_exp_neg_Ioi, ← Real.exp_add]
        congr 1
        ring
  rw [← hUnion, setIntegral_union hDisj measurableSet_Ioi (hInt.mono_set hLo) (hInt.mono_set hHi)]
  linarith only [hUpper₁, hUpper₂]

/-- A scaled radial window of width `1/n` has the chi-square rate
function in its exponent, with a uniform polynomial prefactor. -/
theorem gaussianRadialKernel_window_lower {n : ℕ} (hn : 1 ≤ n) {r β : ℝ}
    (hr : 1 ≤ r) (hβ : r ≤ β) :
    Real.exp (-β - 1 / 2) / (5 * β * (n : ℝ)) *
      Real.exp (-(n : ℝ) * (r ^ 2 - 1 - Real.log (r ^ 2)) / 2) ≤
    (∫ s in Icc r (r + 1 / (n : ℝ)), gaussianRadialKernel n s) /
      (∫ s in Ioi (0 : ℝ), gaussianRadialKernel n s) := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hr' : 0 < r := by linarith
  have hβ' : 0 < β := hr'.trans_le hβ
  let A := Icc r (r + 1 / (n : ℝ))
  let c := r ^ (n - 1) * Real.exp (-(n : ℝ) * r ^ 2 / 2 - β - 1 / 2)
  have hA : A ⊆ Ioi 0 := fun _ h => hr'.trans_le h.1
  have hInt := gaussianRadialKernel_integrable hn
  have hc : 0 < c := by dsimp [c]; positivity
  have hLo : c / (n : ℝ) ≤ ∫ s in A, gaussianRadialKernel n s := by
    calc
      _ = ∫ _ in A, c := by
        change _ = ∫ _ in Icc r (r + 1 / (n : ℝ)), c
        rw [setIntegral_const, measureReal_def, Real.volume_Icc, add_sub_cancel_left,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        ring
      _ ≤ _ := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hInt.mono_set hA) measurableSet_Icc (fun s hs => ?_)
        have hs0 : 0 ≤ s := hr'.le.trans hs.1
        have hsq : s ^ 2 ≤ (r + 1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ hs0 hs.2 _
        have hMul := mul_le_mul_of_nonneg_left hsq hn'.le
        have hExpand : (n : ℝ) * (r + 1 / (n : ℝ)) ^ 2 =
            (n : ℝ) * r ^ 2 + 2 * r + 1 / (n : ℝ) := by
          field_simp [hn'.ne'] <;> ring
        rw [hExpand] at hMul
        have hInv : 1 / (n : ℝ) ≤ 1 := div_le_one hn' |>.mpr hn₁
        exact mul_le_mul (pow_le_pow_left₀ hr'.le hs.1 _) (Real.exp_le_exp.mpr
          (by linarith only [hMul, hInv, hβ])) (Real.exp_nonneg _) (pow_nonneg hs0 _)
  have hHi := gaussianRadialKernel_normalizer_le hn
  have hDen : 0 < ∫ s in Ioi (0 : ℝ), gaussianRadialKernel n s := by
    apply (div_pos hc hn').trans_le (hLo.trans ?_)
    exact setIntegral_mono_set hInt
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        mul_nonneg (pow_nonneg hs.le _) (Real.exp_nonneg _))
      (Filter.Eventually.of_forall fun _ hs => hA hs)
  have hExp : Real.exp (-(n : ℝ) * (r ^ 2 - 1 - Real.log (r ^ 2)) / 2) =
      Real.exp ((n : ℝ) * (Real.log r - r ^ 2 / 2)) / Real.exp (-(n : ℝ) / 2) := by
    rw [Real.log_pow, ← Real.exp_sub]
    push_cast
    congr 1
    ring
  have hPeak : (r ^ (n - 1) * Real.exp (-(n : ℝ) * r ^ 2 / 2)) =
      Real.exp ((n : ℝ) * (Real.log r - r ^ 2 / 2)) / r := gaussianRadialKernel_eq hn hr'
  have hNumerator : c = Real.exp (-β - 1 / 2) *
      (Real.exp ((n : ℝ) * (Real.log r - r ^ 2 / 2)) / r) := by
    calc
      c = (r ^ (n - 1) * Real.exp (-(n : ℝ) * r ^ 2 / 2)) *
          Real.exp (-β - 1 / 2) := by
        dsimp [c]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ = _ := by rw [hPeak, mul_comm]
  calc
    _ ≤ Real.exp (-β - 1 / 2) / (5 * r * (n : ℝ)) *
        Real.exp (-(n : ℝ) * (r ^ 2 - 1 - Real.log (r ^ 2)) / 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.exp_nonneg _)
        (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_right hβ hn'.le]))
        (Real.exp_nonneg _)
    _ = (c / (n : ℝ)) / (5 * Real.exp (-(n : ℝ) / 2)) := by
      rw [hExp, hNumerator]
      field_simp [hn'.ne', hr'.ne', Real.exp_ne_zero _]
    _ ≤ _ := (div_le_div_of_nonneg_right hLo (by positivity)).trans
      (div_le_div_of_nonneg_left ((div_pos hc hn').le.trans hLo) hDen hHi)

/-- Lower bound for the axial factor of the saddle-point rectangle. -/
theorem gaussian_axial_rectangle_lower {n b y : ℝ} (hn : 1 ≤ n) (hy : 0 ≤ y) (hby : y ≤ b) :
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-n * (b - y) ^ 2 / 2 - b - 1 / 2)) /
      Real.sqrt n ≤
      (gaussianReal (Real.sqrt n * b) 1).real
        (Icc (Real.sqrt n * y - (Real.sqrt n)⁻¹) (Real.sqrt n * y)) := by
  let s := Real.sqrt n
  let A := Icc (s * y - s⁻¹) (s * y)
  let c := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-n * (b - y) ^ 2 / 2 - b - 1 / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs₂ : s ^ 2 = n := Real.sq_sqrt (by linarith)
  have hWidth : s * y - (s * y - s⁻¹) = s⁻¹ := by ring
  have hInv : (s⁻¹) ^ 2 ≤ 1 := by
    rw [inv_pow, hs₂]
    exact inv_le_one_of_one_le₀ hn
  have hInt := (integrable_gaussianPDFReal (s * b) 1).integrableOn (s := A)
  have hLower : c / s ≤ ∫ z in A, gaussianPDFReal (s * b) 1 z := by
    calc
      _ = ∫ _ in A, c := by
        change _ = ∫ _ in Icc (s * y - s⁻¹) (s * y), c
        rw [setIntegral_const, measureReal_def, Real.volume_Icc, hWidth,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul, div_eq_mul_inv, mul_comm]
      _ ≤ _ := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          hInt measurableSet_Icc (fun z hz => ?_)
        have hNonneg : 0 ≤ s * b - z := by
          linarith only [mul_le_mul_of_nonneg_left hby hs.le, hz.2]
        have hDist : s * b - z ≤ s * (b - y) + s⁻¹ := by
          linarith only [hz.1]
        have hSquare := pow_le_pow_left₀ hNonneg hDist 2
        have hIdentity : (s * (b - y) + s⁻¹) ^ 2 =
            n * (b - y) ^ 2 + 2 * (b - y) + s⁻¹ ^ 2 := by
          calc
            _ = s ^ 2 * (b - y) ^ 2 + 2 * (s * s⁻¹) * (b - y) + s⁻¹ ^ 2 := by ring
            _ = _ := by rw [hs₂, mul_inv_cancel₀ hs.ne', mul_one]
        rw [hIdentity] at hSquare
        have hExp : -n * (b - y) ^ 2 / 2 - b - 1 / 2 ≤ -(z - s * b) ^ 2 / 2 := by
          nlinarith only [hSquare, hInv, hy]
        unfold c
        rw [gaussianPDFReal_def]
        norm_num only [NNReal.coe_one, mul_one, one_div]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
  change c / s ≤ (gaussianReal (s * b) 1).real A
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  · exact hLower
  · exact setIntegral_nonneg measurableSet_Icc (fun _ _ => gaussianPDFReal_nonneg _ _ _)

/-- The normalized mass of a Gaussian radius set can be computed in
coordinates scaled by the square root of the dimension. -/
theorem gaussianRadialKernel_rescale_ratio {n : ℕ} (hn : 1 ≤ n) (A : Set ℝ) :
    (∫ z in Real.sqrt (n : ℝ) • A, z ^ (n - 1) * Real.exp (-z ^ 2 / 2)) /
      (∫ z in Ioi (0 : ℝ), z ^ (n - 1) * Real.exp (-z ^ 2 / 2)) =
    (∫ z in A, gaussianRadialKernel n z) /
      (∫ z in Ioi (0 : ℝ), gaussianRadialKernel n z) := by
  let s := Real.sqrt (n : ℝ)
  let K (z : ℝ) := z ^ (n - 1) * Real.exp (-z ^ 2 / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hs₂ : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK (z : ℝ) : K (s • z) = s ^ (n - 1) * gaussianRadialKernel n z := by
    unfold K gaussianRadialKernel
    rw [smul_eq_mul, mul_pow, mul_pow, hs₂]
    ring_nf
  have hScale (B : Set ℝ) :
      (∫ z in s • B, K z) = (s * s ^ (n - 1)) * ∫ z in B, gaussianRadialKernel n z := by
    have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) K B hs
    rw [Module.finrank_self, pow_one, smul_eq_mul] at h
    simp_rw [hK, integral_const_mul] at h
    calc
      _ = s * (s⁻¹ * ∫ z in s • B, K z) := by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      _ = _ := by rw [← h, mul_assoc]
  have hRay : s • Ioi (0 : ℝ) = Ioi 0 := by rw [LinearOrderedField.smul_Ioi hs, mul_zero]
  change (∫ z in s • A, K z) / (∫ z in Ioi (0 : ℝ), K z) = _
  have hDen := hScale (Ioi (0 : ℝ))
  rw [hRay] at hDen
  rw [hScale A, hDen, mul_div_mul_left _ _ (by positivity)]

/-- Radial factor of the Gaussian polar measure before normalization. -/
def gaussianPolarRadiusMeasure (n : ℕ) : Measure (Ioi (0 : ℝ)) :=
  (Measure.volumeIoiPow (n - 1)).withDensity (fun r =>
    ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-(r.val ^ 2) / 2)))

private theorem gaussianPolarRadiusMeasure_real {n : ℕ} (hn : 1 ≤ n)
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) :
    (gaussianPolarRadiusMeasure n).real ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' B) =
      (1 / Real.sqrt (2 * Real.pi)) ^ n * ∫ r in B, r ^ (n - 1) * Real.exp (-r ^ 2 / 2) := by
  let c := (1 / Real.sqrt (2 * Real.pi)) ^ n
  let F (x : ℝ) := c * (x ^ (n - 1) * Real.exp (-x ^ 2 / 2))
  have hc : 0 < c := by dsimp [c]; positivity
  have hFint : IntegrableOn F B volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (show -1 < ((n - 1 : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (n - 1)])
    have h' : IntegrableOn (fun x : ℝ => x ^ (n - 1) * Real.exp (-x ^ 2 / 2)) (Ioi 0) := by
      convert h using 1
      funext x
      simp only [Real.rpow_natCast]
      congr 2
      ring
    exact (h'.mono_set hBpos).const_mul c
  have hProduct (r : Ioi (0 : ℝ)) :
      ENNReal.ofReal (r.val ^ (n - 1)) * ENNReal.ofReal (c * Real.exp (-(r.val ^ 2) / 2)) =
        ENNReal.ofReal (F r.val) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg r.2.le _)]
    congr 1
    dsimp [F]
    ring
  have hNonneg (x : ℝ) (hx : x ∈ B) : 0 ≤ F x :=
    mul_nonneg hc.le (mul_nonneg (pow_nonneg (hBpos hx).le _) (Real.exp_nonneg _))
  unfold gaussianPolarRadiusMeasure Measure.volumeIoiPow Measure.real
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop),
    withDensity_apply _ (hB.preimage measurable_subtype_coe)]
  change (∫⁻ r in (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' B,
    ENNReal.ofReal (r.val ^ (n - 1)) * ENNReal.ofReal (c * Real.exp (-(r.val ^ 2) / 2))
      ∂((volume : Measure ℝ).comap Subtype.val)).toReal = _
  simp_rw [hProduct]
  rw [setLIntegral_subtype measurableSet_Ioi _ (fun x => ENNReal.ofReal (F x)),
    Subtype.image_preimage_val, inter_eq_right.2 hBpos,
    ← ofReal_integral_eq_lintegral_ofReal hFint (ae_restrict_of_forall_mem hB hNonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hB hNonneg)]
  exact integral_const_mul c (fun x => x ^ (n - 1) * Real.exp (-x ^ 2 / 2))

/-- An actual normalized Gaussian radius falls in the saddle window with
the lower bound obtained from the scaled radial kernel. -/
theorem gaussian_polar_radius_window_lower {n : ℕ} (hn : 1 ≤ n) {r β : ℝ}
    (hr : 1 ≤ r) (hβ : r ≤ β) :
    let ν := gaussianPolarRadiusMeasure n
    let ν₁ := (ν univ)⁻¹ • ν
    Real.exp (-β - 1 / 2) / (5 * β * (n : ℝ)) *
      Real.exp (-(n : ℝ) * (r ^ 2 - 1 - Real.log (r ^ 2)) / 2) ≤
      ν₁.real {u | Real.sqrt (n : ℝ) * r ≤ u.val ∧
        u.val ≤ Real.sqrt (n : ℝ) * (r + 1 / (n : ℝ))} := by
  let s := Real.sqrt (n : ℝ)
  let B := Icc (s * r) (s * (r + 1 / (n : ℝ)))
  let A := Icc r (r + 1 / (n : ℝ))
  let ν := gaussianPolarRadiusMeasure n
  let c := (1 / Real.sqrt (2 * Real.pi)) ^ n
  let K (z : ℝ) := z ^ (n - 1) * Real.exp (-z ^ 2 / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hr' : 0 < r := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hBpos : B ⊆ Ioi 0 := fun z hz => (mul_pos hs hr').trans_le hz.1
  have hImage : s • A = B := LinearOrderedField.smul_Icc hs
  have hAll : ν.real univ = c * ∫ z in Ioi (0 : ℝ), K z := by
    have hPreimage : (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Ioi 0 = univ := by
      ext z
      exact iff_true_intro z.2
    simpa only [hPreimage, ν, c, K] using
      (gaussianPolarRadiusMeasure_real hn measurableSet_Ioi (Subset.rfl : Ioi (0 : ℝ) ⊆ Ioi 0))
  have hWindow : ν.real ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' B) = c * ∫ z in B, K z :=
    gaussianPolarRadiusMeasure_real hn measurableSet_Icc hBpos
  have hNorm : ((ν univ)⁻¹ • ν).real ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' B) =
      ((∫ z in A, gaussianRadialKernel n z) / ∫ z in Ioi (0 : ℝ), gaussianRadialKernel n z) := by
    calc
      _ = ν.real ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' B) / ν.real univ := by
        simp [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
          div_eq_mul_inv, mul_comm]
      _ = (∫ z in B, K z) / ∫ z in Ioi (0 : ℝ), K z := by
        rw [hWindow, hAll, mul_div_mul_left _ _ hc.ne']
      _ = _ := by rw [← hImage]; exact gaussianRadialKernel_rescale_ratio hn A
  change _ ≤ ((ν univ)⁻¹ • ν).real ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' B)
  rw [hNorm]
  exact gaussianRadialKernel_window_lower hn hr hβ

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
