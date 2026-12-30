import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarMixedTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A channel-independent depth with any prescribed inverse-polynomial mixed fraction. -/

open InfoTheory MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem log2_mul_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log2 (a * b) = log2 a + log2 b := by
  unfold log2
  rw [Real.log_mul ha.ne' hb.ne', add_div]

private theorem log2_mono_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_nonneg (by norm_num))

/-- Rescaling the failure parameter in Lemma A.2 gives the finite depth and mixed
fraction used in Theorem 3. When the chosen depth is below block depth, truncation
removes a fraction of at most `m ^ (-c)` of the prefix blocks. -/
theorem mixture_truncatedDepth {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : ProbabilityMeasure OverlapLabel) (m : ℕ) (f : ℝ),
      2 ≤ m → 1 ≤ f →
      let s : ℕ := ⌈C * (log2 m + log2 f)⌉₊
      s < m → (mixedDensity (mixtureThresholdInformation μ f : Word m → Prop) s : ℝ) ≤ (m : ℝ) ^ (-c) := by
  obtain ⟨rho, hrho, C₀, hC₀, hstep, htail⟩ := universal_mixture_polarization_tail
  let e : ℕ := ⌈c⌉₊ + 1
  have hce : c ≤ e := (Nat.le_ceil c).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have he1 : 1 ≤ e := by dsimp [e]; omega
  let C := C₀ * ((e : ℝ) + 3)
  refine ⟨C, mul_pos (by linarith) (by positivity), fun μ m f hm hf => ?_⟩
  let s : ℕ := ⌈C * (log2 m + log2 f)⌉₊
  change s < m → (mixedDensity (mixtureThresholdInformation μ f : Word m → Prop) s : ℝ) ≤ (m : ℝ) ^ (-c)
  intro hs
  let t := m - s
  let r : ℝ := (m : ℝ) ^ e
  let baseM : ℝ := m + f + 2
  let M : ℝ := r * baseM
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hf0 : 0 < f := by linarith
  have hr : 2 ≤ r := hm2.trans (by
    simpa [r] using (le_self_pow₀ (show (1 : ℝ) ≤ m by linarith) (by omega : e ≠ 0)))
  have hr0 : 0 < r := by linarith
  have hM0 : 0 < baseM := by dsimp [baseM]; linarith
  have hM : r + 2 ≤ M := by
    change r + 2 ≤ r * baseM
    have hscale := mul_le_mul_of_nonneg_left (show 2 ≤ baseM by dsimp [baseM]; linarith) hr0.le
    linarith only [hscale, hr]
  have hMlarge : baseM ≤ M := by
    change baseM ≤ r * baseM
    exact le_mul_of_one_le_left hM0.le (by linarith)
  have hmLog : 1 ≤ log2 m := by
    have hl₂ : log2 2 = 1 := div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    rw [← hl₂]
    exact log2_mono_pos (by norm_num) hm2
  have hfLog : 0 ≤ log2 f := div_nonneg (Real.log_nonneg hf) (Real.log_nonneg (by norm_num))
  have hlogM : log2 M ≤ ((e : ℝ) + 3) * (log2 m + log2 f) := by
    have hmul : baseM ≤ 3 * (m : ℝ) * f := by
      have h1 := le_mul_of_one_le_right hm0.le hf
      have h2 := le_mul_of_one_le_left hf0.le (show (1 : ℝ) ≤ m by linarith)
      dsimp [baseM]
      linarith only [hm2, h1, h2]
    have hl₃ : log2 3 ≤ 2 := by
      have h4 : log2 4 = 2 := by
        unfold log2
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, mul_div_cancel_right₀ _
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
        norm_num
      rw [← h4]
      exact log2_mono_pos (by norm_num) (by norm_num)
    have hbase := log2_mono_pos hM0 hmul
    rw [log2_mul_pos (by positivity : 0 < 3 * (m : ℝ)) hf0, log2_mul_pos (by norm_num) hm0] at hbase
    have hlogr : log2 r = e * log2 m := by
      dsimp [r, log2]
      rw [Real.log_pow, mul_div_assoc]
    change log2 (r * baseM) ≤ _
    rw [log2_mul_pos hr0 hM0, hlogr]
    nlinarith only [hbase, hl₃, hmLog, hfLog, mul_nonneg (Nat.cast_nonneg (α := ℝ) e) hfLog]
  have hsBound : ⌈C₀ * log2 M⌉₊ ≤ s := by
    apply Nat.ceil_le_ceil
    dsimp [C]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlogM (by linarith)
  have htail' := htail μ r M s hr hM
  have hfail := htail'.2 (htail'.1.trans hsBound)
  have hlen : s + t = m := Nat.add_sub_of_le hs.le
  have hbase_eq : (s : ℝ) + t + f + 2 = baseM := by rw [← Nat.cast_add, hlen]
  have hmix := mixture_mixedDensity_le_endpointFailure (s := s) (t := t) μ f hf
  simp only [hbase_eq] at hmix
  have hfail_le :
      wordEventFraction (fun w : Word s => Real.exp (-baseM * Real.log 2) ≤ mixtureOverlap (mixturePath μ w) ∧
        Real.exp (-baseM * Real.log 2) ≤ mixtureCapacity (mixturePath μ w)) ≤ 1 / (2 * r ^ 2) := by
    have hτ : Real.exp (-M * Real.log 2) ≤ Real.exp (-baseM * Real.log 2) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hMlarge (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))])
    apply le_trans (wordEventFraction_mono ?_) hfail
    exact fun _ h => ⟨hτ.trans h.1, hτ.trans h.2⟩
  have hcompare : 1 / (2 * r ^ 2) ≤ (m : ℝ) ^ (-c) := by
    calc
      _ ≤ 1 / r := by
        apply one_div_le_one_div_of_le hr0
        nlinarith only [hr, mul_nonneg hr0.le (show 0 ≤ 2 * r - 1 by linarith)]
      _ = (m : ℝ) ^ (-(e : ℝ)) := by dsimp [r]; rw [Real.rpow_neg hm0.le, Real.rpow_natCast, one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hce)
  exact Eq.ndrec (motive := fun length =>
    (mixedDensity (mixtureThresholdInformation μ f : Word length → Prop) s : ℝ) ≤ (m : ℝ) ^ (-c))
    (hmix.trans (hfail_le.trans hcompare)) hlen

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
