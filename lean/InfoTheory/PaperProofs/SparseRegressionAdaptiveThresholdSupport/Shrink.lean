import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Gram
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.ScoreUniform

/-! Lemma 3: uniform residual shrinkage and score drift. -/

open MeasureTheory Real Filter Finset
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- `M = ⌈2 k a ℓ⌉`, the cap on the number of discovered true coordinates. -/
def cascadeCap (p k : ℕ) : ℕ := ⌈2 * (k:ℝ) * parA p k * parEll p k⌉₊

theorem designApply_add (X : Matrix (Fin n) (Fin p) ℝ) (u v : Fin p → ℝ) :
    designApply X (u + v) = designApply X u + designApply X v := by
  unfold designApply; rw [Matrix.mulVec_add]; rfl

theorem designApply_sub (X : Matrix (Fin n) (Fin p) ℝ) (u v : Fin p → ℝ) :
    designApply X (u - v) = designApply X u - designApply X v := by
  unfold designApply; rw [Matrix.mulVec_sub]; rfl

theorem designApply_smul (X : Matrix (Fin n) (Fin p) ℝ) (c : ℝ) (v : Fin p → ℝ) :
    designApply X (c • v) = c • designApply X v := by
  unfold designApply; rw [Matrix.mulVec_smul]; rfl

theorem screeningResidual_eq (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (A : Finset (Fin p)) :
    screeningResidual X y A = y - designApply X (regressionIndicator A) := rfl

theorem regressionIndicator_union {B F : Finset (Fin p)} (h : Disjoint B F) :
    regressionIndicator (B ∪ F) = regressionIndicator B + regressionIndicator F := by
  funext j
  simp only [regressionIndicator, mem_union, Pi.add_apply]
  by_cases hB : j ∈ B
  · simp [hB, disjoint_left.mp h hB]
  · simp [hB]

theorem regressionIndicator_support {A J : Finset (Fin p)} (h : A ⊆ J) :
    ∀ j ∉ J, regressionIndicator A j = 0 := fun j hj => by
  simp [regressionIndicator, show j ∉ A from fun hA => hj (h hA)]

theorem regressionIndicator_dot {A J : Finset (Fin p)} (h : A ⊆ J) :
    regressionIndicator J ⬝ᵥ regressionIndicator A = (A.card : ℝ) := by
  simp only [dotProduct, regressionIndicator, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  simp only [sum_ite_mem]
  rw [sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext j
  simp only [mem_inter, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hj => h hj

theorem regressionIndicator_dot_disjoint {A J : Finset (Fin p)} (h : Disjoint A J) (v : Fin p → ℝ)
    (hv : ∀ j ∉ J, v j = 0) : v ⬝ᵥ regressionIndicator A = 0 := by
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ A
  · rw [hv j (disjoint_left.mp h hj), zero_mul]
  · simp [regressionIndicator, hj]

/-- The expansion of `‖y - X 1_B‖²` around `‖y‖²` on the event of Lemma 1. -/
theorem residual_sq_expand {k : ℕ} (hk : 0 < k) (hn : 0 < n) {σ δ : ℝ} (hσ : 0 ≤ σ)
    {S : Finset (Fin p)} (hS : S.card = k) {ω : Sample n p}
    (hG : ‖gramBlock ω.1 S S - 1‖ ≤ δ) (hδ : δ ≤ 1) (hz : ‖ω.2‖ / √n ≤ 2*σ)
    {B : Finset (Fin p)} (hB : B ⊆ S) :
    |‖observation S ω - designApply ω.1 (regressionIndicator B)‖^2 / ((n:ℝ)*k) -
      ‖observation S ω‖^2 / ((n:ℝ)*k) + (B.card : ℝ)/k| ≤
      3*δ*√((B.card : ℝ)/k) + 4*σ*(√(2*(B.card : ℝ))/k) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hG
  have hmk : (B.card : ℝ) ≤ k := by rw [← hS]; exact_mod_cast card_le_card hB
  set m : ℝ := (B.card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set s := regressionIndicator S
  set b := regressionIndicator B
  set y := observation S ω with hy
  have hsup := regressionIndicator_support (Subset.refl S)
  have hbsup := regressionIndicator_support hB
  have h1 := gram_form_le hG hsup hbsup
  rw [regressionIndicator_dot hB, vecNorm_indicator, vecNorm_indicator, hS, ← hm] at h1
  have h2 := gram_form_le hG hbsup hbsup
  rw [regressionIndicator_dot (Subset.refl B), vecNorm_indicator, real_inner_self_eq_norm_sq, ← hm,
    mul_assoc, mul_self_sqrt hm0] at h2
  have hsn : 0 < √(n:ℝ) := sqrt_pos.mpr hnR
  have h3 : |⟪ω.2, designApply ω.1 b⟫| / n ≤ 2*σ*√(2*m) := by
    have h4 : ‖designApply ω.1 b‖ ≤ √(2*m) * √n := by
      rw [← sqrt_mul (by positivity)]
      refine le_sqrt_of_sq_le ((norm_designApply_le hn hG hbsup).trans ?_)
      rw [vecNorm_indicator, sq_sqrt hm0]
      nlinarith [mul_nonneg hnR.le hm0]
    have h5 : ‖ω.2‖ ≤ 2*σ*√n := by rwa [div_le_iff₀ hsn] at hz
    rw [div_le_iff₀ hnR]
    calc _ ≤ ‖ω.2‖ * ‖designApply ω.1 b‖ := abs_real_inner_le_norm _ _
      _ ≤ (2*σ*√n) * (√(2*m) * √n) := by gcongr
      _ = 2*σ*√(2*m) * (√n*√n) := by ring
      _ = _ := by rw [mul_self_sqrt hnR.le]
  have hexp : ‖y - designApply ω.1 b‖^2 = ‖y‖^2 - 2*(⟪designApply ω.1 s, designApply ω.1 b⟫ +
      ⟪ω.2, designApply ω.1 b⟫) + ‖designApply ω.1 b‖^2 := by
    rw [norm_sub_sq_real, ← inner_add_left]; rfl
  have he : ‖y - designApply ω.1 b‖^2 / ((n:ℝ)*k) - ‖y‖^2 / ((n:ℝ)*k) + m/k =
      (1/k) * (-2*(⟪designApply ω.1 s, designApply ω.1 b⟫/n - m) - 2*(⟪ω.2, designApply ω.1 b⟫/n) +
        (‖designApply ω.1 b‖^2/n - m)) := by
    rw [hexp]; field_simp; ring
  rw [he, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/k)]
  have h3' : |⟪ω.2, designApply ω.1 b⟫/(n:ℝ)| ≤ 2*σ*√(2*m) := by
    rwa [abs_div, abs_of_pos hnR]
  have hsum : |-2*(⟪designApply ω.1 s, designApply ω.1 b⟫/n - m) - 2*(⟪ω.2, designApply ω.1 b⟫/n) +
        (‖designApply ω.1 b‖^2/n - m)| ≤ 2*(δ*√k*√m) + 2*(2*σ*√(2*m)) + δ*m := by
    rw [abs_le] at h1 h2 h3' ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
  have hsk : 0 < √(k:ℝ) := sqrt_pos.mpr hkR
  have hmm : m ≤ √k*√m := by
    rw [← sqrt_mul hkR.le]
    exact le_sqrt_of_sq_le (by nlinarith)
  have hq : √(m/k) = √k*√m/k := by
    rw [sqrt_div hm0, div_eq_div_iff hsk.ne' hkR.ne']
    nlinarith [mul_self_sqrt hkR.le]
  calc _ ≤ (1/k) * (2*(δ*√k*√m) + 2*(2*σ*√(2*m)) + δ*(√k*√m)) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left hmm hδ0
        linarith
    _ = _ := by rw [hq]; field_simp; ring

/-- The linearized norm: `|‖r‖/√(nk) - (1 - m/(2k))| ≤ E`. -/
theorem residual_norm_expand {k : ℕ} (hk : 0 < k) (hn : 0 < n) {σ δ δ' e : ℝ} (hσ : 0 ≤ σ)
    {S : Finset (Fin p)} (hS : S.card = k) {ω : Sample n p}
    (hG : ‖gramBlock ω.1 S S - 1‖ ≤ δ) (hδ : δ ≤ 1) (hz : ‖ω.2‖ / √n ≤ 2*σ)
    (he : |‖observation S ω‖^2 / ((n:ℝ)*k) - 1| ≤ e)
    {B F' : Finset (Fin p)} (hB : B ⊆ S) (hBF : Disjoint B F')
    (hF : ‖gramBlock ω.1 F' F' - 1‖ ≤ δ') :
    |‖screeningResidual ω.1 (observation S ω) (B ∪ F')‖ / √((n:ℝ)*k) - (1 - (B.card : ℝ)/(2*k))| ≤
      2*(e + 3*δ*√((B.card : ℝ)/k) + 4*σ*(√(2*(B.card : ℝ))/k)) + ((B.card : ℝ)/k)^2/2 +
        √((1+δ') * ((F'.card : ℝ)/k)) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hmk : (B.card : ℝ) ≤ k := by rw [← hS]; exact_mod_cast card_le_card hB
  have hN : 0 < √((n:ℝ)*k) := sqrt_pos.mpr (by positivity)
  have h1 := residual_sq_expand hk hn hσ hS hG hδ hz hB
  set m : ℝ := (B.card : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set R := observation S ω - designApply ω.1 (regressionIndicator B) with hR
  have hres : screeningResidual ω.1 (observation S ω) (B ∪ F') =
      R - designApply ω.1 (regressionIndicator F') := by
    rw [screeningResidual_eq, regressionIndicator_union hBF, designApply_add, hR]; abel
  set w := ‖R‖ / √((n:ℝ)*k)
  have hw0 : 0 ≤ w := by positivity
  have hw2 : w^2 = ‖R‖^2 / ((n:ℝ)*k) := by simp only [w]; rw [div_pow, sq_sqrt (by positivity)]
  set h := 1 - m/(2*k) with hh
  have hmk1 : m/k ≤ 1 := (div_le_one hkR).mpr hmk
  have hmk0 : 0 ≤ m/k := by positivity
  have hhm : h = 1 - (m/k)/2 := by rw [hh]; field_simp
  have hh2 : 1/2 ≤ h := by rw [hhm]; linarith
  set E1 := e + 3*δ*√(m/k) + 4*σ*(√(2*m)/k)
  have h4 : |w^2 - h^2| ≤ E1 + (m/k)^2/4 := by
    have h5 : w^2 - h^2 = (‖R‖^2 / ((n:ℝ)*k) - ‖observation S ω‖^2 / ((n:ℝ)*k) + m/k) +
        (‖observation S ω‖^2 / ((n:ℝ)*k) - 1) - (m/k)^2/4 := by rw [hw2, hhm]; ring
    rw [h5]
    have h6 : 0 ≤ (m/k)^2/4 := by positivity
    rw [abs_le] at h1 he ⊢
    simp only [E1]
    constructor <;> linarith [h1.1, h1.2, he.1, he.2]
  have h7 : |w - h| ≤ 2*(E1 + (m/k)^2/4) := by
    have h8 : |w - h| * (w + h) = |w^2 - h^2| := by
      rw [show w^2 - h^2 = (w-h)*(w+h) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ w+h)]
    nlinarith [abs_nonneg (w-h)]
  have h9 : ‖designApply ω.1 (regressionIndicator F')‖ / √((n:ℝ)*k) ≤
      √((1+δ') * ((F'.card : ℝ)/k)) := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    refine (norm_designApply_le hn hF (regressionIndicator_support (Subset.refl F'))).trans ?_
    rw [vecNorm_indicator, sq_sqrt (Nat.cast_nonneg _)]
    apply le_of_eq; field_simp
  have h10 : |‖screeningResidual ω.1 (observation S ω) (B ∪ F')‖ / √((n:ℝ)*k) - w| ≤
      √((1+δ') * ((F'.card : ℝ)/k)) := by
    refine le_trans ?_ h9
    rw [← sub_div, abs_div, abs_of_pos hN]
    refine div_le_div_of_nonneg_right ?_ hN.le
    rw [hres]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [sub_sub_cancel_left, norm_neg]
  calc _ = |(‖screeningResidual ω.1 (observation S ω) (B ∪ F')‖ / √((n:ℝ)*k) - w) + (w - h)| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-! ### Sizes of the concentration radii and of `M` -/

/-- `δ_k(k) = 100 √(k/n) ≤ 100/√L`. -/
theorem gramDelta_self_le {k n p : ℕ} (hk : 0 < k) (hL : 0 < parL p k)
    (hn : (k:ℝ) * (parL p k + 1) ≤ n) : gramDelta n k k ≤ 100/√(parL p k) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hn0 : (0:ℝ) < n := by nlinarith
  have h1 : entropyScale k k = k := by
    unfold entropyScale; rw [log_e_div hk hk]; ring
  unfold gramDelta
  have h2 : (k:ℝ)/n ≤ (parL p k)⁻¹ := by
    rw [div_le_iff₀ hn0, ← div_eq_inv_mul, le_div_iff₀ hL]
    nlinarith
  rw [h1, div_eq_mul_inv 100, ← sqrt_inv]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt h2) (by norm_num)

/-- `δ_k(p) ≤ 100`. -/
theorem gramDelta_full_le {k n p : ℕ} (hk : 0 < k) (hkp : k ≤ p)
    (hn : (k:ℝ) * (parL p k + 1) ≤ n) (hL : 0 < parL p k) : gramDelta n k p ≤ 100 := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hpR : (0:ℝ) < p := by exact_mod_cast hk.trans_le hkp
  have hn0 : (0:ℝ) < n := by nlinarith
  have h1 : entropyScale p k = k * (parL p k + 1) := by
    unfold entropyScale parL
    rw [log_e_div hk (hk.trans_le hkp), log_div hpR.ne' hkR.ne']; ring
  unfold gramDelta
  rw [h1]
  have h2 : √(k * (parL p k + 1) / n) ≤ 1 := sqrt_le_one.mpr ((div_le_one hn0).mpr hn)
  linarith

/-- Lemma 1, final clause: `δ_k(k) = O(L^{-1/2})` and `δ_k(p) = O(1)`, with constants `100`. -/
theorem gram_radii {k n : ℕ → ℕ} (hk : ∀ᶠ p in atTop, 1 ≤ k p)
    (hkp : Tendsto (fun p => (k p : ℝ) / p) atTop (𝓝 0))
    (hn : ∀ᶠ p in atTop, (k p : ℝ) * (parL p (k p) + 1) ≤ n p) :
    ∀ᶠ p in atTop, gramDelta (n p) (k p) (k p) ≤ 100/√(parL p (k p)) ∧
      gramDelta (n p) (k p) p ≤ 100 := by
  filter_upwards [hk, hn, (parL_tendsto hkp hk).eventually_gt_atTop 0,
    hkp.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with p h1 h2 h3 h4 h5
  have hpR : (0:ℝ) < p := by exact_mod_cast h5
  rw [div_lt_one hpR] at h4
  exact ⟨gramDelta_self_le h1 h3 h2, gramDelta_full_le h1 (by exact_mod_cast h4.le) h2 h3⟩

namespace Regime
variable {k : ℕ → ℕ} (h : Regime k)
include h

/-- `a ℓ^m → 0` for every `m`. -/
theorem a_ell_pow (m : ℕ) : Tendsto (fun p => parA p (k p) * parEll p (k p) ^ m) atTop (𝓝 0) := by
  have h1 := (ell_pow_div_sqrtL h.L_top m).const_mul √2
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [h.ell_top.eventually_ge_atTop 0] with p hl
    unfold parA; positivity
  · filter_upwards [h.L_top.eventually_gt_atTop 0, h.ell_top.eventually_ge_atTop 1] with p hL hl
    have h2 : 1 ≤ √(parEll p (k p)) := one_le_sqrt.mpr hl
    have h3 : 0 < √(parL p (k p)) := sqrt_pos.mpr hL
    unfold parA
    rw [sqrt_div two_pos.le, sqrt_mul hL.le]
    calc √2 / (√(parL p (k p)) * √(parEll p (k p))) * parEll p (k p) ^ m
        ≤ √2 / (√(parL p (k p)) * 1) * parEll p (k p) ^ m := by gcongr
      _ = _ := by rw [mul_one]; ring

/-- `σ ℓ → 0`; here the polynomial decay of the noise is used. -/
theorem noise_ell {α : ℝ} (hα : 0 < α) :
    Tendsto (fun p => noiseLevel α p * parEll p (k p)) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [h.ell_top.eventually_ge_atTop 0] with p hl
    exact mul_nonneg (noiseLevel_nonneg α p) hl
  · filter_upwards [h.L_top.eventually_gt_atTop 0, h.k_pos, eventually_ge_atTop 1] with p hL hk hp
    have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp
    have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hk
    have h2 : parEll p (k p) ≤ log p := by
      refine (log_le_sub_one_of_pos hL).trans ?_
      have : parL p (k p) ≤ log p := by
        unfold parL
        exact log_le_log (by positivity) (div_le_self (by linarith) hkR)
      linarith
    simp only [Function.comp]
    unfold noiseLevel
    rw [rpow_neg (by linarith), div_eq_inv_mul]
    gcongr

theorem kpos_le : ∀ᶠ p in atTop, k p ≤ p := by
  filter_upwards [h.small.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with p h4 h5
  have hpR : (0:ℝ) < p := by exact_mod_cast h5
  rw [div_lt_one hpR] at h4
  exact_mod_cast h4.le

/-- `M ≤ 3 k a ℓ`. -/
theorem cascadeCap_le : ∀ᶠ p in atTop,
    (cascadeCap p (k p) : ℝ) ≤ 3 * k p * parA p (k p) * parEll p (k p) := by
  filter_upwards [h.large.eventually_ge_atTop 1, h.ell_top.eventually_ge_atTop 1,
    h.L_top.eventually_gt_atTop 0] with p h1 h2 h3
  have h4 : 0 < parA p (k p) := by unfold parA; positivity
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  nlinarith

end Regime

/-- The normalization identity `b a √ℓ = 2`. -/
theorem parB_mul_parA {p k : ℕ} (hL : 0 < parL p k) (hl : 0 < parEll p k) :
    parB p k * parA p k * √(parEll p k) = 2 := by
  unfold parB parA
  rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
  rw [show 2 * parL p k * (2 / (parL p k * parEll p k)) * parEll p k = 2^2 by field_simp]
  exact sqrt_sq two_pos.le

/-- The deterministic error of the residual norm divided by `a`, for `m ≤ 3kaℓ`. -/
def shrinkError (η σ L ell a ka : ℝ) : ℝ :=
  2*(η + 300*√3*√(ell/(L*a)) + 4*√6*σ*√(ell/ka)) + 9/2*(a*ell^2) + √101*(√ell/L)

theorem shrinkError_bound {η σ L ell a K m f δ δ' : ℝ} (hσ : 0 ≤ σ) (hL : 1 ≤ L)
    (hl : 1 ≤ ell) (ha : a = √(2/(L*ell))) (hK : 0 < K) (hm : 0 ≤ m) (hmM : m ≤ 3*K*a*ell)
    (hδ : δ ≤ 100/√L) (hδ' : δ' ≤ 100) (hf0 : 0 ≤ f) (hf : f ≤ K/L^3) :
    2*(η*a + 3*δ*√(m/K) + 4*σ*(√(2*m)/K)) + (m/K)^2/2 + √((1+δ')*(f/K)) ≤
      shrinkError η σ L ell a (K*a) * a := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < ell := by linarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha2 : a^2 = 2/(L*ell) := by rw [ha, sq_sqrt (by positivity)]
  have hmK : m/K ≤ 3*a*ell := by rw [div_le_iff₀ hK]; linarith
  have e1 : √(m/K) ≤ √3*√(ell/(L*a))*(√L*a) := by
    refine (sqrt_le_sqrt hmK).trans (le_of_eq ?_)
    rw [← sqrt_mul (by norm_num), ← sqrt_sq ha0.le, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity),
      sqrt_sq ha0.le]
    congr 1; field_simp
  have t1 : 3*δ*√(m/K) ≤ 300*√3*√(ell/(L*a))*a := by
    have hsL : 0 < √L := sqrt_pos.mpr hL0
    calc 3*δ*√(m/K) ≤ 3*(100/√L)*(√3*√(ell/(L*a))*(√L*a)) := by gcongr
      _ = _ := by field_simp; norm_num
  have t2 : 4*σ*(√(2*m)/K) ≤ 4*√6*σ*√(ell/(K*a))*a := by
    have e2 : √(2*m)/K ≤ √6*√(ell/(K*a))*a := by
      rw [← sqrt_mul (by norm_num), ← sqrt_sq ha0.le, ← sqrt_mul (by positivity), sqrt_sq ha0.le]
      rw [div_le_iff₀ hK]
      rw [show √(6*(ell/(K*a))*a^2)*K = √(6*(ell/(K*a))*a^2)*√(K^2) by rw [sqrt_sq hK.le],
        ← sqrt_mul (by positivity)]
      refine sqrt_le_sqrt ?_
      calc 2*m ≤ 2*(3*K*a*ell) := by linarith
        _ = _ := by field_simp; norm_num
    calc _ ≤ 4*σ*(√6*√(ell/(K*a))*a) := by gcongr
      _ = _ := by ring
  have t3 : (m/K)^2/2 ≤ 9/2*(a*ell^2)*a := by
    have : (m/K)^2 ≤ (3*a*ell)^2 := by gcongr
    nlinarith
  have t4 : √((1+δ')*(f/K)) ≤ √101*(√ell/L)*a := by
    have h1 : f/K ≤ 1/L^3 := by
      rw [div_le_iff₀ hK]; calc f ≤ K/L^3 := hf
        _ = _ := by ring
    have h2 : √ell/L*a = √2/(L*√L) := by
      rw [ha, sqrt_div two_pos.le, sqrt_mul hL0.le]
      have : 0 < √L := sqrt_pos.mpr hL0
      have : 0 < √ell := sqrt_pos.mpr hl0
      field_simp
    have h3 : (√2/(L*√L))^2 = 2/L^3 := by
      rw [div_pow, mul_pow, sq_sqrt two_pos.le, sq_sqrt hL0.le]; ring
    calc √((1+δ')*(f/K)) ≤ √(101*(2/L^3)) := by
          refine sqrt_le_sqrt ?_
          have h4 : 0 ≤ f/K := by positivity
          have h5 : 1/L^3 ≤ 2/L^3 := by gcongr; norm_num
          nlinarith
      _ = √101*(√ell/L*a) := by
          rw [sqrt_mul (by norm_num), h2, ← h3, sqrt_sq (by positivity)]
      _ = _ := by ring
  unfold shrinkError
  nlinarith [t1, t2, t3, t4]

theorem shrinkError_tendsto {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) (η : ℝ) :
    Tendsto (fun p => shrinkError η (noiseLevel α p) (parL p (k p)) (parEll p (k p)) (parA p (k p))
      (k p * parA p (k p))) atTop (𝓝 (2*η)) := by
  have t1 : Tendsto (fun p => √(parEll p (k p) / (parL p (k p) * parA p (k p)))) atTop (𝓝 0) := by
    have h1 := (continuous_sqrt.tendsto _).comp (ell_pow_div_sqrtL h.L_top 2)
    rw [sqrt_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun p => sqrt_nonneg _) ?_ h1
    filter_upwards [h.L_top.eventually_gt_atTop 0, h.ell_top.eventually_ge_atTop 1] with p hL hl
    refine sqrt_le_sqrt ?_
    have hsL : 0 < √(parL p (k p)) := sqrt_pos.mpr hL
    have hsl : 0 < √(parEll p (k p)) := sqrt_pos.mpr (by linarith)
    have e1 : parL p (k p) * parA p (k p) = √2*√(parL p (k p))/√(parEll p (k p)) := by
      unfold parA
      rw [sqrt_div two_pos.le, sqrt_mul hL.le]
      field_simp
      rw [sq_sqrt hL.le]
    rw [e1, div_div_eq_mul_div]
    have h2 : √(parEll p (k p)) ≤ parEll p (k p) := by
      nlinarith [mul_self_sqrt (by linarith : 0 ≤ parEll p (k p)), one_le_sqrt.mpr hl]
    have h3 : (1:ℝ) ≤ √2 := one_le_sqrt.mpr one_le_two
    calc _ ≤ parEll p (k p) * parEll p (k p) / (1*√(parL p (k p))) := by gcongr
      _ = _ := by simp only; rw [one_mul, sq]
  have t2 : Tendsto (fun p => noiseLevel α p * √(parEll p (k p) / (k p * parA p (k p)))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun p => mul_nonneg (noiseLevel_nonneg α p) (sqrt_nonneg _))
      ?_ (h.noise_ell hα)
    filter_upwards [h.large.eventually_ge_atTop 1, h.ell_top.eventually_ge_atTop 1] with p h1 hl
    refine mul_le_mul_of_nonneg_left ?_ (noiseLevel_nonneg α p)
    refine sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    exact (div_le_self (by linarith) h1).trans (by nlinarith)
  have t3 := h.a_ell_pow 2
  have t4 : Tendsto (fun p => √(parEll p (k p)) / parL p (k p)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (ell_pow_div_sqrtL h.L_top 1)
    · filter_upwards [h.L_top.eventually_gt_atTop 0] with p hL; positivity
    · filter_upwards [h.L_top.eventually_ge_atTop 1, h.ell_top.eventually_ge_atTop 1] with p hL hl
      have h2 : √(parEll p (k p)) ≤ parEll p (k p) := by
        nlinarith [mul_self_sqrt (by linarith : 0 ≤ parEll p (k p)), one_le_sqrt.mpr hl]
      have h3 : √(parL p (k p)) ≤ parL p (k p) := by
        nlinarith [mul_self_sqrt (by linarith : 0 ≤ parL p (k p)), one_le_sqrt.mpr hL]
      rw [pow_one]
      have : 0 < √(parL p (k p)) := sqrt_pos.mpr (by linarith)
      gcongr
  have h5 := ((((t1.const_mul (300*√3)).const_add η).add (t2.const_mul (4*√6))).const_mul 2).add
    ((t3.const_mul (9/2)).add (t4.const_mul √101))
  simp only [mul_zero, add_zero] at h5
  refine h5.congr fun p => ?_
  unfold shrinkError
  ring

/-- The family of sets over which Lemma 3 is uniform. -/
def Admissible (k : ℕ) (S B F' : Finset (Fin p)) : Prop :=
  B ⊆ S ∧ B.card ≤ cascadeCap p k ∧ Disjoint F' S ∧ (F'.card : ℝ) ≤ k / parL p k ^ 3

/-- The cutoff event of Lemma 3(a) with tolerance `η/√ℓ`. -/
def CutoffEvent (η : ℝ) (k : ℕ) (S : Finset (Fin p)) : Set (Sample n p) :=
  {ω | ∀ B F', Admissible k S B F' →
    |parT p k * ‖screeningResidual ω.1 (observation S ω) (B ∪ F')‖ / √((n:ℝ)*k) -
      (parB p k - (B.card : ℝ)/(k * parA p k) / √(parEll p k))| ≤ η / √(parEll p k)}

theorem gram_whp {k : ℕ → ℕ} (h : Regime k) (α c : ℝ) :
    Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => GramEvent (k p) (noiseLevel α p) S) :=
  gram_concentration (noiseLevel_nonneg α) h.k_top h.small (sampleSize_large h.L_top h.k_pos c)

/-- Lemma 3(a): uniformly over `A = B ∪ F`, `t‖r‖/√(nk) = b - x/√ℓ + o_P(1/√ℓ)`. -/
theorem residual_shrinkage {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) (c : ℝ) {η : ℝ}
    (hη : 0 < η) : Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => CutoffEvent η (k p) S) := by
  have hη8 : 0 < η/16 := by positivity
  refine ((gram_whp h α c).inter (energy_whp h hα c hη8)).mono ?_
  have hs := (shrinkError_tendsto h hα (η/16)).eventually (gt_mem_nhds (show 2*(η/16) < η/4 by linarith))
  have hsa : Tendsto (fun p => 12 * (parEll p (k p) * √(parEll p (k p)) / parB p (k p))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p => parEll p (k p) * √(parEll p (k p)) / parB p (k p)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (ell_pow_div_sqrtL h.L_top 2)
      · filter_upwards [h.ell_top.eventually_ge_atTop 0] with p hl
        unfold parB; positivity
      · filter_upwards [h.L_top.eventually_gt_atTop 0, h.ell_top.eventually_ge_atTop 1] with p hL hl
        have h2 : √(parEll p (k p)) ≤ parEll p (k p) := by
          nlinarith [mul_self_sqrt (by linarith : 0 ≤ parEll p (k p)), one_le_sqrt.mpr hl]
        have h3 : √(parL p (k p)) ≤ parB p (k p) := sqrt_le_sqrt (by linarith)
        have h4 : 0 < √(parL p (k p)) := sqrt_pos.mpr hL
        rw [sq]
        gcongr
    simpa using h1.const_mul 12
  filter_upwards [h.k_pos, h.kpos_le, h.L_top.eventually_ge_atTop 2, h.ell_top.eventually_ge_atTop 1,
    (h.a_ell_pow 0).eventually (gt_mem_nhds one_pos), sampleSize_large h.L_top h.k_pos c,
    h.L_top.eventually_ge_atTop 10000, h.cascadeCap_le, hs, eventually_ge_atTop 1,
    hsa.eventually (gt_mem_nhds (show (0:ℝ) < η/2 by positivity)),
    (tendsto_const_nhds.mul (shrinkError_tendsto h hα (η/16))|>.mul (h.a_ell_pow 0)).eventually
      (gt_mem_nhds (show (1:ℝ) * (2*(η/16)) * 0 < 1 by simp))]
    with p hk hkp hL hl ha1 hn hL4 hM hs hp hsa hE1 S hS ω hω B F' hA
  obtain ⟨hB, hBM, hF, hFc⟩ := hA
  obtain ⟨hG, he⟩ := hω
  have hkR : (0:ℝ) < k p := by exact_mod_cast hk
  have hn0R : (0:ℝ) < sampleSize c p (k p) := by nlinarith
  have hn0 : 0 < sampleSize c p (k p) := by exact_mod_cast hn0R
  set L := parL p (k p) with hLd
  set ell := parEll p (k p) with hld
  set a := parA p (k p) with had
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < ell := by linarith
  have ha0 : 0 < a := (by rw [had]; unfold parA; positivity)
  have hsL : 100 ≤ √L := le_sqrt_of_sq_le (by linarith)
  have hδ := gramDelta_self_le hk hL0 hn
  have hδ1 : gramDelta (sampleSize c p (k p)) (k p) (k p) ≤ 1 :=
    hδ.trans ((div_le_one (by linarith)).mpr hsL)
  have hδ' := gramDelta_full_le hk hkp hn hL0
  have hFk : F'.card ≤ k p := by
    have h1 : (F'.card : ℝ) ≤ k p := hFc.trans (div_le_self hkR.le (one_le_pow₀ (by linarith)))
    exact_mod_cast h1
  have hx := residual_norm_expand hk hn0 (noiseLevel_nonneg α p) hS
    (hG.1 (k p) hk le_rfl S (Subset.refl S) hS.le) hδ1 hG.2.2.1 he hB
    (disjoint_of_subset_left hB hF.symm) (hG.2.1 (k p) hk le_rfl F' hFk)
  have hy := shrinkError_bound (η := η/16) (a := a) (σ := noiseLevel α p) (K := (k p:ℝ)) (m := (B.card : ℝ))
    (f := (F'.card : ℝ)) (noiseLevel_nonneg α p) (by linarith : 1 ≤ L) hl rfl hkR (Nat.cast_nonneg _)
    ((Nat.cast_le.mpr hBM).trans hM) hδ hδ' (Nat.cast_nonneg _) hFc
  have hz := hx.trans hy
  set E := shrinkError (η/16) (noiseLevel α p) L ell a ((k p:ℝ)*a)
  set ρ := ‖screeningResidual ω.1 (observation S ω) (B ∪ F')‖ / √((sampleSize c p (k p) : ℝ)*k p) with hρ
  have hid : parB p (k p) * a * √ell = 2 := parB_mul_parA hL0 hl0
  have hsl : 0 < √ell := sqrt_pos.mpr hl0
  have hb0 : 0 < parB p (k p) := by unfold parB; positivity
  have hbr : parB p (k p) - (B.card : ℝ)/(k p * a) / √ell = parB p (k p) * (1 - (B.card:ℝ)/(2*k p)) := by
    have : parB p (k p) = 2/(a*√ell) := by rw [eq_div_iff (by positivity)]; linarith
    rw [this]; field_simp
  have hρ2 : ρ ≤ 2 := by
    have h1 := (abs_le.mp hz).2
    have h2 : 0 ≤ (B.card:ℝ)/(2*k p) := by positivity
    rw [pow_zero, mul_one, one_mul] at hE1
    linarith
  have hρ0 : 0 ≤ ρ := by positivity
  rw [hbr, mul_div_assoc, ← hρ, le_div_iff₀ hsl]
  have hsplit : parT p (k p) * ρ - parB p (k p) * (1 - (B.card:ℝ)/(2*k p)) =
      6*ell/parB p (k p) * ρ + parB p (k p) * (ρ - (1 - (B.card:ℝ)/(2*k p))) := by
    unfold parT; ring
  rw [hsplit]
  calc _ ≤ (6*ell/parB p (k p) * 2 + parB p (k p) * (E*a)) * √ell := by
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hsl.le
        rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos hb0]
        gcongr
    _ = 12 * (ell*√ell/parB p (k p)) + (parB p (k p) * a * √ell) * E := by ring
    _ ≤ η/2 + 2*(η/4) := by rw [hid]; gcongr
    _ = η := by ring

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
