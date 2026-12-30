import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Model
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.GramScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Asymptotic consequences of `k = o(p)` and `ka → ∞`. -/

open Real Filter
open scoped Topology

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

/-- A property that holds eventually along every selection holds eventually for all choices. -/
theorem eventually_forall_of_seq {α : ℕ → Type*} [∀ p, Nonempty (α p)] {P : ∀ p, α p → Prop}
    (h : ∀ x : ∀ p, α p, ∀ᶠ p in atTop, P p (x p)) : ∀ᶠ p in atTop, ∀ a, P p a := by
  classical
  let x : ∀ p, α p := fun p => if hp : ∃ a, ¬ P p a then hp.choose else Classical.arbitrary _
  filter_upwards [h x] with p hp a
  by_contra hno
  have he : ∃ a, ¬ P p a := ⟨a, hno⟩
  simp only [x, he, dif_pos] at hp
  exact he.choose_spec hp

theorem log_pow_div_sqrt (m : ℕ) : Tendsto (fun x : ℝ => log x ^ m / √x) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (m:ℝ) (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  refine h1.congr' ?_
  filter_upwards with x
  rw [rpow_natCast, sqrt_eq_rpow]

/-- The scaling of Theorems 1 and 2: `k = o(p)` and `k a → ∞`. -/
structure Regime (k : ℕ → ℕ) : Prop where
  small : Tendsto (fun p => (k p : ℝ) / p) atTop (𝓝 0)
  large : Tendsto (fun p => (k p : ℝ) * parA p (k p)) atTop atTop

/-- `L → ∞` whenever `k = o(p)` and `k ≥ 1` eventually. -/
theorem parL_tendsto {k : ℕ → ℕ} (hs : Tendsto (fun p => (k p : ℝ) / p) atTop (𝓝 0))
    (h1 : ∀ᶠ p in atTop, 1 ≤ k p) : Tendsto (fun p => parL p (k p)) atTop atTop := by
  have h2 : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs, ?_⟩
    filter_upwards [h1, eventually_ge_atTop 1] with p hk hp
    have h3 : (0:ℝ) < k p := by exact_mod_cast hk
    have h4 : (0:ℝ) < p := by exact_mod_cast hp
    exact div_pos h3 h4
  have h3 := tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h2)
  refine h3.congr fun p => ?_
  simp [parL, Function.comp]

/-! ### Facts that hold as soon as `L → ∞` -/

section LogScale
variable {k : ℕ → ℕ} (hL : Tendsto (fun p => parL p (k p)) atTop atTop)
include hL

theorem parEll_tendsto : Tendsto (fun p => parEll p (k p)) atTop atTop := tendsto_log_atTop.comp hL

theorem ell_pow_div_sqrtL (m : ℕ) :
    Tendsto (fun p => parEll p (k p) ^ m / √(parL p (k p))) atTop (𝓝 0) :=
  (log_pow_div_sqrt m).comp hL

theorem parB_tendsto : Tendsto (fun p => parB p (k p)) atTop atTop :=
  tendsto_sqrt_atTop.comp (hL.const_mul_atTop two_pos)

theorem sqrt_ell_tendsto : Tendsto (fun p => √(parEll p (k p))) atTop atTop :=
  tendsto_sqrt_atTop.comp (parEll_tendsto hL)

/-- `√(ℓ+c)/√ℓ → 1`. -/
theorem sqrt_ell_add_div (c : ℝ) :
    Tendsto (fun p => √(parEll p (k p) + c) / √(parEll p (k p))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => √(1 + c/x)) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 + c/x) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 := (continuous_sqrt.tendsto _).comp h
    rw [add_zero, sqrt_one] at h2
    exact h2
  refine (h1.comp (parEll_tendsto hL)).congr' ?_
  filter_upwards [(parEll_tendsto hL).eventually_gt_atTop 0,
    (parEll_tendsto hL).eventually_ge_atTop (-c)] with p h2 h3
  simp only [Function.comp]
  rw [← sqrt_div (by linarith)]
  congr 1
  field_simp

/-- `√(ℓ+c)/b → 0`. -/
theorem sqrt_ell_add_div_b (c : ℝ) :
    Tendsto (fun p => √(parEll p (k p) + c) / parB p (k p)) atTop (𝓝 0) := by
  have h1 := (sqrt_ell_add_div hL c).mul (ell_pow_div_sqrtL hL 1)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun p => by unfold parB; positivity) ?_ h1
  filter_upwards [(parEll_tendsto hL).eventually_ge_atTop 1, hL.eventually_gt_atTop 0] with p h2 h3
  have h4 : 1 ≤ √(parEll p (k p)) := one_le_sqrt.mpr h2
  have h5 : √(parL p (k p)) ≤ parB p (k p) := sqrt_le_sqrt (by linarith)
  have h6 : 0 < √(parL p (k p)) := sqrt_pos.mpr h3
  have h7 : √(parEll p (k p)) * √(parEll p (k p)) = parEll p (k p) := mul_self_sqrt (by linarith)
  calc √(parEll p (k p) + c) / parB p (k p) ≤ √(parEll p (k p) + c) / √(parL p (k p)) := by gcongr
    _ ≤ (√(parEll p (k p) + c) * √(parEll p (k p))) / √(parL p (k p)) := by
        gcongr
        exact le_mul_of_one_le_right (sqrt_nonneg _) h4
    _ = _ := by
        rw [pow_one, div_mul_div_comm]
        rw [div_eq_div_iff h6.ne' (by positivity)]
        calc _ = √(parEll p (k p) + c) * (√(parEll p (k p)) * √(parEll p (k p))) * √(parL p (k p)) := by ring
          _ = _ := by rw [h7]

/-- The base `v = b - √(ℓ+c)` of the sample size. -/
theorem base_div_b (c : ℝ) :
    Tendsto (fun p => (parB p (k p) - √(parEll p (k p) + c)) / parB p (k p)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (sqrt_ell_add_div_b hL c)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(parB_tendsto hL).eventually_gt_atTop 0] with p hp
  field_simp

end LogScale

namespace Regime
variable {k : ℕ → ℕ} (h : Regime k)
include h

theorem k_pos : ∀ᶠ p in atTop, 1 ≤ k p := by
  filter_upwards [h.large.eventually_gt_atTop 0] with p hp
  rcases Nat.eq_zero_or_pos (k p) with h0 | h0
  · rw [h0] at hp; simp at hp
  · exact h0

theorem L_top : Tendsto (fun p => parL p (k p)) atTop atTop := parL_tendsto h.small h.k_pos

theorem ell_top : Tendsto (fun p => parEll p (k p)) atTop atTop := parEll_tendsto h.L_top

/-- `k / (√L √ℓ) → ∞`. -/
theorem k_div_top : Tendsto (fun p => (k p : ℝ) / (√(parL p (k p)) * √(parEll p (k p)))) atTop atTop := by
  have h1 := h.large.atTop_div_const (sqrt_pos.mpr (two_pos (α := ℝ)))
  refine h1.congr' ?_
  filter_upwards [h.L_top.eventually_gt_atTop 0, h.ell_top.eventually_gt_atTop 0] with p hL hl
  unfold parA
  rw [sqrt_div two_pos.le, sqrt_mul hL.le]
  have : √(2:ℝ) ≠ 0 := by positivity
  field_simp

theorem kR_top : Tendsto (fun p => (k p : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ h.k_div_top
  filter_upwards [h.L_top.eventually_ge_atTop 1, h.ell_top.eventually_ge_atTop 1] with p hL hl
  refine div_le_self (Nat.cast_nonneg _) ?_
  have h1 := one_le_sqrt.mpr hL
  have h2 := one_le_sqrt.mpr hl
  nlinarith

theorem k_top : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp h.kR_top

/-- `ℓ^m / k → 0` for every `m`. -/
theorem ell_pow_div_k (m : ℕ) : Tendsto (fun p => parEll p (k p) ^ m / (k p : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (ell_pow_div_sqrtL h.L_top m)
  · filter_upwards [h.ell_top.eventually_ge_atTop 0] with p hl
    positivity
  · filter_upwards [h.k_div_top.eventually_ge_atTop 1, h.L_top.eventually_gt_atTop 0,
      h.ell_top.eventually_ge_atTop 1] with p h1 hL hl
    have h2 : 0 < √(parL p (k p)) := sqrt_pos.mpr hL
    have h3 : 1 ≤ √(parEll p (k p)) := one_le_sqrt.mpr hl
    rw [le_div_iff₀ (by positivity), one_mul] at h1
    have h4 : √(parL p (k p)) ≤ k p := (le_mul_of_one_le_right h2.le h3).trans h1
    gcongr

/-- `ℓ^m/√k → 0`. -/
theorem ell_pow_div_sqrt_k (m : ℕ) :
    Tendsto (fun p => parEll p (k p) ^ m / √(k p : ℝ)) atTop (𝓝 0) := by
  have h1 := (continuous_sqrt.tendsto _).comp (h.ell_pow_div_k (2*m))
  rw [sqrt_zero] at h1
  refine h1.congr' ?_
  filter_upwards [h.ell_top.eventually_ge_atTop 0] with p hl
  simp only [Function.comp]
  rw [sqrt_div (by positivity), mul_comm 2 m, pow_mul, sqrt_sq (by positivity)]

end Regime

/-! ### The sample size -/

section SampleSize
variable {c : ℝ} {p k : ℕ}

theorem sampleSize_ge (c : ℝ) (p k : ℕ) :
    (k:ℝ) * (parB p k - √(parEll p k + c))^2 ≤ sampleSize c p k := Nat.le_ceil _

theorem sampleSize_lt (c : ℝ) (p k : ℕ) :
    (sampleSize c p k : ℝ) < (k:ℝ) * (parB p k - √(parEll p k + c))^2 + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-- `v ≤ μ ≤ v + 1/v` for the base `v > 0`. -/
theorem parMu_bounds (hk : 1 ≤ k) (hv : 0 < parB p k - √(parEll p k + c)) :
    parB p k - √(parEll p k + c) ≤ parMu (sampleSize c p k) k ∧
    parMu (sampleSize c p k) k ≤ parB p k - √(parEll p k + c) + 1/(parB p k - √(parEll p k + c)) := by
  set v := parB p k - √(parEll p k + c)
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  unfold parMu
  constructor
  · refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hk0]
    linarith [sampleSize_ge c p k]
  · refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hk0]
    have h1 := sampleSize_lt c p k
    have h2 : (v + 1/v)^2 = v^2 + 2 + (1/v)^2 := by field_simp; ring
    rw [h2]
    have h3 : 0 ≤ (1/v)^2 := sq_nonneg _
    nlinarith

end SampleSize

section SampleSeq
variable {k : ℕ → ℕ} (hL : Tendsto (fun p => parL p (k p)) atTop atTop)
  (hk : ∀ᶠ p in atTop, 1 ≤ k p) (c : ℝ)
include hL

theorem base_tendsto : Tendsto (fun p => parB p (k p) - √(parEll p (k p) + c)) atTop atTop := by
  have h := (base_div_b hL c).pos_mul_atTop one_pos (parB_tendsto hL)
  refine h.congr' ?_
  filter_upwards [(parB_tendsto hL).eventually_gt_atTop 0] with p hp
  field_simp

include hk

/-- `√ℓ (μ - (b - √(ℓ+c))) → 0`. -/
theorem mu_shift : Tendsto (fun p => √(parEll p (k p)) *
    (parMu (sampleSize c p (k p)) (k p) - (parB p (k p) - √(parEll p (k p) + c)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun p => √(parEll p (k p)) / (parB p (k p) - √(parEll p (k p) + c))) atTop (𝓝 0) := by
    have e1 := (sqrt_ell_add_div_b hL 0).div (base_div_b hL c) one_ne_zero
    rw [zero_div] at e1
    refine e1.congr' ?_
    filter_upwards [(parB_tendsto hL).eventually_gt_atTop 0,
      (base_tendsto hL c).eventually_gt_atTop 0] with p hb hv
    simp only [Pi.div_apply, add_zero]
    field_simp
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hk, (base_tendsto hL c).eventually_gt_atTop 0] with p hk1 hv
    exact mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (parMu_bounds hk1 hv).1)
  · filter_upwards [hk, (base_tendsto hL c).eventually_gt_atTop 0] with p hk1 hv
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    linarith [(parMu_bounds hk1 hv).2]

/-- `μ/b → 1`. -/
theorem mu_div_b : Tendsto (fun p => parMu (sampleSize c p (k p)) (k p) / parB p (k p)) atTop (𝓝 1) := by
  have h1 := (mu_shift hL hk c).div_atTop
    ((sqrt_ell_tendsto hL).atTop_mul_atTop₀ (parB_tendsto hL))
  have h2 := h1.add (base_div_b hL c)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [(parB_tendsto hL).eventually_gt_atTop 0,
    (sqrt_ell_tendsto hL).eventually_gt_atTop 0] with p hb hl
  field_simp
  ring

/-- `n/(kL) → 2`. -/
theorem sampleSize_ratio :
    Tendsto (fun p => (sampleSize c p (k p) : ℝ) / (k p * parL p (k p))) atTop (𝓝 2) := by
  have h1 := ((mu_div_b hL hk c).pow 2).const_mul 2
  rw [one_pow, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0, hk] with p hp hk1
  have hk0 : (0:ℝ) < k p := by exact_mod_cast hk1
  rw [div_pow]
  unfold parMu parB
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
  field_simp

/-- Eventually `n ≥ k (L+1)`, so Lemma 1 applies. -/
theorem sampleSize_large :
    ∀ᶠ p in atTop, (k p : ℝ) * (parL p (k p) + 1) ≤ sampleSize c p (k p) := by
  filter_upwards [(sampleSize_ratio hL hk c).eventually (lt_mem_nhds (show (3/2:ℝ) < 2 by norm_num)),
    hL.eventually_ge_atTop 2, hk] with p h1 h2 hk1
  have hk0 : (0:ℝ) < k p := by exact_mod_cast hk1
  rw [lt_div_iff₀ (by positivity)] at h1
  nlinarith

end SampleSeq

/-- `σ = p^{-α}` lies in `(0,1]` for `p ≥ 1`, and tends to zero. -/
theorem noiseLevel_pos (α : ℝ) {p : ℕ} (hp : 1 ≤ p) : 0 < noiseLevel α p :=
  rpow_pos_of_pos (by exact_mod_cast hp) _

theorem noiseLevel_nonneg (α : ℝ) (p : ℕ) : 0 ≤ noiseLevel α p := rpow_nonneg (Nat.cast_nonneg p) _

theorem noiseLevel_le_one {α : ℝ} (hα : 0 < α) {p : ℕ} (hp : 1 ≤ p) : noiseLevel α p ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith)

theorem noiseLevel_tendsto {α : ℝ} (hα : 0 < α) : Tendsto (noiseLevel α) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
