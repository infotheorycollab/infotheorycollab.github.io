import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.Defs
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.GaussianTools
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.SmoothMax
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ComponentTails

/-!
# Lindeberg Replacement Step for Lemma 1 (`lem:compare`)

This module proves:
1. Derivative, Hessian `ℓ¹`, and third-order Taylor remainder bounds for the composite
   smooth test function `Ψ(y) = smoothCutoff ((smoothMax β y - u) / δ)`.
2. A general sub-Gaussian cube-of-maximum moment bound
   `E[max_j |X_j|³] ≤ 28 σ³ (2 log(2m) + 2)^{3/2}`.
3. Step 1 of Lemma 1 (`lindeberg_smooth_diff`): replacing the `N` independent triples
   `(Re s_i, Im s_i, |s_i|² - 1)` one by one with independent centered Gaussian triples of
   covariance `diag(1/2, 1/2, v)` changes `E[Ψ(Q)]` by at most
   `C(μ) * (1/δ³ + β/δ² + β²/δ) * (2 log(2m) + 2)^{3/2} / √N`.
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Composite Smooth Test Function `Ψ = f ∘ F` -/

/-- Rescaled smooth cutoff applied to the smooth maximum:
`psiCutoff u δ β y = smoothCutoff ((smoothMax β y - u) / δ)`. -/
def psiCutoff {m : ℕ} (u δ β : ℝ) (y : Fin m → ℝ) : ℝ :=
  smoothCutoff ((smoothMax β y - u) / δ)

/-- First directional derivative of `smoothMax β` at `y` along `w`. -/
def smDir1 {m : ℕ} (β : ℝ) (y w : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, softmaxW β y k * w k

/-- Second directional derivative of `smoothMax β` at `y` along `w`. -/
def smDir2 {m : ℕ} (β : ℝ) (y w : Fin m → ℝ) : ℝ :=
  β * ∑ k : Fin m, softmaxW β y k * (w k - smDir1 β y w) ^ 2

/-- Third directional derivative of `smoothMax β` at `y` along `w`. -/
def smDir3 {m : ℕ} (β : ℝ) (y w : Fin m → ℝ) : ℝ :=
  β ^ 2 * ∑ k : Fin m, softmaxW β y k * (w k - smDir1 β y w) ^ 3

/-- First directional derivative of `psiCutoff u δ β` at `y` along `w`. -/
def psiCutoff1 {m : ℕ} (u δ β : ℝ) (y w : Fin m → ℝ) : ℝ :=
  smoothCutoff1 ((smoothMax β y - u) / δ) * (smDir1 β y w / δ)

/-- Second directional derivative of `psiCutoff u δ β` at `y` along `w`. -/
def psiCutoff2 {m : ℕ} (u δ β : ℝ) (y w : Fin m → ℝ) : ℝ :=
  smoothCutoff2 ((smoothMax β y - u) / δ) * (smDir1 β y w / δ) ^ 2 +
    smoothCutoff1 ((smoothMax β y - u) / δ) * (smDir2 β y w / δ)

/-- Third directional derivative of `psiCutoff u δ β` at `y` along `w`. -/
def psiCutoff3 {m : ℕ} (u δ β : ℝ) (y w : Fin m → ℝ) : ℝ :=
  smoothCutoff3 ((smoothMax β y - u) / δ) * (smDir1 β y w / δ) ^ 3 +
    3 * smoothCutoff2 ((smoothMax β y - u) / δ) *
      (smDir1 β y w / δ) * (smDir2 β y w / δ) +
    smoothCutoff1 ((smoothMax β y - u) / δ) * (smDir3 β y w / δ)

/-- Hessian entry `∂²Ψ / ∂y_j ∂y_k` of `psiCutoff u δ β` at `y`. -/
def psiHess {m : ℕ} (u δ β : ℝ) (y : Fin m → ℝ) (j k : Fin m) : ℝ :=
  smoothCutoff2 ((smoothMax β y - u) / δ) * (softmaxW β y j * softmaxW β y k / δ ^ 2) +
    smoothCutoff1 ((smoothMax β y - u) / δ) * (smoothMaxHess β y j k / δ)

lemma psiCutoff_mem_Icc {m : ℕ} (u δ β : ℝ) (y : Fin m → ℝ) :
    psiCutoff u δ β y ∈ Set.Icc (0 : ℝ) 1 :=
  smoothCutoff_mem_Icc _

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_smoothMax {m : ℕ} (hm : 0 < m) (β : ℝ) :
    Continuous (smoothMax (m := m) β) := by
  unfold smoothMax
  refine continuous_const.mul (Continuous.log ?_ fun y => (sum_exp_pos hm β y).ne')
  exact continuous_finset_sum' Finset.univ (fun j (y : Fin m → ℝ) => Real.exp (β * y j))
    fun j _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))

lemma continuous_softmaxW {m : ℕ} (hm : 0 < m) (β : ℝ) (j : Fin m) :
    Continuous (fun y : Fin m → ℝ => softmaxW β y j) := by
  unfold softmaxW
  refine Continuous.div (Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))) ?_
    (fun y => (sum_exp_pos hm β y).ne')
  exact continuous_finset_sum' Finset.univ (fun k (y : Fin m → ℝ) => Real.exp (β * y k))
    fun k _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply k))

lemma continuous_smoothCutoff3 : Continuous smoothCutoff3 := by
  have heq : smoothCutoff3 = fun x : ℝ =>
      -840 * max 0 (min 1 x) + 5040 * (max 0 (min 1 x)) ^ 2 -
        8400 * (max 0 (min 1 x)) ^ 3 + 4200 * (max 0 (min 1 x)) ^ 4 := by
    funext x
    unfold smoothCutoff3
    split_ifs with h0 h1
    · have ht : max (0 : ℝ) (min 1 x) = 0 := by
        rw [min_eq_right (by linarith), max_eq_left h0]
      simp [ht]
    · have ht : max (0 : ℝ) (min 1 x) = 1 := by
        rw [min_eq_left h1, max_eq_right (by norm_num)]
      simp [ht]; norm_num
    · push Not at h0 h1
      have ht : max (0 : ℝ) (min 1 x) = x := by
        rw [min_eq_right h1.le, max_eq_right h0.le]
      simp [ht]
  rw [heq]
  have hc : Continuous (fun x : ℝ => max (0 : ℝ) (min (1 : ℝ) x)) :=
    Continuous.max continuous_const (Continuous.min continuous_const continuous_id)
  exact (((continuous_const.mul hc).add
    (continuous_const.mul (hc.pow 2))).sub
    (continuous_const.mul (hc.pow 3))).add
    (continuous_const.mul (hc.pow 4))

lemma psiCutoff_continuous {m : ℕ} (hm : 0 < m) (u δ β : ℝ) :
    Continuous (psiCutoff (m := m) u δ β) := by
  have hsc : Continuous smoothCutoff :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothCutoff x).continuousAt
  exact hsc.comp (((continuous_smoothMax hm β).sub continuous_const).div_const δ)

lemma hasDerivAt_psiCutoff_dir1 {m : ℕ} (hm : 0 < m) (u δ : ℝ) {β : ℝ} (hβ : 0 < β)
    (y w : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s => psiCutoff u δ β (fun k => y k + s * w k))
      (psiCutoff1 u δ β (fun k => y k + t * w k) w) t := by
  have h1 : HasDerivAt (fun s => (smoothMax β (fun k => y k + s * w k) - u) / δ)
      (smDir1 β (fun k => y k + t * w k) w / δ) t := by
    exact ((hasDerivAt_smoothMax_dir1 hm hβ y w t).sub_const u).div_const δ
  exact (hasDerivAt_smoothCutoff _).comp t h1

lemma hasDerivAt_psiCutoff_dir2 {m : ℕ} (hm : 0 < m) (u δ : ℝ) {β : ℝ} (hβ : 0 < β)
    (y w : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s => psiCutoff1 u δ β (fun k => y k + s * w k) w)
      (psiCutoff2 u δ β (fun k => y k + t * w k) w) t := by
  have hz : HasDerivAt (fun s => (smoothMax β (fun k => y k + s * w k) - u) / δ)
      (smDir1 β (fun k => y k + t * w k) w / δ) t :=
    ((hasDerivAt_smoothMax_dir1 hm hβ y w t).sub_const u).div_const δ
  have hf1 : HasDerivAt (fun s => smoothCutoff1 ((smoothMax β (fun k => y k + s * w k) - u) / δ))
      (smoothCutoff2 ((smoothMax β (fun k => y k + t * w k) - u) / δ) *
        (smDir1 β (fun k => y k + t * w k) w / δ)) t :=
    (hasDerivAt_smoothCutoff1 _).comp t hz
  have hF1 : HasDerivAt (fun s => smDir1 β (fun k => y k + s * w k) w / δ)
      (smDir2 β (fun k => y k + t * w k) w / δ) t :=
    (hasDerivAt_smoothMax_dir2 hm β y w t).div_const δ
  exact (hf1.mul hF1).congr_deriv (by unfold psiCutoff2; ring)

lemma hasDerivAt_psiCutoff_dir3 {m : ℕ} (hm : 0 < m) (u δ : ℝ) {β : ℝ} (hβ : 0 < β)
    (y w : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s => psiCutoff2 u δ β (fun k => y k + s * w k) w)
      (psiCutoff3 u δ β (fun k => y k + t * w k) w) t := by
  have hz : HasDerivAt (fun s => (smoothMax β (fun k => y k + s * w k) - u) / δ)
      (smDir1 β (fun k => y k + t * w k) w / δ) t :=
    ((hasDerivAt_smoothMax_dir1 hm hβ y w t).sub_const u).div_const δ
  have hf1 : HasDerivAt (fun s => smoothCutoff1 ((smoothMax β (fun k => y k + s * w k) - u) / δ))
      (smoothCutoff2 ((smoothMax β (fun k => y k + t * w k) - u) / δ) *
        (smDir1 β (fun k => y k + t * w k) w / δ)) t :=
    (hasDerivAt_smoothCutoff1 _).comp t hz
  have hf2 : HasDerivAt (fun s => smoothCutoff2 ((smoothMax β (fun k => y k + s * w k) - u) / δ))
      (smoothCutoff3 ((smoothMax β (fun k => y k + t * w k) - u) / δ) *
        (smDir1 β (fun k => y k + t * w k) w / δ)) t :=
    (hasDerivAt_smoothCutoff2 _).comp t hz
  have hF1 : HasDerivAt (fun s => smDir1 β (fun k => y k + s * w k) w / δ)
      (smDir2 β (fun k => y k + t * w k) w / δ) t :=
    (hasDerivAt_smoothMax_dir2 hm β y w t).div_const δ
  have hF1sq : HasDerivAt (fun s => (smDir1 β (fun k => y k + s * w k) w / δ) ^ 2)
      (2 * (smDir1 β (fun k => y k + t * w k) w / δ) *
        (smDir2 β (fun k => y k + t * w k) w / δ)) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (smDir1 β (fun k => y k + t * w k) w / δ))
        (smDir1 β (fun k => y k + t * w k) w / δ) := by
      simpa using hasDerivAt_pow 2 (smDir1 β (fun k => y k + t * w k) w / δ)
    exact hp.comp t hF1
  have hF2 : HasDerivAt (fun s => smDir2 β (fun k => y k + s * w k) w / δ)
      (smDir3 β (fun k => y k + t * w k) w / δ) t :=
    (hasDerivAt_smoothMax_dir3 hm β y w t).div_const δ
  exact ((hf2.mul hF1sq).add (hf1.mul hF2)).congr_deriv (by unfold psiCutoff3; ring)

lemma psiCutoff2_eq_sum_psiHess {m : ℕ} (hm : 0 < m) (u δ β : ℝ) (y w : Fin m → ℝ) :
    psiCutoff2 u δ β y w = ∑ j : Fin m, ∑ k : Fin m, psiHess u δ β y j k * w j * w k := by
  have h1 : (smDir1 β y w / δ) ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m, (softmaxW β y j * softmaxW β y k / δ ^ 2) * w j * w k := by
    unfold smDir1
    have hsq : (∑ j : Fin m, softmaxW β y j * w j) ^ 2 =
        ∑ j : Fin m, ∑ k : Fin m, (softmaxW β y j * w j) * (softmaxW β y k * w k) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    rw [div_pow, hsq, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : smDir2 β y w = ∑ j : Fin m, ∑ k : Fin m, smoothMaxHess β y j k * w j * w k := by
    unfold smDir2 smoothMaxHess smDir1
    have hA : ∑ j : Fin m, ∑ k : Fin m,
        β * ((if j = k then softmaxW β y j else 0) - softmaxW β y j * softmaxW β y k) * w j * w k =
        β * (∑ j : Fin m, softmaxW β y j * w j ^ 2 - (∑ j : Fin m, softmaxW β y j * w j) ^ 2) := by
      have hdiag : ∑ j : Fin m, ∑ k : Fin m, (if j = k then softmaxW β y j else 0) * w j * w k =
          ∑ j : Fin m, softmaxW β y j * w j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have : ∀ k : Fin m, (if j = k then softmaxW β y j else 0) * w j * w k =
            if k = j then softmaxW β y j * w j ^ 2 else 0 := by
          intro k; by_cases hjk : j = k
          · subst hjk; simp [sq]; ring
          · have hkj : k ≠ j := Ne.symm hjk; simp [hjk, hkj]
        simp_rw [this]; simp
      have hoff : ∑ j : Fin m, ∑ k : Fin m, (softmaxW β y j * softmaxW β y k) * w j * w k =
          (∑ j : Fin m, softmaxW β y j * w j) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [← hdiag, ← hoff, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hA]
    congr 1
    let μ₁ := ∑ k : Fin m, softmaxW β y k * w k
    have hexp : ∑ k : Fin m, softmaxW β y k * (w k - μ₁) ^ 2 =
        ∑ k : Fin m, softmaxW β y k * w k ^ 2 - 2 * μ₁ * (∑ k : Fin m, softmaxW β y k * w k) +
          μ₁ ^ 2 * ∑ k : Fin m, softmaxW β y k := by
      have hterm : ∀ k : Fin m, softmaxW β y k * (w k - μ₁) ^ 2 =
          softmaxW β y k * w k ^ 2 - (2 * μ₁) * (softmaxW β y k * w k) +
            μ₁ ^ 2 * softmaxW β y k := fun k => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, sum_softmaxW hm β y, mul_one]
    change ∑ k : Fin m, softmaxW β y k * w k ^ 2 - 2 * μ₁ * μ₁ + μ₁ ^ 2 =
      ∑ k : Fin m, softmaxW β y k * w k ^ 2 - μ₁ ^ 2
    ring
  unfold psiCutoff2 psiHess
  rw [h1, h2]
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- `ℓ¹` bound on the Hessian of `psiCutoff`:
`∑_{j,k} |Ψ_{jk}(y)| ≤ 5040 / δ² + 8 β / δ`. -/
lemma sum_abs_psiHess_le {m : ℕ} (hm : 0 < m) (u : ℝ) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (y : Fin m → ℝ) :
    ∑ j : Fin m, ∑ k : Fin m, |psiHess u δ β y j k| ≤ 5040 / δ ^ 2 + 8 * β / δ := by
  have h1 : ∀ j k : Fin m, |psiHess u δ β y j k| ≤
      5040 * (softmaxW β y j * softmaxW β y k / δ ^ 2) +
        4 * (|smoothMaxHess β y j k| / δ) := by
    intro j k
    unfold psiHess
    calc |smoothCutoff2 ((smoothMax β y - u) / δ) * (softmaxW β y j * softmaxW β y k / δ ^ 2) +
            smoothCutoff1 ((smoothMax β y - u) / δ) * (smoothMaxHess β y j k / δ)|
        ≤ |smoothCutoff2 ((smoothMax β y - u) / δ) * (softmaxW β y j * softmaxW β y k / δ ^ 2)| +
            |smoothCutoff1 ((smoothMax β y - u) / δ) * (smoothMaxHess β y j k / δ)| :=
          abs_add_le _ _
      _ = |smoothCutoff2 ((smoothMax β y - u) / δ)| * (softmaxW β y j * softmaxW β y k / δ ^ 2) +
            |smoothCutoff1 ((smoothMax β y - u) / δ)| * (|smoothMaxHess β y j k| / δ) := by
          rw [abs_mul, abs_mul,
              abs_of_nonneg (div_nonneg (mul_nonneg (softmaxW_nonneg hm β y j)
                (softmaxW_nonneg hm β y k)) (sq_nonneg δ)),
              abs_div, abs_of_pos hδ]
      _ ≤ 5040 * (softmaxW β y j * softmaxW β y k / δ ^ 2) +
            4 * (|smoothMaxHess β y j k| / δ) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right (abs_smoothCutoff2_le _)
              (div_nonneg (mul_nonneg (softmaxW_nonneg hm β y j) (softmaxW_nonneg hm β y k))
                (sq_nonneg δ)))
            (mul_le_mul_of_nonneg_right (abs_smoothCutoff1_le _)
              (div_nonneg (abs_nonneg _) hδ.le))
  calc ∑ j : Fin m, ∑ k : Fin m, |psiHess u δ β y j k|
      ≤ ∑ j : Fin m, ∑ k : Fin m,
          (5040 * (softmaxW β y j * softmaxW β y k / δ ^ 2) +
            4 * (|smoothMaxHess β y j k| / δ)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h1 j k
    _ = 5040 * ((∑ j : Fin m, ∑ k : Fin m, softmaxW β y j * softmaxW β y k) / δ ^ 2) +
          4 * ((∑ j : Fin m, ∑ k : Fin m, |smoothMaxHess β y j k|) / δ) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_div, Finset.mul_sum]
        · rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_div, Finset.mul_sum]
    _ ≤ 5040 * (1 / δ ^ 2) + 4 * ((2 * β) / δ) := by
        have hsumW : ∑ j : Fin m, ∑ k : Fin m, softmaxW β y j * softmaxW β y k = 1 := by
          have hinner : ∀ j : Fin m, ∑ k : Fin m, softmaxW β y j * softmaxW β y k = softmaxW β y j :=
            fun j => by rw [← Finset.mul_sum, sum_softmaxW hm β y, mul_one]
          simp_rw [hinner, sum_softmaxW hm β y]
        rw [hsumW]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sum_abs_smoothMaxHess_le hm hβ y) hδ.le)
          (by norm_num : (0 : ℝ) ≤ 4))
    _ = 5040 / δ ^ 2 + 8 * β / δ := by ring

private lemma abs_smDir1_le {m : ℕ} (hm : 0 < m) (β : ℝ) {W : ℝ}
    (y w : Fin m → ℝ) (hw : ∀ j, |w j| ≤ W) :
    |smDir1 β y w| ≤ W := by
  unfold smDir1
  calc |∑ k : Fin m, softmaxW β y k * w k|
      ≤ ∑ k : Fin m, |softmaxW β y k * w k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin m, softmaxW β y k * W := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (softmaxW_nonneg hm β y k)]
        exact mul_le_mul_of_nonneg_left (hw k) (softmaxW_nonneg hm β y k)
    _ = (∑ k : Fin m, softmaxW β y k) * W := by rw [← Finset.sum_mul]
    _ = W := by rw [sum_softmaxW hm β y, one_mul]

private lemma abs_smDir2_le {m : ℕ} (hm : 0 < m) {β W : ℝ} (hβ : 0 < β)
    (y w : Fin m → ℝ) (hw : ∀ j, |w j| ≤ W) :
    |smDir2 β y w| ≤ 4 * β * W ^ 2 := by
  have hF1 := abs_smDir1_le hm β y w hw
  have hdiff : ∀ k : Fin m, |w k - smDir1 β y w| ≤ 2 * W := fun k => by
    calc |w k - smDir1 β y w| ≤ |w k| + |smDir1 β y w| := abs_sub _ _
      _ ≤ W + W := add_le_add (hw k) hF1
      _ = 2 * W := by ring
  unfold smDir2
  rw [abs_mul, abs_of_pos hβ]
  calc β * |∑ k : Fin m, softmaxW β y k * (w k - smDir1 β y w) ^ 2|
      ≤ β * ∑ k : Fin m, |softmaxW β y k * (w k - smDir1 β y w) ^ 2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ.le
    _ ≤ β * ∑ k : Fin m, softmaxW β y k * (2 * W) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hβ.le
        rw [abs_mul, abs_of_nonneg (softmaxW_nonneg hm β y k), abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (softmaxW_nonneg hm β y k)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff k) 2
    _ = β * ((∑ k : Fin m, softmaxW β y k) * (2 * W) ^ 2) := by rw [← Finset.sum_mul]
    _ = 4 * β * W ^ 2 := by rw [sum_softmaxW hm β y, one_mul]; ring

private lemma abs_smDir3_le {m : ℕ} (hm : 0 < m) {β W : ℝ}
    (y w : Fin m → ℝ) (hw : ∀ j, |w j| ≤ W) :
    |smDir3 β y w| ≤ 8 * β ^ 2 * W ^ 3 := by
  have hF1 := abs_smDir1_le hm β y w hw
  have hdiff : ∀ k : Fin m, |w k - smDir1 β y w| ≤ 2 * W := fun k => by
    calc |w k - smDir1 β y w| ≤ |w k| + |smDir1 β y w| := abs_sub _ _
      _ ≤ W + W := add_le_add (hw k) hF1
      _ = 2 * W := by ring
  unfold smDir3
  rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
  calc β ^ 2 * |∑ k : Fin m, softmaxW β y k * (w k - smDir1 β y w) ^ 3|
      ≤ β ^ 2 * ∑ k : Fin m, |softmaxW β y k * (w k - smDir1 β y w) ^ 3| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg β)
    _ ≤ β ^ 2 * ∑ k : Fin m, softmaxW β y k * (2 * W) ^ 3 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (sq_nonneg β)
        rw [abs_mul, abs_of_nonneg (softmaxW_nonneg hm β y k), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hdiff k) 3)
          (softmaxW_nonneg hm β y k)
    _ = β ^ 2 * ((∑ k : Fin m, softmaxW β y k) * (2 * W) ^ 3) := by rw [← Finset.sum_mul]
    _ = 8 * β ^ 2 * W ^ 3 := by rw [sum_softmaxW hm β y, one_mul]; ring

/-- Pointwise bound on `|psiCutoff3 u δ β y w|` in terms of `max_j |w_j| ≤ W`. -/
lemma abs_psiCutoff3_le {m : ℕ} (hm : 0 < m) (u : ℝ) {δ β W : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hW : 0 ≤ W) (y w : Fin m → ℝ) (hw : ∀ j, |w j| ≤ W) :
    |psiCutoff3 u δ β y w| ≤ 60480 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * W ^ 3 := by
  have hF1 := abs_smDir1_le hm β y w hw
  have hF2 := abs_smDir2_le hm hβ y w hw
  have hF3 := abs_smDir3_le hm (β := β) y w hw
  unfold psiCutoff3
  have hterm1 : |smoothCutoff3 ((smoothMax β y - u) / δ) * (smDir1 β y w / δ) ^ 3| ≤
      18480 * (W ^ 3 / δ ^ 3) := by
    rw [abs_mul, abs_pow, abs_div, abs_of_pos hδ, ← div_pow]
    exact mul_le_mul (abs_smoothCutoff3_le _)
      (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hδ.le) (div_le_div_of_nonneg_right hF1 hδ.le) 3)
      (pow_nonneg (div_nonneg (abs_nonneg _) hδ.le) 3) (by norm_num)
  have hterm2 : |3 * smoothCutoff2 ((smoothMax β y - u) / δ) *
      (smDir1 β y w / δ) * (smDir2 β y w / δ)| ≤ 60480 * (β / δ ^ 2) * W ^ 3 := by
    have hrew : |3 * smoothCutoff2 ((smoothMax β y - u) / δ) *
        (smDir1 β y w / δ) * (smDir2 β y w / δ)| =
        3 * |smoothCutoff2 ((smoothMax β y - u) / δ)| * (|smDir1 β y w| / δ) *
          (|smDir2 β y w| / δ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hδ,
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [hrew]
    calc 3 * |smoothCutoff2 ((smoothMax β y - u) / δ)| * (|smDir1 β y w| / δ) *
            (|smDir2 β y w| / δ)
        ≤ 3 * 5040 * (W / δ) * (4 * β * W ^ 2 / δ) := by
          have ha : 3 * |smoothCutoff2 ((smoothMax β y - u) / δ)| ≤ 3 * 5040 :=
            mul_le_mul_of_nonneg_left (abs_smoothCutoff2_le _) (by norm_num)
          have hb : |smDir1 β y w| / δ ≤ W / δ := div_le_div_of_nonneg_right hF1 hδ.le
          have hc : |smDir2 β y w| / δ ≤ 4 * β * W ^ 2 / δ := div_le_div_of_nonneg_right hF2 hδ.le
          exact mul_le_mul
            (mul_le_mul ha hb (div_nonneg (abs_nonneg _) hδ.le) (by norm_num))
            hc (div_nonneg (abs_nonneg _) hδ.le) (by positivity)
      _ = 60480 * (β / δ ^ 2) * W ^ 3 := by ring
  have hterm3 : |smoothCutoff1 ((smoothMax β y - u) / δ) * (smDir3 β y w / δ)| ≤
      32 * (β ^ 2 / δ) * W ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos hδ]
    calc |smoothCutoff1 ((smoothMax β y - u) / δ)| * (|smDir3 β y w| / δ)
        ≤ 4 * (8 * β ^ 2 * W ^ 3 / δ) :=
          mul_le_mul (abs_smoothCutoff1_le _) (div_le_div_of_nonneg_right hF3 hδ.le)
            (div_nonneg (abs_nonneg _) hδ.le) (by norm_num)
      _ = 32 * (β ^ 2 / δ) * W ^ 3 := by ring
  calc |smoothCutoff3 ((smoothMax β y - u) / δ) * (smDir1 β y w / δ) ^ 3 +
          3 * smoothCutoff2 ((smoothMax β y - u) / δ) *
            (smDir1 β y w / δ) * (smDir2 β y w / δ) +
          smoothCutoff1 ((smoothMax β y - u) / δ) * (smDir3 β y w / δ)|
      ≤ |smoothCutoff3 ((smoothMax β y - u) / δ) * (smDir1 β y w / δ) ^ 3 +
          3 * smoothCutoff2 ((smoothMax β y - u) / δ) *
            (smDir1 β y w / δ) * (smDir2 β y w / δ)| +
          |smoothCutoff1 ((smoothMax β y - u) / δ) * (smDir3 β y w / δ)| := abs_add_le _ _
    _ ≤ |smoothCutoff3 ((smoothMax β y - u) / δ) * (smDir1 β y w / δ) ^ 3| +
          |3 * smoothCutoff2 ((smoothMax β y - u) / δ) *
            (smDir1 β y w / δ) * (smDir2 β y w / δ)| +
          |smoothCutoff1 ((smoothMax β y - u) / δ) * (smDir3 β y w / δ)| :=
        add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ 18480 * (W ^ 3 / δ ^ 3) + 60480 * (β / δ ^ 2) * W ^ 3 + 32 * (β ^ 2 / δ) * W ^ 3 :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ ≤ 60480 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * W ^ 3 := by
        have h1 : 0 ≤ W ^ 3 / δ ^ 3 := div_nonneg (pow_nonneg hW 3) (pow_nonneg hδ.le 3)
        have h2 : 0 ≤ β ^ 2 * W ^ 3 / δ :=
          div_nonneg (mul_nonneg (sq_nonneg β) (pow_nonneg hW 3)) hδ.le
        have hrw : 18480 * (W ^ 3 / δ ^ 3) + 60480 * (β / δ ^ 2) * W ^ 3 + 32 * (β ^ 2 / δ) * W ^ 3 =
            18480 * (W ^ 3 / δ ^ 3) + 60480 * (β / δ ^ 2) * W ^ 3 + 32 * (β ^ 2 * W ^ 3 / δ) := by
          ring
        have hrw2 : 60480 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * W ^ 3 =
            60480 * (W ^ 3 / δ ^ 3) + 60480 * (β / δ ^ 2) * W ^ 3 +
              60480 * (β ^ 2 * W ^ 3 / δ) := by ring
        rw [hrw, hrw2]
        linarith

/-- Third-order Taylor remainder bound for `psiCutoff u δ β` from `y` to `y + w`. -/
lemma psiCutoff_taylor_bound {m : ℕ} (hm : 0 < m) (u : ℝ) {δ β W : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hW : 0 ≤ W) (y w : Fin m → ℝ) (hw : ∀ j, |w j| ≤ W) :
    |psiCutoff u δ β (fun k => y k + w k) - psiCutoff u δ β y -
        psiCutoff1 u δ β y w - psiCutoff2 u δ β y w / 2| ≤
      10080 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * W ^ 3 := by
  have hM : 0 ≤ 60480 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * W ^ 3 := by positivity
  have hcont3 : Continuous (fun t : ℝ => psiCutoff3 u δ β (fun k => y k + t * w k) w) := by
    have hline : Continuous (fun t : ℝ => (fun k : Fin m => y k + t * w k)) :=
      continuous_pi fun k => continuous_const.add (continuous_id.mul continuous_const)
    have hsm : Continuous (fun t : ℝ => (smoothMax β (fun k => y k + t * w k) - u) / δ) :=
      (((continuous_smoothMax hm β).comp hline).sub continuous_const).div_const δ
    have hsc1 : Continuous smoothCutoff1 :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothCutoff1 x).continuousAt
    have hsc2 : Continuous smoothCutoff2 :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothCutoff2 x).continuousAt
    have hF1 : Continuous (fun t : ℝ => smDir1 β (fun k => y k + t * w k) w) := by
      unfold smDir1
      exact continuous_finset_sum' Finset.univ
        (fun k (t : ℝ) => softmaxW β (fun j => y j + t * w j) k * w k)
        fun k _ => ((continuous_softmaxW hm β k).comp hline).mul continuous_const
    have hF2 : Continuous (fun t : ℝ => smDir2 β (fun k => y k + t * w k) w) := by
      unfold smDir2
      exact continuous_const.mul (continuous_finset_sum' Finset.univ
        (fun k (t : ℝ) => softmaxW β (fun j => y j + t * w j) k *
          (w k - smDir1 β (fun j => y j + t * w j) w) ^ 2)
        fun k _ => ((continuous_softmaxW hm β k).comp hline).mul ((continuous_const.sub hF1).pow 2))
    have hF3 : Continuous (fun t : ℝ => smDir3 β (fun k => y k + t * w k) w) := by
      unfold smDir3
      exact continuous_const.mul (continuous_finset_sum' Finset.univ
        (fun k (t : ℝ) => softmaxW β (fun j => y j + t * w j) k *
          (w k - smDir1 β (fun j => y j + t * w j) w) ^ 3)
        fun k _ => ((continuous_softmaxW hm β k).comp hline).mul ((continuous_const.sub hF1).pow 3))
    unfold psiCutoff3
    exact (((continuous_smoothCutoff3.comp hsm).mul ((hF1.div_const δ).pow 3)).add
      (((continuous_const.mul (hsc2.comp hsm)).mul (hF1.div_const δ)).mul (hF2.div_const δ))).add
      ((hsc1.comp hsm).mul (hF3.div_const δ))
  have htaylor := taylor_third_order_bound (M := 60480 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * W ^ 3)
    hM
    (fun t _ => hasDerivAt_psiCutoff_dir1 hm u δ hβ y w t)
    (fun t _ => hasDerivAt_psiCutoff_dir2 hm u δ hβ y w t)
    (fun t _ => hasDerivAt_psiCutoff_dir3 hm u δ hβ y w t)
    hcont3.continuousOn
    (fun t _ => abs_psiCutoff3_le hm u hδ hβ hW _ w hw)
  have h1 : (fun k => y k + (1 : ℝ) * w k) = (fun k => y k + w k) := by funext k; ring
  have h0 : (fun k => y k + (0 : ℝ) * w k) = y := by funext k; ring
  rw [h1, h0] at htaylor
  calc |psiCutoff u δ β (fun k => y k + w k) - psiCutoff u δ β y -
          psiCutoff1 u δ β y w - psiCutoff2 u δ β y w / 2|
      ≤ 60480 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * W ^ 3 / 6 := htaylor
    _ = 10080 * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) * W ^ 3 := by ring

/-! ### 2. Sub-Gaussian Cube-of-Maximum Moment Bound -/

/-- Elementary bound `(a + b)³ ≤ 4 (a³ + b³)` for `a, b ≥ 0`. -/
lemma add_cube_le_four_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b), mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

/-- Elementary bound `(max u 0)³ ≤ (6 / λ³) exp(λ u)` for `λ > 0`. -/
lemma max_zero_cube_le_exp {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    (max u 0) ^ 3 ≤ (6 / lam ^ 3) * Real.exp (lam * u) := by
  by_cases hu : u ≤ 0
  · rw [max_eq_right hu]; simp; positivity
  · push Not at hu
    rw [max_eq_left hu.le]
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le hu.le) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at hsum
    have h3 : (lam * u) ^ 3 / 6 ≤ Real.exp (lam * u) := by
      have h1 : 0 ≤ (lam * u) := mul_nonneg hlam.le hu.le
      have h2 : 0 ≤ (lam * u) ^ 2 / 2 := by positivity
      linarith
    have hlam3 : 0 < lam ^ 3 := pow_pos hlam 3
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam3]
    have : (lam * u) ^ 3 = lam ^ 3 * u ^ 3 := by ring
    linarith

private lemma aestronglyMeasurable_sup'_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (s : Finset (Fin m)) (hs : s.Nonempty) (X : Fin m → Ω → ℝ)
    (hmeas : ∀ j, AEStronglyMeasurable (X j) P) :
    AEStronglyMeasurable (fun ω => s.sup' hs (fun j => |X j ω|)) P := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun ω => (insert a s).sup' (Finset.insert_nonempty a s) (fun j => |X j ω|)) =
          (fun ω => max |X a ω| (s.sup' hs' (fun j => |X j ω|))) := by
        funext ω; exact Finset.sup'_insert hs' (fun j => |X j ω|)
      rw [heq]
      exact continuous_max.comp_aestronglyMeasurable ((hmeas a).norm.prodMk (ih hs'))
    · have heq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst heq
      simpa using (hmeas a).norm

/-- If `X_0, ..., X_{m-1}` are sub-Gaussian with parameter `σ > 0` under a probability measure `P`,
then `E[(max_j |X_j|)³] ≤ 28 σ³ (2 log(2m) + 2)^{3/2}`. -/
lemma expect_max_abs_cube_le_of_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (X : Fin m → Ω → ℝ)
    (hmeas : ∀ j, AEStronglyMeasurable (X j) P)
    (hint : ∀ j (t : ℝ), Integrable (fun ω => Real.exp (t * X j ω)) P)
    (hmgf : ∀ j (t : ℝ), ∫ ω, Real.exp (t * X j ω) ∂P ≤ Real.exp (t ^ 2 * σ ^ 2 / 2)) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    ∫ ω, (Finset.univ.sup' hne (fun j => |X j ω|)) ^ 3 ∂P ≤
      28 * σ ^ 3 * (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) := by
  intro hne
  let Y : Ω → ℝ := fun ω => Finset.univ.sup' hne (fun j => |X j ω|)
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω =>
    (abs_nonneg (X ⟨0, hm⟩ ω)).trans (Finset.le_sup' (fun j => |X j ω|) (Finset.mem_univ _))
  have h2m_ge : (2 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hlog_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
  let A : ℝ := 2 * Real.log (2 * (m : ℝ)) + 2
  have hA_ge : 2 ≤ A := by dsimp [A]; linarith
  have hA_pos : 0 < A := by linarith
  let lam : ℝ := Real.sqrt A / σ
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr hA_pos) hσ
  let R : ℝ := lam * σ ^ 2
  have hR_nonneg : 0 ≤ R := by positivity
  -- Pointwise bound: Y(ω)³ ≤ 4 R³ + (24 / λ³) exp(-λ R) ∑_j (exp(λ X_j) + exp(-λ X_j))
  have hpt : ∀ ω, (Y ω) ^ 3 ≤ 4 * R ^ 3 + (24 / lam ^ 3) * Real.exp (-(lam * R)) *
      ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) := by
    intro ω
    have hsplit : Y ω ≤ R + max (Y ω - R) 0 := by linarith [le_max_left (Y ω - R) 0]
    have hcube1 : (Y ω) ^ 3 ≤ (R + max (Y ω - R) 0) ^ 3 :=
      pow_le_pow_left₀ (hY_nonneg ω) hsplit 3
    have hcube2 : (R + max (Y ω - R) 0) ^ 3 ≤ 4 * (R ^ 3 + (max (Y ω - R) 0) ^ 3) :=
      add_cube_le_four_mul hR_nonneg (le_max_right _ _)
    have hexp1 : (max (Y ω - R) 0) ^ 3 ≤ (6 / lam ^ 3) * Real.exp (lam * (Y ω - R)) :=
      max_zero_cube_le_exp hlam_pos (Y ω - R)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j => |X j ω|)
    have hexpY : Real.exp (lam * Y ω) ≤
        ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) := by
      have h1 : Real.exp (lam * Y ω) ≤
          Real.exp (lam * X j₀ ω) + Real.exp ((-lam) * X j₀ ω) := by
        have hYeq : Y ω = |X j₀ ω| := hj₀
        rw [hYeq]
        rcases le_or_gt 0 (X j₀ ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-lam) * X j₀ ω)]
        · rw [abs_of_neg h, show lam * -X j₀ ω = (-lam) * X j₀ ω by ring]
          linarith [Real.exp_pos (lam * X j₀ ω)]
      exact h1.trans (Finset.single_le_sum
        (f := fun j : Fin m => Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω))
        (fun j _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ j₀))
    have hexp2 : Real.exp (lam * (Y ω - R)) ≤ Real.exp (-(lam * R)) *
        ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) := by
      rw [show lam * (Y ω - R) = -(lam * R) + lam * Y ω by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hexpY (Real.exp_pos _).le
    have hstep : (max (Y ω - R) 0) ^ 3 ≤ (6 / lam ^ 3) * (Real.exp (-(lam * R)) *
        ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω))) :=
      hexp1.trans (mul_le_mul_of_nonneg_left hexp2 (div_nonneg (by norm_num) (pow_nonneg hlam_pos.le 3)))
    have hstep4 : 4 * (max (Y ω - R) 0) ^ 3 ≤ (24 / lam ^ 3) * Real.exp (-(lam * R)) *
        ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) := by
      calc 4 * (max (Y ω - R) 0) ^ 3
          ≤ 4 * ((6 / lam ^ 3) * (Real.exp (-(lam * R)) *
              ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)))) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = (24 / lam ^ 3) * Real.exp (-(lam * R)) *
              ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) := by ring
    calc (Y ω) ^ 3 ≤ 4 * (R ^ 3 + (max (Y ω - R) 0) ^ 3) := hcube1.trans hcube2
      _ ≤ 4 * R ^ 3 + (24 / lam ^ 3) * Real.exp (-(lam * R)) *
            ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) := by
          linarith [hstep4]
  -- Integrability of RHS and LHS
  have hint_sum : Integrable (fun ω =>
      ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω))) P :=
    integrable_finsetSum Finset.univ fun j _ => (hint j lam).add (hint j (-lam))
  have hint_rhs : Integrable (fun ω => 4 * R ^ 3 + (24 / lam ^ 3) * Real.exp (-(lam * R)) *
      ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω))) P :=
    (integrable_const _).add (hint_sum.const_mul _)
  have hY_meas : AEStronglyMeasurable (fun ω => (Y ω) ^ 3) P :=
    (aestronglyMeasurable_sup'_abs Finset.univ hne X hmeas).pow 3
  have hint_lhs : Integrable (fun ω => (Y ω) ^ 3) P :=
    hint_rhs.mono' hY_meas (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hY_nonneg ω) 3)]
      exact hpt ω)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  have hsum_int : ∫ ω, ∑ j : Fin m, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) ∂P =
      ∑ j : Fin m, ∫ ω, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) ∂P :=
    integral_finsetSum Finset.univ fun j _ => (hint j lam).add (hint j (-lam))
  rw [integral_add (integrable_const _) (hint_sum.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, hsum_int] at hint_le
  -- Bound the sum of integrals
  have hsum_le : ∑ j : Fin m, ∫ ω, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) ∂P ≤
      2 * (m : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
    calc ∑ j : Fin m, ∫ ω, (Real.exp (lam * X j ω) + Real.exp ((-lam) * X j ω)) ∂P
        = ∑ j : Fin m, ((∫ ω, Real.exp (lam * X j ω) ∂P) +
            (∫ ω, Real.exp ((-lam) * X j ω) ∂P)) := by
          refine Finset.sum_congr rfl fun j _ => integral_add (hint j lam) (hint j (-lam))
      _ ≤ ∑ _j : Fin m, (Real.exp (lam ^ 2 * σ ^ 2 / 2) + Real.exp (lam ^ 2 * σ ^ 2 / 2)) := by
          refine Finset.sum_le_sum fun j _ => add_le_add (hmgf j lam) ?_
          simpa [neg_sq] using hmgf j (-lam)
      _ = 2 * (m : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2) := by simp; ring
  have hlamR : lam * R = A := by
    dsimp [R, lam]
    rw [show Real.sqrt A / σ * (Real.sqrt A / σ * σ ^ 2) = (Real.sqrt A) ^ 2 by
      field_simp [hσ.ne']]
    exact Real.sq_sqrt hA_pos.le
  have hlam2σ2 : lam ^ 2 * σ ^ 2 = A := by
    dsimp [lam]
    rw [div_pow, Real.sq_sqrt hA_pos.le]
    field_simp [hσ.ne']
  have hexp_cancel : Real.exp (-(lam * R)) * (2 * (m : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2)) ≤ 1 := by
    rw [hlamR, hlam2σ2]
    have h1 : Real.exp (-A) * (2 * (m : ℝ) * Real.exp (A / 2)) =
        (2 * (m : ℝ)) * Real.exp (-(A / 2)) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [h1]
    have h2 : -(A / 2) = -Real.log (2 * (m : ℝ)) - 1 := by dsimp [A]; ring
    rw [h2, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith : (0 : ℝ) < 2 * m)]
    have h3 : (2 * (m : ℝ)) * (2 * (m : ℝ))⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    rw [← mul_assoc, h3, one_mul]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have hA32 : (Real.sqrt A) ^ 3 = A ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
    norm_num
  have hR3 : R ^ 3 = σ ^ 3 * A ^ (3 / 2 : ℝ) := by
    have hR_eq : R = σ * Real.sqrt A := by
      dsimp [R, lam]; field_simp [hσ.ne']
    rw [hR_eq, mul_pow, hA32]
  have hlam_inv3 : 1 / lam ^ 3 ≤ σ ^ 3 * A ^ (3 / 2 : ℝ) := by
    have h1 : 1 / lam ^ 3 = σ ^ 3 / A ^ (3 / 2 : ℝ) := by
      dsimp [lam]; rw [div_pow, hA32]; field_simp
    rw [h1]
    have hA32_ge : (1 : ℝ) ≤ A ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    calc σ ^ 3 / A ^ (3 / 2 : ℝ) ≤ σ ^ 3 / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hA32_ge
      _ = σ ^ 3 * 1 := by ring
      _ ≤ σ ^ 3 * A ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hA32_ge (by positivity)
  calc ∫ ω, (Y ω) ^ 3 ∂P
      ≤ 4 * R ^ 3 + (24 / lam ^ 3) * Real.exp (-(lam * R)) *
          (2 * (m : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2)) :=
        hint_le.trans (add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
    _ = 4 * R ^ 3 + 24 * (1 / lam ^ 3) *
          (Real.exp (-(lam * R)) * (2 * (m : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2))) := by ring
    _ ≤ 4 * R ^ 3 + 24 * (1 / lam ^ 3) * 1 :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hexp_cancel (by positivity))
    _ ≤ 4 * (σ ^ 3 * A ^ (3 / 2 : ℝ)) + 24 * (σ ^ 3 * A ^ (3 / 2 : ℝ)) * 1 := by
        rw [hR3]
        exact add_le_add (le_refl _) (by nlinarith [hlam_inv3])
    _ = 28 * σ ^ 3 * A ^ (3 / 2 : ℝ) := by ring

/-! ### 3. Hybrid Lindeberg Construction and Step 1 of Lemma 1 -/

/-- The complex Gaussian vector extracted from `ω : (Fin N × Fin 3) → ℝ`:
`gaussC ω i = (ω (i, 0) + I * ω (i, 1)) / √2`. -/
def gaussC {N : ℕ} (ω : (Fin N × Fin 3) → ℝ) (i : Fin N) : ℂ :=
  ((ω (i, 0) / Real.sqrt 2 : ℝ) : ℂ) + ((ω (i, 1) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I

/-- The hybrid complex symbol vector at Lindeberg stage `k`: Gaussian for `i < k`, payload `s` for `i ≥ k`. -/
def hybridSym {N : ℕ} (k : ℕ) (s : Fin N → ℂ) (ω : (Fin N × Fin 3) → ℝ) (i : Fin N) : ℂ :=
  if i.1 < k then gaussC ω i else s i

/-- The hybrid diagonal scalar at Lindeberg stage `k`: `√v * ω (i, 2)` for `i < k`,
`‖s i‖² - 1` for `i ≥ k`. -/
def hybridDiag {N : ℕ} (v : ℝ) (k : ℕ) (s : Fin N → ℂ) (ω : (Fin N × Fin 3) → ℝ) (i : Fin N) : ℝ :=
  if i.1 < k then Real.sqrt v * ω (i, 2) else ‖s i‖ ^ 2 - 1

/-- The hybrid quadratic form vector at stage `k` for a list of matrices `H : Fin m → Matrix (Fin N) (Fin N) ℂ`:
`hybridForm v H k s ω j = N^{-1/2} (Re(∑_{a ≠ b} conj(w_a) (H_j)_{ab} w_b) + ∑_a Re((H_j)_{aa}) d_a)`. -/
def hybridForm {N m : ℕ} (v : ℝ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (s : Fin N → ℂ) (ω : (Fin N × Fin 3) → ℝ) (j : Fin m) : ℝ :=
  (Real.sqrt (N : ℝ))⁻¹ *
    ((∑ a : Fin N, ∑ b : Fin N,
        if a = b then (0 : ℂ) else star (hybridSym k s ω a) * H j a b * hybridSym k s ω b).re +
      ∑ a : Fin N, (H j a a).re * hybridDiag v k s ω a)

/-- Purely Gaussian quadratic form (stage `k = N`, independent of `s`):
`gaussQuadForm v H ω j = N^{-1/2} (Re(∑_{a ≠ b} conj(g_a) (H_j)_{ab} g_b) + ∑_a Re((H_j)_{aa}) √v ω(a, 2))`. -/
def gaussQuadForm {N m : ℕ} (v : ℝ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (ω : (Fin N × Fin 3) → ℝ) (j : Fin m) : ℝ :=
  (Real.sqrt (N : ℝ))⁻¹ *
    ((∑ a : Fin N, ∑ b : Fin N,
        if a = b then (0 : ℂ) else star (gaussC ω a) * H j a b * gaussC ω b).re +
      ∑ a : Fin N, (H j a a).re * (Real.sqrt v * ω (a, 2)))

lemma hybridForm_zero {N m : ℕ} (v : ℝ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hH_tr : ∀ j, Matrix.trace (H j) = 0)
    (s : Fin N → ℂ) (ω : (Fin N × Fin 3) → ℝ) (j : Fin m) :
    hybridForm v H 0 s ω j =
      (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re := by
  unfold hybridForm hybridSym hybridDiag
  simp only [Nat.not_lt_zero, ↓reduceIte]
  congr 1
  have hsplit : dotProduct (star s) ((H j).mulVec s) =
      (∑ a : Fin N, ∑ b : Fin N, if a = b then (0 : ℂ) else star (s a) * H j a b * s b) +
      ∑ a : Fin N, H j a a * ((‖s a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsplit_a : ∑ b : Fin N, star (s a) * (H j a b * s b) =
        (∑ b : Fin N, if a = b then (0 : ℂ) else star (s a) * H j a b * s b) +
          star (s a) * H j a a * s a := by
      have : ∀ b : Fin N, star (s a) * (H j a b * s b) =
          (if a = b then (0 : ℂ) else star (s a) * H j a b * s b) +
            (if b = a then star (s a) * H j a a * s a else 0) := by
        intro b; by_cases hab : a = b
        · subst hab; simp [mul_assoc]
        · have hba : b ≠ a := Ne.symm hab; simp [hab, hba, mul_assoc]
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit_a]
    congr 1
    have hnorm : star (s a) * s a = ((‖s a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc star (s a) * H j a a * s a = H j a a * (star (s a) * s a) := by ring
      _ = H j a a * ((‖s a‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
  have htr_re : ∑ a : Fin N, (H j a a).re = 0 := by
    have h := congrArg Complex.re (hH_tr j)
    simpa [Matrix.trace, Matrix.diag_apply] using h
  rw [hsplit, Complex.add_re]
  congr 1
  rw [Complex.re_sum]
  calc ∑ a : Fin N, (H j a a).re * (‖s a‖ ^ 2 - 1)
      = (∑ a : Fin N, (H j a a).re * ‖s a‖ ^ 2) - ∑ a : Fin N, (H j a a).re := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin N, (H j a a).re * ‖s a‖ ^ 2 := by rw [htr_re, sub_zero]
    _ = ∑ a : Fin N, (H j a a * ((‖s a‖ ^ 2 : ℝ) : ℂ)).re := by
        refine Finset.sum_congr rfl fun a _ => by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma hybridForm_N {N m : ℕ} (v : ℝ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (s : Fin N → ℂ) (ω : (Fin N × Fin 3) → ℝ) (j : Fin m) :
    hybridForm v H N s ω j = gaussQuadForm v H ω j := by
  unfold hybridForm hybridSym hybridDiag gaussQuadForm
  congr 2
  · congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [a.2, b.2]
  · refine Finset.sum_congr rfl fun a _ => by simp [a.2]

/-- Standard Gaussian product measure on `(Fin N × Fin 3) → ℝ`. -/
abbrev lindebergGaussMeasure (N : ℕ) : Measure ((Fin N × Fin 3) → ℝ) :=
  stdGaussPi (Fin N × Fin 3)

/-- Joint product measure `(μ.payloadMeasure N).prod (stdGaussPi (Fin N × Fin 3))` for Lindeberg. -/
abbrev lindebergMeasure (μ : SymbolLaw) (N : ℕ) :
    Measure ((Fin N → ℂ) × ((Fin N × Fin 3) → ℝ)) :=
  (μ.payloadMeasure N).prod (stdGaussPi (Fin N × Fin 3))

/-- Third absolute moment of a standard Gaussian: `E[|g|³] ≤ 2` (exact value is `2 √(2/π) < 1.6`). -/
lemma integral_abs_cube_stdGauss_le :
    ∫ x : ℝ, |x| ^ 3 ∂(gaussianReal 0 1) ≤ 2 := by
  have hsharp : ∀ x : ℝ, |x| ^ 3 ≤ (x ^ 2 + x ^ 4) / 2 := by
    intro x
    have h4 : |x| ^ 4 = x ^ 4 := by
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    rw [← sq_abs, ← h4]
    nlinarith [sq_nonneg (|x| * (1 - |x|))]
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    simpa [pow_two] using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
  have hint4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have h4 := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 4).integrable_norm_rpow
      (by norm_num) (by norm_num)
    refine h4.congr (Filter.Eventually.of_forall fun x => ?_)
    have h4eq : |x| ^ 4 = x ^ 4 := by
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    simp [Real.norm_eq_abs, h4eq]
  have hint3 : Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) :=
    ((hint2.add hint4).div_const 2).mono' (continuous_abs.pow 3).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) 3)]
        exact hsharp x)
  have hE4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    have hint_x4' : Integrable (fun x : ℝ => x * x ^ 3) (gaussianReal 0 1) :=
      hint4.congr (Filter.Eventually.of_forall fun x => by ring)
    have hibp := gaussian_ibp_1d (f := fun x : ℝ => x ^ 3) (f' := fun x : ℝ => 3 * x ^ 2)
      (fun x => by simpa using hasDerivAt_pow 3 x)
      (by continuity) hint_x4' (hint2.const_mul 3)
      ⟨1, by norm_num, 3, fun x => by
        rw [one_mul, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg x) (by linarith) 3⟩
    have hrew : (fun x : ℝ => x * x ^ 3) = (fun x : ℝ => x ^ 4) := by funext x; ring
    rw [hrew, integral_const_mul, integral_sq_stdGauss, mul_one] at hibp
    exact hibp
  calc ∫ x : ℝ, |x| ^ 3 ∂(gaussianReal 0 1)
      ≤ ∫ x : ℝ, (x ^ 2 + x ^ 4) / 2 ∂(gaussianReal 0 1) :=
        integral_mono hint3 ((hint2.add hint4).div_const 2) hsharp
    _ = ((∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) + ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1)) / 2 := by
        rw [integral_div, integral_add hint2 hint4]
    _ = 2 := by rw [integral_sq_stdGauss, hE4]; norm_num

/-- Coordinate-splitting equivalence for `stdGaussPi (Fin N × Fin 3)` at a fixed index `i₀ : Fin N`. -/
def splitGaussEquiv {N : ℕ} (i₀ : Fin N) :
    ((Fin N × Fin 3) → ℝ) ≃ᵐ (Fin 3 → ℝ) × (({i : Fin N // i ≠ i₀} × Fin 3) → ℝ) :=
  { toFun := fun ω => (fun r => ω (i₀, r), fun p => ω (p.1.1, p.2))
    invFun := fun q p =>
      if h : p.1 = i₀ then q.1 p.2 else q.2 (⟨p.1, h⟩, p.2)
    left_inv := fun ω => by
      funext ⟨i, r⟩; by_cases h : i = i₀ <;> simp [h]
    right_inv := fun ⟨q₁, q₂⟩ => by
      ext r
      · simp
      · simp [r.1.2]
    measurable_toFun := Measurable.prodMk
      (measurable_pi_iff.mpr fun r => measurable_pi_apply (i₀, r))
      (measurable_pi_iff.mpr fun p => measurable_pi_apply (p.1.1, p.2))
    measurable_invFun := measurable_pi_iff.mpr fun ⟨i, r⟩ => by
      change Measurable (fun q : (Fin 3 → ℝ) × (({j : Fin N // j ≠ i₀} × Fin 3) → ℝ) =>
        if h : i = i₀ then q.1 r else q.2 (⟨i, h⟩, r))
      by_cases h : i = i₀
      · simp only [h, ↓reduceDIte]
        exact (measurable_pi_apply (X := fun _ : Fin 3 => ℝ) r).comp measurable_fst
      · simp only [h, ↓reduceDIte]
        exact (measurable_pi_apply (X := fun _ : {j : Fin N // j ≠ i₀} × Fin 3 => ℝ)
          (⟨i, h⟩, r)).comp measurable_snd }

lemma measurePreserving_splitGaussEquiv {N : ℕ} (i₀ : Fin N) :
    MeasurePreserving (splitGaussEquiv i₀)
      (stdGaussPi (Fin N × Fin 3))
      ((stdGaussPi (Fin 3)).prod (stdGaussPi ({i : Fin N // i ≠ i₀} × Fin 3))) := by
  refine ⟨(splitGaussEquiv i₀).measurable, ?_⟩
  -- Prove by pulling back through the inverse and using Measure.pi_eq
  have h1 : Measure.map (splitGaussEquiv i₀).symm
      ((stdGaussPi (Fin 3)).prod (stdGaussPi ({i : Fin N // i ≠ i₀} × Fin 3))) =
      stdGaussPi (Fin N × Fin 3) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (splitGaussEquiv i₀).symm.measurable (MeasurableSet.univ_pi hs)]
    let S₁ : Set (Fin 3 → ℝ) := Set.univ.pi fun r => s (i₀, r)
    let S₂ : Set (({i : Fin N // i ≠ i₀} × Fin 3) → ℝ) := Set.univ.pi fun p => s (p.1.1, p.2)
    have hpre : (splitGaussEquiv i₀).symm ⁻¹' Set.univ.pi s = S₁ ×ˢ S₂ := by
      ext ⟨q₁, q₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        S₁, S₂, splitGaussEquiv]
      constructor
      · intro h
        exact ⟨fun r => by simpa using h (i₀, r), fun p => by simpa [p.1.2] using h (p.1.1, p.2)⟩
      · rintro ⟨h1, h2⟩ ⟨i, r⟩
        by_cases hi : i = i₀
        · subst hi; simpa using h1 r
        · simpa [hi] using h2 (⟨i, hi⟩, r)
    rw [hpre, Measure.prod_prod]
    unfold stdGaussPi
    rw [Measure.pi_pi, Measure.pi_pi]
    -- Recombine the product over (Fin N × Fin 3)
    have hprod : (∏ p : Fin N × Fin 3, gaussianReal 0 1 (s p)) =
        (∏ r : Fin 3, gaussianReal 0 1 (s (i₀, r))) *
        (∏ p : {i : Fin N // i ≠ i₀} × Fin 3, gaussianReal 0 1 (s (p.1.1, p.2))) := by
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
      rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin N => ∏ r : Fin 3, gaussianReal 0 1 (s (i, r)))
        (Finset.mem_univ i₀)]
      congr 1
      refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
        (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hprod]
  rw [← h1, Measure.map_map (splitGaussEquiv i₀).measurable (splitGaussEquiv i₀).symm.measurable]
  simp

/-- MGF bound for `Re(a * g)` where `g = (g₀ + I g₁)/√2` with `g₀, g₁ ~ N(0,1)` independent:
`E[exp(t Re(a g))] = exp(t² ‖a‖² / 4)`. -/
lemma integral_exp_re_mul_gaussC (a : ℂ) (t : ℝ) :
    ∫ g : Fin 3 → ℝ,
      Real.exp (t * (a * (((g 0 / Real.sqrt 2 : ℝ) : ℂ) +
        ((g 1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)).re) ∂(stdGaussPi (Fin 3)) =
      Real.exp (t ^ 2 * ‖a‖ ^ 2 / 4) := by
  have hre : ∀ g : Fin 3 → ℝ,
      t * (a * (((g 0 / Real.sqrt 2 : ℝ) : ℂ) +
        ((g 1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)).re =
      (t * a.re / Real.sqrt 2) * g 0 + (-(t * a.im / Real.sqrt 2)) * g 1 + 0 * g 2 := by
    intro g; simp [Complex.mul_re]; ring
  simp_rw [hre, Real.exp_add]
  have hprod : (fun g : Fin 3 → ℝ =>
      Real.exp ((t * a.re / Real.sqrt 2) * g 0) *
      Real.exp (-(t * a.im / Real.sqrt 2) * g 1) *
      Real.exp (0 * g 2)) =
      (fun g : Fin 3 → ℝ => ∏ r : Fin 3,
        Real.exp ((![t * a.re / Real.sqrt 2, -(t * a.im / Real.sqrt 2), 0] r) * g r)) := by
    funext g; simp [Fin.prod_univ_three]
  rw [hprod]
  unfold stdGaussPi
  rw [integral_fintype_prod_eq_prod
    (f := fun (r : Fin 3) (x : ℝ) => Real.exp ((![t * a.re / Real.sqrt 2, -(t * a.im / Real.sqrt 2), 0] r) * x))]
  simp [Fin.prod_univ_three, mgf_stdGauss]
  rw [← Real.exp_add]
  congr 1
  have hsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [h2]; ring

/-- MGF bound for a hybrid linear combination `∑_{l ≠ i₀} Re(a_l * w_l)` where `w_l` is
Gaussian for `l < k` and `s_l ~ μ` for `l ≥ k`. -/
lemma mgf_hybrid_linear_sum_le {μ : SymbolLaw} {N : ℕ} (k : ℕ)
    (a : Fin N → ℂ) (t : ℝ) :
    ∫ p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ),
      Real.exp (t * ∑ l : Fin N, (a l * hybridSym k p.1 p.2 l).re) ∂(lindebergMeasure μ N) ≤
      Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ l : Fin N, ‖a l‖ ^ 2) / 2) := by
  -- Split the sum into `l < k` (depends only on ω) and `l ≥ k` (depends only on s)
  let fS : (Fin N → ℂ) → ℝ := fun s =>
    Real.exp (t * ∑ l : Fin N, if l.1 < k then 0 else (a l * s l).re)
  let fG : ((Fin N × Fin 3) → ℝ) → ℝ := fun ω =>
    Real.exp (t * ∑ l : Fin N, if l.1 < k then (a l * gaussC ω l).re else 0)
  have hfac : ∀ p : (Fin N → ℂ) × ((Fin N × Fin 3) → ℝ),
      Real.exp (t * ∑ l : Fin N, (a l * hybridSym k p.1 p.2 l).re) = fS p.1 * fG p.2 := by
    intro ⟨s, ω⟩
    dsimp [fS, fG]
    rw [← Real.exp_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold hybridSym; split_ifs <;> ring
  simp_rw [hfac]
  rw [integral_prod_mul (μ := μ.payloadMeasure N) (ν := stdGaussPi (Fin N × Fin 3)) fS fG]
  -- Bound the payload factor using `mgf_linear_re_sum_le`
  let aS : Fin N → ℂ := fun l => if l.1 < k then 0 else a l
  have hfS : ∫ s, fS s ∂(μ.payloadMeasure N) ≤
      Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ l : Fin N, ‖aS l‖ ^ 2) / 2) := by
    rw [integral_payloadMeasure]
    have hrew : ∀ s, fS s = Real.exp (t * ∑ l : Fin N, (aS l * s l).re) := by
      intro s; dsimp [fS, aS]; congr 2; refine Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
    simp_rw [hrew]
    exact mgf_linear_re_sum_le aS t
  -- Bound the Gaussian factor by exact product evaluation
  let aG : Fin N → ℂ := fun l => if l.1 < k then a l else 0
  have hfG : ∫ ω, fG ω ∂(stdGaussPi (Fin N × Fin 3)) =
      Real.exp (t ^ 2 * (∑ l : Fin N, ‖aG l‖ ^ 2) / 4) := by
    -- Product over (l, r) : Fin N × Fin 3
    let c : Fin N × Fin 3 → ℝ := fun ⟨l, r⟩ =>
      if r = 0 then t * (aG l).re / Real.sqrt 2
      else if r = 1 then -(t * (aG l).im / Real.sqrt 2)
      else 0
    have hrew : ∀ ω, fG ω = ∏ p : Fin N × Fin 3, Real.exp (c p * ω p) := by
      intro ω
      rw [← Real.exp_sum, Fintype.sum_prod_type]
      dsimp [fG]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l.1 < k
      · simp [Fin.sum_univ_three, c, aG, hl, gaussC, Complex.mul_re]; ring
      · simp [c, aG, hl]
    simp_rw [hrew]
    unfold stdGaussPi
    rw [integral_fintype_prod_eq_prod (f := fun (p : Fin N × Fin 3) (x : ℝ) => Real.exp (c p * x))]
    simp_rw [mgf_stdGauss, ← Real.exp_sum, Fintype.sum_prod_type]
    congr 1
    have hterm : ∀ l : Fin N, ∑ r : Fin 3, (c (l, r)) ^ 2 / 2 = t ^ 2 * ‖aG l‖ ^ 2 / 4 := by
      intro l
      simp [Fin.sum_univ_three, c]
      have hsq : ‖aG l‖ ^ 2 = (aG l).re ^ 2 + (aG l).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hsq]
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hne]
      rw [h2]; ring
    simp_rw [hterm]
    rw [← Finset.sum_div, ← Finset.mul_sum]
  have hb_ge1 : 1 ≤ μ.maxModulus := by
    by_contra hlt
    push Not at hlt
    have hsum : ∑ z ∈ μ.supp, μ.weight z * ‖z‖ ^ 2 < 1 := by
      calc ∑ z ∈ μ.supp, μ.weight z * ‖z‖ ^ 2
          ≤ ∑ z ∈ μ.supp, μ.weight z * μ.maxModulus ^ 2 :=
            Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (μ.norm_le_maxModulus hz) 2) (μ.weight_nonneg z)
        _ = μ.maxModulus ^ 2 := by rw [← Finset.sum_mul, μ.sum_weight, one_mul]
        _ < 1 := by nlinarith [μ.maxModulus_pos]
    linarith [μ.unit_power]
  have hfG_le : ∫ ω, fG ω ∂(stdGaussPi (Fin N × Fin 3)) ≤
      Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ l : Fin N, ‖aG l‖ ^ 2) / 2) := by
    rw [hfG]
    refine Real.exp_le_exp.mpr ?_
    have hnonneg : 0 ≤ t ^ 2 * ∑ l : Fin N, ‖aG l‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (μ.maxModulus - 1)]
  have hsum_norm : (∑ l : Fin N, ‖aS l‖ ^ 2) + (∑ l : Fin N, ‖aG l‖ ^ 2) =
      ∑ l : Fin N, ‖a l‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by dsimp [aS, aG]; split_ifs <;> simp
  calc (∫ s, fS s ∂(μ.payloadMeasure N)) * (∫ ω, fG ω ∂(stdGaussPi (Fin N × Fin 3)))
      ≤ Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ l : Fin N, ‖aS l‖ ^ 2) / 2) *
          Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ l : Fin N, ‖aG l‖ ^ 2) / 2) :=
        mul_le_mul hfS hfG_le (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (t ^ 2 * μ.maxModulus ^ 2 * (∑ l : Fin N, ‖a l‖ ^ 2) / 2) := by
        rw [← Real.exp_add]; congr 1; rw [← hsum_norm]; ring

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
