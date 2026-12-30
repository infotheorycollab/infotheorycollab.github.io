import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Maximum, Explicit `C³` Cutoff, and Taylor Remainder Bounds

This module provides the analytic smoothing machinery used in the proof of **Lemma 1**
(`lem:compare` in `main.tex`):
- Smooth maximum `F(y) = β⁻¹ log ∑_j exp(β y_j)` with distance bound `0 ≤ F(y) - max_j y_j ≤ β⁻¹ log m`,
  exact first three directional derivatives, and Hessian `ℓ¹` bound `∑_{j,k} |F_{jk}(y)| ≤ 2 β`.
- Explicit `C³` decreasing cutoff `smoothCutoff : ℝ → [0, 1]` equal to `1` on `(-∞, 0]` and `0` on
  `[1, ∞)`, built from the degree-7 Hermite polynomial `1 - 35 x⁴ + 84 x⁵ - 70 x⁶ + 20 x⁷`.
- Rescaled composite `Ψ(y) = f((F(y) - u) / δ)` with explicit Hessian `ℓ¹` bound and
  third directional derivative bound.
- Elementary 1D third-order Taylor remainder bound `|h(1) - h(0) - h'(0) - h''(0)/2| ≤ M / 6`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Smooth Maximum and Softmax Weights -/

/-- Smooth maximum `F_β(y) = β⁻¹ log ∑_j exp(β y_j)`. -/
def smoothMax {m : ℕ} (β : ℝ) (y : Fin m → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ j : Fin m, Real.exp (β * y j))

/-- Softmax weight `p_j(y) = exp(β y_j) / ∑_k exp(β y_k)`. -/
def softmaxW {m : ℕ} (β : ℝ) (y : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.exp (β * y j) / ∑ k : Fin m, Real.exp (β * y k)

lemma sum_exp_pos {m : ℕ} (hm : 0 < m) (β : ℝ) (y : Fin m → ℝ) :
    0 < ∑ j : Fin m, Real.exp (β * y j) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) hne

lemma softmaxW_pos {m : ℕ} (hm : 0 < m) (β : ℝ) (y : Fin m → ℝ) (j : Fin m) :
    0 < softmaxW β y j :=
  div_pos (Real.exp_pos _) (sum_exp_pos hm β y)

lemma softmaxW_nonneg {m : ℕ} (hm : 0 < m) (β : ℝ) (y : Fin m → ℝ) (j : Fin m) :
    0 ≤ softmaxW β y j :=
  (softmaxW_pos hm β y j).le

lemma sum_softmaxW {m : ℕ} (hm : 0 < m) (β : ℝ) (y : Fin m → ℝ) :
    ∑ j : Fin m, softmaxW β y j = 1 := by
  unfold softmaxW
  rw [← Finset.sum_div, div_self (sum_exp_pos hm β y).ne']

/-- Smooth maximum sandwiches the true maximum: `max_j y_j ≤ F_β(y) ≤ max_j y_j + β⁻¹ log m`. -/
lemma smoothMax_bounds {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (y : Fin m → ℝ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    Finset.univ.sup' hne y ≤ smoothMax β y ∧
      smoothMax β y ≤ Finset.univ.sup' hne y + β⁻¹ * Real.log (m : ℝ) := by
  intro hne
  let M : ℝ := Finset.univ.sup' hne y
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne y
  have hsum_ge : Real.exp (β * M) ≤ ∑ j : Fin m, Real.exp (β * y j) := by
    rw [show M = y j₀ from hj₀]
    exact Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j₀)
  have hsum_le : ∑ j : Fin m, Real.exp (β * y j) ≤ (m : ℝ) * Real.exp (β * M) := by
    calc ∑ j : Fin m, Real.exp (β * y j)
        ≤ ∑ _j : Fin m, Real.exp (β * M) := by
          refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' y (Finset.mem_univ j)) hβ.le
      _ = (m : ℝ) * Real.exp (β * M) := by simp
  constructor
  · unfold smoothMax
    have hlog := Real.log_le_log (Real.exp_pos _) hsum_ge
    rw [Real.log_exp] at hlog
    calc M = β⁻¹ * (β * M) := by field_simp [hβ.ne']
      _ ≤ β⁻¹ * Real.log (∑ j : Fin m, Real.exp (β * y j)) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
  · unfold smoothMax
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlog := Real.log_le_log (sum_exp_pos hm β y) hsum_le
    rw [Real.log_mul hm_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    calc β⁻¹ * Real.log (∑ j : Fin m, Real.exp (β * y j))
        ≤ β⁻¹ * (Real.log (m : ℝ) + β * M) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
      _ = M + β⁻¹ * Real.log (m : ℝ) := by field_simp [hβ.ne']; ring

/-- First directional derivative of `t ↦ softmaxW β (y + t w) j`. -/
lemma hasDerivAt_softmaxW_dir {m : ℕ} (hm : 0 < m) (β : ℝ) (y w : Fin m → ℝ)
    (j : Fin m) (t : ℝ) :
    let yt : Fin m → ℝ := fun k => y k + t * w k
    let μ₁ : ℝ := ∑ k : Fin m, softmaxW β yt k * w k
    HasDerivAt (fun s => softmaxW β (fun k => y k + s * w k) j)
      (β * softmaxW β yt j * (w j - μ₁)) t := by
  intro yt μ₁
  let num : ℝ → ℝ := fun s => Real.exp (β * (y j + s * w j))
  let den : ℝ → ℝ := fun s => ∑ k : Fin m, Real.exp (β * (y k + s * w k))
  have hnum : HasDerivAt num (β * w j * num t) t := by
    have hlin : HasDerivAt (fun s => β * (y j + s * w j)) (β * w j) t := by
      have h1 : HasDerivAt (fun s => y j + s * w j) (w j) t := by
        simpa using (hasDerivAt_const t (y j)).fun_add ((hasDerivAt_id t).mul_const (w j))
      exact h1.const_mul β
    exact (hlin.exp).congr_deriv (by ring)
  have hden : HasDerivAt den (∑ k : Fin m, β * w k * Real.exp (β * yt k)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hlin : HasDerivAt (fun s => β * (y k + s * w k)) (β * w k) t := by
      have h1 : HasDerivAt (fun s => y k + s * w k) (w k) t := by
        simpa using (hasDerivAt_const t (y k)).fun_add ((hasDerivAt_id t).mul_const (w k))
      exact h1.const_mul β
    exact (hlin.exp).congr_deriv (by ring)
  have hden_pos : 0 < den t := sum_exp_pos hm β yt
  have hq := hnum.div hden hden_pos.ne'
  refine hq.congr_deriv ?_
  have hden_ne : den t ≠ 0 := hden_pos.ne'
  have hμ₁ : μ₁ * den t = ∑ k : Fin m, Real.exp (β * yt k) * w k := by
    dsimp [μ₁, softmaxW, den, yt]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hden_ne]
  have hsum_eq : ∑ k : Fin m, β * w k * Real.exp (β * yt k) = β * (μ₁ * den t) := by
    rw [hμ₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_eq]
  dsimp [softmaxW, num, den, yt]
  field_simp [hden_ne]

/-- First, second, and third directional derivatives of `t ↦ smoothMax β (y + t w)`. -/
lemma hasDerivAt_smoothMax_dir1 {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (y w : Fin m → ℝ)
    (t : ℝ) :
    HasDerivAt (fun s => smoothMax β (fun k => y k + s * w k))
      (∑ k : Fin m, softmaxW β (fun k => y k + t * w k) k * w k) t := by
  let den : ℝ → ℝ := fun s => ∑ k : Fin m, Real.exp (β * (y k + s * w k))
  have hden : HasDerivAt den (∑ k : Fin m, β * w k * Real.exp (β * (y k + t * w k))) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hlin : HasDerivAt (fun s => β * (y k + s * w k)) (β * w k) t := by
      have h1 : HasDerivAt (fun s => y k + s * w k) (w k) t := by
        simpa using (hasDerivAt_const t (y k)).fun_add ((hasDerivAt_id t).mul_const (w k))
      exact h1.const_mul β
    exact (hlin.exp).congr_deriv (by ring)
  have hden_pos : 0 < den t := sum_exp_pos hm β _
  have hlog := (hden.log hden_pos.ne').const_mul β⁻¹
  refine hlog.congr_deriv ?_
  dsimp [softmaxW, den]
  have hden_ne : (∑ k : Fin m, Real.exp (β * (y k + t * w k))) ≠ 0 := hden_pos.ne'
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hβ.ne', hden_ne]

lemma hasDerivAt_smoothMax_dir2 {m : ℕ} (hm : 0 < m) (β : ℝ) (y w : Fin m → ℝ) (t : ℝ) :
    let yt : Fin m → ℝ := fun k => y k + t * w k
    let μ₁ : ℝ := ∑ k : Fin m, softmaxW β yt k * w k
    HasDerivAt (fun s => ∑ k : Fin m, softmaxW β (fun j => y j + s * w j) k * w k)
      (β * ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) ^ 2) t := by
  intro yt μ₁
  have hsum : HasDerivAt (fun s => ∑ k : Fin m, softmaxW β (fun j => y j + s * w j) k * w k)
      (∑ k : Fin m, (β * softmaxW β yt k * (w k - μ₁)) * w k) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_softmaxW_dir hm β y w k t).mul_const (w k)
  refine hsum.congr_deriv ?_
  have hzero : ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) = 0 := by
    have : ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) =
        (∑ k : Fin m, softmaxW β yt k * w k) - μ₁ * ∑ k : Fin m, softmaxW β yt k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, sum_softmaxW hm β yt, mul_one, sub_self]
  have hvar : ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) * w k =
      ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) ^ 2 := by
    have hdiff : ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) * w k -
        ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) ^ 2 =
        μ₁ * ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hzero, mul_zero] at hdiff
    linarith
  rw [← hvar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma hasDerivAt_smoothMax_dir3 {m : ℕ} (hm : 0 < m) (β : ℝ) (y w : Fin m → ℝ) (t : ℝ) :
    let yt : Fin m → ℝ := fun k => y k + t * w k
    let μ₁ : ℝ := ∑ k : Fin m, softmaxW β yt k * w k
    HasDerivAt (fun s => β * ∑ k : Fin m,
        softmaxW β (fun j => y j + s * w j) k *
          (w k - ∑ j : Fin m, softmaxW β (fun l => y l + s * w l) j * w j) ^ 2)
      (β ^ 2 * ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) ^ 3) t := by
  intro yt μ₁
  let μ1f : ℝ → ℝ := fun s => ∑ j : Fin m, softmaxW β (fun l => y l + s * w l) j * w j
  let μ2 : ℝ := ∑ j : Fin m, softmaxW β yt j * (w j - μ₁) ^ 2
  have hμ1 : HasDerivAt μ1f (β * μ2) t := hasDerivAt_smoothMax_dir2 hm β y w t
  have hterm : ∀ k : Fin m,
      HasDerivAt (fun s => softmaxW β (fun j => y j + s * w j) k * (w k - μ1f s) ^ 2)
        ((β * softmaxW β yt k * (w k - μ₁)) * (w k - μ₁) ^ 2 +
          softmaxW β yt k * (2 * (w k - μ₁) * (-(β * μ2)))) t := by
    intro k
    have h1 := hasDerivAt_softmaxW_dir hm β y w k t
    have h2 : HasDerivAt (fun s => (w k - μ1f s) ^ 2) (2 * (w k - μ₁) * (-(β * μ2))) t := by
      have hsub : HasDerivAt (fun s => w k - μ1f s) (-(β * μ2)) t := by
        simpa using (hasDerivAt_const t (w k)).fun_sub hμ1
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (w k - μ₁)) (w k - μ₁) := by
        simpa using hasDerivAt_pow 2 (w k - μ₁)
      exact hsq.comp t hsub
    exact h1.mul h2
  have hsum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) fun k _ => hterm k).const_mul β
  refine hsum.congr_deriv ?_
  have hzero : ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) = 0 := by
    have : ∑ k : Fin m, softmaxW β yt k * (w k - μ₁) =
        (∑ k : Fin m, softmaxW β yt k * w k) - μ₁ * ∑ k : Fin m, softmaxW β yt k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, sum_softmaxW hm β yt, mul_one, sub_self]
  have hsplit : ∑ k : Fin m, ((β * softmaxW β yt k * (w k - μ₁)) * (w k - μ₁) ^ 2 +
      softmaxW β yt k * (2 * (w k - μ₁) * (-(β * μ2)))) =
      β * (∑ k : Fin m, softmaxW β yt k * (w k - μ₁) ^ 3) -
      2 * β * μ2 * (∑ k : Fin m, softmaxW β yt k * (w k - μ₁)) := by
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, hzero, mul_zero, sub_zero]
  ring

/-- Hessian entry `F_{jk}(y) = β (δ_{jk} p_j - p_j p_k)` of `smoothMax β`. -/
def smoothMaxHess {m : ℕ} (β : ℝ) (y : Fin m → ℝ) (j k : Fin m) : ℝ :=
  β * ((if j = k then softmaxW β y j else 0) - softmaxW β y j * softmaxW β y k)

/-- `ℓ¹` bound on the Hessian of `smoothMax β`: `∑_{j,k} |F_{jk}(y)| ≤ 2 β`. -/
lemma sum_abs_smoothMaxHess_le {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (y : Fin m → ℝ) :
    ∑ j : Fin m, ∑ k : Fin m, |smoothMaxHess β y j k| ≤ 2 * β := by
  have hterm : ∀ j k : Fin m, |smoothMaxHess β y j k| ≤
      β * ((if j = k then softmaxW β y j else 0) + softmaxW β y j * softmaxW β y k) := by
    intro j k
    unfold smoothMaxHess
    rw [abs_mul, abs_of_pos hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    calc |(if j = k then softmaxW β y j else 0) - softmaxW β y j * softmaxW β y k|
        ≤ |if j = k then softmaxW β y j else 0| + |softmaxW β y j * softmaxW β y k| :=
          abs_sub _ _
      _ = (if j = k then softmaxW β y j else 0) + softmaxW β y j * softmaxW β y k := by
          rw [abs_of_nonneg (by split_ifs <;> [exact softmaxW_nonneg hm β y j; exact le_refl 0]),
              abs_of_nonneg (mul_nonneg (softmaxW_nonneg hm β y j) (softmaxW_nonneg hm β y k))]
  calc ∑ j : Fin m, ∑ k : Fin m, |smoothMaxHess β y j k|
      ≤ ∑ j : Fin m, ∑ k : Fin m,
          β * ((if j = k then softmaxW β y j else 0) + softmaxW β y j * softmaxW β y k) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
    _ = β * ((∑ j : Fin m, ∑ k : Fin m, if j = k then softmaxW β y j else 0) +
          (∑ j : Fin m, ∑ k : Fin m, softmaxW β y j * softmaxW β y k)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ = β * (1 + 1) := by
        congr 1
        · have h1 : (∑ j : Fin m, ∑ k : Fin m, if j = k then softmaxW β y j else 0) = 1 := by
            have h1' : ∀ j : Fin m, (∑ k : Fin m, if j = k then softmaxW β y j else 0) = softmaxW β y j := by
              intro j; simp
            simp_rw [h1', sum_softmaxW hm β y]
          have h2 : (∑ j : Fin m, ∑ k : Fin m, softmaxW β y j * softmaxW β y k) = 1 := by
            simp_rw [← Finset.mul_sum, sum_softmaxW hm β y, mul_one, sum_softmaxW hm β y]
          rw [h1, h2]
    _ = 2 * β := by ring

/-! ### 2. Explicit `C³` Decreasing Cutoff -/

/-- Explicit `C³` decreasing cutoff: `1` on `(-∞, 0]`, `0` on `[1, ∞)`, and the degree-7 Hermite
polynomial `1 - 35 x⁴ + 84 x⁵ - 70 x⁶ + 20 x⁷` on `(0, 1)`. -/
def smoothCutoff (x : ℝ) : ℝ :=
  if x ≤ 0 then 1
  else if 1 ≤ x then 0
  else 1 - 35 * x ^ 4 + 84 * x ^ 5 - 70 * x ^ 6 + 20 * x ^ 7

def smoothCutoff1 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 0
  else -140 * x ^ 3 + 420 * x ^ 4 - 420 * x ^ 5 + 140 * x ^ 6

def smoothCutoff2 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 0
  else -420 * x ^ 2 + 1680 * x ^ 3 - 2100 * x ^ 4 + 840 * x ^ 5

def smoothCutoff3 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 0
  else -840 * x + 5040 * x ^ 2 - 8400 * x ^ 3 + 4200 * x ^ 4

lemma smoothCutoff1_nonpos (x : ℝ) : smoothCutoff1 x ≤ 0 := by
  unfold smoothCutoff1
  split_ifs with h0 h1
  · exact le_refl 0
  · exact le_refl 0
  · push Not at h0 h1
    have hfac : -140 * x ^ 3 + 420 * x ^ 4 - 420 * x ^ 5 + 140 * x ^ 6 =
        -140 * x ^ 3 * (1 - x) ^ 3 := by ring
    rw [hfac]
    have h1 : 0 ≤ x ^ 3 := pow_nonneg h0.le 3
    have h2 : 0 ≤ (1 - x) ^ 3 := pow_nonneg (by linarith) 3
    nlinarith

lemma abs_smoothCutoff1_le (x : ℝ) : |smoothCutoff1 x| ≤ 4 := by
  unfold smoothCutoff1
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hfac : -140 * x ^ 3 + 420 * x ^ 4 - 420 * x ^ 5 + 140 * x ^ 6 =
        -140 * (x * (1 - x)) ^ 3 := by ring
    rw [hfac, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 140)]
    have hprod_nonneg : 0 ≤ x * (1 - x) := mul_nonneg h0.le (by linarith)
    have hprod_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [abs_of_nonneg (pow_nonneg hprod_nonneg 3)]
    have hcube : (x * (1 - x)) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hprod_nonneg hprod_le 3
    linarith

lemma abs_smoothCutoff2_le (x : ℝ) : |smoothCutoff2 x| ≤ 5040 := by
  unfold smoothCutoff2
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hx3 : x ^ 3 ≤ 1 := by nlinarith
    have hx4 : x ^ 4 ≤ 1 := by nlinarith
    have hx5 : x ^ 5 ≤ 1 := by nlinarith
    have hx2' : 0 ≤ x ^ 2 := by positivity
    have hx3' : 0 ≤ x ^ 3 := by positivity
    have hx4' : 0 ≤ x ^ 4 := by positivity
    have hx5' : 0 ≤ x ^ 5 := by positivity
    rw [abs_le]; constructor <;> linarith

lemma abs_smoothCutoff3_le (x : ℝ) : |smoothCutoff3 x| ≤ 18480 := by
  unfold smoothCutoff3
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hx3 : x ^ 3 ≤ 1 := by nlinarith
    have hx4 : x ^ 4 ≤ 1 := by nlinarith
    have hx2' : 0 ≤ x ^ 2 := by positivity
    have hx3' : 0 ≤ x ^ 3 := by positivity
    have hx4' : 0 ≤ x ^ 4 := by positivity
    rw [abs_le]; constructor <;> linarith

/-- Helper: gluing `HasDerivAt` for a piecewise polynomial constant on `(-∞, 0]` and `[1, ∞)`
whose value and derivative match at `0` and `1`. -/
lemma hasDerivAt_piecewise_Ioo {p p' : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hp : ∀ x, HasDerivAt p (p' x) x)
    (hp0 : p 0 = c₀) (hp1 : p 1 = c₁)
    (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (x : ℝ) :
    HasDerivAt (fun t => if t ≤ 0 then c₀ else if 1 ≤ t then c₁ else p t)
      (if x ≤ 0 then 0 else if 1 ≤ x then 0 else p' x) x := by
  let g : ℝ → ℝ := fun t => if t ≤ 0 then c₀ else if 1 ≤ t then c₁ else p t
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · simp only [hx0.le, ↓reduceIte]
    have hev : g =ᶠ[nhds x] fun _ => c₀ := by
      filter_upwards [Iio_mem_nhds hx0] with t ht
      simp [g, le_of_lt (Set.mem_Iio.mp ht)]
    exact (hasDerivAt_const x c₀).congr_of_eventuallyEq hev
  · simp only [le_refl, ↓reduceIte]
    have hleft : HasDerivWithinAt g 0 (Set.Iic 0) 0 := by
      have heq : Set.EqOn g (fun _ => c₀) (Set.Iic 0) := fun t ht => by simp [g, Set.mem_Iic.mp ht]
      exact (hasDerivWithinAt_const 0 (Set.Iic 0) c₀).congr heq (by simp [g])
    have hright : HasDerivWithinAt g 0 (Set.Ici 0) 0 := by
      have hev : g =ᶠ[nhdsWithin 0 (Set.Ici 0)] p := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
          self_mem_nhdsWithin] with t ht1 ht0
        simp only [Set.mem_Iio, Set.mem_Ici] at ht1 ht0
        by_cases h : t ≤ 0
        · have ht_eq : t = 0 := le_antisymm h ht0
          subst ht_eq; simp [g, hp0]
        · simp [g, h, not_le.mpr ht1]
      exact ((hp 0).hasDerivWithinAt.congr_deriv hp'0).congr_of_eventuallyEq hev (by simp [g, hp0])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hnot0 : ¬ (x ≤ 0) := not_le.mpr hx0
      have hnot1 : ¬ (1 ≤ x) := not_le.mpr hx1
      simp only [hnot0, hnot1, ↓reduceIte]
      have hev : g =ᶠ[nhds x] p := by
        filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
        simp [g, not_le.mpr ht.1, not_le.mpr ht.2]
      exact (hp x).congr_of_eventuallyEq hev
    · simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte]
      have hleft : HasDerivWithinAt g 0 (Set.Iic 1) 1 := by
        have hev : g =ᶠ[nhdsWithin 1 (Set.Iic 1)] p := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
            self_mem_nhdsWithin] with t ht0 ht1
          simp only [Set.mem_Ioi, Set.mem_Iic] at ht0 ht1
          by_cases h : 1 ≤ t
          · have ht_eq : t = 1 := le_antisymm ht1 h
            subst ht_eq; simp [g, hp1]
          · simp [g, not_le.mpr ht0, h]
        exact ((hp 1).hasDerivWithinAt.congr_deriv hp'1).congr_of_eventuallyEq hev (by simp [g, hp1])
      have hright : HasDerivWithinAt g 0 (Set.Ici 1) 1 := by
        have heq : Set.EqOn g (fun _ => c₁) (Set.Ici 1) := fun t ht => by
          have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
          simp [g, show ¬ (t ≤ 0) by linarith, ht1]
        exact (hasDerivWithinAt_const 1 (Set.Ici 1) c₁).congr heq (by simp [g])
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · have hnot0 : ¬ (x ≤ 0) := by linarith
      simp only [hnot0, hx1.le, ↓reduceIte]
      have hev : g =ᶠ[nhds x] fun _ => c₁ := by
        filter_upwards [Ioi_mem_nhds hx1] with t ht
        have ht1 : 1 ≤ t := le_of_lt ht
        simp [g, show ¬ (t ≤ 0) by linarith, ht1]
      exact (hasDerivAt_const x c₁).congr_of_eventuallyEq hev

lemma hasDerivAt_smoothCutoff (x : ℝ) : HasDerivAt smoothCutoff (smoothCutoff1 x) x := by
  refine hasDerivAt_piecewise_Ioo (p := fun t => 1 - 35 * t ^ 4 + 84 * t ^ 5 - 70 * t ^ 6 + 20 * t ^ 7)
    (p' := fun t => -140 * t ^ 3 + 420 * t ^ 4 - 420 * t ^ 5 + 140 * t ^ 6)
    ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
  intro t
  have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have h5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
  have h6 : HasDerivAt (fun s : ℝ => s ^ 6) (6 * t ^ 5) t := by simpa using hasDerivAt_pow 6 t
  have h7 : HasDerivAt (fun s : ℝ => s ^ 7) (7 * t ^ 6) t := by simpa using hasDerivAt_pow 7 t
  exact (((((hasDerivAt_const t (1 : ℝ)).sub (h4.const_mul 35)).add (h5.const_mul 84)).sub
    (h6.const_mul 70)).add (h7.const_mul 20)).congr_deriv (by ring)

lemma hasDerivAt_smoothCutoff1 (x : ℝ) : HasDerivAt smoothCutoff1 (smoothCutoff2 x) x := by
  refine hasDerivAt_piecewise_Ioo
    (p := fun t => -140 * t ^ 3 + 420 * t ^ 4 - 420 * t ^ 5 + 140 * t ^ 6)
    (p' := fun t => -420 * t ^ 2 + 1680 * t ^ 3 - 2100 * t ^ 4 + 840 * t ^ 5)
    ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
  intro t
  have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have h5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
  have h6 : HasDerivAt (fun s : ℝ => s ^ 6) (6 * t ^ 5) t := by simpa using hasDerivAt_pow 6 t
  exact ((((h3.const_mul (-140)).add (h4.const_mul 420)).sub (h5.const_mul 420)).add
    (h6.const_mul 140)).congr_deriv (by ring)

lemma hasDerivAt_smoothCutoff2 (x : ℝ) : HasDerivAt smoothCutoff2 (smoothCutoff3 x) x := by
  refine hasDerivAt_piecewise_Ioo
    (p := fun t => -420 * t ^ 2 + 1680 * t ^ 3 - 2100 * t ^ 4 + 840 * t ^ 5)
    (p' := fun t => -840 * t + 5040 * t ^ 2 - 8400 * t ^ 3 + 4200 * t ^ 4)
    ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
  intro t
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have h5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
  exact ((((h2.const_mul (-420)).add (h3.const_mul 1680)).sub (h4.const_mul 2100)).add
    (h5.const_mul 840)).congr_deriv (by ring)

lemma smoothCutoff_antitone : Antitone smoothCutoff :=
  antitone_of_deriv_nonpos (fun x => (hasDerivAt_smoothCutoff x).differentiableAt)
    (fun x => by rw [(hasDerivAt_smoothCutoff x).deriv]; exact smoothCutoff1_nonpos x)

lemma smoothCutoff_mem_Icc (x : ℝ) : smoothCutoff x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · have h1 : smoothCutoff 1 = 0 := by simp [smoothCutoff]
    by_cases hx : 1 ≤ x
    · simp [smoothCutoff, show ¬ (x ≤ 0) by linarith, hx]
    · push Not at hx
      rw [← h1]
      exact smoothCutoff_antitone hx.le
  · have h0 : smoothCutoff 0 = 1 := by simp [smoothCutoff]
    by_cases hx : x ≤ 0
    · simp [smoothCutoff, hx]
    · push Not at hx
      rw [← h0]
      exact smoothCutoff_antitone hx.le

/-! ### 3. Third-Order 1D Taylor Remainder Bound -/

/-- Elementary 1D third-order Taylor remainder bound: if `h` has continuous derivatives `h₁, h₂, h₃`
with `|h₃(t)| ≤ M` on `[0, 1]`, then `|h(1) - h(0) - h₁(0) - h₂(0) / 2| ≤ M / 6`. -/
lemma taylor_third_order_bound {h h₁ h₂ h₃ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h₁ t) t)
    (hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h₁ (h₂ t) t)
    (hd3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h₂ (h₃ t) t)
    (hcont3 : ContinuousOn h₃ (Set.Icc 0 1))
    (hbound3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h₃ t| ≤ M) :
    |h 1 - h 0 - h₁ 0 - h₂ 0 / 2| ≤ M / 6 := by
  let R : ℝ → ℝ := fun t => h 1 - h t - (1 - t) * h₁ t - (1 - t) ^ 2 / 2 * h₂ t
  have hR_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt R (-(1 - t) ^ 2 / 2 * h₃ t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h1t : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hsq : HasDerivAt (fun s : ℝ => (1 - s) ^ 2 / 2) (-(1 - t)) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (1 - t)) (1 - t) := by
        simpa using hasDerivAt_pow 2 (1 - t)
      exact ((hp.comp t h1t).div_const 2).congr_deriv (by ring)
    have hA : HasDerivAt (fun s => (1 - s) * h₁ s) ((-1) * h₁ t + (1 - t) * h₂ t) t :=
      h1t.mul (hd2 t ht)
    have hB : HasDerivAt (fun s => (1 - s) ^ 2 / 2 * h₂ s)
        (-(1 - t) * h₂ t + (1 - t) ^ 2 / 2 * h₃ t) t :=
      hsq.mul (hd3 t ht)
    have hC := (((hasDerivAt_const t (h 1)).fun_sub (hd1 t ht)).fun_sub hA).fun_sub hB
    exact hC.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t => -(1 - t) ^ 2 / 2 * h₃ t) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ => -(1 - t) ^ 2 / 2 * h₃ t) (Set.Icc 0 1) :=
      (Continuous.continuousOn (by continuity)).mul hcont3
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hR_deriv hint
  have hR1 : R 1 = 0 := by simp [R]
  have hR0 : R 0 = h 1 - h 0 - h₁ 0 - h₂ 0 / 2 := by simp [R]; ring
  have heq : h 1 - h 0 - h₁ 0 - h₂ 0 / 2 = ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * h₃ t := by
    have hneg : ∫ t in (0 : ℝ)..1, -(1 - t) ^ 2 / 2 * h₃ t =
        -(∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * h₃ t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hR1, hR0, hneg] at hftc
    linarith
  rw [heq]
  have hnorm_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * h₃ t‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * M := by
    calc ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * h₃ t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖(1 - t) ^ 2 / 2 * h₃ t‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * M := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht => ?_
          · exact ((Continuous.continuousOn (by continuity)).mul hcont3).norm.intervalIntegrable_of_Icc
              (by norm_num)
          · exact (Continuous.continuousOn (by continuity)).intervalIntegrable_of_Icc (by norm_num)
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ 2 / 2)]
            exact mul_le_mul_of_nonneg_left (hbound3 t ht) (by positivity)
  have hval : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * M = M / 6 := by
    have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => -(1 - s) ^ 3 / 6 * M) ((1 - t) ^ 2 / 2 * M) t := by
      intro t _
      have h1t : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * (1 - t) ^ 2) (1 - t) := by
        simpa using hasDerivAt_pow 3 (1 - t)
      exact ((((h3.comp t h1t).neg).div_const 6).mul_const M).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((Continuous.continuousOn (by continuity)).intervalIntegrable_of_Icc (by norm_num))]
    ring
  rw [← Real.norm_eq_abs]
  exact hnorm_le.trans (le_of_eq hval)

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
