import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.Defs
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.GaussianTools
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.LindebergStep
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Real Block Representation, Spectral MGF Bound, and Coordinatewise Gaussian IBP

This module provides the linear-algebraic and Gaussian tools for Step 2 of Lemma 1
(`lem:compare` in `main.tex`):
1. `realBlock N H`: the symmetric `2N × 2N` real block matrix representing `offDiagMat H / (2 √N)`,
   with exact quadratic form, trace covariance, and operator-norm `≤ 1 / √N` bounds.
2. `expect_max_quadForm_le`: via the spectral theorem and orthogonal invariance of `stdGaussPi`,
   the maximum of `|hᵀ S_{jk} h - tr(S_{jk})|` over `m²` symmetrized products `S_{jk}` has
   expectation `≤ 5 √((log(2 m²) + 1) / N)` whenever `16 (log(2 m²) + 1) ≤ N`.
3. `gaussian_ibp_pi`: coordinatewise Stein's lemma on `stdGaussPi ι`.
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Real Block Representation of `offDiagMat H / (2 √N)` -/

/-- Real `2N × 2N` block matrix representing `offDiagMat H / (2 √N)` on `Fin N ⊕ Fin N`. -/
def realBlock (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.of fun p q =>
    match p, q with
    | Sum.inl a, Sum.inl b => (offDiagMat H a b).re / (2 * Real.sqrt (N : ℝ))
    | Sum.inl a, Sum.inr b => -((offDiagMat H a b).im) / (2 * Real.sqrt (N : ℝ))
    | Sum.inr a, Sum.inl b => (offDiagMat H a b).im / (2 * Real.sqrt (N : ℝ))
    | Sum.inr a, Sum.inr b => (offDiagMat H a b).re / (2 * Real.sqrt (N : ℝ))

lemma realBlock_diag_zero (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) (p : Fin N ⊕ Fin N) :
    realBlock N H p p = 0 := by
  cases p <;> simp [realBlock, offDiagMat]

lemma realBlock_trace_zero (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) :
    (realBlock N H).trace = 0 := by
  simp_rw [Matrix.trace, Matrix.diag_apply, realBlock_diag_zero]
  simp

lemma realBlock_isSymmetric {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    (realBlock N H).IsHermitian := by
  ext p q
  have hoff : ∀ a b : Fin N, offDiagMat H b a = star (offDiagMat H a b) := by
    intro a b; unfold offDiagMat
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [Matrix.of_apply, hab, hba, ↓reduceIte]
      have h := congrFun (congrFun hH b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
  cases p with
  | inl a =>
    cases q with
    | inl b =>
      simp only [Matrix.conjTranspose_apply, star_trivial, realBlock, Matrix.of_apply]
      rw [hoff a b, Complex.star_def, Complex.conj_re]
    | inr b =>
      simp only [Matrix.conjTranspose_apply, star_trivial, realBlock, Matrix.of_apply]
      rw [hoff a b, Complex.star_def, Complex.conj_im]
  | inr a =>
    cases q with
    | inl b =>
      simp only [Matrix.conjTranspose_apply, star_trivial, realBlock, Matrix.of_apply]
      rw [hoff a b, Complex.star_def, Complex.conj_im, neg_neg]
    | inr b =>
      simp only [Matrix.conjTranspose_apply, star_trivial, realBlock, Matrix.of_apply]
      rw [hoff a b, Complex.star_def, Complex.conj_re]

/-- Quadratic form identity: `h ⬝ᵥ (realBlock N H) *ᵥ h = N^{-1/2} Re(∑_{a ≠ b} conj(g_a) H_{ab} g_b)`
where `g_a = (h(inl a) + I h(inr a)) / √2`. -/
lemma realBlock_quadForm {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (h : Fin N ⊕ Fin N → ℝ) :
    let g : Fin N → ℂ := fun a =>
      ((h (Sum.inl a) / Real.sqrt 2 : ℝ) : ℂ) + ((h (Sum.inr a) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
    dotProduct h ((realBlock N H).mulVec h) =
      (Real.sqrt (N : ℝ))⁻¹ *
        (∑ a : Fin N, ∑ b : Fin N, if a = b then (0 : ℂ) else star (g a) * H a b * g b).re := by
  intro g
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, realBlock, Matrix.of_apply]
  rw [Complex.re_sum, Finset.mul_sum]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · simp [hab, offDiagMat]
  · simp only [hab, ↓reduceIte, offDiagMat, Matrix.of_apply]
    have hgre : (g a).re = h (Sum.inl a) / Real.sqrt 2 := by simp [g]
    have hgim : (g a).im = h (Sum.inr a) / Real.sqrt 2 := by simp [g]
    have hgre' : (g b).re = h (Sum.inl b) / Real.sqrt 2 := by simp [g]
    have hgim' : (g b).im = h (Sum.inr b) / Real.sqrt 2 := by simp [g]
    rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, hgre, hgim, hgre', hgim']
    have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, ← sq, h2]
    simp only [div_eq_mul_inv]
    linear_combination
      ((Real.sqrt (N : ℝ))⁻¹ * (h (Sum.inl a) * (H a b).re * h (Sum.inl b) -
        h (Sum.inl a) * (H a b).im * h (Sum.inr b) +
        h (Sum.inr a) * (H a b).im * h (Sum.inl b) +
        h (Sum.inr a) * (H a b).re * h (Sum.inr b))) * hinv2.symm

/-- Trace covariance identity: `2 tr(realBlock N H * realBlock N K) = N⁻¹ Re(tr(offDiagMat H * offDiagMat K))`. -/
lemma two_mul_trace_realBlock_mul {N : ℕ} (H K : Matrix (Fin N) (Fin N) ℂ) :
    2 * (realBlock N H * realBlock N K).trace =
      (N : ℝ)⁻¹ * ((offDiagMat H * offDiagMat K).trace).re := by
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    realBlock, Matrix.of_apply]
  rw [Complex.re_sum, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.mul_re]
  have hNsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hNne : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))
    field_simp [hNne]
    rw [hNsq]; ring

/-- Operator norm bound: for a Hermitian contraction `H`, `‖realBlock N H *ᵥ x‖₂ ≤ (1 / √N) ‖x‖₂`. -/
lemma realBlock_opNorm_le {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH_op : ∀ v : Fin N → ℂ, ∑ i : Fin N, ‖(H.mulVec v) i‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2)
    (x : Fin N ⊕ Fin N → ℝ) :
    ∑ p : Fin N ⊕ Fin N, ((realBlock N H).mulVec x p) ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ p : Fin N ⊕ Fin N, (x p) ^ 2 := by
  -- Complexify x as v a = x (inl a) + I * x (inr a)
  let v : Fin N → ℂ := fun a => (x (Sum.inl a) : ℂ) + (x (Sum.inr a) : ℂ) * Complex.I
  have hv_norm : ∑ a : Fin N, ‖v a‖ ^ 2 = ∑ p : Fin N ⊕ Fin N, (x p) ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [v]; ring
  -- (realBlock N H *ᵥ x) encodes (offDiagMat H *ᵥ v) / (2 √N)
  have hmul_eq : ∀ a : Fin N,
      ((realBlock N H).mulVec x (Sum.inl a)) ^ 2 + ((realBlock N H).mulVec x (Sum.inr a)) ^ 2 =
      ‖((offDiagMat H).mulVec v) a‖ ^ 2 / (4 * (N : ℝ)) := by
    intro a
    have hre : ((offDiagMat H).mulVec v a).re =
        (2 * Real.sqrt (N : ℝ)) * ((realBlock N H).mulVec x (Sum.inl a)) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realBlock, Matrix.of_apply,
        Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hne : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
      simp only [v, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        add_zero, mul_one, zero_add]
      field_simp [hne]; ring
    have him : ((offDiagMat H).mulVec v a).im =
        (2 * Real.sqrt (N : ℝ)) * ((realBlock N H).mulVec x (Sum.inr a)) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realBlock, Matrix.of_apply,
        Complex.im_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hne : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
      simp only [v, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        add_zero, mul_one, zero_add]
      field_simp [hne]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hNsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hNne]
    nlinarith [hNsq]
  -- Bound ‖offDiagMat H *ᵥ v‖₂² ≤ 4 ‖v‖₂² via offDiagMat H = H - diagPartMat H
  have hoff_op : ∑ a : Fin N, ‖((offDiagMat H).mulVec v) a‖ ^ 2 ≤ 4 * ∑ a : Fin N, ‖v a‖ ^ 2 := by
    have hsplit : ∀ a : Fin N,
        ((offDiagMat H).mulVec v) a = (H.mulVec v) a - H a a * v a := by
      intro a
      simp only [Matrix.mulVec, dotProduct, offDiagMat, Matrix.of_apply]
      have hterm : ∀ b : Fin N, (if a = b then (0 : ℂ) else H a b) * v b =
          H a b * v b - if b = a then H a a * v a else 0 := by
        intro b; by_cases hab : a = b
        · subst hab; simp
        · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
      rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hdiag_le : ∀ a : Fin N, ‖H a a * v a‖ ^ 2 ≤ ‖v a‖ ^ 2 := by
      intro a
      rw [norm_mul, mul_pow]
      have h1 : ‖H a a‖ ^ 2 ≤ 1 := by
        let e : Fin N → ℂ := fun i => if i = a then 1 else 0
        have he_norm : ∑ i : Fin N, ‖e i‖ ^ 2 = 1 := by
          have : ∀ i : Fin N, ‖e i‖ ^ 2 = if i = a then 1 else 0 := fun i => by
            by_cases hi : i = a <;> simp [e, hi]
          simp_rw [this]; simp
        have hmul_e : (H.mulVec e) a = H a a := by
          simp only [Matrix.mulVec, dotProduct, e, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        calc ‖H a a‖ ^ 2 = ‖(H.mulVec e) a‖ ^ 2 := by rw [hmul_e]
          _ ≤ ∑ i : Fin N, ‖(H.mulVec e) i‖ ^ 2 :=
              Finset.single_le_sum (f := fun i => ‖(H.mulVec e) i‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
          _ ≤ ∑ i : Fin N, ‖e i‖ ^ 2 := hH_op e
          _ = 1 := he_norm
      nlinarith [sq_nonneg ‖v a‖]
    have hpt : ∀ a : Fin N, ‖((offDiagMat H).mulVec v) a‖ ^ 2 ≤
        2 * ‖(H.mulVec v) a‖ ^ 2 + 2 * ‖v a‖ ^ 2 := by
      intro a
      rw [hsplit a]
      have htri : ‖(H.mulVec v) a - H a a * v a‖ ≤ ‖(H.mulVec v) a‖ + ‖H a a * v a‖ :=
        norm_sub_le _ _
      have hsq1 : ‖(H.mulVec v) a - H a a * v a‖ ^ 2 ≤ (‖(H.mulVec v) a‖ + ‖H a a * v a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (‖(H.mulVec v) a‖ + ‖H a a * v a‖) ^ 2 ≤
          2 * ‖(H.mulVec v) a‖ ^ 2 + 2 * ‖H a a * v a‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(H.mulVec v) a‖ - ‖H a a * v a‖)]
      linarith [hsq1, hsq2, hdiag_le a]
    calc ∑ a : Fin N, ‖((offDiagMat H).mulVec v) a‖ ^ 2
        ≤ ∑ a : Fin N, (2 * ‖(H.mulVec v) a‖ ^ 2 + 2 * ‖v a‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => hpt a
      _ = 2 * (∑ a : Fin N, ‖(H.mulVec v) a‖ ^ 2) + 2 * (∑ a : Fin N, ‖v a‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (∑ a : Fin N, ‖v a‖ ^ 2) + 2 * (∑ a : Fin N, ‖v a‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hH_op v) (by norm_num)) (le_refl _)
      _ = 4 * ∑ a : Fin N, ‖v a‖ ^ 2 := by ring
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp_rw [hmul_eq]
  rw [← Finset.sum_div, ← hv_norm]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * N)]
  have hrew : (N : ℝ)⁻¹ * (∑ a : Fin N, ‖v a‖ ^ 2) * (4 * (N : ℝ)) = 4 * ∑ a : Fin N, ‖v a‖ ^ 2 := by
    field_simp [hNpos.ne']
  rw [hrew]
  exact hoff_op

/-! ### 2. Spectral MGF Bound for Centered Gaussian Quadratic Forms -/

/-- Symmetrized product `S = (A * B + B * A) / 2` of two symmetric matrices with operator norm `≤ 1/√N`
is symmetric and has operator norm `≤ 1/N`. -/
lemma symProd_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((1 / 2 : ℝ) • (A * B + B * A)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB, add_comm]

lemma symProd_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ x : ι → ℝ, ∑ p, (A.mulVec x p) ^ 2 ≤ r * ∑ p, (x p) ^ 2)
    (hB : ∀ x : ι → ℝ, ∑ p, (B.mulVec x p) ^ 2 ≤ r * ∑ p, (x p) ^ 2)
    (x : ι → ℝ) :
    ∑ p, (((1 / 2 : ℝ) • (A * B + B * A)).mulVec x p) ^ 2 ≤ r ^ 2 * ∑ p, (x p) ^ 2 := by
  have hpt : ∀ p : ι,
      (((1 / 2 : ℝ) • (A * B + B * A)).mulVec x p) ^ 2 ≤
      ((A.mulVec (B.mulVec x) p) ^ 2 + (B.mulVec (A.mulVec x) p) ^ 2) / 2 := by
    intro p
    have heq : ((1 / 2 : ℝ) • (A * B + B * A)).mulVec x p =
        (A.mulVec (B.mulVec x) p + B.mulVec (A.mulVec x) p) / 2 := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec,
          Pi.add_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      ring
    rw [heq]
    nlinarith [sq_nonneg (A.mulVec (B.mulVec x) p - B.mulVec (A.mulVec x) p)]
  calc ∑ p, (((1 / 2 : ℝ) • (A * B + B * A)).mulVec x p) ^ 2
      ≤ ∑ p, ((A.mulVec (B.mulVec x) p) ^ 2 + (B.mulVec (A.mulVec x) p) ^ 2) / 2 :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = ((∑ p, (A.mulVec (B.mulVec x) p) ^ 2) + ∑ p, (B.mulVec (A.mulVec x) p) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (r * (∑ p, (B.mulVec x p) ^ 2) + r * (∑ p, (A.mulVec x p) ^ 2)) / 2 :=
        div_le_div_of_nonneg_right (add_le_add (hA _) (hB _)) (by norm_num)
    _ ≤ (r * (r * ∑ p, (x p) ^ 2) + r * (r * ∑ p, (x p) ^ 2)) / 2 :=
        div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left (hB x) hr)
            (mul_le_mul_of_nonneg_left (hA x) hr)) (by norm_num)
    _ = r ^ 2 * ∑ p, (x p) ^ 2 := by ring

/-- Centered quadratic form MGF bound: if `S` is a real symmetric `2N × 2N` matrix with
`‖S‖_op ≤ 1 / N`, then for `|t| ≤ N / 4`,
`E[exp(t (hᵀ S h - tr S))] ≤ exp(4 t² / N)`. -/
lemma quadForm_mgf_bound {N : ℕ} (hN : 0 < N)
    {S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hS : S.IsHermitian)
    (hS_op : ∀ x : Fin N ⊕ Fin N → ℝ,
      ∑ p, (S.mulVec x p) ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 * ∑ p, (x p) ^ 2)
    {t : ℝ} (ht : |t| ≤ (N : ℝ) / 4) :
    Integrable (fun h => Real.exp (t * (dotProduct h (S.mulVec h) - S.trace)))
      (stdGaussPi (Fin N ⊕ Fin N)) ∧
    ∫ h, Real.exp (t * (dotProduct h (S.mulVec h) - S.trace)) ∂(stdGaussPi (Fin N ⊕ Fin N)) ≤
      Real.exp (4 * t ^ 2 / (N : ℝ)) := by
  let ι := Fin N ⊕ Fin N
  -- Spectral theorem gives orthonormal eigenbasis b and real eigenvalues lam
  let b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := hS.eigenvectorBasis
  let lam : ι → ℝ := hS.eigenvalues
  -- Every eigenvalue satisfies |lam r| ≤ 1 / N
  have hlam_le : ∀ r : ι, |lam r| ≤ (N : ℝ)⁻¹ := by
    intro r
    let v : ι → ℝ := fun p => (b r).ofLp p
    have hv_norm : ∑ p : ι, (v p) ^ 2 = 1 := by
      have h1 : ‖b r‖ ^ 2 = 1 := by rw [b.orthonormal.1 r, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [v, Real.norm_eq_abs, sq_abs] using h1
    have heig : S.mulVec v = fun p => lam r * v p := by
      funext p
      have h := congrFun (hS.mulVec_eigenvectorBasis r) p
      simpa [v, b, lam, Pi.smul_apply, smul_eq_mul] using h
    have hsq : (lam r) ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 := by
      have h := hS_op v
      rw [heig, hv_norm, mul_one] at h
      have hsum : ∑ p : ι, (lam r * v p) ^ 2 = (lam r) ^ 2 := by
        have : ∀ p : ι, (lam r * v p) ^ 2 = (lam r) ^ 2 * (v p) ^ 2 := fun p => by ring
        simp_rw [this, ← Finset.mul_sum, hv_norm, mul_one]
      rwa [hsum] at h
    have hnn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (lam r)]
  -- Coordinate map T(h) r = ⟪b r, WithLp.toLp 2 h⟫ preserves stdGaussPi ι
  have hmp : MeasurePreserving (fun h : ι → ℝ => fun r : ι => @inner ℝ _ _ (b r) (WithLp.toLp 2 h))
      (stdGaussPi ι) (stdGaussPi ι) :=
    measurePreserving_orthonormalBasis_stdGaussPi b
  -- Express hᵀ S h - tr S = ∑ r, lam r * ((T h r)² - 1)
  have hquad_eq : ∀ h : ι → ℝ,
      dotProduct h (S.mulVec h) - S.trace =
        ∑ r : ι, lam r * ((@inner ℝ _ _ (b r) (WithLp.toLp 2 h)) ^ 2 - 1) := by
    intro h
    have htr : S.trace = ∑ r : ι, lam r := hS.trace_eq_sum_eigenvalues
    have hquad : dotProduct h (S.mulVec h) =
        ∑ r : ι, lam r * (@inner ℝ _ _ (b r) (WithLp.toLp 2 h)) ^ 2 := by
      -- Expand h in the orthonormal basis b
      let x : EuclideanSpace ℝ ι := WithLp.toLp 2 h
      have hx : x = ∑ r : ι, (@inner ℝ _ _ (b r) x) • b r := (b.sum_repr' x).symm
      have hSx : WithLp.toLp 2 (S.mulVec h) = ∑ r : ι, (lam r * @inner ℝ _ _ (b r) x) • b r := by
        have hlin : WithLp.toLp 2 (S.mulVec h) =
            (Matrix.toEuclideanLin S) x := rfl
        rw [hlin, hx, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, mul_comm, mul_smul]
        refine congrArg₂ HSMul.hSMul (by rw [← hx]) ?_
        apply WithLp.ofLp_injective 2
        funext p
        have heig := congrFun (hS.mulVec_eigenvectorBasis r) p
        simpa [Matrix.toEuclideanLin, b, lam] using heig
      have hdot : dotProduct h (S.mulVec h) = @inner ℝ _ _ x (WithLp.toLp 2 (S.mulVec h)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [x, dotProduct, mul_comm]
      rw [hdot, hSx, inner_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_smul_right, real_inner_comm]
      ring
    rw [hquad, htr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  -- Now use measurePreserving_orthonormalBasis_stdGaussPi
  let Φ : (ι → ℝ) → (ι → ℝ) := fun h r => @inner ℝ _ _ (b r) (WithLp.toLp 2 h)
  have hΦ_me : MeasurableEmbedding Φ := by
    -- Φ is a continuous linear equivalence (orthogonal change of basis)
    let e : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv.trans
        (b.repr.toContinuousLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv)
    have hΦ_eq : Φ = e := by
      funext h r; simp [Φ, e, OrthonormalBasis.repr_apply_apply]
    rw [hΦ_eq]
    exact e.toHomeomorph.measurableEmbedding
  have hcomp_eq : (fun h : ι → ℝ => Real.exp (t * (dotProduct h (S.mulVec h) - S.trace))) =
      (fun g : ι → ℝ => ∏ r : ι, Real.exp ((t * lam r) * ((g r) ^ 2 - 1))) ∘ Φ := by
    funext h
    simp only [Function.comp_apply, Φ, hquad_eq h, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => by ring_nf
  have htl : ∀ r : ι, |t * lam r| ≤ 1 / 4 := fun r => by
    rw [abs_mul]
    calc |t| * |lam r| ≤ ((N : ℝ) / 4) * (N : ℝ)⁻¹ :=
          mul_le_mul ht (hlam_le r) (abs_nonneg _) (by positivity)
      _ = 1 / 4 := by
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hNne]
  have hint_g : Integrable (fun g : ι → ℝ => ∏ r : ι, Real.exp ((t * lam r) * ((g r) ^ 2 - 1)))
      (stdGaussPi ι) := by
    unfold stdGaussPi
    refine Integrable.fintype_prod (f := fun (r : ι) (x : ℝ) => Real.exp ((t * lam r) * (x ^ 2 - 1)))
      fun r => ?_
    have hlt : t * lam r < 1 / 2 := by linarith [(abs_le.mp (htl r)).2]
    rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    have hrew' : (fun x : ℝ => Real.exp ((t * lam r) * (x ^ 2 - 1)) * (gaussianPDF 0 1 x).toReal) =
        fun x => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t * lam r))) *
          Real.exp (-((1 - 2 * (t * lam r)) / 2) * x ^ 2) := by
      funext x
      rw [toReal_gaussianPDF]
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, mul_assoc (Real.sqrt (2 * Real.pi))⁻¹,
          ← Real.exp_add]
      congr 2; ring
    rw [hrew']
    exact (integrable_exp_neg_mul_sq (by linarith : (0 : ℝ) < (1 - 2 * (t * lam r)) / 2)).const_mul _
  rw [hcomp_eq]
  refine ⟨(hmp.integrable_comp_emb hΦ_me).mpr hint_g, ?_⟩
  have hint_eq := hmp.integral_comp hΦ_me
    (fun g : ι → ℝ => ∏ r : ι, Real.exp ((t * lam r) * ((g r) ^ 2 - 1)))
  change ∫ h, (fun g : ι → ℝ => ∏ r : ι, Real.exp ((t * lam r) * ((g r) ^ 2 - 1))) (Φ h)
      ∂(stdGaussPi ι) ≤ _
  rw [hint_eq]
  unfold stdGaussPi
  rw [integral_fintype_prod_eq_prod
    (f := fun (r : ι) (x : ℝ) => Real.exp ((t * lam r) * (x ^ 2 - 1)))]
  have hprod_le : ∏ r : ι, ∫ x : ℝ, Real.exp ((t * lam r) * (x ^ 2 - 1)) ∂gaussianReal 0 1 ≤
      ∏ r : ι, Real.exp (2 * (t * lam r) ^ 2) := by
    gcongr with r
    have hlt : t * lam r < 1 / 2 := by linarith [(abs_le.mp (htl r)).2]
    rw [integral_exp_chiSq_sub_one hlt]
    exact chiSq_mgf_bound (htl r)
  calc ∏ r : ι, ∫ x : ℝ, Real.exp ((t * lam r) * (x ^ 2 - 1)) ∂gaussianReal 0 1
      ≤ ∏ r : ι, Real.exp (2 * (t * lam r) ^ 2) := hprod_le
    _ = Real.exp (∑ r : ι, 2 * (t * lam r) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (4 * t ^ 2 / (N : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        calc ∑ r : ι, 2 * (t * lam r) ^ 2
            ≤ ∑ _r : ι, 2 * t ^ 2 * ((N : ℝ)⁻¹) ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hsq : (lam r) ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hlam_le r) 2
              have : 2 * (t * lam r) ^ 2 = 2 * t ^ 2 * (lam r) ^ 2 := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (Fintype.card ι : ℝ) * (2 * t ^ 2 * ((N : ℝ)⁻¹) ^ 2) := by simp
          _ = (2 * (N : ℝ)) * (2 * t ^ 2 * ((N : ℝ)⁻¹) ^ 2) := by
              have hcard : (Fintype.card ι : ℝ) = 2 * (N : ℝ) := by
                simp [ι]; ring
              rw [hcard]
          _ = 4 * t ^ 2 / (N : ℝ) := by
              have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
              field_simp [hNne]; ring

/-- Expected maximum of `|hᵀ S_{jk} h - tr S_{jk}|` over `m²` symmetric matrices `S_{jk}` with
operator norm `≤ 1 / N`, assuming `16 * (Real.log (2 * m²) + 1) ≤ N`. -/
lemma expect_max_quadForm_le {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (S : Fin m → Fin m → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hS : ∀ j k, (S j k).IsHermitian)
    (hS_op : ∀ j k (x : Fin N ⊕ Fin N → ℝ),
      ∑ p, ((S j k).mulVec x p) ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 * ∑ p, (x p) ^ 2)
    (hN_large : 16 * (Real.log (2 * ((m : ℝ) ^ 2)) + 1) ≤ (N : ℝ)) :
    let hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
    ∫ h, Finset.univ.sup' hne (fun jk => |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|)
      ∂(stdGaussPi (Fin N ⊕ Fin N)) ≤
      5 * Real.sqrt ((Real.log (2 * ((m : ℝ) ^ 2)) + 1) / (N : ℝ)) := by
  intro hne
  let L0 : ℝ := Real.log (2 * ((m : ℝ) ^ 2)) + 1
  have hm2 : (2 : ℝ) ≤ 2 * ((m : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    nlinarith
  have hL0_pos : 0 < L0 := by
    dsimp [L0]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * ((m : ℝ) ^ 2))]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let t : ℝ := (1 / 4 : ℝ) * Real.sqrt ((N : ℝ) * L0)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ (N : ℝ) / 4 := by
    dsimp [t]
    have h1 : Real.sqrt ((N : ℝ) * L0) ≤ (N : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨hN_pos.le, by nlinarith⟩
    linarith
  -- Index the 2 m² signed variables by Bool × Fin m × Fin m
  let α := Bool × (Fin m × Fin m)
  let hneα : (Finset.univ : Finset α).Nonempty := ⟨(true, (⟨0, hm⟩, ⟨0, hm⟩)), Finset.mem_univ _⟩
  let X : α → (Fin N ⊕ Fin N → ℝ) → ℝ := fun a h =>
    if a.1 then dotProduct h ((S a.2.1 a.2.2).mulVec h) - (S a.2.1 a.2.2).trace
    else -(dotProduct h ((S a.2.1 a.2.2).mulVec h) - (S a.2.1 a.2.2).trace)
  have hsup_eq : ∀ h : Fin N ⊕ Fin N → ℝ,
      Finset.univ.sup' hne (fun jk => |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|) =
      Finset.univ.sup' hneα (fun a => X a h) := by
    intro h
    apply le_antisymm
    · refine Finset.sup'_le hne _ fun jk _ => ?_
      rcases le_or_gt 0 (dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace) with hnn | hneg
      · rw [abs_of_nonneg hnn]
        exact Finset.le_sup' (f := fun a => X a h) (Finset.mem_univ (true, jk))
      · rw [abs_of_neg hneg]
        exact Finset.le_sup' (f := fun a => X a h) (Finset.mem_univ (false, jk))
    · refine Finset.sup'_le hneα _ fun ⟨b, jk⟩ _ => ?_
      have hle : X (b, jk) h ≤ |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace| := by
        cases b
        · dsimp [X]; exact neg_le_abs _
        · dsimp [X]; exact le_abs_self _
      exact hle.trans (Finset.le_sup'
        (f := fun jk : Fin m × Fin m => |dotProduct h ((S jk.1 jk.2).mulVec h) - (S jk.1 jk.2).trace|)
        (Finset.mem_univ jk))
  simp_rw [hsup_eq]
  have hmgf : ∀ a : α,
      Integrable (fun h => Real.exp (t * X a h)) (stdGaussPi (Fin N ⊕ Fin N)) ∧
      ∫ h, Real.exp (t * X a h) ∂(stdGaussPi (Fin N ⊕ Fin N)) ≤
        Real.exp (t ^ 2 * (8 / (N : ℝ)) / 2) := by
    rintro ⟨b, j, k⟩
    have h4eq : t ^ 2 * (8 / (N : ℝ)) / 2 = 4 * t ^ 2 / (N : ℝ) := by ring
    rw [h4eq]
    cases b
    · have h := quadForm_mgf_bound hN (hS j k) (hS_op j k) (t := -t)
        (by rw [abs_neg, abs_of_pos ht_pos]; exact ht_le)
      have hrew : (fun h => Real.exp (t * X (false, j, k) h)) =
          (fun h => Real.exp ((-t) * (dotProduct h ((S j k).mulVec h) - (S j k).trace))) := by
        funext h; dsimp [X]; ring_nf
      rw [hrew]
      simpa [neg_sq] using h
    · exact quadForm_mgf_bound hN (hS j k) (hS_op j k) (t := t)
        (by rw [abs_of_pos ht_pos]; exact ht_le)
  have hmeas : ∀ a : α, AEStronglyMeasurable (X a) (stdGaussPi (Fin N ⊕ Fin N)) := by
    rintro ⟨b, j, k⟩
    have hm_quad : Measurable (fun h : Fin N ⊕ Fin N → ℝ =>
        dotProduct h ((S j k).mulVec h) - (S j k).trace) := by
      refine Measurable.sub ?_ measurable_const
      change Measurable (fun h : Fin N ⊕ Fin N → ℝ =>
        ∑ p : Fin N ⊕ Fin N, h p * ∑ q : Fin N ⊕ Fin N, S j k p q * h q)
      refine Finset.measurable_sum Finset.univ fun p _ =>
        (measurable_pi_apply p).mul (Finset.measurable_sum Finset.univ fun q _ =>
          measurable_const.mul (measurable_pi_apply q))
    cases b
    · exact hm_quad.neg.aestronglyMeasurable
    · exact hm_quad.aestronglyMeasurable
  have hintX : ∀ a ∈ (Finset.univ : Finset α), Integrable (X a) (stdGaussPi (Fin N ⊕ Fin N)) := by
    rintro ⟨b, j, k⟩ _
    have hpos := (hmgf (true, j, k)).1
    have hneg := (hmgf (false, j, k)).1
    have hdom : Integrable (fun h => t⁻¹ * (Real.exp (t * X (true, j, k) h) +
        Real.exp (t * X (false, j, k) h))) (stdGaussPi (Fin N ⊕ Fin N)) :=
      (hpos.add hneg).const_mul t⁻¹
    refine hdom.mono' (hmeas (b, j, k)) (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs]
    have habs : |X (b, j, k) h| = |X (true, j, k) h| := by
      cases b
      · dsimp [X]; exact abs_neg _
      · rfl
    rw [habs]
    have hle1 : t * |X (true, j, k) h| ≤
        Real.exp (t * X (true, j, k) h) + Real.exp (t * X (false, j, k) h) := by
      rcases le_or_gt 0 (X (true, j, k) h) with hnn | hlt
      · rw [abs_of_nonneg hnn]
        linarith [Real.add_one_le_exp (t * X (true, j, k) h),
          Real.exp_pos (t * X (false, j, k) h)]
      · rw [abs_of_neg hlt]
        have heq : t * -X (true, j, k) h = t * X (false, j, k) h := by dsimp [X]
        rw [heq]
        linarith [Real.add_one_le_exp (t * X (false, j, k) h),
          Real.exp_pos (t * X (true, j, k) h)]
    have hmul := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr ht_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hmul
  have hbound := expect_max_le_of_mgf hneα (X := X) ht_pos (σsq := 8 / (N : ℝ))
    hintX (fun a _ => (hmgf a).1) (fun a _ => (hmgf a).2)
  have hcard : ((Finset.univ : Finset α).card : ℝ) = 2 * ((m : ℝ) ^ 2) := by
    simp [α]; ring
  rw [hcard] at hbound
  calc ∫ h, Finset.univ.sup' hneα (fun a => X a h) ∂(stdGaussPi (Fin N ⊕ Fin N))
      ≤ Real.log (2 * ((m : ℝ) ^ 2)) / t + t * (8 / (N : ℝ)) / 2 := hbound
    _ ≤ L0 / t + t * (8 / (N : ℝ)) / 2 :=
        add_le_add (div_le_div_of_nonneg_right (by dsimp [L0]; linarith) ht_pos.le) (le_refl _)
    _ = 5 * Real.sqrt (L0 / (N : ℝ)) := by
        dsimp [t]
        rw [Real.sqrt_mul hN_pos.le, Real.sqrt_div hL0_pos.le]
        have hNne : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hN_pos
        have hLne : Real.sqrt L0 ≠ 0 := Real.sqrt_ne_zero'.mpr hL0_pos
        have hNsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
        have hLsq : (Real.sqrt L0) ^ 2 = L0 := Real.sq_sqrt hL0_pos.le
        field_simp [hNne, hLne, hN_pos.ne']
        nlinarith [hNsq, hLsq]

/-! ### 3. Coordinatewise Gaussian Integration by Parts on `stdGaussPi ι` -/

/-- Splitting equivalence for `stdGaussPi ι` isolating a single coordinate `p : ι`. -/
def splitCoordEquiv {ι : Type*} [DecidableEq ι] (p : ι) :
    (ι → ℝ) ≃ᵐ ℝ × ({q : ι // q ≠ p} → ℝ) :=
  { toFun := fun x => (x p, fun q => x q.1)
    invFun := fun y i => if h : i = p then y.1 else y.2 ⟨i, h⟩
    left_inv := fun x => by funext i; by_cases h : i = p <;> simp [h]
    right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun q => by simp [q.2])
    measurable_toFun := Measurable.prodMk (measurable_pi_apply p)
      (measurable_pi_iff.mpr fun q => measurable_pi_apply q.1)
    measurable_invFun := measurable_pi_iff.mpr fun i => by
      change Measurable (fun y : ℝ × ({q : ι // q ≠ p} → ℝ) =>
        if h : i = p then y.1 else y.2 ⟨i, h⟩)
      by_cases h : i = p
      · simp only [h, ↓reduceDIte]; exact measurable_fst
      · simp only [h, ↓reduceDIte]
        exact (measurable_pi_apply (X := fun _ : {q : ι // q ≠ p} => ℝ) ⟨i, h⟩).comp measurable_snd }

lemma measurePreserving_splitCoordEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) :
    MeasurePreserving (splitCoordEquiv p)
      (stdGaussPi ι) ((gaussianReal 0 1).prod (stdGaussPi {q : ι // q ≠ p})) := by
  refine ⟨(splitCoordEquiv p).measurable, ?_⟩
  have h1 : Measure.map (splitCoordEquiv p).symm
      ((gaussianReal 0 1).prod (stdGaussPi {q : ι // q ≠ p})) = stdGaussPi ι := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (splitCoordEquiv p).symm.measurable (MeasurableSet.univ_pi hs)]
    let S₂ : Set ({q : ι // q ≠ p} → ℝ) := Set.univ.pi fun q => s q.1
    have hpre : (splitCoordEquiv p).symm ⁻¹' Set.univ.pi s = s p ×ˢ S₂ := by
      ext ⟨a, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        S₂, splitCoordEquiv]
      constructor
      · intro h
        exact ⟨by simpa using h p, fun q => by simpa [q.2] using h q.1⟩
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i = p
        · subst hi; simpa using h1
        · simpa [hi] using h2 ⟨i, hi⟩
    rw [hpre, Measure.prod_prod]
    unfold stdGaussPi
    rw [Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ (fun i : ι => gaussianReal 0 1 (s i)) (Finset.mem_univ p)]
    congr 1
    refine Finset.prod_bij (fun q _ => q.1)
      (fun q _ => Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩)
      (fun q₁ _ q₂ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [← h1, Measure.map_map (splitCoordEquiv p).measurable (splitCoordEquiv p).symm.measurable]
  simp

/-- Coordinatewise Gaussian integration by parts (Stein's lemma) on `stdGaussPi ι`:
for any `p : ι`, if `x ↦ F (Function.update x p t)` has continuous derivative `F'` with
polynomial growth in `t`, and `x ↦ x p * F x` and `F'` are integrable, then
`E[x_p * F(x)] = E[F'(x)]`. -/
lemma gaussian_ibp_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι)
    {F F' : (ι → ℝ) → ℝ}
    (hderiv : ∀ (x : ι → ℝ) (t : ℝ),
      HasDerivAt (fun s => F (Function.update x p s)) (F' (Function.update x p t)) t)
    (hcont' : ∀ x : ι → ℝ, Continuous (fun s => F' (Function.update x p s)))
    (hint1 : Integrable (fun x => x p * F x) (stdGaussPi ι))
    (hint2 : Integrable F' (stdGaussPi ι))
    (hpoly : ∀ x : ι → ℝ, ∃ C > 0, ∃ k : ℕ,
      ∀ t : ℝ, |F (Function.update x p t)| ≤ C * (1 + |t|) ^ k) :
    ∫ x, x p * F x ∂(stdGaussPi ι) = ∫ x, F' x ∂(stdGaussPi ι) := by
  have hmp := (measurePreserving_splitCoordEquiv p).symm
  have hme := (splitCoordEquiv p).symm.measurableEmbedding
  have hint1' : Integrable (fun y : ℝ × ({q : ι // q ≠ p} → ℝ) =>
      y.1 * F ((splitCoordEquiv p).symm y))
      ((gaussianReal 0 1).prod (stdGaussPi {q : ι // q ≠ p})) := by
    have h := (hmp.integrable_comp_emb hme).mpr hint1
    refine h.congr (Filter.Eventually.of_forall fun ⟨a, r⟩ => ?_)
    simp [splitCoordEquiv]
  have hint2' : Integrable (fun y : ℝ × ({q : ι // q ≠ p} → ℝ) =>
      F' ((splitCoordEquiv p).symm y))
      ((gaussianReal 0 1).prod (stdGaussPi {q : ι // q ≠ p})) :=
    (hmp.integrable_comp_emb hme).mpr hint2
  rw [← hmp.integral_comp', ← hmp.integral_comp']
  have hrew1 : (fun y : ℝ × ({q : ι // q ≠ p} → ℝ) =>
      (splitCoordEquiv p).symm y p * F ((splitCoordEquiv p).symm y)) =
      fun y => y.1 * F ((splitCoordEquiv p).symm y) := by
    funext ⟨a, r⟩; simp [splitCoordEquiv]
  rw [hrew1, integral_prod_symm _ hint1', integral_prod_symm _ hint2']
  refine integral_congr_ae ?_
  filter_upwards [hint1'.prod_left_ae, hint2'.prod_left_ae] with r hr1 hr2
  let x₀ : ι → ℝ := (splitCoordEquiv p).symm (0, r)
  have hupd : ∀ s : ℝ, (splitCoordEquiv p).symm (s, r) = Function.update x₀ p s := by
    intro s; funext i
    by_cases hi : i = p
    · subst hi; simp [splitCoordEquiv, x₀]
    · simp [splitCoordEquiv, x₀, hi]
  simp_rw [hupd] at hr1 hr2 ⊢
  exact gaussian_ibp_1d (hderiv x₀) (hcont' x₀) hr1 hr2 (hpoly x₀)

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
