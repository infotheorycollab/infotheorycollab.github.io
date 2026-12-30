import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Appendix A: Matrix Calculus, PSD Polarization, Gaussian Stein Identities, and Bayes Sampling Bound

Formalizes the technical backbone of Appendix~\ref{app:calculus}:
1. PSD polarization (`psd_polarization`) including null directions;
2. PSD trace bounds (`psd_trace_sq_le_sq_trace`, `psd_col_sq_sum_le_diag`);
3. Matrix derivatives of `H(t) = V(t) / tr V(t)` and `H_α(t) = C(t) / (α² + tr C(t))`
   along elementary shears `A_t = I_d + t e_j e_aᵀ`;
4. Gaussian Stein score identities for translation (`gaussian_stein_translation`) and
   `𝔤𝔩_d(ℝ)` linear deformations (`gaussian_stein_linear`) via dominated convergence;
5. Bayes Gaussian posterior Laplace sampling lower bound (`bayes_sampling_lower_bound`):
   `n ≥ 0.12 d / α²` (`d ≥ 1`) and `n ≥ 0.32 d / α²` (`d ≥ 2`).
-/

open scoped BigOperators NNReal ENNReal Real Matrix MatrixOrder
open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-! ### 1. PSD Polarization and Trace Inequalities -/

/-- Quadratic form of a PSD matrix is nonnegative. -/
lemma psd_quadForm_nonneg {d : ℕ} {H : Mat d} (hH : H.PosSemidef) (v : Vec d) :
    0 ≤ dot v (H.mulVec v) := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 v
  simpa [dot, dotProduct, star_trivial] using h

/-- For a PSD matrix `H`, if `xᵀ H x = 0`, then `H x = 0`. -/
lemma psd_mulVec_eq_zero_of_quadForm_eq_zero {d : ℕ} {H : Mat d} (hH : H.PosSemidef)
    {x : Vec d} (hx : dot x (H.mulVec x) = 0) : H.mulVec x = 0 := by
  have hnn := Matrix.nonneg_iff_posSemidef.mpr hH
  have hherm : (CFC.sqrt H)ᵀ = CFC.sqrt H :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hsq : euclidNormSq ((CFC.sqrt H).mulVec x) = 0 := by
    rw [← dot_self, dot_mulVec_transpose, hherm, Matrix.mulVec_mulVec,
        CFC.sqrt_mul_sqrt_self H hnn, hx]
  have h0 : (CFC.sqrt H).mulVec x = 0 := (euclidNormSq_eq_zero_iff _).mp hsq
  calc H.mulVec x = (CFC.sqrt H * CFC.sqrt H).mulVec x := by rw [CFC.sqrt_mul_sqrt_self H hnn]
    _ = (CFC.sqrt H).mulVec ((CFC.sqrt H).mulVec x) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

/-- **Appendix A.2 (PSD Polarization, including null directions)**:
If `H'` is PSD, `ΔH` is symmetric (`ΔHᵀ = ΔH`), `η ≥ 0`, and
`|vᵀ ΔH v| ≤ η * vᵀ H' v` for all `v ∈ ℝᵈ`, then for all `x, y ∈ ℝᵈ`,
`|xᵀ ΔH y| ≤ η * √((xᵀ H' x) * (yᵀ H' y))`. -/
theorem psd_polarization {d : ℕ} {H' ΔH : Mat d}
    (hH' : H'.PosSemidef) (hΔ_sym : ΔHᵀ = ΔH) {η : ℝ} (hη : 0 ≤ η)
    (hdom : ∀ v : Vec d, |dot v (ΔH.mulVec v)| ≤ η * dot v (H'.mulVec v)) :
    ∀ x y : Vec d,
      |dot x (ΔH.mulVec y)| ≤ η * Real.sqrt (dot x (H'.mulVec x) * dot y (H'.mulVec y)) := by
  have hH'_sym : H'ᵀ = H' := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH'.isHermitian.eq
  have hpos_add : (η • H' + ΔH).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_add, Matrix.transpose_smul, hH'_sym, hΔ_sym]
    · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
                 dotProduct_smul, smul_eq_mul]
      have h1 := (abs_le.mp (hdom v)).1
      change 0 ≤ η * dot v (H'.mulVec v) + dot v (ΔH.mulVec v)
      linarith
  have hpos_sub : (η • H' - ΔH).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_sub, Matrix.transpose_smul, hH'_sym, hΔ_sym]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
                 dotProduct_smul, smul_eq_mul]
      have h2 := (abs_le.mp (hdom v)).2
      change 0 ≤ η * dot v (H'.mulVec v) - dot v (ΔH.mulVec v)
      linarith
  intro x y
  have hx_nn : 0 ≤ dot x (H'.mulVec x) := psd_quadForm_nonneg hH' x
  have hy_nn : 0 ≤ dot y (H'.mulVec y) := psd_quadForm_nonneg hH' y
  by_cases hx0 : dot x (H'.mulVec x) = 0
  · have hΔx_quad : dot x (ΔH.mulVec x) = 0 := by
      have h := hdom x; rw [hx0, mul_zero] at h
      exact abs_nonpos_iff.mp h
    have hadd0 : dot x ((η • H' + ΔH).mulVec x) = 0 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dot_add_right, dot_smul_right, hx0, hΔx_quad]; ring
    have hsub0 : dot x ((η • H' - ΔH).mulVec x) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dot_sub_right, dot_smul_right, hx0, hΔx_quad]; ring
    have h1 := psd_mulVec_eq_zero_of_quadForm_eq_zero hpos_add hadd0
    have h2 := psd_mulVec_eq_zero_of_quadForm_eq_zero hpos_sub hsub0
    have hΔx : ΔH.mulVec x = 0 := by
      rw [Matrix.add_mulVec] at h1; rw [Matrix.sub_mulVec] at h2
      ext i
      have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi1 hi2 ⊢
      linarith
    have hdot0 : dot x (ΔH.mulVec y) = 0 := by
      rw [dot_comm, dot_mulVec_transpose, hΔ_sym, hΔx]; simp [dot]
    rw [hdot0, abs_zero, hx0, zero_mul, Real.sqrt_zero, mul_zero]
  · by_cases hy0 : dot y (H'.mulVec y) = 0
    · have hΔy_quad : dot y (ΔH.mulVec y) = 0 := by
        have h := hdom y; rw [hy0, mul_zero] at h; exact abs_nonpos_iff.mp h
      have hadd0 : dot y ((η • H' + ΔH).mulVec y) = 0 := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, dot_add_right, dot_smul_right, hy0, hΔy_quad]; ring
      have hsub0 : dot y ((η • H' - ΔH).mulVec y) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dot_sub_right, dot_smul_right, hy0, hΔy_quad]; ring
      have h1 := psd_mulVec_eq_zero_of_quadForm_eq_zero hpos_add hadd0
      have h2 := psd_mulVec_eq_zero_of_quadForm_eq_zero hpos_sub hsub0
      have hΔy : ΔH.mulVec y = 0 := by
        rw [Matrix.add_mulVec] at h1; rw [Matrix.sub_mulVec] at h2
        ext i
        have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi1 hi2 ⊢
        linarith
      rw [hΔy]; simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
      exact mul_nonneg hη (Real.sqrt_nonneg _)
    · -- Both xᵀ H' x > 0 and yᵀ H' y > 0: normalize and polarize
      have hx_pos : 0 < dot x (H'.mulVec x) := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      have hy_pos : 0 < dot y (H'.mulVec y) := lt_of_le_of_ne hy_nn (Ne.symm hy0)
      set sx := Real.sqrt (dot x (H'.mulVec x))
      set sy := Real.sqrt (dot y (H'.mulVec y))
      have hsx_pos : 0 < sx := Real.sqrt_pos.mpr hx_pos
      have hsy_pos : 0 < sy := Real.sqrt_pos.mpr hy_pos
      set tx : Vec d := sx⁻¹ • x
      set ty : Vec d := sy⁻¹ • y
      have htx : dot tx (H'.mulVec tx) = 1 := by
        dsimp only [tx]
        rw [Matrix.mulVec_smul, dot_smul_left, dot_smul_right, ← mul_assoc, ← mul_inv,
            ← sq, Real.sq_sqrt hx_nn, inv_mul_cancel₀ hx_pos.ne']
      have hty : dot ty (H'.mulVec ty) = 1 := by
        dsimp only [ty]
        rw [Matrix.mulVec_smul, dot_smul_left, dot_smul_right, ← mul_assoc, ← mul_inv,
            ← sq, Real.sq_sqrt hy_nn, inv_mul_cancel₀ hy_pos.ne']
      have hpol_Δ : dot tx (ΔH.mulVec ty) =
          (1 / 4 : ℝ) * (dot (tx + ty) (ΔH.mulVec (tx + ty)) - dot (tx - ty) (ΔH.mulVec (tx - ty))) := by
        have hsym_xy : dot ty (ΔH.mulVec tx) = dot tx (ΔH.mulVec ty) := by
          rw [dot_comm, dot_mulVec_transpose, hΔ_sym]
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dot_add_left, dot_add_right,
                   dot_sub_left, dot_sub_right, hsym_xy]
        ring
      have hpol_H : dot (tx + ty) (H'.mulVec (tx + ty)) + dot (tx - ty) (H'.mulVec (tx - ty)) = 4 := by
        have hsym_xy : dot ty (H'.mulVec tx) = dot tx (H'.mulVec ty) := by
          rw [dot_comm, dot_mulVec_transpose, hH'_sym]
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dot_add_left, dot_add_right,
                   dot_sub_left, dot_sub_right, hsym_xy, htx, hty]
        ring
      have ht_bound : |dot tx (ΔH.mulVec ty)| ≤ η := by
        rw [hpol_Δ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have htri := abs_sub (dot (tx + ty) (ΔH.mulVec (tx + ty))) (dot (tx - ty) (ΔH.mulVec (tx - ty)))
        have h1 := hdom (tx + ty)
        have h2 := hdom (tx - ty)
        nlinarith
      have hscale : |dot x (ΔH.mulVec y)| = sx * sy * |dot tx (ΔH.mulVec ty)| := by
        dsimp only [tx, ty]
        rw [Matrix.mulVec_smul, dot_smul_left, dot_smul_right, abs_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hsx_pos), abs_of_pos (inv_pos.mpr hsy_pos)]
        field_simp [hsx_pos.ne', hsy_pos.ne']
      rw [hscale, Real.sqrt_mul hx_nn]
      exact (mul_le_mul_of_nonneg_left ht_bound (mul_nonneg hsx_pos.le hsy_pos.le)).trans_eq (by ring)

/-- Diagonal entries of a PSD matrix are nonnegative. -/
lemma psd_diag_nonneg {d : ℕ} {H : Mat d} (hH : H.PosSemidef) (i : Fin d) :
    0 ≤ H i i := by
  have h := psd_quadForm_nonneg hH (stdBasis i)
  simpa [dot, stdBasis, Matrix.mulVec, dotProduct] using h

/-- Trace of a PSD matrix is nonnegative. -/
lemma psd_trace_nonneg {d : ℕ} {H : Mat d} (hH : H.PosSemidef) : 0 ≤ H.trace :=
  Finset.sum_nonneg fun i _ => psd_diag_nonneg hH i

/-- Cauchy-Schwarz for entries of a PSD matrix: `(H i j)² ≤ H i i * H j j`. -/
lemma psd_entry_sq_le {d : ℕ} {H : Mat d} (hH : H.PosSemidef) (i j : Fin d) :
    (H i j) ^ 2 ≤ H i i * H j j := by
  have hH_sym : Hᵀ = H := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have h := psd_polarization hH hH_sym zero_le_one
    (fun v => by rw [one_mul, abs_of_nonneg (psd_quadForm_nonneg hH v)]) (stdBasis i) (stdBasis j)
  have h1 : dot (stdBasis i) (H.mulVec (stdBasis j)) = H i j := by
    simp [dot, stdBasis, Matrix.mulVec, dotProduct]
  have h2 : dot (stdBasis i) (H.mulVec (stdBasis i)) = H i i := by
    simp [dot, stdBasis, Matrix.mulVec, dotProduct]
  have h3 : dot (stdBasis j) (H.mulVec (stdBasis j)) = H j j := by
    simp [dot, stdBasis, Matrix.mulVec, dotProduct]
  rw [h1, h2, h3, one_mul] at h
  have hsq : |H i j| ^ 2 ≤ (Real.sqrt (H i i * H j j)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, Real.sq_sqrt (mul_nonneg (psd_diag_nonneg hH i) (psd_diag_nonneg hH j))] at hsq

/-- For a PSD matrix `H`, `tr(H) = 0 ↔ H = 0`. -/
lemma psd_trace_eq_zero_iff {d : ℕ} {H : Mat d} (hH : H.PosSemidef) :
    H.trace = 0 ↔ H = 0 := by
  constructor
  · intro htr
    have hdiag : ∀ i : Fin d, H i i = 0 := by
      intro i
      have hle : H i i ≤ H.trace :=
        Finset.single_le_sum (fun j _ => psd_diag_nonneg hH j) (Finset.mem_univ i)
      linarith [psd_diag_nonneg hH i]
    ext i j
    have hsq := psd_entry_sq_le hH i j
    rw [hdiag i, zero_mul] at hsq
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  · rintro rfl; simp

/-- For a PSD matrix `H` with `tr(H) ≤ 1`, `∑_{b} (H b a)² ≤ H a a` for every `a`,
and `∑_{i,j} (H i j)² ≤ tr(H)`. -/
lemma psd_col_sq_sum_le_diag {d : ℕ} {H : Mat d} (hH : H.PosSemidef) (htr : H.trace ≤ 1)
    (a : Fin d) :
    ∑ b : Fin d, (H b a) ^ 2 ≤ H a a := by
  calc ∑ b : Fin d, (H b a) ^ 2
      ≤ ∑ b : Fin d, H b b * H a a := Finset.sum_le_sum fun b _ => psd_entry_sq_le hH b a
    _ = H.trace * H a a := by rw [← Finset.sum_mul]; rfl
    _ ≤ 1 * H a a := mul_le_mul_of_nonneg_right htr (psd_diag_nonneg hH a)
    _ = H a a := one_mul _

lemma psd_frob_sq_le_trace {d : ℕ} {H : Mat d} (hH : H.PosSemidef) (htr : H.trace ≤ 1) :
    ∑ a : Fin d, ∑ j : Fin d, (H j a) ^ 2 ≤ H.trace :=
  Finset.sum_le_sum fun a _ => psd_col_sq_sum_le_diag hH htr a

/-! ### 2. Matrix Calculus for `A_t = I_d + t e_j e_aᵀ` -/

/-- Elementary matrix `E_{ja} = e_j e_aᵀ`. -/
def elemMat {d : ℕ} (j a : Fin d) : Mat d :=
  Matrix.of fun r c => if r = j ∧ c = a then 1 else 0

/-- Elementary deformation `A_t = I_d + t E_{ja}`. -/
def elemDefMat {d : ℕ} (j a : Fin d) (t : ℝ) : Mat d :=
  1 + t • elemMat j a

/-- Explicit inverse of `A_t = I_d + t E_{ja}` for `1 + t * δ_{j=a} ≠ 0`:
`A_t⁻¹ = I_d - (t / (1 + t * δ_{j=a})) E_{ja}`. -/
noncomputable def elemDefMatInv {d : ℕ} (j a : Fin d) (t : ℝ) : Mat d :=
  1 - (t / (1 + if j = a then t else 0)) • elemMat j a

lemma elemMat_mul_elemMat {d : ℕ} (j a : Fin d) :
    elemMat j a * elemMat j a = if j = a then elemMat j a else 0 := by
  ext r c
  simp only [Matrix.mul_apply, elemMat, Matrix.of_apply]
  by_cases hja : j = a
  · subst hja
    simp only [ite_true]
    by_cases hr : r = j <;> by_cases hc : c = j
    · rw [hr, hc, Finset.sum_eq_single j] <;> simp
    · simp [hr, hc]
    · simp [hr, hc]
    · simp [hr, hc]
  · simp only [hja, ite_false, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = a
    · subst hk; simp [hja, Ne.symm hja]
    · simp [hk]

lemma elemDefMat_mulVec {d : ℕ} (j a : Fin d) (t : ℝ) (z : Vec d) (i : Fin d) :
    ((elemDefMat j a t).mulVec z) i = if i = j then z i + t * z a else z i := by
  unfold elemDefMat
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, elemMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [hij, ite_false, false_and, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]

lemma elemDefMatInv_mulVec {d : ℕ} {b a : Fin d} (hba : b ≠ a) (t : ℝ) (x : Vec d) (i : Fin d) :
    ((elemDefMatInv b a t).mulVec x) i = if i = b then x i - t * x a else x i := by
  unfold elemDefMatInv
  rw [if_neg hba, add_zero, div_one, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, elemMat, Matrix.of_apply]
  by_cases hib : i = b
  · subst hib
    simp only [ite_true, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [hib, ite_false, false_and, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]

lemma elemDefMat_mul_inv {d : ℕ} (j a : Fin d) {t : ℝ}
    (ht : 1 + (if j = a then t else 0) ≠ 0) :
    elemDefMat j a t * elemDefMatInv j a t = 1 := by
  unfold elemDefMat elemDefMatInv
  set c : ℝ := t / (1 + if j = a then t else 0)
  simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
             Matrix.mul_smul, Matrix.smul_mul, elemMat_mul_elemMat]
  by_cases hja : j = a
  · subst hja
    simp only [ite_true] at ht c ⊢
    ext r c'
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcoeff : t - c - t * c = 0 := by
      dsimp only [c]; rw [if_pos rfl]; field_simp [ht]; ring
    linear_combination hcoeff * elemMat j j r c'
  · simp only [hja, ite_false, add_zero, div_one] at c ⊢
    ext r c'
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
               smul_eq_mul, mul_zero]
    have hc_eq : c = t := by dsimp only [c]; rw [if_neg hja, add_zero, div_one]
    rw [hc_eq]; ring

lemma elemDefMatInv_mul {d : ℕ} (j a : Fin d) {t : ℝ}
    (ht : 1 + (if j = a then t else 0) ≠ 0) :
    elemDefMatInv j a t * elemDefMat j a t = 1 :=
  mul_eq_one_comm.mp (elemDefMat_mul_inv j a ht)

/-- Determinant of `A_t = I_d + t E_{ja}` equals `1 + t * δ_{j=a}`. -/
lemma det_elemDefMat {d : ℕ} (j a : Fin d) (t : ℝ) :
    (elemDefMat j a t).det = 1 + if j = a then t else 0 := by
  unfold elemDefMat elemMat
  by_cases hja : j = a
  · subst hja
    -- Diagonal matrix with 1 + t at (j, j) and 1 elsewhere
    have hdiag : (1 + t • Matrix.of fun r c : Fin d => if r = j ∧ c = j then (1 : ℝ) else 0) =
        Matrix.diagonal (fun i : Fin d => if i = j then 1 + t else 1) := by
      ext r c
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
                 Matrix.diagonal_apply, smul_eq_mul]
      by_cases hrc : r = c
      · subst hrc; by_cases hrj : r = j <;> simp [hrj]
      · have : ¬ (r = j ∧ c = j) := fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)
        simp [hrc, this]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_ite_eq']
    simp
  · -- Strictly triangular (after permutation): det = 1 via Matrix.det_apply
    rw [if_neg hja, add_zero, Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, one_smul, Equiv.Perm.coe_one, id_eq]
      refine Finset.prod_eq_one fun i _ => ?_
      have hne : ¬ (i = j ∧ i = a) := fun ⟨h1, h2⟩ => hja (h1.symm.trans h2)
      simp [hne]
    · intro σ _ hσ1
      -- Since σ ≠ 1, ∃ k ≠ a with σ k ≠ k (otherwise σ i = i for all i ≠ a, forcing σ a = a and σ = 1)
      have hex_k : ∃ k : Fin d, k ≠ a ∧ σ k ≠ k := by
        by_contra hall; push_neg at hall
        apply hσ1
        exact Equiv.Perm.ext fun i => by
          simp only [Equiv.Perm.coe_one, id_eq]
          by_cases hia : i = a
          · by_contra hne
            have hne' : σ i ≠ a := by rwa [← hia]
            have h1 : σ (σ i) = σ i := hall (σ i) hne'
            exact hne (σ.injective h1)
          · exact hall i hia
      obtain ⟨k, hka, hσk⟩ := hex_k
      have hprod0 : ∏ i : Fin d,
          ((1 : Mat d) + t • Matrix.of fun r c : Fin d => if r = j ∧ c = a then (1 : ℝ) else 0) (σ i) i = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [Matrix.one_apply, hσk, hka]
      rw [hprod0, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ 1) hnot

/-- Exact derivative of `H(t)_{ja} = (A_t⁻¹ V A_t⁻¹ᵀ)_{ja} / tr(A_t⁻¹ V A_t⁻¹ᵀ)` at `t = 0`
(Appendix A.1): `-Ḣ_{ja}(0) = H_{aa} + δ_{j=a} H_{jj} - 2 H_{ja}²`. -/
theorem deriv_H_at_zero {d : ℕ} {V : Mat d} (hV : V.PosSemidef) (hV_ne : V ≠ 0) (j a : Fin d) :
    let H : Mat d := (V.trace)⁻¹ • V
    HasDerivAt
      (fun t : ℝ =>
        let Vt := elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ
        Vt j a / Vt.trace)
      (-(H a a + (if j = a then H j j else 0) - 2 * (H j a) ^ 2)) 0 := by
  intro H
  have htr_pos : 0 < V.trace :=
    lt_of_le_of_ne (psd_trace_nonneg hV) (Ne.symm (mt (psd_trace_eq_zero_iff hV).mp hV_ne))
  have hV_sym : Vᵀ = V := hV.isHermitian.eq
  let c : ℝ → ℝ := fun t => t / (1 + if j = a then t else 0)
  have hc0 : c 0 = 0 := by simp [c]
  have hc_deriv : HasDerivAt c 1 0 := by
    by_cases hja : j = a
    · simp only [c, hja, ite_true]
      have hd : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      have h := (hasDerivAt_id (0 : ℝ)).div hd (by norm_num)
      have heq : (fun t : ℝ => t / (1 + t)) = (id : ℝ → ℝ) / (fun t : ℝ => 1 + t) := rfl
      rw [heq]; convert h using 1; norm_num
    · simp only [c, hja, ite_false, add_zero, div_one]
      exact hasDerivAt_id 0
  -- Expand Vt r s = V r s - c t * ((E V + V Eᵀ) r s) + (c t)^2 * ((E V Eᵀ) r s)
  let E : Mat d := elemMat j a
  have hVt_eq : ∀ t : ℝ, elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ =
      V - c t • (E * V + V * Eᵀ) + (c t) ^ 2 • (E * V * Eᵀ) := by
    intro t
    unfold elemDefMatInv
    change (1 - c t • E) * V * (1 - c t • E)ᵀ = _
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
               Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
               Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    ext r s; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hEV : ∀ r s : Fin d, (E * V) r s = if r = j then V a s else 0 := by
    intro r s
    simp only [Matrix.mul_apply, E, elemMat, Matrix.of_apply]
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr]
  have hVEt : ∀ r s : Fin d, (V * Eᵀ) r s = if s = j then V r a else 0 := by
    intro r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, elemMat, Matrix.of_apply]
    by_cases hs : s = j
    · subst hs; simp
    · simp [hs]
  have hVt_entry_deriv : ∀ r s : Fin d,
      HasDerivAt (fun t : ℝ => (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ) r s)
        (-((E * V + V * Eᵀ) r s)) 0 := by
    intro r s
    have hrew : (fun t : ℝ => (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ) r s) =
        fun t => V r s - c t * (E * V + V * Eᵀ) r s + (c t) ^ 2 * (E * V * Eᵀ) r s := by
      ext t; rw [hVt_eq t]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hrew]
    have h1 : HasDerivAt (fun t => c t * (E * V + V * Eᵀ) r s) (1 * (E * V + V * Eᵀ) r s) 0 :=
      hc_deriv.mul_const _
    have h2 : HasDerivAt (fun t => (c t) ^ 2 * (E * V * Eᵀ) r s) (0 * (E * V * Eᵀ) r s) 0 := by
      have hc2 : HasDerivAt (fun t => (c t) ^ 2) (2 * (c 0) ^ 1 * 1) 0 := hc_deriv.pow 2
      rw [hc0] at hc2; simp only [pow_one, mul_zero, zero_mul] at hc2
      exact hc2.mul_const _
    have h3 := ((hasDerivAt_const (0 : ℝ) (V r s)).sub h1).add h2
    convert h3 using 1; ring
  have hnum_deriv : HasDerivAt (fun t : ℝ => (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ) j a)
      (-(V a a + if j = a then V j j else 0)) 0 := by
    have h := hVt_entry_deriv j a
    have hev : (E * V + V * Eᵀ) j a = V a a + if j = a then V j j else 0 := by
      simp only [Matrix.add_apply, hEV, hVEt, ite_true]
      by_cases hja : j = a
      · subst hja; simp
      · simp [hja, Ne.symm hja]
    rwa [hev] at h
  have htr_deriv : HasDerivAt (fun t : ℝ => (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ).trace)
      (-2 * V j a) 0 := by
    have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ => hVt_entry_deriv i i
    have hval : ∑ i : Fin d, -((E * V + V * Eᵀ) i i) = -2 * V j a := by
      simp only [Matrix.add_apply, hEV, hVEt, Finset.sum_neg_distrib, Finset.sum_add_distrib,
                 Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hsym : V a j = V j a := by
        have := congrFun (congrFun hV_sym j) a; simpa [Matrix.transpose_apply] using this
      linarith
    rw [hval] at hsum
    change HasDerivAt (fun t : ℝ => ∑ i : Fin d, (elemDefMatInv j a t * V * (elemDefMatInv j a t)ᵀ) i i) (-2 * V j a) 0
    convert hsum using 1
    ext t; simp [Finset.sum_apply]
  have hVt0 : elemDefMatInv j a 0 * V * (elemDefMatInv j a 0)ᵀ = V := by
    rw [hVt_eq 0, hc0]; simp
  have hquot := hnum_deriv.div htr_deriv (by rw [hVt0]; exact htr_pos.ne')
  rw [hVt0] at hquot
  convert hquot using 1
  simp only [H, Matrix.smul_apply, smul_eq_mul]
  by_cases hja : j = a <;> simp [hja] <;> field_simp [htr_pos.ne'] <;> ring

/-- Exact derivative of `H_α(t)_{ba} = (A_t⁻¹ C A_t⁻¹ᵀ)_{ba} / (α² + tr(A_t⁻¹ C A_t⁻¹ᵀ))`
at `t = 0` for off-diagonal shear `b ≠ a`: `-Ḣ_{α,ba}(0) = H_{α,aa} - 2 H_{α,ba}²`. -/
theorem deriv_H_alpha_shear_at_zero {d : ℕ} {C : Mat d} (hC : C.PosSemidef) {α : ℝ} (hα : 0 < α)
    {b a : Fin d} (hba : b ≠ a) :
    let H : Mat d := (α ^ 2 + C.trace)⁻¹ • C
    HasDerivAt
      (fun t : ℝ =>
        let Ct := elemDefMatInv b a t * C * (elemDefMatInv b a t)ᵀ
        Ct b a / (α ^ 2 + Ct.trace))
      (-(H a a - 2 * (H b a) ^ 2)) 0 := by
  intro H
  have hden_pos : 0 < α ^ 2 + C.trace := by linarith [sq_pos_of_pos hα, psd_trace_nonneg hC]
  have hC_sym : Cᵀ = C := hC.isHermitian.eq
  let E : Mat d := elemMat b a
  have hCt_eq : ∀ t : ℝ, elemDefMatInv b a t * C * (elemDefMatInv b a t)ᵀ =
      C - t • (E * C + C * Eᵀ) + t ^ 2 • (E * C * Eᵀ) := by
    intro t
    unfold elemDefMatInv
    simp only [hba, ite_false, add_zero, div_one]
    change (1 - t • E) * C * (1 - t • E)ᵀ = _
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
               Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
               Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    ext r s; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hEC : ∀ r s : Fin d, (E * C) r s = if r = b then C a s else 0 := by
    intro r s; simp only [Matrix.mul_apply, E, elemMat, Matrix.of_apply]
    by_cases hr : r = b; subst hr; simp; simp [hr]
  have hCEt : ∀ r s : Fin d, (C * Eᵀ) r s = if s = b then C r a else 0 := by
    intro r s; simp only [Matrix.mul_apply, Matrix.transpose_apply, E, elemMat, Matrix.of_apply]
    by_cases hs : s = b; subst hs; simp; simp [hs]
  have hCt_entry_deriv : ∀ r s : Fin d,
      HasDerivAt (fun t : ℝ => (elemDefMatInv b a t * C * (elemDefMatInv b a t)ᵀ) r s)
        (-((E * C + C * Eᵀ) r s)) 0 := by
    intro r s
    have hrew : (fun t : ℝ => (elemDefMatInv b a t * C * (elemDefMatInv b a t)ᵀ) r s) =
        fun t => C r s - t * (E * C + C * Eᵀ) r s + t ^ 2 * (E * C * Eᵀ) r s := by
      ext t; rw [hCt_eq t]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hrew]
    have h1 : HasDerivAt (fun t : ℝ => t * (E * C + C * Eᵀ) r s) (1 * (E * C + C * Eᵀ) r s) 0 :=
      (hasDerivAt_id 0).mul_const _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (E * C * Eᵀ) r s) (0 * (E * C * Eᵀ) r s) 0 := by
      have hc2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 0
      simp only [pow_one, mul_zero] at hc2
      exact hc2.mul_const _
    convert ((hasDerivAt_const (0 : ℝ) (C r s)).sub h1).add h2 using 1; ring
  have hnum_deriv : HasDerivAt (fun t : ℝ => (elemDefMatInv b a t * C * (elemDefMatInv b a t)ᵀ) b a)
      (-C a a) 0 := by
    have h := hCt_entry_deriv b a
    have hec : (E * C + C * Eᵀ) b a = C a a := by
      simp [Matrix.add_apply, hEC, hCEt, Ne.symm hba]
    rwa [hec] at h
  have hden_deriv : HasDerivAt (fun t : ℝ => α ^ 2 + (elemDefMatInv b a t * C * (elemDefMatInv b a t)ᵀ).trace)
      (-2 * C b a) 0 := by
    have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ => hCt_entry_deriv i i
    have hval : ∑ i : Fin d, -((E * C + C * Eᵀ) i i) = -2 * C b a := by
      simp only [Matrix.add_apply, hEC, hCEt, Finset.sum_neg_distrib, Finset.sum_add_distrib,
                 Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hsym : C a b = C b a := by
        have := congrFun (congrFun hC_sym b) a; simpa [Matrix.transpose_apply] using this
      linarith
    rw [hval] at hsum
    have htr : HasDerivAt (fun t : ℝ => (elemDefMatInv b a t * C * (elemDefMatInv b a t)ᵀ).trace) (-2 * C b a) 0 := by
      change HasDerivAt (fun t : ℝ => ∑ i : Fin d, (elemDefMatInv b a t * C * (elemDefMatInv b a t)ᵀ) i i) (-2 * C b a) 0
      convert hsum using 1
      ext t; simp [Finset.sum_apply]
    exact htr.const_add (α ^ 2)
  have hCt0 : elemDefMatInv b a 0 * C * (elemDefMatInv b a 0)ᵀ = C := by
    rw [hCt_eq 0]; simp
  have hquot := hnum_deriv.div hden_deriv (by rw [hCt0]; exact hden_pos.ne')
  rw [hCt0] at hquot
  convert hquot using 1
  simp only [H, Matrix.smul_apply, smul_eq_mul]
  field_simp [hden_pos.ne']
  ring

/-! ### 3. Bayes Gaussian Posterior Laplace Sampling Bound (Appendix A.3) -/

set_option maxHeartbeats 400000 in
/-- 1D Gaussian Laplace expectation bound:
for `Z ~ 𝓝(m, σ²)` (`σ² > 0`) and `α > 0`,
`∫ z, exp(-(y - z)² / α²) d(𝓝(m, σ²)) ≤ (1 + 2 σ² / α²)^(-1/2)`. -/
lemma gaussian_1d_laplace_le {m y σsq α : ℝ} (hσ : 0 < σsq) (hα : 0 < α) :
    ∫ z : ℝ, Real.exp (-(y - z) ^ 2 / α ^ 2) ∂(ProbabilityTheory.gaussianReal m ⟨σsq, hσ.le⟩) ≤
    (1 + 2 * σsq / α ^ 2) ^ (-(1 / 2 : ℝ)) := by
  let v : ℝ≥0 := ⟨σsq, hσ.le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp hσ.ne'
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
  -- Complete the square in the exponent:
  -- -(z - m)² / (2 σ²) - (y - z)² / α² = -A (z - c)² - (y - m)² / (α² + 2 σ²) ≤ -A (z - c)²
  -- where A = 1/(2 σ²) + 1/α² = (α² + 2 σ²) / (2 σ² α²)
  set A : ℝ := (α ^ 2 + 2 * σsq) / (2 * σsq * α ^ 2)
  set c : ℝ := (m * α ^ 2 + 2 * y * σsq) / (α ^ 2 + 2 * σsq)
  have hA_pos : 0 < A := by positivity
  have hdenom_pos : 0 < α ^ 2 + 2 * σsq := by positivity
  have hexp_le : ∀ z : ℝ,
      ProbabilityTheory.gaussianPDFReal m v z • Real.exp (-(y - z) ^ 2 / α ^ 2) ≤
      (1 / Real.sqrt (2 * Real.pi * σsq)) * Real.exp (-A * (z - c) ^ 2) := by
    intro z
    rw [smul_eq_mul, ProbabilityTheory.gaussianPDFReal]
    have hv_coe : (v : ℝ) = σsq := rfl
    rw [hv_coe]
    have hrew : (√(2 * Real.pi * σsq))⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * σsq)) * Real.exp (-(y - z) ^ 2 / α ^ 2) =
        (1 / Real.sqrt (2 * Real.pi * σsq)) * Real.exp (-(z - m) ^ 2 / (2 * σsq) + -(y - z) ^ 2 / α ^ 2) := by
      rw [mul_assoc, ← Real.exp_add, one_div]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hident : -(z - m) ^ 2 / (2 * σsq) + -(y - z) ^ 2 / α ^ 2 =
        -A * (z - c) ^ 2 - (y - m) ^ 2 / (α ^ 2 + 2 * σsq) := by
      dsimp only [A, c]
      field_simp [hσ.ne', hα.ne', hdenom_pos.ne']
      ring
    rw [hident]
    linarith [div_nonneg (sq_nonneg (y - m)) hdenom_pos.le]
  have hint_rhs : Integrable (fun z : ℝ => (1 / Real.sqrt (2 * Real.pi * σsq)) * Real.exp (-A * (z - c) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq hA_pos).comp_sub_right c).const_mul _
  have hint_lhs : Integrable (fun z : ℝ => ProbabilityTheory.gaussianPDFReal m v z • Real.exp (-(y - z) ^ 2 / α ^ 2)) volume := by
    refine hint_rhs.mono' ?_ (ae_of_all _ fun z => ?_)
    · have hm_exp : Measurable (fun z : ℝ => Real.exp (-(y - z) ^ 2 / α ^ 2)) :=
        Real.continuous_exp.measurable.comp
          ((((measurable_const.sub (measurable_id : Measurable (fun z : ℝ => z))).pow_const 2).neg).div_const _)
      exact ((ProbabilityTheory.measurable_gaussianPDFReal m v).mul hm_exp).aestronglyMeasurable
    · rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)]
      exact hexp_le z
  calc ∫ z : ℝ, ProbabilityTheory.gaussianPDFReal m v z • Real.exp (-(y - z) ^ 2 / α ^ 2)
      ≤ ∫ z : ℝ, (1 / Real.sqrt (2 * Real.pi * σsq)) * Real.exp (-A * (z - c) ^ 2) :=
        integral_mono hint_lhs hint_rhs hexp_le
    _ = (1 / Real.sqrt (2 * Real.pi * σsq)) * ∫ z : ℝ, Real.exp (-A * (z - c) ^ 2) :=
        integral_const_mul _ _
    _ = (1 / Real.sqrt (2 * Real.pi * σsq)) * Real.sqrt (Real.pi / A) := by
        congr 1
        rw [MeasureTheory.integral_sub_right_eq_self (fun z : ℝ => Real.exp (-A * z ^ 2)) c]
        exact integral_gaussian A
    _ = (1 + 2 * σsq / α ^ 2) ^ (-(1 / 2 : ℝ)) := by
        have h1 : 1 + 2 * σsq / α ^ 2 = (α ^ 2 + 2 * σsq) / α ^ 2 := by field_simp [hα.ne']
        have h2 : Real.pi / A = (2 * Real.pi * σsq) / (1 + 2 * σsq / α ^ 2) := by
          dsimp only [A]; rw [h1]; field_simp [hσ.ne', hα.ne', hdenom_pos.ne']
        rw [h2, Real.sqrt_div (by positivity), one_div_mul_eq_div, div_div,
            mul_comm (Real.sqrt (1 + 2 * σsq / α ^ 2)), div_mul_eq_div_div,
            div_self (Real.sqrt_pos.mpr (by positivity)).ne', one_div,
            Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]

/-- Algebraic step of Appendix A.3: from `2/3 ≤ e * (1 + 2 / (n α²))^(-d/2)` (with `n, d ≥ 1`, `α > 0`),
deduce `n ≥ 0.12 d / α²` for `d ≥ 1` and `n ≥ 0.32 d / α²` for `d ≥ 2`. -/
lemma bayes_sampling_algebra {n d : ℕ} {α : ℝ} (hd : 1 ≤ d) (hα : 0 < α) (hn : 1 ≤ n)
    (hbound : (2 / 3 : ℝ) ≤ Real.exp 1 * (1 + 2 / ((n : ℝ) * α ^ 2)) ^ (-((d : ℝ) / 2))) :
    0.12 * (d : ℝ) / α ^ 2 ≤ (n : ℝ) ∧ (2 ≤ d → 0.32 * (d : ℝ) / α ^ 2 ≤ (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Take logs: (d / 2) * log(1 + 2 / (n α²)) ≤ log(3 e / 2)
  have h1 : (1 + 2 / ((n : ℝ) * α ^ 2)) ^ ((d : ℝ) / 2) ≤ (3 / 2 : ℝ) * Real.exp 1 := by
    rw [Real.rpow_neg (by positivity)] at hbound
    have hpos : 0 < (1 + 2 / ((n : ℝ) * α ^ 2)) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hmul := mul_le_mul_of_nonneg_right hbound hpos.le
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
    linarith
  have hlog : ((d : ℝ) / 2) * Real.log (1 + 2 / ((n : ℝ) * α ^ 2)) ≤ Real.log ((3 / 2 : ℝ) * Real.exp 1) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) h1
    rwa [Real.log_rpow (by positivity)] at this
  -- Let x = (2 / d) * log(3 e / 2) > 0; then 2 / (n α²) ≤ exp(x) - 1, so n α² / d ≥ (1 / log(3e/2)) * (x / (exp x - 1))
  set C : ℝ := Real.log ((3 / 2 : ℝ) * Real.exp 1)
  have hC_pos : 0 < C := Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  set x : ℝ := 2 * C / (d : ℝ)
  have hx_pos : 0 < x := by positivity
  have hlog_le_x : Real.log (1 + 2 / ((n : ℝ) * α ^ 2)) ≤ x := by
    dsimp only [x, C]
    rw [le_div_iff₀ hd_pos]; linarith
  have hexp_le : 1 + 2 / ((n : ℝ) * α ^ 2) ≤ Real.exp x := by
    have := Real.exp_le_exp.mpr hlog_le_x
    rwa [Real.exp_log (by positivity)] at this
  have h2_le : 2 / ((n : ℝ) * α ^ 2) ≤ Real.exp x - 1 := by linarith
  have hexp_sub_pos : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx_pos.ne']
  have hn_lower : 2 / (Real.exp x - 1) ≤ (n : ℝ) * α ^ 2 := by
    rw [div_le_iff₀ hexp_sub_pos]
    have h := (div_le_iff₀ (mul_pos hn_pos (sq_pos_of_pos hα))).mp h2_le
    linarith
  -- Monotonicity of t ↦ t / (exp t - 1) on (0, ∞): if 0 < t₁ ≤ t₂, then t₂ / (exp t₂ - 1) ≤ t₁ / (exp t₁ - 1)
  have hanti_f : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → t₂ / (Real.exp t₂ - 1) ≤ t₁ / (Real.exp t₁ - 1) := by
    intro t₁ t₂ ht1 h12
    have ht2 : 0 < t₂ := lt_of_lt_of_le ht1 h12
    have he1 : 0 < Real.exp t₁ - 1 := by linarith [Real.add_one_lt_exp ht1.ne']
    have he2 : 0 < Real.exp t₂ - 1 := by linarith [Real.add_one_lt_exp ht2.ne']
    rw [div_le_div_iff₀ he2 he1]
    -- Equivalent to (exp t₁ - 1) / t₁ ≤ (exp t₂ - 1) / t₂, which is convex secant monotonicity of exp at 0!
    have hsec := convexOn_exp.secant_mono (Set.mem_univ (0 : ℝ)) (Set.mem_univ t₁) (Set.mem_univ t₂)
      ht1.ne' ht2.ne' h12
    simp only [Real.exp_zero, sub_zero] at hsec
    rw [div_le_div_iff₀ ht1 ht2] at hsec
    linarith
  -- Notice n α² / d ≥ (1 / C) * (x / (exp x - 1))
  have hkey : (1 / C) * (x / (Real.exp x - 1)) ≤ (n : ℝ) * α ^ 2 / (d : ℝ) := by
    have hrew : (1 / C) * (x / (Real.exp x - 1)) = (2 / (Real.exp x - 1)) / (d : ℝ) := by
      dsimp only [x]; field_simp [hC_pos.ne', hd_pos.ne', hexp_sub_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hn_lower hd_pos.le
  -- Bound e < 2.72
  have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  constructor
  · -- d ≥ 1: x ≤ 2 C, so n α² / d ≥ (1 / C) * (2 C / (exp(2C) - 1)) = 2 / ((3e/2)² - 1) = 8 / (9 e² - 4) > 0.12
    have hx_le : x ≤ 2 * C := by dsimp only [x]; exact div_le_self (by positivity) (by exact_mod_cast hd)
    have hmono := hanti_f x (2 * C) hx_pos hx_le
    have hexp2C : Real.exp (2 * C) = (9 / 4 : ℝ) * (Real.exp 1) ^ 2 := by
      dsimp only [C]
      rw [show (2 : ℝ) * Real.log ((3 / 2 : ℝ) * Real.exp 1) = Real.log (((3 / 2 : ℝ) * Real.exp 1) ^ 2) by
            rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      ring
    have hval : (1 / C) * ((2 * C) / (Real.exp (2 * C) - 1)) = 8 / (9 * (Real.exp 1) ^ 2 - 4) := by
      rw [hexp2C]; field_simp [hC_pos.ne']; ring
    have hnum : (0.12 : ℝ) ≤ 8 / (9 * (Real.exp 1) ^ 2 - 4) := by
      have hden : 0 < 9 * (Real.exp 1) ^ 2 - 4 := by
        have : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      rw [le_div_iff₀ hden]
      nlinarith [Real.exp_pos 1]
    have hcomb : (0.12 : ℝ) ≤ (n : ℝ) * α ^ 2 / (d : ℝ) := by
      calc (0.12 : ℝ) ≤ 8 / (9 * (Real.exp 1) ^ 2 - 4) := hnum
        _ = (1 / C) * ((2 * C) / (Real.exp (2 * C) - 1)) := hval.symm
        _ ≤ (1 / C) * (x / (Real.exp x - 1)) := mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ (n : ℝ) * α ^ 2 / (d : ℝ) := hkey
    rw [div_le_iff₀ (sq_pos_of_pos hα)]
    have := (le_div_iff₀ hd_pos).mp hcomb
    linarith
  · -- d ≥ 2: x ≤ C, so n α² / d ≥ (1 / C) * (C / (exp(C) - 1)) = 1 / (3e/2 - 1) = 2 / (3 e - 2) > 0.32
    intro hd2
    have hx_le : x ≤ C := by
      dsimp only [x]; rw [div_le_iff₀ hd_pos]
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      nlinarith
    have hmono := hanti_f x C hx_pos hx_le
    have hexpC : Real.exp C = (3 / 2 : ℝ) * Real.exp 1 := Real.exp_log (by positivity)
    have hval : (1 / C) * (C / (Real.exp C - 1)) = 2 / (3 * Real.exp 1 - 2) := by
      rw [hexpC]; field_simp [hC_pos.ne']
    have hnum : (0.32 : ℝ) ≤ 2 / (3 * Real.exp 1 - 2) := by
      have hden : 0 < 3 * Real.exp 1 - 2 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [le_div_iff₀ hden]; linarith
    have hcomb : (0.32 : ℝ) ≤ (n : ℝ) * α ^ 2 / (d : ℝ) := by
      calc (0.32 : ℝ) ≤ 2 / (3 * Real.exp 1 - 2) := hnum
        _ = (1 / C) * (C / (Real.exp C - 1)) := hval.symm
        _ ≤ (1 / C) * (x / (Real.exp x - 1)) := mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ (n : ℝ) * α ^ 2 / (d : ℝ) := hkey
    rw [div_le_iff₀ (sq_pos_of_pos hα)]
    have := (le_div_iff₀ hd_pos).mp hcomb
    linarith

/-! ### 4. Product Measure Factorization & Gaussian Radon–Nikodym Densities -/

/-- Product `lintegral` factorization on `Fin k`:
`∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂(μ i)`. -/
lemma lintegral_pi_prod_fin : ∀ {k : ℕ} {α : Fin k → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0∞), (∀ i, Measurable (f i)) →
    (∫⁻ x, ∏ i : Fin k, f i (x i) ∂(Measure.pi μ)) = ∏ i : Fin k, ∫⁻ a, f i a ∂(μ i)
  | 0, α, _, μ, _, f, _ => by
      simp [Measure.pi_univ]
  | m + 1, α, _, μ, _, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove α 0
      have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi fun j : Fin m => μ j.succ)) :=
        MeasureTheory.measurePreserving_piFinSuccAbove μ 0
      rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have hprod_eq : ∀ p : α 0 × (∀ j : Fin m, α j.succ),
          (∏ i : Fin (m + 1), f i (e.symm p i)) = f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := by
        intro ⟨a, b⟩
        rw [Fin.prod_univ_succ]
        have h0 : e.symm (a, b) 0 = a := Fin.insertNth_apply_same (α := α) 0 a b
        have hs : ∀ j : Fin m, e.symm (a, b) j.succ = b j := fun j => Fin.insertNth_apply_succAbove (α := α) 0 a b j
        exact congrArg₂ (· * ·) (congrArg (f 0) h0)
          (Finset.prod_congr rfl fun j _ => congrArg (f j.succ) (hs j))
      have hcomp : (fun x : ∀ i : Fin (m + 1), α i => ∏ i : Fin (m + 1), f i (x i)) ∘ e.symm =
          fun p : α 0 × (∀ j : Fin m, α j.succ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) :=
        funext hprod_eq
      change ∫⁻ p, ((fun x => ∏ i, f i (x i)) ∘ e.symm) p ∂((μ 0).prod (Measure.pi fun j : Fin m => μ j.succ)) = _
      rw [hcomp]
      have hmeas_prod : Measurable (fun p : α 0 × (∀ j : Fin m, α j.succ) =>
          f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) :=
        ((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod (s := Finset.univ)
            (f := fun j (p : α 0 × (∀ j : Fin m, α j.succ)) => f j.succ (p.2 j))
            fun j _ => (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
      rw [lintegral_prod _ hmeas_prod.aemeasurable]
      simp_rw [lintegral_const_mul _ (Finset.measurable_prod (s := Finset.univ)
        (f := fun j (b : ∀ j : Fin m, α j.succ) => f j.succ (b j))
        fun j _ => (hf j.succ).comp (measurable_pi_apply j))]
      rw [lintegral_mul_const _ (hf 0), lintegral_pi_prod_fin (fun j => μ j.succ) (fun j => f j.succ) (fun j => hf j.succ),
          Fin.prod_univ_succ]

set_option maxHeartbeats 400000 in
/-- Product of `withDensity` probability measures on `Fin k`. -/
lemma measure_pi_withDensity_fin {k : ℕ} {α : Fin k → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ∀ i, α i → ℝ≥0∞) (hg_meas : ∀ i, Measurable (g i))
    (hg_one : ∀ i, ∫⁻ a, g i a ∂(μ i) = 1) :
    Measure.pi (fun i => (μ i).withDensity (g i)) =
    (Measure.pi μ).withDensity (fun x => ∏ i : Fin k, g i (x i)) := by
  haveI : ∀ i, IsProbabilityMeasure ((μ i).withDensity (g i)) := fun i =>
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hg_one i]⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : ∀ i : Fin k, α i,
      (Set.univ.pi s).indicator (fun x => ∏ i : Fin k, g i (x i)) x =
      ∏ i : Fin k, (s i).indicator (g i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  simp_rw [hind]
  rw [lintegral_pi_prod_fin μ (fun i => (s i).indicator (g i)) (fun i => (hg_meas i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- 1D Gaussian shift Radon–Nikodym density:
`𝓝(m, 1) = 𝓝(0, 1).withDensity (fun x => ofReal (exp (m * x - m² / 2)))`. -/
lemma gaussianReal_withDensity_shift (m : ℝ) :
    ProbabilityTheory.gaussianReal m 1 =
    (ProbabilityTheory.gaussianReal 0 1).withDensity
      (fun x : ℝ => ENNReal.ofReal (Real.exp (m * x - m ^ 2 / 2))) := by
  have hmeas_sh : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (m * x - m ^ 2 / 2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_id).sub measurable_const))
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero m one_ne_zero,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul (volume : Measure ℝ) (ProbabilityTheory.measurable_gaussianPDF 0 1) hmeas_sh]
  congr 1; funext x
  rw [Pi.mul_apply, ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDF,
      ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- `gaussianMeasure μ 1 = Measure.pi fun j => gaussianReal (μ j) 1`. -/
lemma gaussianMeasure_one_eq_pi {d : ℕ} (μ : Vec d) :
    gaussianMeasure μ 1 = Measure.pi (fun j : Fin d => ProbabilityTheory.gaussianReal (μ j) 1) := by
  unfold gaussianMeasure stdGaussian
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas_add : Measurable (fun z : Vec d => μ + (1 : Mat d).mulVec z) :=
    measurable_const.add (measurable_mulVec 1)
  rw [Measure.map_apply hmeas_add (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : Vec d => μ + (1 : Mat d).mulVec z) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : Fin d => (fun t : ℝ => μ j + t) ⁻¹' s j) := by
    ext z; simp [Matrix.one_mulVec]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hmap : ProbabilityTheory.gaussianReal (μ j) 1 =
      Measure.map (fun t : ℝ => μ j + t) (ProbabilityTheory.gaussianReal 0 1) := by
    have h := ProbabilityTheory.gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 1) (μ j)
    simpa [add_comm] using h.symm
  have hm_add : Measurable (fun t : ℝ => μ j + t) := measurable_const.add measurable_id
  rw [hmap, ← Measure.map_apply hm_add (hs j)]

/-- `gaussianMeasure μ 1` as a density w.r.t. `stdGaussian d`. -/
lemma gaussianMeasure_one_withDensity {d : ℕ} (μ : Vec d) :
    gaussianMeasure μ 1 =
    (stdGaussian d).withDensity
      (fun x : Vec d => ENNReal.ofReal (Real.exp (dot μ x - euclidNormSq μ / 2))) := by
  rw [gaussianMeasure_one_eq_pi]
  have hpi := measure_pi_withDensity_fin (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
    (fun j x => ENNReal.ofReal (Real.exp (μ j * x - (μ j) ^ 2 / 2)))
    (fun j => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_id).sub measurable_const)))
    (fun j => by
      have h := congrArg (fun ν : Measure ℝ => ν Set.univ) (gaussianReal_withDensity_shift (μ j))
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] at h
      exact h.symm)
  have hrew : (fun j : Fin d => ProbabilityTheory.gaussianReal (μ j) 1) =
      (fun j : Fin d => (ProbabilityTheory.gaussianReal 0 1).withDensity
        (fun x => ENNReal.ofReal (Real.exp (μ j * x - (μ j) ^ 2 / 2)))) :=
    funext fun j => gaussianReal_withDensity_shift (μ j)
  rw [hrew, hpi]
  congr 1; funext x
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  unfold dot euclidNormSq
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]

/-- `gaussianSampleMeasure n d μ 1` as a density w.r.t. `gaussianSampleMeasure n d 0 1`. -/
lemma gaussianSampleMeasure_one_withDensity {n d : ℕ} (μ : Vec d) :
    gaussianSampleMeasure n d μ 1 =
    (gaussianSampleMeasure n d 0 1).withDensity
      (fun D : Fin n → Vec d =>
        ENNReal.ofReal (Real.exp ((∑ i : Fin n, dot μ (D i)) - (n : ℝ) * euclidNormSq μ / 2))) := by
  unfold gaussianSampleMeasure
  have h0 : gaussianMeasure (0 : Vec d) 1 = stdGaussian d := by
    unfold gaussianMeasure
    have : (fun z : Vec d => (0 : Vec d) + (1 : Mat d).mulVec z) = id := by
      ext z i; simp [Matrix.one_mulVec]
    rw [this, Measure.map_id]
  simp_rw [h0, gaussianMeasure_one_withDensity μ]
  have hpi := measure_pi_withDensity_fin (fun _ : Fin n => stdGaussian d)
    (fun _ x => ENNReal.ofReal (Real.exp (dot μ x - euclidNormSq μ / 2)))
    (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum (s := Finset.univ) (f := fun j (x : Vec d) => μ j * x j)
        fun j _ => measurable_const.mul (measurable_pi_apply j)).sub measurable_const)))
    (fun _ => by
      have h := congrArg (fun ν : Measure (Vec d) => ν Set.univ) (gaussianMeasure_one_withDensity μ)
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
      haveI : IsProbabilityMeasure (gaussianMeasure μ 1) := by
        rw [gaussianMeasure_one_eq_pi]; infer_instance
      rw [measure_univ] at h; exact h.symm)
  rw [hpi]
  congr 1; funext D
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- 1D Gaussian exponential-quadratic integrability: `x ↦ exp(c * x²)` is integrable under `𝓝(0, 1)`
for every `c < 1 / 2`. -/
lemma integrable_exp_mul_sq_gaussianReal {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (c * x ^ 2)) (ProbabilityTheory.gaussianReal 0 1) := by
  have hmeas : Measurable (fun x : ℝ => Real.exp (c * x ^ 2)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_id : Measurable (fun x : ℝ => x)).pow_const 2))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 1) hmeas.enorm]
  have hrew : ∀ x : ℝ, (ProbabilityTheory.gaussianPDF 0 1 * fun x => ‖Real.exp (c * x ^ 2)‖ₑ) x =
      ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 - c) * x ^ 2)) := by
    intro x
    rw [Pi.mul_apply, ← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
        ProbabilityTheory.gaussianPDF, ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
        ProbabilityTheory.gaussianPDFReal]
    congr 1
    simp only [NNReal.coe_one, mul_one, sub_zero, one_div]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [hrew]
  have hint := (integrable_exp_neg_mul_sq (by linarith : 0 < 1 / 2 - c)).const_mul (1 / Real.sqrt (2 * Real.pi))
  have hlt := hint.2
  rw [HasFiniteIntegral] at hlt
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hlt
  rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]

/-- Under `gaussianSampleMeasure n d 0 1`, `D ↦ exp((1/4) * ∑_i ‖D_i‖₂²)` is integrable. -/
lemma integrable_exp_quarter_sample {n d : ℕ} :
    Integrable (fun D : Fin n → Vec d => Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i)))
      (gaussianSampleMeasure n d 0 1) := by
  have h0 : gaussianMeasure (0 : Vec d) 1 = stdGaussian d := by
    unfold gaussianMeasure
    have : (fun z : Vec d => (0 : Vec d) + (1 : Mat d).mulVec z) = id := by
      ext z i; simp [Matrix.one_mulVec]
    rw [this, Measure.map_id]
  unfold gaussianSampleMeasure
  simp_rw [h0]
  have hmeas : Measurable (fun D : Fin n → Vec d => Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i))) := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum (s := Finset.univ) (f := fun i (D : Fin n → Vec d) => euclidNormSq (D i)) fun i _ => ?_
    exact (Finset.measurable_sum (s := Finset.univ) (f := fun j (x : Vec d) => (x j) ^ 2)
      fun j _ => (measurable_pi_apply j).pow_const 2).comp (measurable_pi_apply i)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h1d_fin : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * x ^ 2)) ∂(ProbabilityTheory.gaussianReal 0 1)) < ⊤ := by
    have hint := integrable_exp_mul_sq_gaussianReal (c := 1 / 4) (by norm_num)
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hint.2
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hrew : ∀ D : Fin n → Vec d,
      ‖Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i))‖ₑ =
      ∏ i : Fin n, ∏ j : Fin d, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * (D i j) ^ 2)) := by
    intro D
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hinner : ∀ i : Fin n,
        (∏ j : Fin d, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * (D i j) ^ 2))) =
        ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * euclidNormSq (D i))) := by
      intro i
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
          euclidNormSq, Finset.mul_sum]
    simp_rw [hinner, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
             Finset.mul_sum]
  simp_rw [hrew]
  rw [lintegral_pi_prod_fin (fun _ : Fin n => stdGaussian d)
        (fun _ x => ∏ j : Fin d, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * (x j) ^ 2)))
        (fun _ => Finset.measurable_prod (s := Finset.univ)
          (f := fun j (x : Vec d) => ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * (x j) ^ 2)))
          fun j _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul ((measurable_pi_apply j).pow_const 2))))]
  refine ENNReal.prod_lt_top fun _ _ => ?_
  unfold stdGaussian
  rw [lintegral_pi_prod_fin (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
        (fun _ t => ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * t ^ 2)))
        (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((measurable_id : Measurable (fun t : ℝ => t)).pow_const 2))))]
  exact ENNReal.prod_lt_top fun _ _ => h1d_fin

/-! ### 5. Gaussian Stein Score Identities (Appendix A.2) -/

/-- **Gaussian Stein translation score identity**:
For any bounded measurable `f : (Fin n → Vec d) → ℝ` (`|f D| ≤ B`) and any direction `u : Vec d`,
`d/dt|_{t=0} E_{D ~ 𝓝(t u, I_d)^n}[f(D)] = E_{D ~ 𝓝(0, I_d)^n}[f(D) * ∑_i uᵀ D_i]`. -/
theorem gaussian_stein_translation {n d : ℕ} {f : (Fin n → Vec d) → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ D, |f D| ≤ B) (u : Vec d) :
    HasDerivAt (fun t : ℝ => ∫ D, f D ∂(gaussianSampleMeasure n d (t • u) 1))
      (∫ D, f D * (∑ i : Fin n, dot u (D i)) ∂(gaussianSampleMeasure n d 0 1)) 0 := by
  let μ0 := gaussianSampleMeasure n d 0 1
  haveI : IsProbabilityMeasure μ0 := by
    unfold μ0 gaussianSampleMeasure
    haveI : IsProbabilityMeasure (gaussianMeasure (0 : Vec d) 1) := by
      rw [gaussianMeasure_one_eq_pi]; infer_instance
    infer_instance
  let S : (Fin n → Vec d) → ℝ := fun D => ∑ i : Fin n, dot u (D i)
  let c : ℝ := (n : ℝ) * euclidNormSq u / 2
  have hS_meas : Measurable S :=
    Finset.measurable_sum (s := Finset.univ) (f := fun i (D : Fin n → Vec d) => dot u (D i)) fun i _ =>
      (Finset.measurable_sum (s := Finset.univ) (f := fun j (x : Vec d) => u j * x j)
        fun j _ => measurable_const.mul (measurable_pi_apply j)).comp (measurable_pi_apply i)
  -- Rewrite the expectation using the Radon–Nikodym density
  have hrew : (fun t : ℝ => ∫ D, f D ∂(gaussianSampleMeasure n d (t • u) 1)) =
      (fun t : ℝ => ∫ D, f D * Real.exp (t * S D - t ^ 2 * c) ∂μ0) := by
    funext t
    dsimp only [μ0]
    rw [gaussianSampleMeasure_one_withDensity (t • u)]
    have hm_dens : Measurable (fun D : Fin n → Vec d =>
        ENNReal.ofReal (Real.exp ((∑ i : Fin n, dot (t • u) (D i)) - (n : ℝ) * euclidNormSq (t • u) / 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((Finset.measurable_sum (s := Finset.univ) (f := fun i (D : Fin n → Vec d) => dot (t • u) (D i)) fun i _ =>
          (Finset.measurable_sum (s := Finset.univ) (f := fun j (x : Vec d) => (t • u) j * x j)
            fun j _ => measurable_const.mul (measurable_pi_apply j)).comp (measurable_pi_apply i)).sub measurable_const))
    rw [integral_withDensity_eq_integral_toReal_smul hm_dens (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun D => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
    congr 1; congr 1
    have hdot : ∑ i : Fin n, dot (t • u) (D i) = t * S D := by
      dsimp only [S]; simp_rw [dot_smul_left, ← Finset.mul_sum]
    have hnorm : euclidNormSq (t • u) = t ^ 2 * euclidNormSq u := by
      unfold euclidNormSq; simp [mul_pow, ← Finset.mul_sum]
    rw [hdot, hnorm]; dsimp only [c]; ring
  rw [hrew]
  have hu_nn : 0 ≤ euclidNorm u := euclidNorm_nonneg u
  have hc_nn' : 0 ≤ c := div_nonneg (mul_nonneg (Nat.cast_nonneg n) (euclidNormSq_nonneg u)) two_pos.le
  -- Choose radius δ > 0 small enough that δ * (‖u‖₂ + 1) = 1 / 8
  set δ : ℝ := 1 / (8 * (euclidNorm u + 1))
  have hδ_pos : 0 < δ := by positivity
  let F : ℝ → (Fin n → Vec d) → ℝ := fun t D => f D * Real.exp (t * S D - t ^ 2 * c)
  let F' : ℝ → (Fin n → Vec d) → ℝ := fun t D => f D * ((S D - 2 * t * c) * Real.exp (t * S D - t ^ 2 * c))
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  -- Dominating function: K * exp((1/4) * ∑_i ‖D_i‖₂²)
  set K : ℝ := B * (16 * (((n : ℝ) + 1) * (euclidNorm u + 1)) + 2 * δ * c) * Real.exp ((n : ℝ) / 8)
  let bound : (Fin n → Vec d) → ℝ := fun D => K * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i))
  have hF_meas : ∀ t : ℝ, Measurable (F t) := fun t =>
    hf_meas.mul (Real.continuous_exp.measurable.comp ((measurable_const.mul hS_meas).sub measurable_const))
  have hF'_meas : Measurable (F' 0) :=
    hf_meas.mul (((hS_meas.sub measurable_const).mul
      (Real.continuous_exp.measurable.comp ((measurable_const.mul hS_meas).sub measurable_const))))
  have hF0_int : Integrable (F 0) μ0 := by
    refine Integrable.of_bound (hF_meas 0).aestronglyMeasurable B (ae_of_all _ fun D => ?_)
    simp only [F, zero_mul, zero_pow two_ne_zero, sub_zero, Real.exp_zero, mul_one, Real.norm_eq_abs]
    exact hf_bdd D
  have hbound_int : Integrable bound μ0 := integrable_exp_quarter_sample.const_mul K
  have h_diff : ∀ᵐ D ∂μ0, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun s => F s D) (F' t D) t := by
    refine ae_of_all _ fun D t _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => s * S D - s ^ 2 * c) (S D - 2 * t * c) t := by
      have ha : HasDerivAt (fun s : ℝ => s * S D) (S D) t := by
        simpa using (hasDerivAt_id t).mul_const (S D)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 * c) (2 * t * c) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        simpa [mul_assoc] using hp.mul_const c
      exact ha.sub hb
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s * S D - s ^ 2 * c))
        (Real.exp (t * S D - t ^ 2 * c) * (S D - 2 * t * c)) t := h1.exp
    convert h2.const_mul (f D) using 1; ring
  have h_bound : ∀ᵐ D ∂μ0, ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖F' t D‖ ≤ bound D := by
    refine ae_of_all _ fun D t ht => ?_
    have ht_abs : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hS_cs : |S D| ≤ (euclidNorm u + 1) * ∑ i : Fin n, (1 + euclidNormSq (D i)) := by
      calc |S D| ≤ ∑ i : Fin n, |dot u (D i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, euclidNorm u * euclidNorm (D i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u (D i)
            have hsq : (dot u (D i)) ^ 2 ≤ (euclidNorm u * euclidNorm (D i)) ^ 2 := by
              rw [mul_pow, euclidNorm_sq, euclidNorm_sq]; exact hcs
            have habs : |dot u (D i)| ^ 2 ≤ (euclidNorm u * euclidNorm (D i)) ^ 2 := by rwa [sq_abs]
            nlinarith [abs_nonneg (dot u (D i)), mul_nonneg hu_nn (euclidNorm_nonneg (D i))]
        _ ≤ ∑ i : Fin n, (euclidNorm u + 1) * (1 + euclidNormSq (D i)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : euclidNorm (D i) ≤ 1 + euclidNormSq (D i) := by
              have hsq : euclidNorm (D i) ^ 2 = euclidNormSq (D i) := euclidNorm_sq (D i)
              nlinarith [euclidNorm_nonneg (D i)]
            nlinarith [hu_nn, euclidNorm_nonneg (D i), euclidNormSq_nonneg (D i)]
        _ = (euclidNorm u + 1) * ∑ i : Fin n, (1 + euclidNormSq (D i)) := by rw [← Finset.mul_sum]
    set Q : ℝ := ∑ i : Fin n, euclidNormSq (D i)
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ => euclidNormSq_nonneg (D i)
    have hsum1 : ∑ i : Fin n, (1 + euclidNormSq (D i)) = (n : ℝ) + Q := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum1] at hS_cs
    -- Bound exp(t * S D - t^2 * c) ≤ exp((1/8) * (n + Q))
    have hexp_le : Real.exp (t * S D - t ^ 2 * c) ≤ Real.exp ((1 / 8 : ℝ) * ((n : ℝ) + Q)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc_nn : 0 ≤ t ^ 2 * c := mul_nonneg (sq_nonneg t) hc_nn'
      have htS : t * S D ≤ δ * |S D| := by
        calc t * S D ≤ |t * S D| := le_abs_self _
          _ = |t| * |S D| := abs_mul t (S D)
          _ ≤ δ * |S D| := mul_le_mul_of_nonneg_right ht_abs.le (abs_nonneg _)
      have hδu : δ * (euclidNorm u + 1) = 1 / 8 := by
        dsimp only [δ]; field_simp [(show (0 : ℝ) < euclidNorm u + 1 by linarith).ne']
      have h1 : δ * |S D| ≤ (1 / 8 : ℝ) * ((n : ℝ) + Q) := by
        calc δ * |S D| ≤ δ * ((euclidNorm u + 1) * ((n : ℝ) + Q)) :=
              mul_le_mul_of_nonneg_left hS_cs hδ_pos.le
          _ = (δ * (euclidNorm u + 1)) * ((n : ℝ) + Q) := by ring
          _ = (1 / 8 : ℝ) * ((n : ℝ) + Q) := by rw [hδu]
      linarith [h1, hc_nn]
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hS_lin : |S D - 2 * t * c| ≤ (16 * (((n : ℝ) + 1) * (euclidNorm u + 1)) + 2 * δ * c) *
        Real.exp ((1 / 8 : ℝ) * Q) := by
      have hQ_exp : Q ≤ 8 * Real.exp ((1 / 8 : ℝ) * Q) := by
        have := Real.add_one_le_exp ((1 / 8 : ℝ) * Q)
        linarith
      have h1_exp : (1 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * Q) := by
        linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * Q)]
      have habs : |S D - 2 * t * c| ≤ |S D| + 2 * δ * c := by
        have htri : |S D - 2 * t * c| ≤ |S D| + |2 * t * c| := by
          simpa using abs_sub_le (S D) 0 (2 * t * c)
        have h2tc : |2 * t * c| ≤ 2 * δ * c := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hc_nn']
          nlinarith [ht_abs]
        linarith
      have hu1_nn : 0 ≤ euclidNorm u + 1 := by linarith
      have hS_le2 : |S D| ≤ (euclidNorm u + 1) * (n : ℝ) * Real.exp ((1 / 8 : ℝ) * Q) +
          8 * (euclidNorm u + 1) * Real.exp ((1 / 8 : ℝ) * Q) := by
        have h1 : (euclidNorm u + 1) * (n : ℝ) ≤ (euclidNorm u + 1) * (n : ℝ) * Real.exp ((1 / 8 : ℝ) * Q) :=
          le_mul_of_one_le_right (mul_nonneg hu1_nn (Nat.cast_nonneg n)) h1_exp
        have h2 : (euclidNorm u + 1) * Q ≤ 8 * (euclidNorm u + 1) * Real.exp ((1 / 8 : ℝ) * Q) := by
          nlinarith
        linarith
      have hcoeff_le : (euclidNorm u + 1) * (n : ℝ) + 8 * (euclidNorm u + 1) ≤
          16 * (((n : ℝ) + 1) * (euclidNorm u + 1)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [mul_nonneg (mul_nonneg two_pos.le hδ_pos.le) hc_nn', Real.exp_pos ((1 / 8 : ℝ) * Q)]
    have hprod_exp : Real.exp ((1 / 8 : ℝ) * Q) * Real.exp ((1 / 8 : ℝ) * ((n : ℝ) + Q)) =
        Real.exp ((n : ℝ) / 8) * Real.exp ((1 / 4 : ℝ) * Q) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1 := mul_le_mul (hf_bdd D) (mul_le_mul hS_lin hexp_le (Real.exp_pos _).le (by positivity))
      (by positivity) hB_nn
    calc |f D| * (|S D - 2 * t * c| * Real.exp (t * S D - t ^ 2 * c))
        ≤ B * ((16 * (((n : ℝ) + 1) * (euclidNorm u + 1)) + 2 * δ * c) * Real.exp ((1 / 8 : ℝ) * Q) *
            Real.exp ((1 / 8 : ℝ) * ((n : ℝ) + Q))) := h1
      _ = K * Real.exp ((1 / 4 : ℝ) * Q) := by
            dsimp only [K]; rw [mul_assoc (16 * (((n : ℝ) + 1) * (euclidNorm u + 1)) + 2 * δ * c), hprod_exp]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ_pos)
    (Filter.Eventually.of_forall fun t => (hF_meas t).aestronglyMeasurable)
    hF0_int hF'_meas.aestronglyMeasurable h_bound hbound_int h_diff).2
  convert hres using 1
  refine integral_congr_ae (ae_of_all _ fun D => ?_)
  simp [F', S]

/-- `stdGaussian d` as a Lebesgue density `∏ j, gaussianPDF 0 1 (x j)`. -/
lemma stdGaussian_eq_volume_withDensity (d : ℕ) :
    stdGaussian d = (volume : Measure (Vec d)).withDensity
      (fun x : Vec d => ∏ j : Fin d, ProbabilityTheory.gaussianPDF 0 1 (x j)) := by
  have hpdf_meas : ∀ j : Fin d, Measurable (fun t : ℝ => ProbabilityTheory.gaussianPDF 0 1 t) :=
    fun _ => ProbabilityTheory.measurable_gaussianPDF 0 1
  unfold stdGaussian
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Vec d,
      (Set.univ.pi s).indicator (fun x : Vec d => ∏ j : Fin d, ProbabilityTheory.gaussianPDF 0 1 (x j)) x =
      ∏ j : Fin d, (s j).indicator (fun t => ProbabilityTheory.gaussianPDF 0 1 t) (x j) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hx j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hx
      rcases hx with ⟨j, hj⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)
  simp_rw [hind]
  rw [volume_pi, lintegral_pi_prod_fin (fun _ : Fin d => (volume : Measure ℝ))
        (fun j => (s j).indicator (fun t => ProbabilityTheory.gaussianPDF 0 1 t))
        (fun j => (hpdf_meas j).indicator (hs j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lintegral_indicator (hs j), ← withDensity_apply _ (hs j),
      ← ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]

/-- Elementary shear `elemDefMat b a t` (`b ≠ a`) preserves Lebesgue measure on `Vec d`. -/
lemma measurePreserving_elemDefMat_volume {d : ℕ} {b a : Fin d} (hba : b ≠ a) (t : ℝ) :
    MeasurePreserving (fun z : Vec d => (elemDefMat b a t).mulVec z) volume volume := by
  have hd_pos : 0 < d := Fin.pos b
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨measurable_mulVec _, ?_⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) b
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) b
  -- Find a' : Fin m such that b.succAbove a' = a
  obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hba.symm
  -- Action of elemDefMat b a t in (e)-coordinates: (z_b, z_rest) ↦ (z_b + t * z_rest a', z_rest)
  have hact : ∀ p : ℝ × Vec m,
      e ((elemDefMat b a t).mulVec (e.symm p)) = (p.1 + t * p.2 a', p.2) := by
    intro ⟨zb, zr⟩
    ext1
    · change ((elemDefMat b a t).mulVec (e.symm (zb, zr))) b = zb + t * zr a'
      rw [elemDefMat_mulVec]
      simp only [ite_true]
      have hb_eq : e.symm (zb, zr) b = zb :=
        Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) => ℝ) b zb zr
      have ha_eq : e.symm (zb, zr) a = zr a' := by
        rw [← ha']; exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) b zb zr a'
      rw [hb_eq, ha_eq]
    · ext j
      change ((elemDefMat b a t).mulVec (e.symm (zb, zr))) (b.succAbove j) = zr j
      rw [elemDefMat_mulVec, if_neg (Fin.succAbove_ne b j)]
      exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) b zb zr j
  -- Show Measure.map f volume = volume by checking on measurable sets via lintegral
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply (measurable_mulVec _) hE]
  have hpre : (fun z : Vec (m + 1) => (elemDefMat b a t).mulVec z) ⁻¹' E =
      e ⁻¹' ((fun p : ℝ × Vec m => (p.1 + t * p.2 a', p.2)) ⁻¹' (e.symm ⁻¹' E)) := by
    ext z; simp only [mem_preimage, ← hact (e z), MeasurableEquiv.symm_apply_apply]
  have hE' : MeasurableSet (e.symm ⁻¹' E) := e.symm.measurable hE
  have hphi_meas : Measurable (fun p : ℝ × Vec m => (p.1 + t * p.2 a', p.2)) := by fun_prop
  have he_vol : (volume.prod volume) (e.symm ⁻¹' E) = volume E := by
    rw [← Measure.map_apply e.symm.measurable hE, hmp.symm.map_eq]
  rw [hpre, ← Measure.map_apply e.measurable (hphi_meas hE'), hmp.map_eq,
      Measure.prod_apply_symm (hphi_meas hE'), ← he_vol, Measure.prod_apply_symm hE']
  refine lintegral_congr fun zr => ?_
  have hsec : (Prod.mk · zr) ⁻¹' ((fun p : ℝ × Vec m => (p.1 + t * p.2 a', p.2)) ⁻¹' (e.symm ⁻¹' E)) =
      (fun zb : ℝ => zb + t * zr a') ⁻¹' ((Prod.mk · zr) ⁻¹' (e.symm ⁻¹' E)) := rfl
  rw [hsec]
  exact MeasureTheory.measure_preimage_add_right volume (t * zr a') _

/-- Shear Radon–Nikodym density (`b ≠ a`):
`gaussianMeasure 0 (elemDefMat b a t) = (stdGaussian d).withDensity (fun x => ofReal (exp (t * x b * x a - t² / 2 * (x a)²)))`. -/
lemma gaussianMeasure_shear_withDensity {d : ℕ} {b a : Fin d} (hba : b ≠ a) (t : ℝ) :
    gaussianMeasure 0 (elemDefMat b a t) =
    (stdGaussian d).withDensity
      (fun x : Vec d => ENNReal.ofReal (Real.exp (t * x b * x a - t ^ 2 / 2 * (x a) ^ 2))) := by
  let f : Vec d → Vec d := fun z => (elemDefMat b a t).mulVec z
  let g : Vec d → Vec d := fun x => (elemDefMatInv b a t).mulVec x
  have hfg : ∀ z : Vec d, g (f z) = z := fun z => by
    dsimp only [f, g]; rw [Matrix.mulVec_mulVec, elemDefMatInv_mul b a (by simp [hba]), Matrix.one_mulVec]
  have hgf : ∀ x : Vec d, f (g x) = x := fun x => by
    dsimp only [f, g]; rw [Matrix.mulVec_mulVec, elemDefMat_mul_inv b a (by simp [hba]), Matrix.one_mulVec]
  have hmp : MeasurePreserving f volume volume := measurePreserving_elemDefMat_volume hba t
  have hmp_inv : MeasurePreserving g volume volume := by
    have : g = fun x => (elemDefMat b a (-t)).mulVec x := by
      ext x i; simp [g, elemDefMatInv, elemDefMat, hba, neg_smul, sub_eq_add_neg]
    rw [this]; exact measurePreserving_elemDefMat_volume hba (-t)
  have h0_eq : gaussianMeasure 0 (elemDefMat b a t) = Measure.map f (stdGaussian d) := by
    unfold gaussianMeasure; congr 1; ext z; simp [f]
  rw [h0_eq]
  refine Measure.ext fun E hE => ?_
  have hm_std : Measurable (fun x : Vec d => ∏ j : Fin d, ProbabilityTheory.gaussianPDF 0 1 (x j)) :=
    Finset.measurable_prod (s := Finset.univ)
      (f := fun j (x : Vec d) => ProbabilityTheory.gaussianPDF 0 1 (x j))
      fun j _ => (ProbabilityTheory.measurable_gaussianPDF 0 1).comp (measurable_pi_apply j)
  have hm_sh : Measurable (fun x : Vec d => ENNReal.ofReal (Real.exp (t * x b * x a - t ^ 2 / 2 * (x a) ^ 2))) := by
    fun_prop
  rw [Measure.map_apply (measurable_mulVec _) hE, stdGaussian_eq_volume_withDensity,
      withDensity_apply _ ((measurable_mulVec _) hE),
      withDensity_apply _ hE,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hm_std hm_sh hE]
  -- Transfer ∫⁻_{f⁻¹ E} stdPdf z dvol = ∫⁻_E stdPdf (g x) dvol via hmp_inv
  have hpre_eq : f ⁻¹' E = g '' E := by
    ext z; simp only [mem_preimage, mem_image]
    exact ⟨fun hz => ⟨f z, hz, hfg z⟩, fun ⟨x, hx, hgx⟩ => by rw [← hgx, hgf]; exact hx⟩
  have hf_meas : Measurable f := measurable_mulVec _
  have hrew_pre : (fun x : Vec d => (elemDefMat b a t).mulVec x) ⁻¹' E = f ⁻¹' E := rfl
  rw [hrew_pre, ← lintegral_indicator (hf_meas hE), ← hmp_inv.lintegral_comp_emb
        ⟨fun x y hxy => by have := congrArg f hxy; simpa [hgf] using this,
         measurable_mulVec _,
         fun s hs => by
           have : g '' s = f ⁻¹' s := by
             ext z; simp only [mem_image, mem_preimage]
             exact ⟨fun ⟨x, hx, hgx⟩ => by rw [← hgx, hgf]; exact hx, fun hz => ⟨f z, hz, hfg z⟩⟩
           rw [this]; exact (measurable_mulVec _) hs⟩]
  rw [← lintegral_indicator hE]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ E
  · have hgx : g x ∈ f ⁻¹' E := by simp [mem_preimage, hgf, hx]
    rw [Set.indicator_of_mem hgx, Set.indicator_of_mem hx]
    -- Compare ∏ j, gaussianPDF 0 1 (g x j) with (∏ j, gaussianPDF 0 1 (x j)) * exp(t x_b x_a - t²/2 x_a²)
    have hpdf_eq : ∀ j : Fin d, j ≠ b → (g x) j = x j := fun j hj => by
      dsimp only [g]; rw [elemDefMatInv_mulVec hba, if_neg hj]
    have hpdf_b : (g x) b = x b - t * x a := by
      dsimp only [g]; rw [elemDefMatInv_mulVec hba, if_pos rfl]
    dsimp only [Pi.mul_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ProbabilityTheory.gaussianPDF 0 1 ((g x) j)) (Finset.mem_univ b),
        ← Finset.mul_prod_erase Finset.univ (fun j => ProbabilityTheory.gaussianPDF 0 1 (x j)) (Finset.mem_univ b)]
    have hrest : ∏ j ∈ Finset.univ.erase b, ProbabilityTheory.gaussianPDF 0 1 ((g x) j) =
        ∏ j ∈ Finset.univ.erase b, ProbabilityTheory.gaussianPDF 0 1 (x j) :=
      Finset.prod_congr rfl fun j hj => by rw [hpdf_eq j (Finset.ne_of_mem_erase hj)]
    rw [hrest, hpdf_b]
    have hb_ratio : ProbabilityTheory.gaussianPDF 0 1 (x b - t * x a) =
        ProbabilityTheory.gaussianPDF 0 1 (x b) *
          ENNReal.ofReal (Real.exp (t * x b * x a - t ^ 2 / 2 * (x a) ^ 2)) := by
      rw [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDF,
          ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
      congr 1
      simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hb_ratio]; ring
  · have hgx : g x ∉ f ⁻¹' E := by simp [mem_preimage, hgf, hx]
    rw [Set.indicator_of_notMem hgx, Set.indicator_of_notMem hx]

/-- `gaussianSampleMeasure n d 0 (elemDefMat b a t)` (`b ≠ a`) as a density w.r.t. `gaussianSampleMeasure n d 0 1`. -/
lemma gaussianSampleMeasure_shear_withDensity {n d : ℕ} {b a : Fin d} (hba : b ≠ a) (t : ℝ) :
    gaussianSampleMeasure n d 0 (elemDefMat b a t) =
    (gaussianSampleMeasure n d 0 1).withDensity
      (fun D : Fin n → Vec d =>
        ENNReal.ofReal (Real.exp (t * (∑ i : Fin n, D i b * D i a) - (t ^ 2 / 2) * (∑ i : Fin n, (D i a) ^ 2)))) := by
  unfold gaussianSampleMeasure
  have h0 : gaussianMeasure (0 : Vec d) 1 = stdGaussian d := by
    unfold gaussianMeasure
    have : (fun z : Vec d => (0 : Vec d) + (1 : Mat d).mulVec z) = id := by
      ext z i; simp [Matrix.one_mulVec]
    rw [this, Measure.map_id]
  simp_rw [h0, gaussianMeasure_shear_withDensity hba t]
  have hpi := measure_pi_withDensity_fin (fun _ : Fin n => stdGaussian d)
    (fun _ x => ENNReal.ofReal (Real.exp (t * x b * x a - t ^ 2 / 2 * (x a) ^ 2)))
    (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (((measurable_const.mul (measurable_pi_apply b)).mul (measurable_pi_apply a)).sub
        (measurable_const.mul ((measurable_pi_apply a).pow_const 2)))))
    (fun _ => by
      have h := congrArg (fun ν : Measure (Vec d) => ν Set.univ) (gaussianMeasure_shear_withDensity hba t)
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
      haveI : IsProbabilityMeasure (gaussianMeasure 0 (elemDefMat b a t)) :=
        ⟨by unfold gaussianMeasure
            have hm : Measurable (fun z : Vec d => (0 : Vec d) + (elemDefMat b a t).mulVec z) :=
              measurable_const.add (measurable_mulVec _)
            rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      rw [measure_univ] at h; exact h.symm)
  rw [hpi]
  congr 1; funext D
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Gaussian Stein off-diagonal shear score identity** (`b ≠ a`):
For any bounded measurable `f : (Fin n → Vec d) → ℝ` (`|f D| ≤ B`),
`d/dt|_{t=0} E_{D ~ 𝓝(0, A_t A_tᵀ)^n}[f(D)] = E_{D ~ 𝓝(0, I_d)^n}[f(D) * ∑_i D_{i,b} D_{i,a}]`,
where `A_t = elemDefMat b a t = I_d + t e_b e_aᵀ`. -/
theorem gaussian_stein_shear {n d : ℕ} {b a : Fin d} (hba : b ≠ a)
    {f : (Fin n → Vec d) → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ D, |f D| ≤ B) :
    HasDerivAt (fun t : ℝ => ∫ D, f D ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t)))
      (∫ D, f D * (∑ i : Fin n, D i b * D i a) ∂(gaussianSampleMeasure n d 0 1)) 0 := by
  let μ0 := gaussianSampleMeasure n d 0 1
  haveI : IsProbabilityMeasure μ0 := by
    unfold μ0 gaussianSampleMeasure
    haveI : IsProbabilityMeasure (gaussianMeasure (0 : Vec d) 1) := by
      rw [gaussianMeasure_one_eq_pi]; infer_instance
    infer_instance
  let S : (Fin n → Vec d) → ℝ := fun D => ∑ i : Fin n, D i b * D i a
  let R : (Fin n → Vec d) → ℝ := fun D => ∑ i : Fin n, (D i a) ^ 2
  have hS_meas : Measurable S := by fun_prop
  have hR_meas : Measurable R := by fun_prop
  have hrew : (fun t : ℝ => ∫ D, f D ∂(gaussianSampleMeasure n d 0 (elemDefMat b a t))) =
      (fun t : ℝ => ∫ D, f D * Real.exp (t * S D - t ^ 2 / 2 * R D) ∂μ0) := by
    funext t
    dsimp only [μ0]
    have hm_dens : Measurable (fun D : Fin n → Vec d =>
        ENNReal.ofReal (Real.exp (t * (∑ i : Fin n, D i b * D i a) - (t ^ 2 / 2) * (∑ i : Fin n, (D i a) ^ 2)))) := by
      fun_prop
    rw [gaussianSampleMeasure_shear_withDensity hba t,
        integral_withDensity_eq_integral_toReal_smul hm_dens (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun D => ?_)
    dsimp only [S, R]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  rw [hrew]
  let F : ℝ → (Fin n → Vec d) → ℝ := fun t D => f D * Real.exp (t * S D - t ^ 2 / 2 * R D)
  let F' : ℝ → (Fin n → Vec d) → ℝ := fun t D => f D * ((S D - t * R D) * Real.exp (t * S D - t ^ 2 / 2 * R D))
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  let bound : (Fin n → Vec d) → ℝ := fun D => (16 * B) * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i))
  have hF_meas : ∀ t : ℝ, Measurable (F t) := fun t =>
    hf_meas.mul (Real.continuous_exp.measurable.comp ((measurable_const.mul hS_meas).sub (measurable_const.mul hR_meas)))
  have hF'_meas : Measurable (F' 0) :=
    hf_meas.mul ((hS_meas.sub (measurable_const.mul hR_meas)).mul
      (Real.continuous_exp.measurable.comp ((measurable_const.mul hS_meas).sub (measurable_const.mul hR_meas))))
  have hF0_int : Integrable (F 0) μ0 := by
    refine Integrable.of_bound (hF_meas 0).aestronglyMeasurable B (ae_of_all _ fun D => ?_)
    simp only [F, zero_mul, zero_pow two_ne_zero, zero_div, sub_zero, Real.exp_zero, mul_one, Real.norm_eq_abs]
    exact hf_bdd D
  have hbound_int : Integrable bound μ0 := integrable_exp_quarter_sample.const_mul (16 * B)
  have h_diff : ∀ᵐ D ∂μ0, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4), HasDerivAt (fun s => F s D) (F' t D) t := by
    refine ae_of_all _ fun D t _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => s * S D - s ^ 2 / 2 * R D) (S D - t * R D) t := by
      have ha : HasDerivAt (fun s : ℝ => s * S D) (S D) t := by
        simpa using (hasDerivAt_id t).mul_const (S D)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2 * R D) (t * R D) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        convert (hp.div_const 2).mul_const (R D) using 1; ring
      exact ha.sub hb
    convert (h1.exp).const_mul (f D) using 1; ring
  have h_bound : ∀ᵐ D ∂μ0, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4), ‖F' t D‖ ≤ bound D := by
    refine ae_of_all _ fun D t ht => ?_
    have ht_abs : |t| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    set Q : ℝ := ∑ i : Fin n, euclidNormSq (D i)
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ => euclidNormSq_nonneg (D i)
    have hS_le : |S D| ≤ Q / 2 := by
      calc |S D| ≤ ∑ i : Fin n, |D i b * D i a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ((D i b) ^ 2 + (D i a) ^ 2) / 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]; nlinarith [sq_abs (D i b), sq_abs (D i a), sq_nonneg (|D i b| - |D i a|)]
        _ ≤ ∑ i : Fin n, euclidNormSq (D i) / 2 := by
            refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ two_pos.le
            have h1 : (D i b) ^ 2 + (D i a) ^ 2 = ∑ j ∈ ({b, a} : Finset (Fin d)), (D i j) ^ 2 := by
              rw [Finset.sum_pair hba]
            rw [h1]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ = Q / 2 := by rw [← Finset.sum_div]
    have hR_nn : 0 ≤ R D := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR_le : R D ≤ Q :=
      Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hexp_le : Real.exp (t * S D - t ^ 2 / 2 * R D) ≤ Real.exp ((1 / 8 : ℝ) * Q) := by
      refine Real.exp_le_exp.mpr ?_
      have htS : t * S D ≤ (1 / 4 : ℝ) * |S D| := by
        calc t * S D ≤ |t * S D| := le_abs_self _
          _ = |t| * |S D| := abs_mul t (S D)
          _ ≤ (1 / 4 : ℝ) * |S D| := mul_le_mul_of_nonneg_right ht_abs.le (abs_nonneg _)
      have htr : 0 ≤ t ^ 2 / 2 * R D := by positivity
      linarith
    have hlin_le : |S D - t * R D| ≤ 16 * Real.exp ((1 / 8 : ℝ) * Q) := by
      have htri : |S D - t * R D| ≤ |S D| + |t * R D| := by simpa using abs_sub_le (S D) 0 (t * R D)
      have htR : |t * R D| ≤ (1 / 4 : ℝ) * Q := by
        rw [abs_mul, abs_of_nonneg hR_nn]; nlinarith
      have hQ_exp : Q ≤ 8 * Real.exp ((1 / 8 : ℝ) * Q) := by
        linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * Q)]
      linarith
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul (hf_bdd D) (mul_le_mul hlin_le hexp_le (Real.exp_pos _).le (by positivity))
      (by positivity) hB_nn
    have hprod_exp : Real.exp ((1 / 8 : ℝ) * Q) * Real.exp ((1 / 8 : ℝ) * Q) = Real.exp ((1 / 4 : ℝ) * Q) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |f D| * (|S D - t * R D| * Real.exp (t * S D - t ^ 2 / 2 * R D))
        ≤ B * (16 * Real.exp ((1 / 8 : ℝ) * Q) * Real.exp ((1 / 8 : ℝ) * Q)) := h1
      _ = (16 * B) * Real.exp ((1 / 4 : ℝ) * Q) := by
            rw [mul_assoc 16, hprod_exp]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
    (Filter.Eventually.of_forall fun t => (hF_meas t).aestronglyMeasurable)
    hF0_int hF'_meas.aestronglyMeasurable h_bound hbound_int h_diff).2
  convert hres using 1
  refine integral_congr_ae (ae_of_all _ fun D => ?_)
  simp [F', S]

/-- 1D Gaussian scaling Radon–Nikodym density: for `c > 0`,
`Measure.map (fun x => c * x) (𝓝(0, 1)) = 𝓝(0, 1).withDensity (fun x => ofReal (c⁻¹ * exp (-((c⁻¹)² - 1) / 2 * x²)))`. -/
lemma gaussianReal_withDensity_scale {c : ℝ} (hc : 0 < c) :
    Measure.map (fun x : ℝ => c * x) (ProbabilityTheory.gaussianReal 0 1) =
    (ProbabilityTheory.gaussianReal 0 1).withDensity
      (fun x : ℝ => ENNReal.ofReal (c⁻¹ * Real.exp (-((c⁻¹) ^ 2 - 1) / 2 * x ^ 2))) := by
  let vc : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  have hvc_coe : (vc : ℝ) = c ^ 2 := rfl
  have hv : vc ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hc).ne'
  have hmap : Measure.map (fun x : ℝ => c * x) (ProbabilityTheory.gaussianReal 0 1) =
      ProbabilityTheory.gaussianReal 0 vc := by
    have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := 1) c
    rw [h]; congr 1
    · ring
    · ext; simp only [NNReal.coe_mul, NNReal.coe_one, mul_one, hvc_coe]; rfl
  have hmeas_sc : Measurable (fun x : ℝ => ENNReal.ofReal (c⁻¹ * Real.exp (-((c⁻¹) ^ 2 - 1) / 2 * x ^ 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_id : Measurable (fun x : ℝ => x)).pow_const 2))))
  rw [hmap, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul (volume : Measure ℝ) (ProbabilityTheory.measurable_gaussianPDF 0 1) hmeas_sc]
  congr 1; funext x
  simp only [Pi.mul_apply, ProbabilityTheory.gaussianPDF]
  rw [← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [ProbabilityTheory.gaussianPDFReal, hvc_coe, NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : Real.sqrt (2 * Real.pi * c ^ 2) = Real.sqrt (2 * Real.pi) * c := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  rw [hsqrt, mul_inv, mul_assoc (Real.sqrt (2 * Real.pi))⁻¹ c⁻¹,
      mul_assoc (Real.sqrt (2 * Real.pi))⁻¹ (Real.exp _),
      ← mul_assoc (Real.exp _) c⁻¹, mul_comm (Real.exp _) c⁻¹,
      mul_assoc c⁻¹, ← Real.exp_add]
  congr 3; field_simp [hc.ne']; ring

/-- Diagonal scaling Radon–Nikodym density (`b = a`, `1 + t > 0`):
`gaussianMeasure 0 (elemDefMat a a t) = (stdGaussian d).withDensity (fun x => ofReal ((1+t)⁻¹ * exp (-((1+t)⁻² - 1)/2 * (x a)²)))`. -/
lemma gaussianMeasure_diag_withDensity {d : ℕ} (a : Fin d) {t : ℝ} (ht : 0 < 1 + t) :
    gaussianMeasure 0 (elemDefMat a a t) =
    (stdGaussian d).withDensity
      (fun x : Vec d => ENNReal.ofReal ((1 + t)⁻¹ * Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * (x a) ^ 2))) := by
  have hact : ∀ z : Vec d, (elemDefMat a a t).mulVec z = fun i => if i = a then (1 + t) * z a else z i := by
    intro z; ext i
    rw [elemDefMat_mulVec]
    split_ifs with h
    · subst h; ring
    · rfl
  have hmap_eq : gaussianMeasure 0 (elemDefMat a a t) =
      Measure.pi (fun j : Fin d =>
        if j = a then Measure.map (fun x : ℝ => (1 + t) * x) (ProbabilityTheory.gaussianReal 0 1)
        else ProbabilityTheory.gaussianReal 0 1) := by
    unfold gaussianMeasure stdGaussian
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hmeas_mul : Measurable (fun z : Vec d => (0 : Vec d) + (elemDefMat a a t).mulVec z) :=
      measurable_const.add (measurable_mulVec _)
    rw [Measure.map_apply hmeas_mul (MeasurableSet.univ_pi hs)]
    have hpre : (fun z : Vec d => (0 : Vec d) + (elemDefMat a a t).mulVec z) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : Fin d => if j = a then (fun x : ℝ => (1 + t) * x) ⁻¹' s j else s j) := by
      ext z; simp only [mem_preimage, mem_pi, mem_univ, forall_const, zero_add, hact]
      refine forall_congr' fun j => ?_
      split_ifs with hj
      · subst hj; rfl
      · rfl
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with hj
    · have hmeas_sc : Measurable (fun x : ℝ => (1 + t) * x) := measurable_const.mul measurable_id
      rw [Measure.map_apply hmeas_sc (hs j)]
    · rfl
  rw [hmap_eq]
  have hpi := measure_pi_withDensity_fin (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
    (fun j x => if j = a then ENNReal.ofReal ((1 + t)⁻¹ * Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * x ^ 2)) else 1)
    (fun j => by
      by_cases hj : j = a
      · simp only [if_pos hj]
        exact ENNReal.measurable_ofReal.comp (measurable_const.mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))))
      · simp only [if_neg hj]; exact measurable_const)
    (fun j => by
      by_cases hj : j = a
      · simp only [if_pos hj]
        have h := congrArg (fun ν : Measure ℝ => ν Set.univ) (gaussianReal_withDensity_scale ht)
        have hm : Measurable (fun x : ℝ => (1 + t) * x) := measurable_const.mul measurable_id
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
            Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ] at h
        exact h.symm
      · simp only [if_neg hj, lintegral_const, measure_univ, one_mul])
  have hrew : (fun j : Fin d =>
      if j = a then Measure.map (fun x : ℝ => (1 + t) * x) (ProbabilityTheory.gaussianReal 0 1)
      else ProbabilityTheory.gaussianReal 0 1) =
      (fun j : Fin d => (ProbabilityTheory.gaussianReal 0 1).withDensity
        (fun x => if j = a then ENNReal.ofReal ((1 + t)⁻¹ * Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * x ^ 2)) else 1)) := by
    funext j; by_cases hj : j = a
    · simp only [if_pos hj]; exact gaussianReal_withDensity_scale ht
    · simp only [if_neg hj]; exact withDensity_one.symm
  rw [hrew, hpi]
  congr 1; funext x
  rw [Finset.prod_ite_eq' Finset.univ a
    (fun j => ENNReal.ofReal ((1 + t)⁻¹ * Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * (x j) ^ 2))),
    if_pos (Finset.mem_univ a)]

/-- `gaussianSampleMeasure n d 0 (elemDefMat a a t)` (`1 + t > 0`) as a density w.r.t. `gaussianSampleMeasure n d 0 1`. -/
lemma gaussianSampleMeasure_diag_withDensity {n d : ℕ} (a : Fin d) {t : ℝ} (ht : 0 < 1 + t) :
    gaussianSampleMeasure n d 0 (elemDefMat a a t) =
    (gaussianSampleMeasure n d 0 1).withDensity
      (fun D : Fin n → Vec d =>
        ENNReal.ofReal (((1 + t)⁻¹) ^ n *
          Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * ∑ i : Fin n, (D i a) ^ 2))) := by
  unfold gaussianSampleMeasure
  have h0 : gaussianMeasure (0 : Vec d) 1 = stdGaussian d := by
    unfold gaussianMeasure
    have : (fun z : Vec d => (0 : Vec d) + (1 : Mat d).mulVec z) = id := by
      ext z i; simp [Matrix.one_mulVec]
    rw [this, Measure.map_id]
  simp_rw [h0, gaussianMeasure_diag_withDensity a ht]
  have hpi := measure_pi_withDensity_fin (fun _ : Fin n => stdGaussian d)
    (fun _ x => ENNReal.ofReal ((1 + t)⁻¹ * Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * (x a) ^ 2)))
    (fun _ => ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_pi_apply a).pow_const 2)))))
    (fun _ => by
      have h := congrArg (fun ν : Measure (Vec d) => ν Set.univ) (gaussianMeasure_diag_withDensity a ht)
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
      haveI : IsProbabilityMeasure (gaussianMeasure 0 (elemDefMat a a t)) :=
        ⟨by unfold gaussianMeasure
            have hm : Measurable (fun z : Vec d => (0 : Vec d) + (elemDefMat a a t).mulVec z) :=
              measurable_const.add (measurable_mulVec _)
            rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      rw [measure_univ] at h; exact h.symm)
  rw [hpi]
  congr 1; funext D
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr ht.le) (Real.exp_pos _).le,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]

/-- **Gaussian Stein diagonal scaling score identity** (`b = a`):
For any bounded measurable `f : (Fin n → Vec d) → ℝ` (`|f D| ≤ B`),
`d/dt|_{t=0} E_{D ~ 𝓝(0, A_t A_tᵀ)^n}[f(D)] = E_{D ~ 𝓝(0, I_d)^n}[f(D) * ∑_i ((D_{i,a})² - 1)]`,
where `A_t = elemDefMat a a t = I_d + t e_a e_aᵀ`. -/
theorem gaussian_stein_diag {n d : ℕ} (a : Fin d)
    {f : (Fin n → Vec d) → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ D, |f D| ≤ B) :
    HasDerivAt (fun t : ℝ => ∫ D, f D ∂(gaussianSampleMeasure n d 0 (elemDefMat a a t)))
      (∫ D, f D * (∑ i : Fin n, ((D i a) ^ 2 - 1)) ∂(gaussianSampleMeasure n d 0 1)) 0 := by
  let μ0 := gaussianSampleMeasure n d 0 1
  haveI : IsProbabilityMeasure μ0 := by
    unfold μ0 gaussianSampleMeasure
    haveI : IsProbabilityMeasure (gaussianMeasure (0 : Vec d) 1) := by
      rw [gaussianMeasure_one_eq_pi]; infer_instance
    infer_instance
  let R : (Fin n → Vec d) → ℝ := fun D => ∑ i : Fin n, (D i a) ^ 2
  have hR_meas : Measurable R :=
    Finset.measurable_sum (s := Finset.univ) (f := fun i (D : Fin n → Vec d) => (D i a) ^ 2) fun i _ =>
      ((measurable_pi_apply a).comp (measurable_pi_apply i)).pow_const 2
  let F : ℝ → (Fin n → Vec d) → ℝ := fun t D =>
    f D * (((1 + t)⁻¹) ^ n * Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * R D))
  let F' : ℝ → (Fin n → Vec d) → ℝ := fun t D =>
    f D * ((((1 + t)⁻¹) ^ (n + 1) * ((1 + t)⁻¹ ^ 2 * R D - (n : ℝ))) *
      Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * R D))
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  -- On ball(0, 1/8), 1 + t ∈ (7/8, 9/8), so 0 < 1 + t and -((1+t)⁻² - 1)/2 < 1/8
  have hEq_nhds : (fun t : ℝ => ∫ D, f D ∂(gaussianSampleMeasure n d 0 (elemDefMat a a t))) =ᶠ[nhds 0]
      (fun t : ℝ => ∫ D, F t D ∂μ0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with t ht
    have ht_abs : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
    have hmeas_d : Measurable (fun D : Fin n → Vec d =>
        ENNReal.ofReal (((1 + t)⁻¹) ^ n * Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * R D))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hR_meas)))
    rw [gaussianSampleMeasure_diag_withDensity a ht_pos,
        integral_withDensity_eq_integral_toReal_smul hmeas_d
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun D => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) n) (Real.exp_pos _).le),
        mul_comm]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq_nhds
  set K : ℝ := B * ((8 / 7 : ℝ) ^ (n + 1) * (16 + (n : ℝ)))
  let bound : (Fin n → Vec d) → ℝ := fun D => K * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (D i))
  have hF_meas : ∀ t : ℝ, Measurable (F t) := fun t =>
    hf_meas.mul (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hR_meas)))
  have hF'_meas : Measurable (F' 0) :=
    hf_meas.mul ((measurable_const.mul ((measurable_const.mul hR_meas).sub measurable_const)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hR_meas)))
  have hF0_int : Integrable (F 0) μ0 := by
    refine Integrable.of_bound (hF_meas 0).aestronglyMeasurable B (ae_of_all _ fun D => ?_)
    simp only [F, add_zero, inv_one, one_pow, sub_self, neg_zero, zero_div, zero_mul, Real.exp_zero,
               mul_one, Real.norm_eq_abs]
    exact hf_bdd D
  have hbound_int : Integrable bound μ0 := integrable_exp_quarter_sample.const_mul K
  have h_diff : ∀ᵐ D ∂μ0, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8), HasDerivAt (fun s => F s D) (F' t D) t := by
    refine ae_of_all _ fun D t ht => ?_
    have ht_abs : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
    have hinv : HasDerivAt (fun s : ℝ => (1 + s)⁻¹) (-1 / (1 + t) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      exact h1.inv ht_pos.ne'
    have hpow : HasDerivAt (fun s : ℝ => ((1 + s)⁻¹) ^ n)
        (-(n : ℝ) * ((1 + t)⁻¹) ^ (n + 1)) t := by
      have hp := hinv.pow n
      convert hp using 1
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ, pow_succ]
        field_simp [ht_pos.ne']
    have hexp_arg : HasDerivAt (fun s : ℝ => -(((1 + s)⁻¹) ^ 2 - 1) / 2 * R D)
        (((1 + t)⁻¹) ^ 3 * R D) t := by
      have hsq := hinv.pow 2
      have hsub := (hsq.sub_const 1).neg.div_const 2
      convert hsub.mul_const (R D) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [ht_pos.ne']
    have hmul := hpow.mul hexp_arg.exp
    convert hmul.const_mul (f D) using 1
    dsimp only [F']
    have hrew : ((1 + t)⁻¹) ^ n * ((1 + t)⁻¹) ^ 3 = ((1 + t)⁻¹) ^ (n + 1) * ((1 + t)⁻¹) ^ 2 := by
      rw [← pow_add, ← pow_add, show n + 3 = n + 1 + 2 by omega]
    symm
    calc f D * (-(n : ℝ) * (1 + t)⁻¹ ^ (n + 1) * Real.exp (-((1 + t)⁻¹ ^ 2 - 1) / 2 * R D) +
            (1 + t)⁻¹ ^ n * (Real.exp (-((1 + t)⁻¹ ^ 2 - 1) / 2 * R D) * ((1 + t)⁻¹ ^ 3 * R D)))
        = f D * ((((1 + t)⁻¹ ^ n * (1 + t)⁻¹ ^ 3) * R D - (n : ℝ) * (1 + t)⁻¹ ^ (n + 1)) *
            Real.exp (-((1 + t)⁻¹ ^ 2 - 1) / 2 * R D)) := by ring
      _ = f D * ((1 + t)⁻¹ ^ (n + 1) * ((1 + t)⁻¹ ^ 2 * R D - (n : ℝ)) *
            Real.exp (-((1 + t)⁻¹ ^ 2 - 1) / 2 * R D)) := by rw [hrew]; ring
  have h_bound : ∀ᵐ D ∂μ0, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 8), ‖F' t D‖ ≤ bound D := by
    refine ae_of_all _ fun D t ht => ?_
    have ht_abs : |t| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_lo : 7 / 8 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
    have ht_hi : 1 + t < 9 / 8 := by linarith [(abs_lt.mp ht_abs).2]
    have ht_pos : 0 < 1 + t := by linarith
    have hinv_le : (1 + t)⁻¹ ≤ 8 / 7 := by
      rw [inv_le_comm₀ ht_pos (by norm_num)]; linarith
    have hinv_ge : 8 / 9 ≤ (1 + t)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) ht_pos]; linarith
    set Q : ℝ := ∑ i : Fin n, euclidNormSq (D i)
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ => euclidNormSq_nonneg (D i)
    have hR_nn : 0 ≤ R D := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR_le : R D ≤ Q :=
      Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hcoeff_le : -(((1 + t)⁻¹) ^ 2 - 1) / 2 ≤ 1 / 8 := by
      have hsq : (8 / 9 : ℝ) ^ 2 ≤ ((1 + t)⁻¹) ^ 2 := by nlinarith
      linarith
    have hexp_le : Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * R D) ≤ Real.exp ((1 / 8 : ℝ) * Q) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpow_le : ((1 + t)⁻¹) ^ (n + 1) ≤ (8 / 7 : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) hinv_le (n + 1)
    have hlin_le : |((1 + t)⁻¹) ^ 2 * R D - (n : ℝ)| ≤ (16 + (n : ℝ)) * Real.exp ((1 / 8 : ℝ) * Q) := by
      have htri : |((1 + t)⁻¹) ^ 2 * R D - (n : ℝ)| ≤ ((1 + t)⁻¹) ^ 2 * R D + (n : ℝ) := by
        have hnn1 : 0 ≤ ((1 + t)⁻¹) ^ 2 * R D := mul_nonneg (sq_nonneg _) hR_nn
        have h1 := abs_sub_le (((1 + t)⁻¹) ^ 2 * R D) 0 (n : ℝ)
        simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hnn1, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1
        exact h1
      have hsq_le : ((1 + t)⁻¹) ^ 2 ≤ 2 := by nlinarith
      have hQ_exp : Q ≤ 8 * Real.exp ((1 / 8 : ℝ) * Q) := by linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * Q)]
      have h1_exp : (1 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * Q) := by linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * Q)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) _), abs_of_pos (Real.exp_pos _)]
    have hprod_exp : Real.exp ((1 / 8 : ℝ) * Q) * Real.exp ((1 / 8 : ℝ) * Q) = Real.exp ((1 / 4 : ℝ) * Q) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmid : ((1 + t)⁻¹) ^ (n + 1) * |((1 + t)⁻¹) ^ 2 * R D - (n : ℝ)| *
        Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * R D) ≤
        ((8 / 7 : ℝ) ^ (n + 1) * (16 + (n : ℝ))) * Real.exp ((1 / 4 : ℝ) * Q) := by
      have hm1 := mul_le_mul hpow_le hlin_le (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul hm1 hexp_le (Real.exp_pos _).le (by positivity)
      calc ((1 + t)⁻¹) ^ (n + 1) * |((1 + t)⁻¹) ^ 2 * R D - (n : ℝ)| *
              Real.exp (-(((1 + t)⁻¹) ^ 2 - 1) / 2 * R D)
          ≤ (8 / 7 : ℝ) ^ (n + 1) * ((16 + (n : ℝ)) * Real.exp ((1 / 8 : ℝ) * Q)) *
              Real.exp ((1 / 8 : ℝ) * Q) := hm2
        _ = ((8 / 7 : ℝ) ^ (n + 1) * (16 + (n : ℝ))) *
              (Real.exp ((1 / 8 : ℝ) * Q) * Real.exp ((1 / 8 : ℝ) * Q)) := by ring
        _ = ((8 / 7 : ℝ) ^ (n + 1) * (16 + (n : ℝ))) * Real.exp ((1 / 4 : ℝ) * Q) := by rw [hprod_exp]
    have hfinal := mul_le_mul (hf_bdd D) hmid (by positivity) hB_nn
    simpa [K, mul_assoc] using hfinal
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8))
    (Filter.Eventually.of_forall fun t => (hF_meas t).aestronglyMeasurable)
    hF0_int hF'_meas.aestronglyMeasurable h_bound hbound_int h_diff).2
  convert hres using 1
  refine integral_congr_ae (ae_of_all _ fun D => ?_)
  simp only [F', add_zero, inv_one, one_pow, one_mul, sub_self, neg_zero, zero_div, zero_mul,
             Real.exp_zero, mul_one]
  congr 1
  dsimp only [R]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-! ### 6. Full Bayes Sampling Lower Bound (Appendix A.3) -/

set_option maxHeartbeats 1600000 in
/-- **Bayes Gaussian Posterior Laplace Sampling Lower Bound (Appendix A.3)**:
Any mechanism `M : (Fin n → Vec d) → Measure (ReleaseOut d)` achieving `(2/3, α)`-accuracy
at `Σ = I_d` for all `μ ∈ ℝᵈ` satisfies `n ≥ 0.12 d / α²` for all `d ≥ 1` and
`n ≥ 0.32 d / α²` for all `d ≥ 2`. -/
theorem bayes_sampling_lower_bound {n d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα : 0 < α) (hn : 1 ≤ n)
    {M : (Fin n → Vec d) → Measure (ReleaseOut d)}
    (hM_prob : ∀ D, IsProbabilityMeasure (M D))
    (hM_meas : ∀ (g : Vec d × (Fin n → Vec d) → ReleaseOut d → ℝ≥0∞),
      Measurable (fun p : (Vec d × (Fin n → Vec d)) × ReleaseOut d => g p.1 p.2) →
      Measurable (fun p : Vec d × (Fin n → Vec d) => ∫⁻ y, g p y ∂(M p.2)))
    (hacc : ∀ μ : Vec d, (2 / 3 : ℝ) ≤ ∫ D, (M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧
      euclidNorm (v - μ) ≤ α} ∂(gaussianSampleMeasure n d μ 1)) :
    0.12 * (d : ℝ) / α ^ 2 ≤ (n : ℝ) ∧ (2 ≤ d → 0.32 * (d : ℝ) / α ^ 2 ≤ (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- For every τ > 0, prove 2/3 ≤ exp(1) * (1 + 2 * σ_τ² / α²)^(-d/2) where σ_τ² = τ² / (n τ² + 1)
  have htau : ∀ τ : ℝ, 0 < τ →
      (2 / 3 : ℝ) ≤ Real.exp 1 * (1 + 2 * (τ ^ 2 / ((n : ℝ) * τ ^ 2 + 1)) / α ^ 2) ^ (-((d : ℝ) / 2)) := by
    intro τ hτ
    set σsq : ℝ := τ ^ 2 / ((n : ℝ) * τ ^ 2 + 1)
    have hσ_pos : 0 < σsq := by positivity
    let vτ : ℝ≥0 := ⟨τ ^ 2, sq_nonneg τ⟩
    let vσ : ℝ≥0 := ⟨σsq, hσ_pos.le⟩
    have hvτ_coe : (vτ : ℝ) = τ ^ 2 := rfl
    have hvσ_coe : (vσ : ℝ) = σsq := rfl
    let prior : Measure (Vec d) := Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 vτ
    haveI : IsProbabilityMeasure prior := by dsimp only [prior]; infer_instance
    -- Measurable Laplace kernel k(μ, y) = 1_{y = inl v} * exp(1 - ‖v - μ‖² / α²)
    let k : Vec d → ReleaseOut d → ℝ≥0∞ := fun μ y =>
      match y with
      | Sum.inl v => ENNReal.ofReal (Real.exp (1 - euclidNormSq (v - μ) / α ^ 2))
      | Sum.inr () => 0
    have hk_meas : Measurable (fun p : Vec d × ReleaseOut d => k p.1 p.2) := by
      have h1 : Measurable (fun p : Vec d × Vec d => ENNReal.ofReal (Real.exp (1 - euclidNormSq (p.2 - p.1) / α ^ 2))) := by
        refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.sub ((Finset.measurable_sum (s := Finset.univ)
            (f := fun j (p : Vec d × Vec d) => (p.2 j - p.1 j) ^ 2)
            fun j _ => (((measurable_pi_apply j).comp measurable_snd).sub
              ((measurable_pi_apply j).comp measurable_fst)).pow_const 2).div_const _)))
      have heq : (fun p : Vec d × ReleaseOut d => k p.1 p.2) =
          (Sum.elim (fun p : Vec d × Vec d => ENNReal.ofReal (Real.exp (1 - euclidNormSq (p.2 - p.1) / α ^ 2)))
            (fun _ : Vec d × Unit => (0 : ℝ≥0∞))) ∘ (MeasurableEquiv.prodSumDistrib (Vec d) (Vec d) Unit) := by
        ext ⟨μ, y⟩; cases y <;> rfl
      rw [heq]
      exact (Measurable.sumElim h1 measurable_const).comp (MeasurableEquiv.prodSumDistrib _ _ _).measurable
    -- Pointwise: (M D).real {y | ∃ v, y = inl v ∧ ‖v - μ‖₂ ≤ α} ≤ (∫⁻ y, k μ y ∂(M D)).toReal
    have hpt_acc : ∀ μ : Vec d, ∀ D : Fin n → Vec d,
        ENNReal.ofReal ((M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}) ≤
        ∫⁻ y, k μ y ∂(M D) := by
      intro μ D
      haveI := hM_prob D
      set E : Set (ReleaseOut d) := {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}
      have hE_meas : MeasurableSet E := by
        rw [measurableSet_sum_iff]
        refine ⟨?_, ?_⟩
        · have hpre : (Sum.inl : Vec d → ReleaseOut d) ⁻¹' E = {v : Vec d | euclidNorm (v - μ) ≤ α} := by
            ext v; simp [E]
          rw [hpre]
          exact measurableSet_le (Real.continuous_sqrt.measurable.comp
            (Finset.measurable_sum (s := Finset.univ) (f := fun j (v : Vec d) => (v j - μ j) ^ 2)
              fun j _ => ((measurable_pi_apply j).sub measurable_const).pow_const 2)) measurable_const
        · have hpre : (Sum.inr : Unit → ReleaseOut d) ⁻¹' E = ∅ := by ext u; simp [E]
          rw [hpre]; exact MeasurableSet.empty
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (M D) E), ← lintegral_indicator_one hE_meas]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ E
      · rw [Set.indicator_of_mem hy]
        rcases hy with ⟨v, rfl, hv⟩
        dsimp only [k]
        have hsq : euclidNormSq (v - μ) ≤ α ^ 2 := by
          rw [← euclidNorm_sq]; exact pow_le_pow_left₀ (euclidNorm_nonneg _) hv 2
        have hge : (1 : ℝ) ≤ Real.exp (1 - euclidNormSq (v - μ) / α ^ 2) := by
          conv_lhs => rw [← Real.exp_zero]
          refine Real.exp_le_exp.mpr ?_
          have : euclidNormSq (v - μ) / α ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hα)).mpr hsq
          linarith
        exact ENNReal.one_le_ofReal.mpr hge
      · rw [Set.indicator_of_notMem hy]; exact zero_le
    -- Integrate hacc μ over μ ~ prior in ENNReal
    have hlow : ENNReal.ofReal (2 / 3 : ℝ) ≤
        ∫⁻ μ : Vec d, ∫⁻ D : Fin n → Vec d, ∫⁻ y, k μ y ∂(M D)
          ∂(gaussianSampleMeasure n d μ 1) ∂prior := by
      have h1 : ∀ μ : Vec d, ENNReal.ofReal (2 / 3 : ℝ) ≤
          ∫⁻ D : Fin n → Vec d, ∫⁻ y, k μ y ∂(M D) ∂(gaussianSampleMeasure n d μ 1) := by
        intro μ
        haveI : IsProbabilityMeasure (gaussianSampleMeasure n d μ 1) := by
          unfold gaussianSampleMeasure
          haveI : IsProbabilityMeasure (gaussianMeasure μ 1) := by
            rw [gaussianMeasure_one_eq_pi]; infer_instance
          infer_instance
        have hacc_μ := hacc μ
        have hmeas_D : Measurable (fun D : Fin n → Vec d =>
            (M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}) := by
          -- Even if we don't have measurability of real directly, note integral_eq_lintegral or use ofReal_le_lintegral!
          -- Better: integral_le_lintegral via norm? Wait: `ofReal (∫ f) ≤ ∫⁻ ofReal (f)` holds for ALL `f`!
          -- Specifically, `ENNReal.ofReal (∫ D, g D) ≤ ∫⁻ D, ENNReal.ofReal (g D)` holds by `ofReal_integral_le_lintegral_ofReal`?
          -- Or we derive Measurable from hM_meas applied to the indicator of E!
          have hE_meas : MeasurableSet {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} := by
            rw [measurableSet_sum_iff]
            refine ⟨?_, ?_⟩
            · have hpre : (Sum.inl : Vec d → ReleaseOut d) ⁻¹' {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} =
                  {v : Vec d | euclidNorm (v - μ) ≤ α} := by ext v; simp
              rw [hpre]
              exact measurableSet_le (Real.continuous_sqrt.measurable.comp
                (Finset.measurable_sum (s := Finset.univ) (f := fun j (v : Vec d) => (v j - μ j) ^ 2)
                  fun j _ => ((measurable_pi_apply j).sub measurable_const).pow_const 2)) measurable_const
            · have hpre : (Sum.inr : Unit → ReleaseOut d) ⁻¹' {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} = ∅ := by
                ext u; simp
              rw [hpre]; exact MeasurableSet.empty
          have hm := hM_meas (fun _ y => Set.indicator {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} (fun _ => 1) y)
            ((measurable_const.indicator hE_meas).comp measurable_snd)
          have hcomp := hm.comp ((measurable_const (a := μ)).prodMk measurable_id)
          refine ENNReal.measurable_toReal.comp ?_
          convert hcomp using 1; ext D; dsimp only [Function.comp_apply, id_eq]
          change (M D) _ = ∫⁻ y, {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}.indicator (1 : ReleaseOut d → ℝ≥0∞) y ∂(M D)
          rw [lintegral_indicator_one hE_meas]
        have hint_D : Integrable (fun D : Fin n → Vec d =>
            (M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}) (gaussianSampleMeasure n d μ 1) := by
          refine Integrable.of_bound hmeas_D.aestronglyMeasurable 1 (ae_of_all _ fun D => ?_)
          haveI := hM_prob D
          rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
        calc ENNReal.ofReal (2 / 3 : ℝ)
            ≤ ENNReal.ofReal (∫ D, (M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}
                ∂(gaussianSampleMeasure n d μ 1)) := ENNReal.ofReal_le_ofReal hacc_μ
          _ = ∫⁻ D, ENNReal.ofReal ((M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α})
                ∂(gaussianSampleMeasure n d μ 1) :=
              ofReal_integral_eq_lintegral_ofReal hint_D (ae_of_all _ fun _ => measureReal_nonneg)
          _ ≤ ∫⁻ D, ∫⁻ y, k μ y ∂(M D) ∂(gaussianSampleMeasure n d μ 1) :=
              lintegral_mono (hpt_acc μ)
      calc ENNReal.ofReal (2 / 3 : ℝ)
          = ∫⁻ _μ : Vec d, ENNReal.ofReal (2 / 3 : ℝ) ∂prior := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ μ : Vec d, ∫⁻ D : Fin n → Vec d, ∫⁻ y, k μ y ∂(M D) ∂(gaussianSampleMeasure n d μ 1) ∂prior :=
            lintegral_mono h1
    -- Express the joint integral over (μ, D) as Lebesgue integral with joint Gaussian density
    -- Joint density factors across coordinates j : Fin d as:
    --   gaussianPDFReal 0 τ² (μ j) * ∏ i, gaussianPDFReal (μ j) 1 (D i j)
    --   = p_marg(D_{\cdot, j}) * gaussianPDFReal (m_j(D)) σsq (μ j)
    let m_post : (Fin n → Vec d) → Vec d := fun D j => σsq * ∑ i : Fin n, D i j
    -- Marginal density factor (depends only on D)
    let p_marg : (Fin n → Vec d) → ℝ≥0∞ := fun D =>
      ∏ j : Fin d, ENNReal.ofReal
        ((Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹) ^ n * Real.sqrt (2 * Real.pi * σsq) *
          Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin n, (D i j) ^ 2) + (1 / (2 * σsq)) * (m_post D j) ^ 2))
    let p_post : (Fin n → Vec d) → Vec d → ℝ≥0∞ := fun D μ =>
      ∏ j : Fin d, ProbabilityTheory.gaussianPDF (m_post D j) vσ (μ j)
    have hfactor : ∀ (μ : Vec d) (D : Fin n → Vec d),
        (∏ j : Fin d, ProbabilityTheory.gaussianPDF 0 vτ (μ j)) *
        (∏ i : Fin n, ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (D i j)) =
        p_marg D * p_post D μ := by
      intro μ D
      rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
      dsimp only [p_marg, p_post]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [ProbabilityTheory.gaussianPDF]
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _]
      rw [← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 vτ (μ j)),
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [ProbabilityTheory.gaussianPDFReal, hvτ_coe, hvσ_coe, NNReal.coe_one, mul_one, sub_zero]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
      have hsqrt_cancel : Real.sqrt (2 * Real.pi * σsq) * (Real.sqrt (2 * Real.pi * σsq))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp_ident : -(μ j) ^ 2 / (2 * τ ^ 2) + ∑ i : Fin n, -(D i j - μ j) ^ 2 / 2 =
          (-(1 / 2 : ℝ) * (∑ i : Fin n, (D i j) ^ 2) + (1 / (2 * σsq)) * (m_post D j) ^ 2) +
          -(μ j - m_post D j) ^ 2 / (2 * σsq) := by
        have hsum_exp : ∑ i : Fin n, -(D i j - μ j) ^ 2 / 2 =
            -(1 / 2 : ℝ) * (∑ i : Fin n, (D i j) ^ 2) + μ j * (∑ i : Fin n, D i j) -
            ((n : ℝ) / 2) * (μ j) ^ 2 := by
          have h1 : ∀ i : Fin n, -(D i j - μ j) ^ 2 / 2 =
              -(1 / 2 : ℝ) * (D i j) ^ 2 + μ j * D i j - (1 / 2 : ℝ) * (μ j) ^ 2 := fun i => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                   Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [hsum_exp]
        dsimp only [m_post, σsq]
        have hden : (n : ℝ) * τ ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hτ.ne', hden]
        ring
      calc (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * Real.exp (-(μ j) ^ 2 / (2 * τ ^ 2)) *
              (((Real.sqrt (2 * Real.pi))⁻¹) ^ n * Real.exp (∑ i : Fin n, -(D i j - μ j) ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹) ^ n *
              (Real.exp (-(μ j) ^ 2 / (2 * τ ^ 2)) * Real.exp (∑ i : Fin n, -(D i j - μ j) ^ 2 / 2)) := by ring
        _ = (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹) ^ n *
              (Real.sqrt (2 * Real.pi * σsq) * (Real.sqrt (2 * Real.pi * σsq))⁻¹) *
              Real.exp (-(μ j) ^ 2 / (2 * τ ^ 2) + ∑ i : Fin n, -(D i j - μ j) ^ 2 / 2) := by
              rw [hsqrt_cancel, mul_one, Real.exp_add]
        _ = (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹) ^ n *
              Real.sqrt (2 * Real.pi * σsq) *
              Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin n, (D i j) ^ 2) + (1 / (2 * σsq)) * (m_post D j) ^ 2) *
              ((Real.sqrt (2 * Real.pi * σsq))⁻¹ * Real.exp (-(μ j - m_post D j) ^ 2 / (2 * σsq))) := by
              rw [hexp_ident, Real.exp_add]; ring
    -- Uniform posterior Laplace bound: for every D and y, ∫⁻ μ, p_post D μ * k μ y ∂vol ≤ ofReal(e * (1 + 2 σsq / α²)^(-d/2))
    have hpost_bound : ∀ (D : Fin n → Vec d) (y : ReleaseOut d),
        (∫⁻ μ : Vec d, p_post D μ * k μ y ∂volume) ≤
        ENNReal.ofReal (Real.exp 1 * (1 + 2 * σsq / α ^ 2) ^ (-((d : ℝ) / 2))) := by
      intro D y
      cases y with
      | inr u =>
        simp [k]
      | inl v =>
        dsimp only [p_post, k]
        have hrew : ∀ μ : Vec d,
            (∏ j : Fin d, ProbabilityTheory.gaussianPDF (m_post D j) vσ (μ j)) *
              ENNReal.ofReal (Real.exp (1 - euclidNormSq (v - μ) / α ^ 2)) =
            ENNReal.ofReal (Real.exp 1) *
              ∏ j : Fin d, ProbabilityTheory.gaussianPDF (m_post D j) vσ (μ j) *
                ENNReal.ofReal (Real.exp (-(v j - μ j) ^ 2 / α ^ 2)) := by
          intro μ
          rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
              ← Real.exp_sum, ← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp 1)), mul_assoc,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3
          unfold euclidNormSq
          have hsub : 1 - (∑ j : Fin d, (v j - μ j) ^ 2) / α ^ 2 =
              1 + ∑ j : Fin d, -(v j - μ j) ^ 2 / α ^ 2 := by
            rw [sub_eq_add_neg, ← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
          exact hsub
        simp_rw [hrew]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, volume_pi,
            lintegral_pi_prod_fin (fun _ : Fin d => (volume : Measure ℝ))
              (fun j t => ProbabilityTheory.gaussianPDF (m_post D j) vσ t *
                ENNReal.ofReal (Real.exp (-(v j - t) ^ 2 / α ^ 2)))
              (fun j => (ProbabilityTheory.measurable_gaussianPDF _ _).mul
                (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                  (((measurable_const.sub (measurable_id : Measurable (fun t : ℝ => t))).pow_const 2).neg.div_const _))))]
        have h1d : ∀ j : Fin d,
            (∫⁻ t : ℝ, ProbabilityTheory.gaussianPDF (m_post D j) vσ t *
              ENNReal.ofReal (Real.exp (-(v j - t) ^ 2 / α ^ 2)) ∂volume) ≤
            ENNReal.ofReal ((1 + 2 * σsq / α ^ 2) ^ (-(1 / 2 : ℝ))) := by
          intro j
          have hv : vσ ≠ 0 := NNReal.coe_ne_zero.mp hσ_pos.ne'
          have hmeas_e : Measurable (fun t : ℝ => Real.exp (-(v j - t) ^ 2 / α ^ 2)) :=
            Real.continuous_exp.measurable.comp
              (((measurable_const.sub (measurable_id : Measurable (fun t : ℝ => t))).pow_const 2).neg.div_const _)
          have hint_e : Integrable (fun t : ℝ => Real.exp (-(v j - t) ^ 2 / α ^ 2))
              (ProbabilityTheory.gaussianReal (m_post D j) vσ) :=
            Integrable.of_bound hmeas_e.aestronglyMeasurable 1 (ae_of_all _ fun t => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              conv_rhs => rw [← Real.exp_zero]
              refine Real.exp_le_exp.mpr ?_
              rw [neg_div]
              have : 0 ≤ (v j - t) ^ 2 / α ^ 2 := by positivity
              linarith)
          have hlin : (∫⁻ t : ℝ, ProbabilityTheory.gaussianPDF (m_post D j) vσ t *
              ENNReal.ofReal (Real.exp (-(v j - t) ^ 2 / α ^ 2)) ∂volume) =
              ENNReal.ofReal (∫ t : ℝ, Real.exp (-(v j - t) ^ 2 / α ^ 2)
                ∂(ProbabilityTheory.gaussianReal (m_post D j) vσ)) := by
            have hm_oe : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(v j - t) ^ 2 / α ^ 2))) :=
              ENNReal.measurable_ofReal.comp hmeas_e
            rw [ofReal_integral_eq_lintegral_ofReal hint_e (ae_of_all _ fun _ => (Real.exp_pos _).le),
                ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv,
                lintegral_withDensity_eq_lintegral_mul _ (ProbabilityTheory.measurable_gaussianPDF _ _) hm_oe]
            rfl
          rw [hlin]
          exact ENNReal.ofReal_le_ofReal (gaussian_1d_laplace_le hσ_pos hα)
        calc ENNReal.ofReal (Real.exp 1) * ∏ j : Fin d,
                (∫⁻ t : ℝ, ProbabilityTheory.gaussianPDF (m_post D j) vσ t *
                  ENNReal.ofReal (Real.exp (-(v j - t) ^ 2 / α ^ 2)) ∂volume)
            ≤ ENNReal.ofReal (Real.exp 1) * ∏ _j : Fin d,
                ENNReal.ofReal ((1 + 2 * σsq / α ^ 2) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul' le_rfl (Finset.prod_le_prod fun j _ => h1d j)
          _ = ENNReal.ofReal (Real.exp 1 * (1 + 2 * σsq / α ^ 2) ^ (-((d : ℝ) / 2))) := by
              rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _,
                  Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  ← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 2
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              congr 1; ring
    -- Total integral of p_marg equals 1 (by Tonelli on the constant 1)
    have hprior_wd : prior = (volume : Measure (Vec d)).withDensity
        (fun μ : Vec d => ∏ j : Fin d, ProbabilityTheory.gaussianPDF 0 vτ (μ j)) := by
      have hv : vτ ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hτ).ne'
      dsimp only [prior]
      refine Measure.pi_eq fun s hs => ?_
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
      have hind : ∀ μ : Vec d,
          (Set.univ.pi s).indicator (fun μ : Vec d => ∏ j : Fin d, ProbabilityTheory.gaussianPDF 0 vτ (μ j)) μ =
          ∏ j : Fin d, (s j).indicator (fun t => ProbabilityTheory.gaussianPDF 0 vτ t) (μ j) := by
        intro μ; by_cases hμ : μ ∈ Set.univ.pi s
        · rw [Set.indicator_of_mem hμ]
          exact Finset.prod_congr rfl fun j _ => (Set.indicator_of_mem (hμ j (Set.mem_univ j)) _).symm
        · rw [Set.indicator_of_notMem hμ]
          simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hμ
          rcases hμ with ⟨j, hj⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
      simp_rw [hind]
      rw [volume_pi, lintegral_pi_prod_fin (fun _ : Fin d => (volume : Measure ℝ))
            (fun j => (s j).indicator (fun t => ProbabilityTheory.gaussianPDF 0 vτ t))
            (fun j => (ProbabilityTheory.measurable_gaussianPDF _ _).indicator (hs j))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [lintegral_indicator (hs j), ← withDensity_apply _ (hs j), ← ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv]
    have hsample_wd : ∀ μ : Vec d, gaussianSampleMeasure n d μ 1 =
        (volume : Measure (Fin n → Vec d)).withDensity
          (fun D : Fin n → Vec d => ∏ i : Fin n, ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (D i j)) := by
      intro μ
      unfold gaussianSampleMeasure
      have h1 : gaussianMeasure μ 1 = (volume : Measure (Vec d)).withDensity
          (fun x : Vec d => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (x j)) := by
        rw [gaussianMeasure_one_eq_pi]
        refine Measure.pi_eq fun s hs => ?_
        rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
        have hind : ∀ x : Vec d,
            (Set.univ.pi s).indicator (fun x : Vec d => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (x j)) x =
            ∏ j : Fin d, (s j).indicator (fun t => ProbabilityTheory.gaussianPDF (μ j) 1 t) (x j) := by
          intro x; by_cases hx : x ∈ Set.univ.pi s
          · rw [Set.indicator_of_mem hx]
            exact Finset.prod_congr rfl fun j _ => (Set.indicator_of_mem (hx j (Set.mem_univ j)) _).symm
          · rw [Set.indicator_of_notMem hx]
            simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hx
            rcases hx with ⟨j, hj⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
        simp_rw [hind]
        rw [volume_pi, lintegral_pi_prod_fin (fun _ : Fin d => (volume : Measure ℝ))
              (fun j => (s j).indicator (fun t => ProbabilityTheory.gaussianPDF (μ j) 1 t))
              (fun j => (ProbabilityTheory.measurable_gaussianPDF _ _).indicator (hs j))]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [lintegral_indicator (hs j), ← withDensity_apply _ (hs j), ← ProbabilityTheory.gaussianReal_of_var_ne_zero (μ j) one_ne_zero]
      haveI : ∀ _ : Fin n, IsProbabilityMeasure ((volume : Measure (Vec d)).withDensity
          (fun x : Vec d => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (x j))) := by
        intro _; rw [← h1, gaussianMeasure_one_eq_pi]; infer_instance
      simp_rw [h1]
      refine Measure.pi_eq fun s hs => ?_
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
      have hind : ∀ D : Fin n → Vec d,
          (Set.univ.pi s).indicator (fun D => ∏ i : Fin n, ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (D i j)) D =
          ∏ i : Fin n, (s i).indicator (fun x => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (x j)) (D i) := by
        intro D; by_cases hD : D ∈ Set.univ.pi s
        · rw [Set.indicator_of_mem hD]
          exact Finset.prod_congr rfl fun i _ =>
            (Set.indicator_of_mem (hD i (Set.mem_univ i))
              (fun x : Vec d => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (x j))).symm
        · rw [Set.indicator_of_notMem hD]
          simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hD
          rcases hD with ⟨i, hi⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
      simp_rw [hind]
      rw [volume_pi, lintegral_pi_prod_fin (fun _ : Fin n => (volume : Measure (Vec d)))
            (fun i => (s i).indicator (fun x => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (x j)))
            (fun i => (Finset.measurable_prod (s := Finset.univ)
              (f := fun j (x : Vec d) => ProbabilityTheory.gaussianPDF (μ j) 1 (x j))
              fun j _ => (ProbabilityTheory.measurable_gaussianPDF _ _).comp (measurable_pi_apply j)).indicator (hs i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]
    -- Measurability of p_marg and p_post
    have hmeas_m : ∀ j : Fin d, Measurable (fun D : Fin n → Vec d => m_post D j) := fun j =>
      measurable_const.mul (Finset.measurable_sum (s := Finset.univ) (f := fun i (D : Fin n → Vec d) => D i j)
        fun i _ => (measurable_pi_apply j).comp (measurable_pi_apply i))
    have hmeas_marg : Measurable p_marg :=
      Finset.measurable_prod (s := Finset.univ)
        (f := fun j (D : Fin n → Vec d) => ENNReal.ofReal
          ((Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹) ^ n * Real.sqrt (2 * Real.pi * σsq) *
            Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin n, (D i j) ^ 2) + (1 / (2 * σsq)) * (m_post D j) ^ 2)))
        fun j _ => ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (Finset.measurable_sum (s := Finset.univ) (f := fun i (D : Fin n → Vec d) => (D i j) ^ 2)
            fun i _ => ((measurable_pi_apply j).comp (measurable_pi_apply i)).pow_const 2)).add
            (measurable_const.mul ((hmeas_m j).pow_const 2)))))
    have hmeas_post : Measurable (fun p : (Fin n → Vec d) × Vec d => p_post p.1 p.2) := by
      refine Finset.measurable_prod (s := Finset.univ)
        (f := fun j (p : (Fin n → Vec d) × Vec d) => ProbabilityTheory.gaussianPDF (m_post p.1 j) vσ (p.2 j))
        fun j _ => ENNReal.measurable_ofReal.comp ?_
      have heq : (fun p : (Fin n → Vec d) × Vec d => ProbabilityTheory.gaussianPDFReal (m_post p.1 j) vσ (p.2 j)) =
          (fun p => (Real.sqrt (2 * Real.pi * σsq))⁻¹ * Real.exp (-(p.2 j - m_post p.1 j) ^ 2 / (2 * σsq))) := by
        ext p; simp [ProbabilityTheory.gaussianPDFReal, hvσ_coe]
      rw [heq]
      exact measurable_const.mul (Real.continuous_exp.measurable.comp
        ((((((measurable_pi_apply j).comp measurable_snd).sub ((hmeas_m j).comp measurable_fst)).pow_const 2).neg).div_const _))
    have hpost_int_one : ∀ D : Fin n → Vec d, (∫⁻ μ : Vec d, p_post D μ ∂volume) = 1 := by
      intro D
      have hv : vσ ≠ 0 := NNReal.coe_ne_zero.mp hσ_pos.ne'
      dsimp only [p_post]
      rw [volume_pi, lintegral_pi_prod_fin (fun _ : Fin d => (volume : Measure ℝ))
            (fun j t => ProbabilityTheory.gaussianPDF (m_post D j) vσ t)
            (fun j => ProbabilityTheory.measurable_gaussianPDF _ _)]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
          ← ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv, measure_univ]
    have hmarg_int_one : (∫⁻ D : Fin n → Vec d, p_marg D ∂volume) = 1 := by
      have h1 : (∫⁻ μ : Vec d, ∫⁻ D : Fin n → Vec d, (1 : ℝ≥0∞) ∂(gaussianSampleMeasure n d μ 1) ∂prior) = 1 := by
        have hinner : ∀ μ : Vec d, (∫⁻ D : Fin n → Vec d, (1 : ℝ≥0∞) ∂(gaussianSampleMeasure n d μ 1)) = 1 := by
          intro μ
          haveI : IsProbabilityMeasure (gaussianSampleMeasure n d μ 1) := by
            unfold gaussianSampleMeasure
            haveI : IsProbabilityMeasure (gaussianMeasure μ 1) := by rw [gaussianMeasure_one_eq_pi]; infer_instance
            infer_instance
          rw [lintegral_const, measure_univ, one_mul]
        simp_rw [hinner, lintegral_const, measure_univ, one_mul]
      rw [hprior_wd, lintegral_withDensity_eq_lintegral_mul _
            (Finset.measurable_prod (s := Finset.univ)
              (f := fun j (μ : Vec d) => ProbabilityTheory.gaussianPDF 0 vτ (μ j))
              fun j _ => (ProbabilityTheory.measurable_gaussianPDF _ _).comp (measurable_pi_apply j))
            (by
              have : (fun μ : Vec d => ∫⁻ D : Fin n → Vec d, (1 : ℝ≥0∞) ∂(gaussianSampleMeasure n d μ 1)) = fun _ => 1 := by
                ext μ
                haveI : IsProbabilityMeasure (gaussianSampleMeasure n d μ 1) := by
                  unfold gaussianSampleMeasure
                  haveI : IsProbabilityMeasure (gaussianMeasure μ 1) := by rw [gaussianMeasure_one_eq_pi]; infer_instance
                  infer_instance
                rw [lintegral_const, measure_univ, one_mul]
              rw [this]; exact measurable_const)] at h1
      simp only [Pi.mul_apply] at h1
      have h2 : (∫⁻ μ : Vec d, (∏ j : Fin d, ProbabilityTheory.gaussianPDF 0 vτ (μ j)) *
          ∫⁻ D : Fin n → Vec d, (1 : ℝ≥0∞) ∂(gaussianSampleMeasure n d μ 1) ∂volume) =
          ∫⁻ μ : Vec d, ∫⁻ D : Fin n → Vec d, p_marg D * p_post D μ ∂volume ∂volume := by
        refine lintegral_congr fun μ => ?_
        rw [hsample_wd μ, lintegral_withDensity_eq_lintegral_mul _
              (Finset.measurable_prod (s := Finset.univ)
                (f := fun i (D : Fin n → Vec d) => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (D i j))
                fun i _ => Finset.measurable_prod (s := Finset.univ)
                  (f := fun j (D : Fin n → Vec d) => ProbabilityTheory.gaussianPDF (μ j) 1 (D i j))
                  fun j _ => (ProbabilityTheory.measurable_gaussianPDF _ _).comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))
              measurable_const]
        simp only [Pi.mul_apply, mul_one]
        rw [← lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ => ProbabilityTheory.gaussianPDF_lt_top.ne)]
        exact lintegral_congr fun D => hfactor μ D
      have h1a : (∫⁻ μ : Vec d, ∫⁻ D : Fin n → Vec d, p_marg D * p_post D μ ∂volume ∂volume) = 1 :=
        h2.symm.trans h1
      rw [lintegral_lintegral_swap ((hmeas_marg.comp measurable_snd).mul
            (hmeas_post.comp measurable_swap)).aemeasurable] at h1a
      have h1' : (∫⁻ D : Fin n → Vec d, ∫⁻ μ : Vec d, p_marg D * p_post D μ ∂volume ∂volume) =
          ∫⁻ D : Fin n → Vec d, p_marg D ∂volume := by
        refine lintegral_congr fun D => ?_
        have hm_p : Measurable (fun μ : Vec d => p_post D μ) :=
          Finset.measurable_prod (s := Finset.univ)
            (f := fun j (μ : Vec d) => ProbabilityTheory.gaussianPDF (m_post D j) vσ (μ j))
            fun j _ => (ProbabilityTheory.measurable_gaussianPDF _ _).comp (measurable_pi_apply j)
        rw [lintegral_const_mul _ hm_p, hpost_int_one D, mul_one]
      exact h1'.symm.trans h1a
    -- Finally, upper bound the triple integral using hfactor + Tonelli + hpost_bound + hmarg_int_one!
    have hupper : (∫⁻ μ : Vec d, ∫⁻ D : Fin n → Vec d, ∫⁻ y, k μ y ∂(M D)
          ∂(gaussianSampleMeasure n d μ 1) ∂prior) ≤
        ENNReal.ofReal (Real.exp 1 * (1 + 2 * σsq / α ^ 2) ^ (-((d : ℝ) / 2))) := by
      have hmeas_inner : Measurable (fun p : Vec d × (Fin n → Vec d) => ∫⁻ y, k p.1 y ∂(M p.2)) :=
        hM_meas (fun p y => k p.1 y) (hk_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have hmeas_outer : Measurable (fun μ : Vec d =>
          ∫⁻ D : Fin n → Vec d, ∫⁻ y, k μ y ∂(M D) ∂(gaussianSampleMeasure n d μ 1)) := by
        have hrew_out : (fun μ : Vec d => ∫⁻ D : Fin n → Vec d, ∫⁻ y, k μ y ∂(M D) ∂(gaussianSampleMeasure n d μ 1)) =
            (fun μ : Vec d => ∫⁻ D : Fin n → Vec d,
              (∏ i : Fin n, ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (D i j)) *
                (∫⁻ y, k μ y ∂(M D)) ∂volume) := by
          ext μ
          have hm_in : Measurable (fun D : Fin n → Vec d => ∫⁻ y, k μ y ∂(M D)) := by
            change Measurable ((fun p : Vec d × (Fin n → Vec d) => ∫⁻ y, k p.1 y ∂(M p.2)) ∘ fun D => (μ, D))
            exact hmeas_inner.comp (Measurable.prodMk measurable_const measurable_id)
          rw [hsample_wd μ, lintegral_withDensity_eq_lintegral_mul _
            (Finset.measurable_prod (s := Finset.univ)
              (f := fun i (D : Fin n → Vec d) => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (D i j))
              fun i _ => Finset.measurable_prod (s := Finset.univ)
                (f := fun j (D : Fin n → Vec d) => ProbabilityTheory.gaussianPDF (μ j) 1 (D i j))
                fun j _ => (ProbabilityTheory.measurable_gaussianPDF _ _).comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))
            hm_in]
          rfl
        rw [hrew_out]
        refine Measurable.lintegral_prod_right' (f := fun p : Vec d × (Fin n → Vec d) =>
          (∏ i : Fin n, ∏ j : Fin d, ProbabilityTheory.gaussianPDF (p.1 j) 1 (p.2 i j)) *
            (∫⁻ y, k p.1 y ∂(M p.2))) ?_
        refine (Finset.measurable_prod (s := Finset.univ)
          (f := fun i (p : Vec d × (Fin n → Vec d)) => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (p.1 j) 1 (p.2 i j))
          fun i _ => Finset.measurable_prod (s := Finset.univ)
            (f := fun j (p : Vec d × (Fin n → Vec d)) => ProbabilityTheory.gaussianPDF (p.1 j) 1 (p.2 i j))
            fun j _ => ENNReal.measurable_ofReal.comp (by
              have heq : (fun p : Vec d × (Fin n → Vec d) => ProbabilityTheory.gaussianPDFReal (p.1 j) 1 (p.2 i j)) =
                  (fun p => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.2 i j - p.1 j) ^ 2 / 2)) := by
                ext p; simp [ProbabilityTheory.gaussianPDFReal]
              rw [heq]
              exact measurable_const.mul (Real.continuous_exp.measurable.comp
                (((((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)).sub
                  ((measurable_pi_apply j).comp measurable_fst)).pow_const 2).neg.div_const _)))).mul hmeas_inner
      rw [hprior_wd, lintegral_withDensity_eq_lintegral_mul _
            (Finset.measurable_prod (s := Finset.univ)
              (f := fun j (μ : Vec d) => ProbabilityTheory.gaussianPDF 0 vτ (μ j))
              fun j _ => (ProbabilityTheory.measurable_gaussianPDF _ _).comp (measurable_pi_apply j))
            hmeas_outer]
      simp only [Pi.mul_apply]
      have hrew_joint : (∫⁻ μ : Vec d, (∏ j : Fin d, ProbabilityTheory.gaussianPDF 0 vτ (μ j)) *
            ∫⁻ D : Fin n → Vec d, ∫⁻ y, k μ y ∂(M D) ∂(gaussianSampleMeasure n d μ 1) ∂volume) =
          ∫⁻ D : Fin n → Vec d, p_marg D * (∫⁻ μ : Vec d, p_post D μ * (∫⁻ y, k μ y ∂(M D)) ∂volume) ∂volume := by
        have hstep1 : ∀ μ : Vec d,
            (∏ j : Fin d, ProbabilityTheory.gaussianPDF 0 vτ (μ j)) *
              (∫⁻ D : Fin n → Vec d, ∫⁻ y, k μ y ∂(M D) ∂(gaussianSampleMeasure n d μ 1)) =
            ∫⁻ D : Fin n → Vec d, (p_marg D * p_post D μ) * (∫⁻ y, k μ y ∂(M D)) ∂volume := by
          intro μ
          have hm_in : Measurable (fun D : Fin n → Vec d => ∫⁻ y, k μ y ∂(M D)) := by
            change Measurable ((fun p : Vec d × (Fin n → Vec d) => ∫⁻ y, k p.1 y ∂(M p.2)) ∘ fun D => (μ, D))
            exact hmeas_inner.comp (Measurable.prodMk measurable_const measurable_id)
          rw [hsample_wd μ, lintegral_withDensity_eq_lintegral_mul _
            (Finset.measurable_prod (s := Finset.univ)
              (f := fun i (D : Fin n → Vec d) => ∏ j : Fin d, ProbabilityTheory.gaussianPDF (μ j) 1 (D i j))
              fun i _ => Finset.measurable_prod (s := Finset.univ)
                (f := fun j (D : Fin n → Vec d) => ProbabilityTheory.gaussianPDF (μ j) 1 (D i j))
                fun j _ => (ProbabilityTheory.measurable_gaussianPDF _ _).comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))
            hm_in]
          simp only [Pi.mul_apply]
          rw [← lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ => ProbabilityTheory.gaussianPDF_lt_top.ne)]
          refine lintegral_congr fun D => ?_
          rw [← mul_assoc, hfactor]
        simp_rw [hstep1]
        rw [lintegral_lintegral_swap (((hmeas_marg.comp measurable_snd).mul
              (hmeas_post.comp measurable_swap)).mul hmeas_inner).aemeasurable]
        refine lintegral_congr fun D => ?_
        have hm_pm : Measurable (fun μ : Vec d => p_post D μ * ∫⁻ y, k μ y ∂(M D)) := by
          have hm1 : Measurable (fun μ : Vec d => p_post D μ) :=
            Finset.measurable_prod (s := Finset.univ)
              (f := fun j (μ : Vec d) => ProbabilityTheory.gaussianPDF (m_post D j) vσ (μ j))
              fun j _ => (ProbabilityTheory.measurable_gaussianPDF _ _).comp (measurable_pi_apply j)
          have hm2 : Measurable (fun μ : Vec d => ∫⁻ y, k μ y ∂(M D)) := by
            change Measurable ((fun p : Vec d × (Fin n → Vec d) => ∫⁻ y, k p.1 y ∂(M p.2)) ∘ fun μ => (μ, D))
            exact hmeas_inner.comp (Measurable.prodMk measurable_id measurable_const)
          exact hm1.mul hm2
        calc (∫⁻ μ : Vec d, p_marg D * p_post D μ * ∫⁻ y, k μ y ∂(M D) ∂volume)
            = ∫⁻ μ : Vec d, p_marg D * (p_post D μ * ∫⁻ y, k μ y ∂(M D)) ∂volume :=
              lintegral_congr fun μ => mul_assoc _ _ _
          _ = p_marg D * ∫⁻ μ : Vec d, p_post D μ * ∫⁻ y, k μ y ∂(M D) ∂volume :=
              lintegral_const_mul _ hm_pm
      rw [hrew_joint]
      have hinner_bound : ∀ D : Fin n → Vec d,
          (∫⁻ μ : Vec d, p_post D μ * (∫⁻ y, k μ y ∂(M D)) ∂volume) ≤
          ENNReal.ofReal (Real.exp 1 * (1 + 2 * σsq / α ^ 2) ^ (-((d : ℝ) / 2))) := by
        intro D
        haveI := hM_prob D
        have hswap : (∫⁻ μ : Vec d, p_post D μ * (∫⁻ y, k μ y ∂(M D)) ∂volume) =
            ∫⁻ y, (∫⁻ μ : Vec d, p_post D μ * k μ y ∂volume) ∂(M D) := by
          have h1 : ∀ μ : Vec d, p_post D μ * (∫⁻ y, k μ y ∂(M D)) = ∫⁻ y, p_post D μ * k μ y ∂(M D) := fun μ =>
            (lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)).symm
          simp_rw [h1]
          exact lintegral_lintegral_swap (((hmeas_post.comp (measurable_const.prodMk measurable_fst))).mul hk_meas).aemeasurable
        rw [hswap]
        calc ∫⁻ y, (∫⁻ μ : Vec d, p_post D μ * k μ y ∂volume) ∂(M D)
            ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp 1 * (1 + 2 * σsq / α ^ 2) ^ (-((d : ℝ) / 2))) ∂(M D) :=
              lintegral_mono (hpost_bound D)
          _ = ENNReal.ofReal (Real.exp 1 * (1 + 2 * σsq / α ^ 2) ^ (-((d : ℝ) / 2))) := by
              rw [lintegral_const, measure_univ, mul_one]
      calc ∫⁻ D : Fin n → Vec d, p_marg D * (∫⁻ μ : Vec d, p_post D μ * (∫⁻ y, k μ y ∂(M D)) ∂volume) ∂volume
          ≤ ∫⁻ D : Fin n → Vec d, p_marg D *
              ENNReal.ofReal (Real.exp 1 * (1 + 2 * σsq / α ^ 2) ^ (-((d : ℝ) / 2))) ∂volume :=
            lintegral_mono fun D => mul_le_mul' le_rfl (hinner_bound D)
        _ = (∫⁻ D : Fin n → Vec d, p_marg D ∂volume) *
              ENNReal.ofReal (Real.exp 1 * (1 + 2 * σsq / α ^ 2) ^ (-((d : ℝ) / 2))) :=
            lintegral_mul_const _ hmeas_marg
        _ = ENNReal.ofReal (Real.exp 1 * (1 + 2 * σsq / α ^ 2) ^ (-((d : ℝ) / 2))) := by
            rw [hmarg_int_one, one_mul]
    have hcomb := le_trans hlow hupper
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  -- Let τ → ∞: τ² / (n τ² + 1) → 1 / n
  have hlim : (2 / 3 : ℝ) ≤ Real.exp 1 * (1 + 2 / ((n : ℝ) * α ^ 2)) ^ (-((d : ℝ) / 2)) := by
    have htend_σ : Filter.Tendsto (fun τ : ℝ => τ ^ 2 / ((n : ℝ) * τ ^ 2 + 1)) Filter.atTop (nhds (1 / (n : ℝ))) := by
      have hinv : Filter.Tendsto (fun τ : ℝ => (τ ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hden : Filter.Tendsto (fun τ : ℝ => (n : ℝ) + (τ ^ 2)⁻¹) Filter.atTop (nhds ((n : ℝ) + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hden
      have h1 : Filter.Tendsto (fun τ : ℝ => 1 / ((n : ℝ) + (τ ^ 2)⁻¹)) Filter.atTop (nhds (1 / (n : ℝ))) :=
        tendsto_const_nhds.div hden hn_pos.ne'
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ
      have hτ2 : τ ^ 2 ≠ 0 := (sq_pos_of_pos hτ).ne'
      field_simp [hτ2]
    have htend_rhs : Filter.Tendsto
        (fun τ : ℝ => Real.exp 1 * (1 + 2 * (τ ^ 2 / ((n : ℝ) * τ ^ 2 + 1)) / α ^ 2) ^ (-((d : ℝ) / 2)))
        Filter.atTop (nhds (Real.exp 1 * (1 + 2 / ((n : ℝ) * α ^ 2)) ^ (-((d : ℝ) / 2)))) := by
      have hbase : Filter.Tendsto (fun τ : ℝ => 1 + 2 * (τ ^ 2 / ((n : ℝ) * τ ^ 2 + 1)) / α ^ 2)
          Filter.atTop (nhds (1 + 2 / ((n : ℝ) * α ^ 2))) := by
        have h : Filter.Tendsto (fun τ : ℝ => (1 : ℝ) + (2 : ℝ) * (τ ^ 2 / ((n : ℝ) * τ ^ 2 + 1)) / α ^ 2)
            Filter.atTop (nhds ((1 : ℝ) + (2 : ℝ) * (1 / (n : ℝ)) / α ^ 2)) :=
          tendsto_const_nhds.add ((tendsto_const_nhds.mul htend_σ).div_const (α ^ 2))
        convert h using 2; field_simp [hn_pos.ne', hα.ne']
      exact tendsto_const_nhds.mul (hbase.rpow_const (Or.inl (show (0 : ℝ) < 1 + 2 / ((n : ℝ) * α ^ 2) by positivity).ne'))
    exact ge_of_tendsto htend_rhs (Filter.eventually_atTop.mpr ⟨1, fun τ hτ => htau τ (by linarith)⟩)
  exact bayes_sampling_algebra hd hα hn hlim

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
