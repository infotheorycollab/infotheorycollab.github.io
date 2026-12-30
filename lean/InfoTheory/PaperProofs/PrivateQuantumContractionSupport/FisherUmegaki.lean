import InfoTheory.PaperProofs.PrivateQuantumContractionSupport.FidelityContraction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Theorem 2: Symmetric Monotone Fisher Metrics and Umegaki Relative Entropy

Formalizes Section IV (Theorem 2) of the manuscript:
1. Elementary second-order fidelity expansion `1 - F(P, P + t X)^2 = (t^2 / 4) G_A(P, X) + O(|t|^3)`
   and SLD metric contraction `fisher_GA_contraction`.
2. Petz reverse channel `petzReverseChannel` preserving projective diameter, duality pairing,
   and RLD metric contraction `fisher_GH_contraction`.
3. Harmonic-arithmetic interpolation `1 / c_s = λ A + (1 - λ) H`, contraction for every extremal
   kernel `fisher_cs_contraction`, and integration to all symmetric monotone metrics
   `fisher_integral_contraction` (eq. (2)).
4. BKM metric as an integral of `c_s` (`metricG_BKM_eq_integral`), scalar resolvent differentiation
   of `Re Tr(P log P)`, exact integral representation of `umegakiRelEnt`, and Umegaki contraction
   `umegaki_contraction_projDiameter` and `umegaki_contraction_purePrivate` (eq. (3)).
5. Sharpness of `b = tanh^2(Δ/4)` and `a^2 = tanh^2(ε/2)` for all metrics and Umegaki relative entropy.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Filter Topology MeasureTheory
open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

namespace InfoTheory.PaperProofs.PrivateQuantumContraction

noncomputable section

/-! ### 1. Second-Order Fidelity Expansion and SLD Contraction (`G_A`) -/

/-- Frobenius norm squared `∑_{i,j} ‖A i j‖^2` of a complex matrix. -/
def frobNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (A i j)

lemma frobNormSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma frobNormSq_eq_trace_mul_herm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    frobNormSq A = (A * A).trace.re := by
  unfold frobNormSq
  rw [show A * A = Aᴴ * A by rw [hA.eq]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

lemma abs_trace_mul_le_frob {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    |(A * B).trace.re| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hre : (A * B).trace.re = ∑ i : Fin d, ∑ j : Fin d, (A i j * B j i).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  rw [hre]
  calc |∑ i : Fin d, ∑ j : Fin d, (A i j * B j i).re|
      ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B j i‖ := by
        calc |∑ i : Fin d, ∑ j : Fin d, (A i j * B j i).re|
            ≤ ∑ i : Fin d, |∑ j : Fin d, (A i j * B j i).re| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d, ∑ j : Fin d, |(A i j * B j i).re| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B j i‖ := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              calc |(A i j * B j i).re| ≤ ‖A i j * B j i‖ := Complex.abs_re_le_norm _
                _ = ‖A i j‖ * ‖B j i‖ := norm_mul _ _
    _ ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
        rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
        apply Real.le_sqrt_of_sq_le
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
          (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
        have hL : ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ =
            ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B j i‖ := Fintype.sum_prod_type _
        have hR1 : ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2 = frobNormSq A := by
          rw [Fintype.sum_prod_type]; unfold frobNormSq
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            (Complex.normSq_eq_norm_sq _).symm
        have hR2 : ∑ p : Fin d × Fin d, ‖B p.2 p.1‖ ^ 2 = frobNormSq B := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]; unfold frobNormSq
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            (Complex.normSq_eq_norm_sq _).symm
        rwa [hL, hR1, hR2] at hcs

lemma abs_trace_le_sqrt_d_frob {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    |A.trace.re| ≤ Real.sqrt d * Real.sqrt (frobNormSq A) := by
  have h1 : |A.trace.re| ≤ ∑ i : Fin d, ‖A i i‖ := by
    rw [Matrix.trace, Complex.re_sum]
    calc |∑ i : Fin d, (A i i).re| ≤ ∑ i : Fin d, |(A i i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ‖A i i‖ := Finset.sum_le_sum fun i _ => Complex.abs_re_le_norm _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun i => ‖A i i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  have hdiag_le : ∑ i : Fin d, ‖A i i‖ ^ 2 ≤ frobNormSq A := by
    unfold frobNormSq
    refine Finset.sum_le_sum fun i _ => ?_
    have hmem : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
    have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (A i j)) hmem
    rwa [Complex.normSq_eq_norm_sq] at hle
  have hsq : (∑ i : Fin d, ‖A i i‖) ^ 2 ≤ (d : ℝ) * frobNormSq A :=
    le_trans hcs (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg d))
  calc |A.trace.re| ≤ ∑ i : Fin d, ‖A i i‖ := h1
    _ ≤ Real.sqrt ((d : ℝ) * frobNormSq A) :=
        Real.le_sqrt_of_sq_le hsq
    _ = Real.sqrt d * Real.sqrt (frobNormSq A) := Real.sqrt_mul (Nat.cast_nonneg d) _

/-- Elementary perturbation lemma: if `P > 0` is Hermitian and `A` is Hermitian, then for sufficiently
    small `|t|`, `P + t • A` is positive definite, and in fact `P + t • A ≥ (p_min / 2) • 1`. -/
lemma posDef_perturbation_bound {d : ℕ} {P A : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hA : A.IsHermitian) :
    ∃ (c δ : ℝ), 0 < c ∧ 0 < δ ∧
      ∀ t : ℝ, |t| ≤ δ → (P + (t : ℂ) • A - (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ => ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨by ext i; exact Fin.elim0 i, fun x => by simp [dotProduct]⟩
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    have hPh := hP.isHermitian
    let evs := Finset.univ.image hPh.eigenvalues
    let pmin := evs.min' (Finset.univ_nonempty.image _)
    obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (Finset.min'_mem evs (Finset.univ_nonempty.image _))
    have hpmin : 0 < pmin := by dsimp [pmin]; rw [← hi0]; exact hP.eigenvalues_pos i0
    let M := Real.sqrt (frobNormSq A) + 1
    have hM : 0 < M := by positivity
    refine ⟨pmin / 2, pmin / (2 * M), by linarith, div_pos hpmin (by linarith), fun t ht => ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change (P + (t : ℂ) • A - ((pmin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hPh.eq, hA.eq]
      simp [Complex.star_def]
    · -- vᴴ (P - (pmin/2) I) v ≥ (pmin/2) ‖v‖^2, and |t| |vᴴ A v| ≤ |t| √(frobNormSq A) ‖v‖^2
      have hP_lb : (pmin : ℝ) * vecNormSq v ≤ (star v ⬝ᵥ P.mulVec v).re := by
        have hPmin : (P - (pmin : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
          rw [hermitian_spectral_eq hPh]
          have hdiag_p : Matrix.diagonal (fun _ : Fin d => (pmin : ℂ)) = (pmin : ℂ) • 1 := by
            ext i j; by_cases h : i = j <;> simp [h]
          have h1 : (pmin : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
              (hPh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
              Matrix.diagonal (fun _ => (pmin : ℂ)) *
              (hPh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
            rw [hdiag_p, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              hermitian_eigenvector_unitary_right hPh]
          rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
          have hD : (Matrix.diagonal (fun i => (hPh.eigenvalues i : ℂ)) -
              Matrix.diagonal (fun _ => (pmin : ℂ))).PosSemidef := by
            have heq : Matrix.diagonal (fun i => (hPh.eigenvalues i : ℂ)) -
                Matrix.diagonal (fun _ => (pmin : ℂ)) =
                Matrix.diagonal (fun i => ((hPh.eigenvalues i - pmin : ℝ) : ℂ)) := by
              ext i j; by_cases hij : i = j <;> simp [hij]
            rw [heq]
            exact diagonal_real_posSemidef _ fun i =>
              sub_nonneg.mpr (Finset.min'_le evs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          exact hD.mul_mul_conjTranspose_same _
        have hnn := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPmin).2 v)).1
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, show star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) from vecInner_self v] at hnn
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re, zero_mul, sub_zero] at hnn
        linarith
      have hA_ub : |(star v ⬝ᵥ A.mulVec v).re| ≤ Real.sqrt (frobNormSq A) * vecNormSq v := by
        have htr : star v ⬝ᵥ A.mulVec v = (A * vecOuter v v).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter, Matrix.of_apply,
            dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [htr]
        have hle := abs_trace_mul_le_frob A (vecOuter v v) hA
        have hfrob_v : frobNormSq (vecOuter v v) = (vecNormSq v) ^ 2 := by
          unfold frobNormSq vecOuter vecNormSq
          simp only [Matrix.of_apply, map_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq, norm_star]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [hfrob_v, Real.sqrt_sq (show 0 ≤ vecNormSq v from Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hle
        exact hle
      have hre_nn : 0 ≤ (star v ⬝ᵥ (P + (t : ℂ) • A - ((pmin / 2 : ℝ) : ℂ) • 1).mulVec v).re := by
        rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, show star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) from vecInner_self v]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hvn : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have htM : |t| * Real.sqrt (frobNormSq A) ≤ pmin / 2 := by
          have h1 : |t| * M ≤ pmin / 2 := by
            have := (le_div_iff₀ (mul_pos two_pos hM)).mp ht
            linarith
          nlinarith [abs_nonneg t]
        have htab : |t * (star v ⬝ᵥ A.mulVec v).re| ≤ (pmin / 2) * vecNormSq v := by
          rw [abs_mul]
          calc |t| * |(star v ⬝ᵥ A.mulVec v).re|
              ≤ |t| * (Real.sqrt (frobNormSq A) * vecNormSq v) :=
                mul_le_mul_of_nonneg_left hA_ub (abs_nonneg t)
            _ = (|t| * Real.sqrt (frobNormSq A)) * vecNormSq v := by ring
            _ ≤ (pmin / 2) * vecNormSq v := mul_le_mul_of_nonneg_right htM hvn
        linarith [(abs_le.mp htab).1]
      have him0 : (star v ⬝ᵥ (P + (t : ℂ) • A - ((pmin / 2 : ℝ) : ℂ) • 1).mulVec v).im = 0 := by
        have hH : (P + (t : ℂ) • A - ((pmin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
          change (P + (t : ℂ) • A - ((pmin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = _
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hPh.eq, hA.eq]
          simp [Complex.star_def]
        have hconj : star (star v ⬝ᵥ (P + (t : ℂ) • A - ((pmin / 2 : ℝ) : ℂ) • 1).mulVec v) =
            star v ⬝ᵥ (P + (t : ℂ) • A - ((pmin / 2 : ℝ) : ℂ) • 1).mulVec v := by
          let M := P + (t : ℂ) • A - ((pmin / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
          change star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hMji : star (M j i) = M i j := by
            have := congrFun (congrFun hH i) j
            simpa [M, Matrix.conjTranspose_apply] using this
          rw [hMji]; ring
        exact Complex.conj_eq_iff_im.mp hconj
      exact Complex.le_def.mpr ⟨hre_nn, him0.symm⟩

set_option maxHeartbeats 600000 in
/-- **Second-order fidelity expansion (Section IV):**
    For a positive definite density matrix `P` and traceless Hermitian `X`,
    `(1 - F(P, P + t X)^2) / t^2 → (1 / 4) G_A(P, X)` as `t → 0`. -/
theorem fidelity_second_order_expansion {d : ℕ} (P : DensityMatrix d) (hP : P.mat.PosDef)
    (X : Matrix (Fin d) (Fin d) ℂ) (hXh : X.IsHermitian) (hXtr : X.trace = 0) :
    ∃ (δ₀ : ℝ) (C : ℝ), 0 < δ₀ ∧ 0 ≤ C ∧
      ∀ (t : ℝ), |t| ≤ δ₀ →
        ∃ (Pt : DensityMatrix d), Pt.mat = P.mat + (t : ℂ) • X ∧
          |1 - (rootFidelity P Pt) ^ 2 - (t ^ 2 / 4) * metricG_A P.mat X| ≤ C * |t| ^ 3 := by
  have hPh := hP.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hPh.eigenvectorUnitary
  have hUL := hermitian_eigenvector_unitary_left hPh
  have hUR := hermitian_eigenvector_unitary_right hPh
  let p : Fin d → ℝ := hPh.eigenvalues
  have hp_pos : ∀ i, 0 < p i := hP.eigenvalues_pos
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (p i : ℂ))
  let sqrtD : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ))
  let Xt : Matrix (Fin d) (Fin d) ℂ := Uᴴ * X * U
  have hXt_h : Xt.IsHermitian := by
    change (Uᴴ * X * U)ᴴ = Uᴴ * X * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hXh.eq, Matrix.mul_assoc]
  have hXt_tr : Xt.trace = 0 := by
    dsimp [Xt]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUR, Matrix.one_mul, hXtr]
  -- Explicit first- and second-order expansion matrices U1 and W1
  let U1 : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j => (((Real.sqrt (p i * p j) / (p i + p j)) : ℝ) : ℂ) * Xt i j
  let W1 : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j => -((((p i + p j)⁻¹ : ℝ) : ℂ) * (U1 * U1) i j)
  have hU1_h : U1.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, U1, Matrix.of_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    have hXji : (starRingEnd ℂ) (Xt j i) = Xt i j := by
      have := congrFun (congrFun hXt_h i) j
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
    rw [hXji, mul_comm (p j), add_comm (p j), mul_comm]
  have hW1_h : W1.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, W1, Matrix.of_apply, map_neg, map_mul, Complex.star_def,
      Complex.conj_ofReal]
    have hU2_h : (U1 * U1).IsHermitian := by
      change (U1 * U1)ᴴ = U1 * U1; rw [Matrix.conjTranspose_mul, hU1_h.eq]
    have hU2ji : (starRingEnd ℂ) ((U1 * U1) j i) = (U1 * U1) i j := by
      have := congrFun (congrFun hU2_h i) j
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
    rw [hU2ji, add_comm (p j)]
  have hDU1 : D * U1 + U1 * D = sqrtD * Xt * sqrtD := by
    ext i j
    simp only [Matrix.add_apply, D, sqrtD, Matrix.diagonal_mul, Matrix.mul_diagonal, U1,
      Matrix.of_apply]
    have hsum_ne : p i + p j ≠ 0 := (add_pos (hp_pos i) (hp_pos j)).ne'
    have hsq : Real.sqrt (p i * p j) = Real.sqrt (p i) * Real.sqrt (p j) :=
      Real.sqrt_mul (hp_pos i).le _
    calc (p i : ℂ) * (((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * Xt i j) +
          (((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * Xt i j) * (p j : ℂ)
        = ((((p i + p j) * (Real.sqrt (p i * p j) / (p i + p j)) : ℝ) : ℂ)) * Xt i j := by
          push_cast; ring
      _ = (Real.sqrt (p i) : ℂ) * Xt i j * (Real.sqrt (p j) : ℂ) := by
          rw [mul_div_cancel₀ _ hsum_ne, hsq]; push_cast; ring
  have hDW1 : D * W1 + W1 * D = -(U1 * U1) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, D, Matrix.diagonal_mul, Matrix.mul_diagonal, W1,
      Matrix.of_apply]
    have hsum_ne : p i + p j ≠ 0 := (add_pos (hp_pos i) (hp_pos j)).ne'
    calc (p i : ℂ) * -((((p i + p j)⁻¹ : ℝ) : ℂ) * (U1 * U1) i j) +
          -((((p i + p j)⁻¹ : ℝ) : ℂ) * (U1 * U1) i j) * (p j : ℂ)
        = -((((p i + p j) * (p i + p j)⁻¹ : ℝ) : ℂ) * (U1 * U1) i j) := by push_cast; ring
      _ = -((U1 * U1) i j) := by rw [mul_inv_cancel₀ hsum_ne, Complex.ofReal_one, one_mul]
  have hU1_tr : U1.trace = 0 := by
    rw [Matrix.trace]
    have hterm : ∀ i : Fin d, U1 i i = ((1 / 2 : ℝ) : ℂ) * Xt i i := by
      intro i
      simp only [U1, Matrix.of_apply]
      congr 1; congr 1
      rw [← sq, Real.sqrt_sq (hp_pos i).le]
      field_simp [(hp_pos i).ne']; ring
    simp_rw [Matrix.diag, hterm, ← Finset.mul_sum]
    change ((1 / 2 : ℝ) : ℂ) * Xt.trace = 0
    rw [hXt_tr, mul_zero]
  have hW1_tr : W1.trace.re = -(1 / 8) * metricG_A P.mat X := by
    have hU1_sq_diag : ∀ i : Fin d, ((U1 * U1) i i).re =
        ∑ j : Fin d, (p i * p j / (p i + p j) ^ 2) * Complex.normSq (Xt i j) := by
      intro i
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hXji : Xt j i = (starRingEnd ℂ) (Xt i j) := by
        have := congrFun (congrFun hXt_h j) i
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
      simp only [U1, Matrix.of_apply, hXji, mul_comm (p j), add_comm (p j)]
      have hmul : (((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * Xt i j) *
          (((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * (starRingEnd ℂ) (Xt i j)) =
          (((p i * p j / (p i + p j) ^ 2) * Complex.normSq (Xt i j) : ℝ) : ℂ) := by
        have hsq : (Real.sqrt (p i * p j) / (p i + p j)) * (Real.sqrt (p i * p j) / (p i + p j)) =
            p i * p j / (p i + p j) ^ 2 := by
          rw [← sq, div_pow, Real.sq_sqrt (mul_pos (hp_pos i) (hp_pos j)).le]
        calc (((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * Xt i j) *
              (((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) * (starRingEnd ℂ) (Xt i j))
            = (((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ) *
               ((Real.sqrt (p i * p j) / (p i + p j) : ℝ) : ℂ)) *
              (Xt i j * (starRingEnd ℂ) (Xt i j)) := by ring
          _ = (((p i * p j / (p i + p j) ^ 2 : ℝ) : ℂ)) * ((Complex.normSq (Xt i j) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, hsq, Complex.mul_conj]
          _ = _ := by rw [← Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_re]
    have htr1 : W1.trace.re = -∑ i : Fin d, ∑ j : Fin d, (p j / (2 * (p i + p j) ^ 2)) * Complex.normSq (Xt i j) := by
      rw [Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag, W1, Matrix.of_apply, Complex.neg_re, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hU1_sq_diag i,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [(hp_pos i).ne', (add_pos (hp_pos i) (hp_pos j)).ne']
      ring
    -- Symmetrize i ↔ j using |Xt i j|^2 = |Xt j i|^2
    have hnorm_sym : ∀ i j : Fin d, Complex.normSq (Xt j i) = Complex.normSq (Xt i j) := by
      intro i j
      have hXji : Xt j i = (starRingEnd ℂ) (Xt i j) := by
        have := congrFun (congrFun hXt_h j) i
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
      rw [hXji, Complex.normSq_conj]
    have hsym : ∑ i : Fin d, ∑ j : Fin d, (p j / (2 * (p i + p j) ^ 2)) * Complex.normSq (Xt i j) =
        ∑ i : Fin d, ∑ j : Fin d, (p i / (2 * (p i + p j) ^ 2)) * Complex.normSq (Xt i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hnorm_sym i j, add_comm (p j)]
    have hGA_eq : metricG_A P.mat X =
        ∑ i : Fin d, ∑ j : Fin d, (2 / (p i + p j)) * Complex.normSq (Xt i j) := by
      unfold metricG_A metricForm arithMean
      rw [dif_pos hPh]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [p]; rw [inv_div]
    have havg : 2 * ∑ i : Fin d, ∑ j : Fin d, (p j / (2 * (p i + p j) ^ 2)) * Complex.normSq (Xt i j) =
        (1 / 4) * metricG_A P.mat X := by
      rw [two_mul]
      conv_lhs => arg 2; rw [hsym]
      rw [← Finset.sum_add_distrib, hGA_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [(add_pos (hp_pos i) (hp_pos j)).ne']
      ring
    linarith
  -- Perturbation bounds for P + t X and A(t) = D + t U1 + t^2 W1
  obtain ⟨cP, δP, hcP, hδP, hP_pert⟩ := posDef_perturbation_bound hP hXh
  have hD_pd : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; exact Complex.zero_lt_real.mpr (hp_pos i)
  obtain ⟨cD1, δD1, hcD1, hδD1, hD1_pert⟩ := posDef_perturbation_bound hD_pd hU1_h
  have hD_cD1_pd : ((cD1 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hcD1)
  obtain ⟨cD2, δD2, hcD2, hδD2, hD2_pert⟩ := posDef_perturbation_bound hD_cD1_pd hW1_h
  let δ₀ := min (min δP δD1) (min (Real.sqrt δD2) 1)
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (lt_min hδP hδD1) (lt_min (Real.sqrt_pos.mpr hδD2) zero_lt_one)
  -- Uniform bound on remainder R(t) = U1 W1 + W1 U1 + t W1^2 for |t| ≤ 1
  let B_R := Real.sqrt (frobNormSq (U1 * W1 + W1 * U1)) + Real.sqrt (frobNormSq (W1 * W1))
  let C_tr := Real.sqrt d * (B_R / cD2)
  let G := metricG_A P.mat X
  have hG_nn : 0 ≤ G := by
    unfold G metricG_A metricForm arithMean; rw [dif_pos hPh]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (inv_nonneg.mpr (div_pos (add_pos (hp_pos i) (hp_pos j)) two_pos).le)
        (Complex.normSq_nonneg _)
  let C := 2 * C_tr + C_tr ^ 2 * δ₀ ^ 3 + (C_tr * G) / 4 + G ^ 2 / 64 * δ₀
  refine ⟨δ₀, C, hδ₀_pos, by positivity, fun t ht => ?_⟩
  have htP : |t| ≤ δP := le_trans ht (le_trans (min_le_left _ _) (min_le_left _ _))
  have htD1 : |t| ≤ δD1 := le_trans ht (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht1 : |t| ≤ 1 := le_trans ht (le_trans (min_le_right _ _) (min_le_right _ _))
  have ht2_le : |t ^ 2| ≤ δD2 := by
    rw [abs_pow]
    have h1 : |t| ≤ Real.sqrt δD2 := le_trans ht (le_trans (min_le_right _ _) (min_le_left _ _))
    calc |t| ^ 2 ≤ (Real.sqrt δD2) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) h1 2
      _ = δD2 := Real.sq_sqrt hδD2.le
  have hPt_psd : (P.mat + (t : ℂ) • X).PosSemidef := by
    have h1 := hP_pert t htP
    have h2 : P.mat + (t : ℂ) • X = (P.mat + (t : ℂ) • X - (cP : ℂ) • 1) + (cP : ℂ) • 1 := by abel
    rw [h2]
    exact h1.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hcP.le))
  let Pt : DensityMatrix d :=
    { mat := P.mat + (t : ℂ) • X
      posSemidef := hPt_psd
      trace_one := by rw [Matrix.trace_add, Matrix.trace_smul, P.trace_one, hXtr, smul_zero, add_zero] }
  refine ⟨Pt, rfl, ?_⟩
  -- Let A(t) = D + t U1 + t^2 W1 and M(t) = D^2 + t sqrtD Xt sqrtD
  let At : Matrix (Fin d) (Fin d) ℂ := D + (t : ℂ) • U1 + ((t ^ 2 : ℝ) : ℂ) • W1
  let Mt : Matrix (Fin d) (Fin d) ℂ := D * D + (t : ℂ) • (sqrtD * Xt * sqrtD)
  let Rt : Matrix (Fin d) (Fin d) ℂ := U1 * W1 + W1 * U1 + (t : ℂ) • (W1 * W1)
  have hAt_ge : (At - (cD2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
    have h1 := hD1_pert t htD1
    have h2 := hD2_pert (t ^ 2) ht2_le
    have heq : At - (cD2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (D + (t : ℂ) • U1 - (cD1 : ℂ) • 1) + ((cD1 : ℂ) • 1 + ((t ^ 2 : ℝ) : ℂ) • W1 - (cD2 : ℂ) • 1) := by
      dsimp [At]; abel
    rw [heq]; exact h1.add h2
  have hAt_sq : At * At = Mt + ((t ^ 3 : ℝ) : ℂ) • Rt := by
    dsimp [At, Mt, Rt]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    have ht2 : (t : ℂ) * (t : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have ht3 : (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) = ((t ^ 3 : ℝ) : ℂ) := by push_cast; ring
    have ht3' : ((t ^ 2 : ℝ) : ℂ) * (t : ℂ) = ((t ^ 3 : ℝ) : ℂ) := by push_cast; ring
    have ht4 : ((t ^ 2 : ℝ) : ℂ) * ((t ^ 2 : ℝ) : ℂ) = ((t ^ 3 : ℝ) : ℂ) * (t : ℂ) := by push_cast; ring
    have hDU : (t : ℂ) • (D * U1) + (t : ℂ) • (U1 * D) = (t : ℂ) • (sqrtD * Xt * sqrtD) := by
      rw [← smul_add, hDU1]
    have hDW : ((t ^ 2 : ℝ) : ℂ) • (D * W1) + ((t ^ 2 : ℝ) : ℂ) • (W1 * D) + ((t ^ 2 : ℝ) : ℂ) • (U1 * U1) = 0 := by
      rw [← smul_add, ← smul_add, hDW1, neg_add_cancel, smul_zero]
    ext r c
    have hDU_rc := congrFun (congrFun hDU r) c
    have hDW_rc := congrFun (congrFun hDW r) c
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Complex.real_smul, smul_eq_mul] at hDU_rc hDW_rc ⊢
    push_cast at hDU_rc hDW_rc ⊢
    linear_combination hDU_rc + hDW_rc
  -- Relate Mt to √P * Pt * √P via U
  have hMt_conj : U * Mt * Uᴴ = CFC.sqrt P.mat * Pt.mat * CFC.sqrt P.mat := by
    have hsqrtP : CFC.sqrt P.mat = U * sqrtD * Uᴴ := by
      convert cfc_sqrt_spectral hP.posSemidef
    have hP_eq : P.mat = U * D * Uᴴ := hermitian_spectral_eq hPh
    have hX_eq : X = U * Xt * Uᴴ := by
      dsimp [Xt]; calc X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hUR, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * X * U) * Uᴴ := by simp [Matrix.mul_assoc]
    have hsqrtD_sq : sqrtD * sqrtD = D := by
      dsimp [sqrtD, D]; rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_pos i).le]
      · simp [hij]
    have htX_eq : (t : ℂ) • (U * Xt * Uᴴ) = U * ((t : ℂ) • Xt) * Uᴴ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsqrtP, show Pt.mat = P.mat + (t : ℂ) • X from rfl, hP_eq, hX_eq, htX_eq,
      ← Matrix.add_mul, ← Matrix.mul_add, unitary_conj_mul hUL, unitary_conj_mul hUL]
    congr 2
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h1 : sqrtD * D * sqrtD = D * D := by
      calc sqrtD * D * sqrtD = sqrtD * (sqrtD * sqrtD) * sqrtD := by rw [hsqrtD_sq]
        _ = (sqrtD * sqrtD) * (sqrtD * sqrtD) := by simp [Matrix.mul_assoc]
        _ = D * D := by rw [hsqrtD_sq]
    rw [h1]
  have hMt_psd : Mt.PosSemidef := by
    have h1 : (CFC.sqrt P.mat * Pt.mat * CFC.sqrt P.mat).PosSemidef := by
      have hsh : (CFC.sqrt P.mat).IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P.mat)).isHermitian
      rw [show CFC.sqrt P.mat * Pt.mat * CFC.sqrt P.mat = CFC.sqrt P.mat * Pt.mat * (CFC.sqrt P.mat)ᴴ by rw [hsh.eq]]
      exact Pt.posSemidef.mul_mul_conjTranspose_same _
    have h2 := h1.conjTranspose_mul_mul_same U
    have heq : Uᴴ * (CFC.sqrt P.mat * Pt.mat * CFC.sqrt P.mat) * U = Mt := by
      rw [← hMt_conj]; calc Uᴴ * (U * Mt * Uᴴ) * U = (Uᴴ * U) * Mt * (Uᴴ * U) := by simp [Matrix.mul_assoc]
        _ = Mt := by rw [hUL, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h2
  let St : Matrix (Fin d) (Fin d) ℂ := CFC.sqrt Mt
  have hSt_psd : St.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Mt)
  have hSt_sq : St * St = Mt := CFC.sqrt_mul_sqrt_self Mt hMt_psd.nonneg
  have hF_eq : rootFidelity P Pt = St.trace.re := by
    rw [rootFidelity_eq_trace_sqrt_sandwich P Pt, ← hMt_conj]
    have hsqrt_conj : CFC.sqrt (U * Mt * Uᴴ) = U * St * Uᴴ := by
      refine (CFC.sqrt_eq_iff _ _ (hMt_psd.mul_mul_conjTranspose_same U).nonneg
        (hSt_psd.mul_mul_conjTranspose_same U).nonneg).mpr ?_
      rw [unitary_conj_mul hUL, hSt_sq]
    rw [hsqrt_conj, unitary_conj_trace hUL]
  -- Sylvester / Frobenius estimate on Δt = St - At
  let Δt : Matrix (Fin d) (Fin d) ℂ := St - At
  have hAt_h : At.IsHermitian := by
    have h1 : (At - (cD2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := hAt_ge.isHermitian
    have h2 : ((cD2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian :=
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hcD2.le)).isHermitian
    have h3 : At = (At - (cD2 : ℂ) • 1) + (cD2 : ℂ) • 1 := by abel
    rw [h3]; exact h1.add h2
  have hΔt_h : Δt.IsHermitian := by
    change (St - At)ᴴ = St - At; rw [Matrix.conjTranspose_sub, hSt_psd.isHermitian.eq, hAt_h.eq]
  have hsylv : St * Δt + Δt * At = -(((t ^ 3 : ℝ) : ℂ) • Rt) := by
    dsimp [Δt]; rw [Matrix.mul_sub, Matrix.sub_mul, hSt_sq, hAt_sq]; abel
  have hLHS_ge : cD2 * frobNormSq Δt ≤ (Δt * (St * Δt + Δt * At)).trace.re := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have h1 : 0 ≤ (Δt * (St * Δt)).trace.re := by
      have hpsd : (Δt * St * Δt).PosSemidef := by
        rw [show Δt * St * Δt = Δt * St * Δtᴴ by rw [hΔt_h.eq]]
        exact hSt_psd.mul_mul_conjTranspose_same Δt
      rw [← Matrix.mul_assoc, hpsd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hpsd.eigenvalues_nonneg i
    have h2 : cD2 * frobNormSq Δt ≤ (Δt * (Δt * At)).trace.re := by
      have hpsd : (Δt * (At - (cD2 : ℂ) • 1) * Δt).PosSemidef := by
        rw [show Δt * (At - (cD2 : ℂ) • 1) * Δt = Δt * (At - (cD2 : ℂ) • 1) * Δtᴴ by rw [hΔt_h.eq]]
        exact hAt_ge.mul_mul_conjTranspose_same Δt
      have hnn : 0 ≤ (Δt * (At - (cD2 : ℂ) • 1) * Δt).trace.re := by
        rw [hpsd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => by simpa using hpsd.eigenvalues_nonneg i
      have htr : (Δt * (At - (cD2 : ℂ) • 1) * Δt).trace = (Δt * (Δt * At)).trace - (cD2 : ℂ) * (Δt * Δt).trace := by
        have htr_id : ∀ (A0 B0 : Matrix (Fin d) (Fin d) ℂ) (c0 : ℂ),
            (A0 * (B0 - c0 • 1) * A0).trace = (A0 * (A0 * B0)).trace - c0 * (A0 * A0).trace := fun A0 B0 c0 => by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (A0 * B0) A0]
        exact htr_id Δt At (cD2 : ℂ)
      rw [htr, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, ← frobNormSq_eq_trace_mul_herm hΔt_h] at hnn
      linarith
    linarith
  have hRt_bound : Real.sqrt (frobNormSq Rt) ≤ B_R := by
    -- Triangle inequality for Frobenius norm on Rt = (U1 W1 + W1 U1) + t (W1^2)
    let M1 := U1 * W1 + W1 * U1
    let M2 := W1 * W1
    have htri : ∀ (X Y : Matrix (Fin d) (Fin d) ℂ),
        Real.sqrt (frobNormSq (X + Y)) ≤ Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y) := by
      intro X Y
      rw [Real.sqrt_le_iff]
      refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      have hexp : frobNormSq (X + Y) ≤ frobNormSq X + 2 * (Real.sqrt (frobNormSq X) * Real.sqrt (frobNormSq Y)) + frobNormSq Y := by
        have h1 : frobNormSq (X + Y) = frobNormSq X + frobNormSq Y +
            2 * ∑ i : Fin d, ∑ j : Fin d, ((X i j) * (starRingEnd ℂ) (Y i j)).re := by
          unfold frobNormSq
          have hterm : ∀ i j : Fin d, Complex.normSq (X i j + Y i j) =
              Complex.normSq (X i j) + Complex.normSq (Y i j) + 2 * (X i j * (starRingEnd ℂ) (Y i j)).re := by
            intro i j; simp [Complex.normSq_apply, Complex.mul_re]; ring
          simp_rw [Matrix.add_apply, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h2 : ∑ i : Fin d, ∑ j : Fin d, (X i j * (starRingEnd ℂ) (Y i j)).re ≤
            Real.sqrt (frobNormSq X) * Real.sqrt (frobNormSq Y) := by
          have hle1 : ∑ i : Fin d, ∑ j : Fin d, (X i j * (starRingEnd ℂ) (Y i j)).re ≤
              ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ * ‖Y i j‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            calc (X i j * (starRingEnd ℂ) (Y i j)).re ≤ |((X i j * (starRingEnd ℂ) (Y i j)).re)| := le_abs_self _
              _ ≤ ‖X i j * (starRingEnd ℂ) (Y i j)‖ := Complex.abs_re_le_norm _
              _ = ‖X i j‖ * ‖Y i j‖ := by rw [norm_mul, Complex.norm_conj]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
            (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
          have hL : ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ = ∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖ :=
            Fintype.sum_prod_type _
          have hRX : ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ ^ 2 = frobNormSq X := by
            rw [Fintype.sum_prod_type]; unfold frobNormSq
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm
          have hRY : ∑ p : Fin d × Fin d, ‖Y p.1 p.2‖ ^ 2 = frobNormSq Y := by
            rw [Fintype.sum_prod_type]; unfold frobNormSq
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm
          rw [hL, hRX, hRY] at hcs
          have hle2 : ∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖ ≤ Real.sqrt (frobNormSq X * frobNormSq Y) :=
            Real.le_sqrt_of_sq_le hcs
          rw [Real.sqrt_mul (frobNormSq_nonneg X)] at hle2
          linarith
        linarith
      nlinarith [Real.sq_sqrt (frobNormSq_nonneg X), Real.sq_sqrt (frobNormSq_nonneg Y)]
    have hsmul : Real.sqrt (frobNormSq ((t : ℂ) • M2)) = |t| * Real.sqrt (frobNormSq M2) := by
      have hf : frobNormSq ((t : ℂ) • M2) = t ^ 2 * frobNormSq M2 := by
        unfold frobNormSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Complex.normSq_ofReal, sq]
      rw [hf, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
    calc Real.sqrt (frobNormSq Rt) ≤ Real.sqrt (frobNormSq M1) + Real.sqrt (frobNormSq ((t : ℂ) • M2)) := htri M1 _
      _ = Real.sqrt (frobNormSq M1) + |t| * Real.sqrt (frobNormSq M2) := by rw [hsmul]
      _ ≤ B_R := by dsimp [B_R, M1, M2]; nlinarith [Real.sqrt_nonneg (frobNormSq M2)]
  have hΔ_frob : Real.sqrt (frobNormSq Δt) ≤ (B_R / cD2) * |t| ^ 3 := by
    have hRHS_le : (Δt * (St * Δt + Δt * At)).trace.re ≤ |t| ^ 3 * Real.sqrt (frobNormSq Δt) * B_R := by
      rw [hsylv, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
        Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have habs : |-(t ^ 3 * (Δt * Rt).trace.re)| ≤ |t| ^ 3 * (Real.sqrt (frobNormSq Δt) * Real.sqrt (frobNormSq Rt)) := by
        rw [abs_neg, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (abs_trace_mul_le_frob Δt Rt hΔt_h) (pow_nonneg (abs_nonneg t) 3)
      have h1 : -(t ^ 3 * (Δt * Rt).trace.re) ≤ |t| ^ 3 * (Real.sqrt (frobNormSq Δt) * B_R) := by
        calc -(t ^ 3 * (Δt * Rt).trace.re) ≤ |-(t ^ 3 * (Δt * Rt).trace.re)| := le_abs_self _
          _ ≤ |t| ^ 3 * (Real.sqrt (frobNormSq Δt) * Real.sqrt (frobNormSq Rt)) := habs
          _ ≤ |t| ^ 3 * (Real.sqrt (frobNormSq Δt) * B_R) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRt_bound (Real.sqrt_nonneg _))
                (pow_nonneg (abs_nonneg t) 3)
      linarith
    by_cases hΔ0 : Real.sqrt (frobNormSq Δt) = 0
    · rw [hΔ0]; positivity
    · have hΔpos : 0 < Real.sqrt (frobNormSq Δt) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hΔ0)
      have hsq : frobNormSq Δt = (Real.sqrt (frobNormSq Δt)) ^ 2 := (Real.sq_sqrt (frobNormSq_nonneg Δt)).symm
      rw [hsq] at hLHS_ge
      have h1 : cD2 * Real.sqrt (frobNormSq Δt) ≤ |t| ^ 3 * B_R := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hcD2]
      linarith
  -- Conclude |F(P, Pt) - (1 - t^2/8 * G)| ≤ C_tr * |t|^3
  have hAt_tr : At.trace.re = 1 - (t ^ 2 / 8) * G := by
    dsimp [At]
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hU1_tr,
      smul_zero, add_zero, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hW1_tr]
    have hD_tr : D.trace.re = 1 := by
      have h1 : P.mat.trace = D.trace := by
        conv_lhs => rw [hermitian_spectral_eq hPh]
        exact unitary_conj_trace hUL D
      rw [← h1, P.trace_one, Complex.one_re]
    rw [hD_tr]; dsimp [G]; ring
  have hF_err : |rootFidelity P Pt - (1 - (t ^ 2 / 8) * G)| ≤ C_tr * |t| ^ 3 := by
    rw [hF_eq, ← hAt_tr, ← Complex.sub_re, ← Matrix.trace_sub]
    calc |(St - At).trace.re| ≤ Real.sqrt d * Real.sqrt (frobNormSq Δt) := abs_trace_le_sqrt_d_frob Δt
      _ ≤ Real.sqrt d * ((B_R / cD2) * |t| ^ 3) := mul_le_mul_of_nonneg_left hΔ_frob (Real.sqrt_nonneg _)
      _ = C_tr * |t| ^ 3 := by dsimp [C_tr]; ring
  -- Square to get |1 - F(P, Pt)^2 - (t^2 / 4) * G| ≤ C * |t|^3
  set e := rootFidelity P Pt - (1 - (t ^ 2 / 8) * G)
  have he : |e| ≤ C_tr * |t| ^ 3 := hF_err
  have hid : 1 - (rootFidelity P Pt) ^ 2 - (t ^ 2 / 4) * G =
      -2 * e - e ^ 2 + (t ^ 2 / 4) * G * e - (t ^ 4 / 64) * G ^ 2 := by
    have hF : rootFidelity P Pt = 1 - (t ^ 2 / 8) * G + e := by dsimp [e]; ring
    rw [hF]; ring
  rw [hid]
  have ht3_le : |t| ^ 3 ≤ δ₀ ^ 3 := pow_le_pow_left₀ (abs_nonneg t) ht 3
  have h1 : |-2 * e| ≤ 2 * C_tr * |t| ^ 3 := by rw [abs_mul]; norm_num; linarith
  have h2 : |e ^ 2| ≤ C_tr ^ 2 * δ₀ ^ 3 * |t| ^ 3 := by
    rw [abs_pow]
    calc |e| ^ 2 ≤ (C_tr * |t| ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg e) he 2
      _ = C_tr ^ 2 * |t| ^ 3 * |t| ^ 3 := by ring
      _ ≤ C_tr ^ 2 * δ₀ ^ 3 * |t| ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht3_le (sq_nonneg C_tr)) (pow_nonneg (abs_nonneg t) 3)
  have h3 : |(t ^ 2 / 4) * G * e| ≤ (C_tr * G / 4) * |t| ^ 3 := by
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg hG_nn]
    have ht2_le1 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    calc |t| ^ 2 / 4 * G * |e| ≤ 1 / 4 * G * (C_tr * |t| ^ 3) := by
          have : |t| ^ 2 / 4 * G ≤ 1 / 4 * G := by nlinarith
          exact mul_le_mul this he (abs_nonneg e) (by positivity)
      _ = (C_tr * G / 4) * |t| ^ 3 := by ring
  have h4 : |(t ^ 4 / 64) * G ^ 2| ≤ (G ^ 2 / 64 * δ₀) * |t| ^ 3 := by
    rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64),
      abs_of_nonneg (sq_nonneg G)]
    have : |t| ^ 4 = |t| * |t| ^ 3 := by ring
    rw [this]
    have hle1 : |t| * |t| ^ 3 ≤ δ₀ * |t| ^ 3 :=
      mul_le_mul_of_nonneg_right ht (pow_nonneg (abs_nonneg t) 3)
    have hle2 : |t| * |t| ^ 3 / 64 * G ^ 2 ≤ δ₀ * |t| ^ 3 / 64 * G ^ 2 := by
      have : |t| * |t| ^ 3 / 64 ≤ δ₀ * |t| ^ 3 / 64 := by linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg G)
    linarith
  calc |-2 * e - e ^ 2 + (t ^ 2 / 4) * G * e - (t ^ 4 / 64) * G ^ 2|
      ≤ |-2 * e - e ^ 2 + (t ^ 2 / 4) * G * e| + |(t ^ 4 / 64) * G ^ 2| := abs_sub _ _
    _ ≤ |-2 * e - e ^ 2| + |(t ^ 2 / 4) * G * e| + |(t ^ 4 / 64) * G ^ 2| := by linarith [abs_add_le (-2 * e - e ^ 2) ((t ^ 2 / 4) * G * e)]
    _ ≤ |-2 * e| + |e ^ 2| + |(t ^ 2 / 4) * G * e| + |(t ^ 4 / 64) * G ^ 2| := by linarith [abs_sub (-2 * e) (e ^ 2)]
    _ ≤ C * |t| ^ 3 := by dsimp [C]; linarith

/-- **Theorem 2 (SLD Fisher metric `G_A` contraction):**
    For any channel `T` of projective diameter `≤ Δ`, `P > 0` with `T P > 0`, and traceless Hermitian `X`,
    `G_A(T P, T X) ≤ tanh^2(Δ / 4) * G_A(P, X)`. -/
theorem fisher_GA_contraction {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) {Δ : ℝ}
    (hT : HasProjDiameterBound T Δ)
    (P : DensityMatrix d₁) (hP : P.mat.PosDef) (hQ : (T.applyMat P.mat).PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) (hXh : X.IsHermitian) (hXtr : X.trace = 0) :
    metricG_A (T.applyMat P.mat) (T.applyMat X) ≤
      (Real.tanh (Δ / 4)) ^ 2 * metricG_A P.mat X := by
  let Q : DensityMatrix d₂ := applyDensity T P
  have hTXh : (T.applyMat X).IsHermitian := applyMat_isHermitian T hXh
  have hTXtr : (T.applyMat X).trace = 0 := by rw [applyMat_trace, hXtr]
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hexp₁⟩ := fidelity_second_order_expansion P hP X hXh hXtr
  obtain ⟨δ₂, C₂, hδ₂, hC₂, hexp₂⟩ := fidelity_second_order_expansion Q hQ (T.applyMat X) hTXh hTXtr
  set b := (Real.tanh (Δ / 4)) ^ 2
  by_contra hgt
  push Not at hgt
  set gap := metricG_A Q.mat (T.applyMat X) - b * metricG_A P.mat X
  have hgap : 0 < gap := sub_pos.mpr hgt
  let t := min (min δ₁ δ₂) (gap / (4 * (C₂ + b * C₁) + 1))
  have ht_pos : 0 < t := lt_min (lt_min hδ₁ hδ₂) (div_pos hgap (by positivity))
  have ht1 : |t| ≤ δ₁ := by rw [abs_of_pos ht_pos]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have ht2 : |t| ≤ δ₂ := by rw [abs_of_pos ht_pos]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  obtain ⟨Pt, hPt_mat, hE1⟩ := hexp₁ t ht1
  obtain ⟨Qt, hQt_mat, hE2⟩ := hexp₂ t ht2
  have hQt_eq : applyDensity T Pt = Qt := by
    have hmat : (applyDensity T Pt).mat = Qt.mat := by
      change T.applyMat Pt.mat = Qt.mat
      rw [hPt_mat, hQt_mat, applyMat_add, applyMat_smul]; rfl
    rcases Qt with ⟨m2, h2, ht2⟩
    have h1 : applyDensity T Pt = ⟨(applyDensity T Pt).mat, (applyDensity T Pt).posSemidef, (applyDensity T Pt).trace_one⟩ := rfl
    rw [h1]; simp only [DensityMatrix.mk.injEq]; exact hmat
  have hF := fidelity_contraction_projDiameter T hT P Pt
  rw [hQt_eq] at hF
  have habs_t : |t| = t := abs_of_pos ht_pos
  rw [habs_t] at hE1 hE2
  have hlow2 : (t ^ 2 / 4) * metricG_A Q.mat (T.applyMat X) - C₂ * t ^ 3 ≤ 1 - (rootFidelity Q Qt) ^ 2 := by
    linarith [(abs_le.mp hE2).1]
  have hup1 : 1 - (rootFidelity P Pt) ^ 2 ≤ (t ^ 2 / 4) * metricG_A P.mat X + C₁ * t ^ 3 := by
    linarith [(abs_le.mp hE1).2]
  have hcomb : (t ^ 2 / 4) * gap ≤ (C₂ + b * C₁) * t ^ 3 := by
    have hb_nn : 0 ≤ b := sq_nonneg _
    have h1 : (t ^ 2 / 4) * metricG_A Q.mat (T.applyMat X) - C₂ * t ^ 3 ≤
        b * ((t ^ 2 / 4) * metricG_A P.mat X + C₁ * t ^ 3) := by
      calc (t ^ 2 / 4) * metricG_A Q.mat (T.applyMat X) - C₂ * t ^ 3
          ≤ 1 - (rootFidelity Q Qt) ^ 2 := hlow2
        _ ≤ b * (1 - (rootFidelity P Pt) ^ 2) := hF
        _ ≤ b * ((t ^ 2 / 4) * metricG_A P.mat X + C₁ * t ^ 3) := mul_le_mul_of_nonneg_left hup1 hb_nn
    dsimp [gap]; linarith
  have hdiv : gap / 4 ≤ (C₂ + b * C₁) * t := by
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have : t ^ 2 * (gap / 4) ≤ t ^ 2 * ((C₂ + b * C₁) * t) := by linarith
    exact le_of_mul_le_mul_left this ht2_pos
  have ht_small : t ≤ gap / (4 * (C₂ + b * C₁) + 1) := min_le_right _ _
  have hstrict : (C₂ + b * C₁) * t < gap / 4 := by
    have h1 : (C₂ + b * C₁) * t ≤ (C₂ + b * C₁) * (gap / (4 * (C₂ + b * C₁) + 1)) :=
      mul_le_mul_of_nonneg_left ht_small (by positivity)
    have h2 : (C₂ + b * C₁) * (gap / (4 * (C₂ + b * C₁) + 1)) < gap / 4 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    linarith
  linarith

/-! ### 2. Petz Reverse Channel and RLD Contraction (`G_H`) -/

/-- Spectral positive square root `P^{1/2}` of a positive definite matrix `P`. -/
def matSqrtPD {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) : Matrix (Fin d) (Fin d) ℂ :=
  (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
  Matrix.diagonal (fun i => (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ)) *
  (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

/-- Spectral inverse square root `P^{-1/2}` of a positive definite matrix `P`. -/
def matInvSqrtPD {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) : Matrix (Fin d) (Fin d) ℂ :=
  (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
  Matrix.diagonal (fun i => (((Real.sqrt (hP.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
  (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma matSqrtPD_isHermitian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    (matSqrtPD hP).IsHermitian := by
  unfold matSqrtPD Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag : Matrix.diagonal (star fun i : Fin d => (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i : Fin d => (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]

lemma matInvSqrtPD_isHermitian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    (matInvSqrtPD hP).IsHermitian := by
  unfold matInvSqrtPD Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag : Matrix.diagonal (star fun i : Fin d => (((Real.sqrt (hP.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) =
      Matrix.diagonal (fun i : Fin d => (((Real.sqrt (hP.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]

lemma matSqrtPD_mul_self {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    matSqrtPD hP * matSqrtPD hP = P := by
  unfold matSqrtPD
  rw [unitary_conj_mul (hermitian_eigenvector_unitary_left hP.isHermitian), Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (fun i : Fin d =>
      (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ) * (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hP.eigenvalues_pos i).le]
    · simp [hij]
  rw [hdiag]; exact (hermitian_spectral_eq hP.isHermitian).symm

lemma matSqrtPD_mul_invSqrtPD {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    matSqrtPD hP * matInvSqrtPD hP = 1 := by
  unfold matSqrtPD matInvSqrtPD
  rw [unitary_conj_mul (hermitian_eigenvector_unitary_left hP.isHermitian), Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (fun i : Fin d =>
      (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ) * (((Real.sqrt (hP.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hpos : (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hP.eigenvalues_pos i)).ne'
      simp [mul_inv_cancel₀ hpos]
    · simp [hij]
  rw [hdiag, Matrix.mul_one, hermitian_eigenvector_unitary_right hP.isHermitian]

lemma matInvSqrtPD_mul_sqrtPD {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    matInvSqrtPD hP * matSqrtPD hP = 1 := by
  have := congrArg Matrix.conjTranspose (matSqrtPD_mul_invSqrtPD hP)
  rw [Matrix.conjTranspose_mul, (matInvSqrtPD_isHermitian hP).eq, (matSqrtPD_isHermitian hP).eq,
    Matrix.conjTranspose_one] at this
  exact this

/-- Petz reverse channel `R(Y) = P^{1/2} T*(Q^{-1/2} Y Q^{-1/2}) P^{1/2}` (Section IV). -/
def petzReverseChannel {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) (P : DensityMatrix d₁)
    (hP : P.mat.PosDef) (hQ : (T.applyMat P.mat).PosDef) : QuantumChannel d₂ d₁ where
  numKraus := T.numKraus
  kraus := fun a => matSqrtPD hP * (T.kraus a)ᴴ * matInvSqrtPD hQ
  tracePreserving := by
    have h1 : ∑ a : Fin T.numKraus,
        (matSqrtPD hP * (T.kraus a)ᴴ * matInvSqrtPD hQ)ᴴ *
        (matSqrtPD hP * (T.kraus a)ᴴ * matInvSqrtPD hQ) =
        matInvSqrtPD hQ * T.applyMat P.mat * matInvSqrtPD hQ := by
      have hInvH := (matInvSqrtPD_isHermitian hQ).eq
      have hSqH := (matSqrtPD_isHermitian hP).eq
      have hSqMul := matSqrtPD_mul_self hP
      have hRhs : matInvSqrtPD hQ * T.applyMat P.mat * matInvSqrtPD hQ =
          matInvSqrtPD hQ * (∑ a : Fin T.numKraus, T.kraus a * P.mat * (T.kraus a)ᴴ) * matInvSqrtPD hQ := rfl
      rw [hRhs, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hInvH, hSqH]
      calc matInvSqrtPD hQ * (T.kraus a * matSqrtPD hP) * (matSqrtPD hP * (T.kraus a)ᴴ * matInvSqrtPD hQ)
          = matInvSqrtPD hQ * (T.kraus a * (matSqrtPD hP * matSqrtPD hP) * (T.kraus a)ᴴ) * matInvSqrtPD hQ := by
            simp [Matrix.mul_assoc]
        _ = matInvSqrtPD hQ * (T.kraus a * P.mat * (T.kraus a)ᴴ) * matInvSqrtPD hQ := by
            rw [hSqMul]
    rw [h1]
    conv_lhs => arg 1; arg 2; rw [← matSqrtPD_mul_self hQ]
    calc matInvSqrtPD hQ * (matSqrtPD hQ * matSqrtPD hQ) * matInvSqrtPD hQ
        = (matInvSqrtPD hQ * matSqrtPD hQ) * (matSqrtPD hQ * matInvSqrtPD hQ) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [matInvSqrtPD_mul_sqrtPD hQ, matSqrtPD_mul_invSqrtPD hQ, Matrix.one_mul]

lemma petzReverseChannel_apply {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) (P : DensityMatrix d₁)
    (hP : P.mat.PosDef) (hQ : (T.applyMat P.mat).PosDef) (Y : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (petzReverseChannel T P hP hQ).applyMat Y =
      matSqrtPD hP * adjointMat T (matInvSqrtPD hQ * Y * matInvSqrtPD hQ) * matSqrtPD hP := by
  have hL : (petzReverseChannel T P hP hQ).applyMat Y =
      ∑ a : Fin T.numKraus,
        (matSqrtPD hP * (T.kraus a)ᴴ * matInvSqrtPD hQ) * Y *
        (matSqrtPD hP * (T.kraus a)ᴴ * matInvSqrtPD hQ)ᴴ := rfl
  have hR : adjointMat T (matInvSqrtPD hQ * Y * matInvSqrtPD hQ) =
      ∑ a : Fin T.numKraus, (T.kraus a)ᴴ * (matInvSqrtPD hQ * Y * matInvSqrtPD hQ) * T.kraus a := rfl
  rw [hL, hR, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (matInvSqrtPD_isHermitian hQ).eq, (matSqrtPD_isHermitian hP).eq]
  simp [Matrix.mul_assoc]

lemma petzReverseChannel_apply_Q {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) (P : DensityMatrix d₁)
    (hP : P.mat.PosDef) (hQ : (T.applyMat P.mat).PosDef) :
    (petzReverseChannel T P hP hQ).applyMat (T.applyMat P.mat) = P.mat := by
  rw [petzReverseChannel_apply]
  have h1 : matInvSqrtPD hQ * T.applyMat P.mat * matInvSqrtPD hQ = 1 := by
    conv_lhs => arg 1; arg 2; rw [← matSqrtPD_mul_self hQ]
    calc matInvSqrtPD hQ * (matSqrtPD hQ * matSqrtPD hQ) * matInvSqrtPD hQ
        = (matInvSqrtPD hQ * matSqrtPD hQ) * (matSqrtPD hQ * matInvSqrtPD hQ) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [matInvSqrtPD_mul_sqrtPD hQ, matSqrtPD_mul_invSqrtPD hQ, Matrix.one_mul]
  rw [h1, adjointMat_one, Matrix.mul_one, matSqrtPD_mul_self hP]

lemma petzReverseChannel_projDiameter {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) {Δ : ℝ}
    (hT : HasProjDiameterBound T Δ)
    (hpd : ∀ ω : DensityMatrix d₁, (T.applyMat ω.mat).PosDef)
    (P : DensityMatrix d₁) (hP : P.mat.PosDef) :
    HasProjDiameterBound (petzReverseChannel T P hP (hpd P)) Δ := by
  let hQ := hpd P
  refine ⟨hT.1, fun ω₁ ω₂ => ?_⟩
  let E₁ := matInvSqrtPD hQ * ω₁.mat * matInvSqrtPD hQ
  let E₂ := matInvSqrtPD hQ * ω₂.mat * matInvSqrtPD hQ
  have hE₁ : E₁.PosSemidef := by
    rw [show E₁ = matInvSqrtPD hQ * ω₁.mat * (matInvSqrtPD hQ)ᴴ by rw [(matInvSqrtPD_isHermitian hQ).eq]]
    exact ω₁.posSemidef.mul_mul_conjTranspose_same _
  have hE₂ : E₂.PosSemidef := by
    rw [show E₂ = matInvSqrtPD hQ * ω₂.mat * (matInvSqrtPD hQ)ᴴ by rw [(matInvSqrtPD_isHermitian hQ).eq]]
    exact ω₂.posSemidef.mul_mul_conjTranspose_same _
  have hE_ne : ∀ ω : DensityMatrix d₂, matInvSqrtPD hQ * ω.mat * matInvSqrtPD hQ ≠ 0 := by
    intro ω h0
    have hω0 : ω.mat = 0 := by
      have := congrArg (fun M => matSqrtPD hQ * M * matSqrtPD hQ) h0
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      calc ω.mat = (matSqrtPD hQ * matInvSqrtPD hQ) * ω.mat * (matInvSqrtPD hQ * matSqrtPD hQ) := by
            rw [matSqrtPD_mul_invSqrtPD hQ, matInvSqrtPD_mul_sqrtPD hQ, Matrix.one_mul, Matrix.mul_one]
        _ = matSqrtPD hQ * (matInvSqrtPD hQ * ω.mat * matInvSqrtPD hQ) * matSqrtPD hQ := by simp [Matrix.mul_assoc]
        _ = 0 := this
    have := ω.trace_one; rw [hω0, Matrix.trace_zero] at this; exact zero_ne_one this
  have hTE_pd : ∀ {E : Matrix (Fin d₂) (Fin d₂) ℂ}, E.PosSemidef → E ≠ 0 → (adjointMat T E).PosDef := by
    intro E hE hEne
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨adjointMat_isHermitian T hE.isHermitian, fun x hx => ?_⟩
    have hxn : 0 < vecNormSq x := by
      by_contra hle; push Not at hle
      apply hx; funext i
      have h0 : ∑ j, ‖x j‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 i (Finset.mem_univ i)))
    let c := (Real.sqrt (vecNormSq x))⁻¹
    let v : Fin d₁ → ℂ := fun i => (c : ℂ) * x i
    have hv_norm : vecNormSq v = 1 := by
      unfold vecNormSq
      have hsum : ∑ i, ‖v i‖ ^ 2 = c ^ 2 * vecNormSq x := by
        unfold vecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [v, Complex.norm_real, mul_pow, c]
      rw [hsum]; dsimp [c]; rw [inv_pow, Real.sq_sqrt hxn.le, inv_mul_cancel₀ hxn.ne']
    let ωv : DensityMatrix d₁ := pureState v hv_norm
    have hpos_tr : 0 < (adjointMat T E * ωv.mat).trace.re := by
      rw [← trace_mul_applyMat, Matrix.trace_mul_comm]
      exact trace_posSemidef_mul_pos (hpd ωv) hE hEne
    have htr_v : (adjointMat T E * ωv.mat).trace = ((c ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ (adjointMat T E).mulVec x) := by
      have h1 : (adjointMat T E * vecOuter v v).trace = star v ⬝ᵥ (adjointMat T E).mulVec v := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter, Matrix.of_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      change (adjointMat T E * vecOuter v v).trace = _
      rw [h1]
      have hv_eq : v = (c : ℂ) • x := by ext i; simp [v]
      rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]; push_cast; ring
    have him0 : (star x ⬝ᵥ (adjointMat T E).mulVec x).im = 0 :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (adjointMat_posSemidef T hE)).2 x)).2.symm
    have hre_pos : 0 < (star x ⬝ᵥ (adjointMat T E).mulVec x).re := by
      rw [htr_v, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpos_tr
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hxn))
      nlinarith
    exact Complex.lt_def.mpr ⟨hre_pos, him0.symm⟩
  obtain ⟨l, u, hl, hlu, hul, hlow, hup⟩ :=
    adjoint_projDiameter_bound hT hE₁ hE₂ (hTE_pd hE₁ (hE_ne ω₁)) (hTE_pd hE₂ (hE_ne ω₂))
  refine ⟨l, u, hl, hlu, hul, ?_, ?_⟩
  · rw [petzReverseChannel_apply, petzReverseChannel_apply]
    have h := hlow.mul_mul_conjTranspose_same (matSqrtPD hP)
    rw [(matSqrtPD_isHermitian hP).eq] at h
    simpa [E₁, E₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using h
  · rw [petzReverseChannel_apply, petzReverseChannel_apply]
    have h := hup.mul_mul_conjTranspose_same (matSqrtPD hP)
    rw [(matSqrtPD_isHermitian hP).eq] at h
    simpa [E₁, E₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using h

set_option maxHeartbeats 600000 in
/-- **Theorem 2 (RLD Fisher metric `G_H` contraction via Petz reversal):**
    For any channel `T` of projective diameter `≤ Δ` with positive definite outputs,
    `P > 0`, and traceless Hermitian `X`, `G_H(T P, T X) ≤ tanh^2(Δ / 4) * G_H(P, X)`. -/
theorem fisher_GH_contraction {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) {Δ : ℝ}
    (hT : HasProjDiameterBound T Δ)
    (hpd : ∀ ω : DensityMatrix d₁, (T.applyMat ω.mat).PosDef)
    (P : DensityMatrix d₁) (hP : P.mat.PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) (hXh : X.IsHermitian) (hXtr : X.trace = 0) :
    metricG_H (T.applyMat P.mat) (T.applyMat X) ≤
      (Real.tanh (Δ / 4)) ^ 2 * metricG_H P.mat X := by
  let Q : DensityMatrix d₂ := applyDensity T P
  have hQ : Q.mat.PosDef := hpd P
  have hPh := hP.isHermitian
  have hQh := hQ.isHermitian
  let R := petzReverseChannel T P hP hQ
  have hR_diam : HasProjDiameterBound R Δ := petzReverseChannel_projDiameter T hT hpd P hP
  have hR_Q : R.applyMat Q.mat = P.mat := petzReverseChannel_apply_Q T P hP hQ
  have hGH_nn : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef) (A : Matrix (Fin d) (Fin d) ℂ),
      0 ≤ metricG_H M A := by
    intro d M hM A
    unfold metricG_H metricForm harmMean arithMean; rw [dif_pos hM.isHermitian]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (inv_nonneg.mpr (div_pos (mul_pos (hM.eigenvalues_pos i) (hM.eigenvalues_pos j))
        (div_pos (add_pos (hM.eigenvalues_pos i) (hM.eigenvalues_pos j)) two_pos)).le)
        (Complex.normSq_nonneg _)
  by_cases hGH0 : metricG_H Q.mat (T.applyMat X) = 0
  · change metricG_H Q.mat (T.applyMat X) ≤ _
    rw [hGH0]; exact mul_nonneg (sq_nonneg _) (hGH_nn hP X)
  have hGH_pos : 0 < metricG_H Q.mat (T.applyMat X) :=
    lt_of_le_of_ne (hGH_nn hQ (T.applyMat X)) (Ne.symm hGH0)
  -- Explicit dual witness Y in the eigenbasis of Q:
  -- Ỹ i j = ((q_i + q_j) / (2 √(q_i q_j))) * (T̃ X) i j
  let UQ : Matrix (Fin d₂) (Fin d₂) ℂ := hQh.eigenvectorUnitary
  have hUQL := hermitian_eigenvector_unitary_left hQh
  have hUQR := hermitian_eigenvector_unitary_right hQh
  let q : Fin d₂ → ℝ := hQh.eigenvalues
  have hq_pos : ∀ i, 0 < q i := hQ.eigenvalues_pos
  let TXt := UQᴴ * T.applyMat X * UQ
  let Yt : Matrix (Fin d₂) (Fin d₂) ℂ :=
    Matrix.of fun i j => ((((q i + q j) / (2 * Real.sqrt (q i * q j))) : ℝ) : ℂ) * TXt i j
  let Y : Matrix (Fin d₂) (Fin d₂) ℂ := UQ * Yt * UQᴴ
  have hTXt_h : TXt.IsHermitian := by
    change (UQᴴ * T.applyMat X * UQ)ᴴ = UQᴴ * T.applyMat X * UQ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (applyMat_isHermitian T hXh).eq, Matrix.mul_assoc]
  have hYt_h : Yt.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Yt, Matrix.of_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    have hji : (starRingEnd ℂ) (TXt j i) = TXt i j := by
      have := congrFun (congrFun hTXt_h i) j
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
    rw [hji, add_comm (q j), mul_comm (q j), mul_comm]
  have hYh : Y.IsHermitian := by
    change (UQ * Yt * UQᴴ)ᴴ = UQ * Yt * UQᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hYt_h.eq, Matrix.mul_assoc]
  have hYtr : Y.trace = 0 := by
    dsimp [Y]; rw [unitary_conj_trace hUQL]
    have hdiag : ∀ i : Fin d₂, Yt i i = TXt i i := by
      intro i; simp only [Yt, Matrix.of_apply]
      have h1 : (q i + q i) / (2 * Real.sqrt (q i * q i)) = 1 := by
        rw [← sq, Real.sqrt_sq (hq_pos i).le]; field_simp [(hq_pos i).ne']; ring
      rw [h1, Complex.ofReal_one, one_mul]
    rw [Matrix.trace]
    simp_rw [Matrix.diag, hdiag]
    change TXt.trace = 0
    dsimp [TXt]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUQR, Matrix.one_mul,
      applyMat_trace, hXtr]
  -- Bilinear pairing [A, B]_M = Re Tr(M^{-1/2} A M^{-1/2} B)
  -- Check [T X, Y]_Q = G_H(Q, T X), G_A(Q, Y) = G_H(Q, T X), [T X, Y]_Q = [X, R Y]_P,
  -- and [X, R Y]_P^2 ≤ G_H(P, X) * G_A(P, R Y).
  have hpair_eval : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef)
      (A B : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian → B.IsHermitian →
      (matInvSqrtPD hM * A * matInvSqrtPD hM * B).trace.re =
        let U : Matrix (Fin d) (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary
        let At := Uᴴ * A * U
        let Bt := Uᴴ * B * U
        ∑ i : Fin d, ∑ j : Fin d,
          (Real.sqrt (hM.isHermitian.eigenvalues i * hM.isHermitian.eigenvalues j))⁻¹ *
          (At i j * (starRingEnd ℂ) (Bt i j)).re := by
    intro d M hM A B hAh hBh
    let U : Matrix (Fin d) (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary
    have hUL := hermitian_eigenvector_unitary_left hM.isHermitian
    have hUR := hermitian_eigenvector_unitary_right hM.isHermitian
    let Di := Matrix.diagonal (fun i => (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ))
    have htr : (matInvSqrtPD hM * A * matInvSqrtPD hM * B).trace =
        (Di * (Uᴴ * A * U) * Di * (Uᴴ * B * U)).trace := by
      have hDi : matInvSqrtPD hM = U * Di * Uᴴ := by
        dsimp only [matInvSqrtPD, U, Di]
      rw [hDi]
      have h1 : (U * Di * Uᴴ) * A * (U * Di * Uᴴ) * B =
          U * (Di * (Uᴴ * A * U) * Di * (Uᴴ * B)) := by simp [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    rw [htr, Matrix.trace, Complex.re_sum]
    have hBth : (Uᴴ * B * U).IsHermitian := by
      change (Uᴴ * B * U)ᴴ = Uᴴ * B * U
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hBh.eq, Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul_entry : (Di * (Uᴴ * A * U) * Di) i j =
        (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) * (Uᴴ * A * U) i j *
        (((Real.sqrt (hM.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) := by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hmul_entry]
    have hBji : (Uᴴ * B * U) j i = (starRingEnd ℂ) ((Uᴴ * B * U) i j) := by
      have := congrFun (congrFun hBth j) i
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
    rw [hBji]
    have hsq : (((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (hM.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (hM.isHermitian.eigenvalues i * hM.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (hM.eigenvalues_pos i).le]
    calc ((((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) * (Uᴴ * A * U) i j *
          (((Real.sqrt (hM.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) ((Uᴴ * B * U) i j)).re
        = ((((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) *
           (((Real.sqrt (hM.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) *
           ((Uᴴ * A * U) i j * (starRingEnd ℂ) ((Uᴴ * B * U) i j))).re := by congr 1; ring
      _ = _ := by rw [hsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hUQY : UQᴴ * Y * UQ = Yt := by
    dsimp [Y]; calc UQᴴ * (UQ * Yt * UQᴴ) * UQ = (UQᴴ * UQ) * Yt * (UQᴴ * UQ) := by simp [Matrix.mul_assoc]
      _ = Yt := by rw [hUQL, Matrix.one_mul, Matrix.mul_one]
  have hpair_Q : (matInvSqrtPD hQ * T.applyMat X * matInvSqrtPD hQ * Y).trace.re =
      metricG_H Q.mat (T.applyMat X) := by
    rw [hpair_eval hQ (T.applyMat X) Y (applyMat_isHermitian T hXh) hYh]
    dsimp only; rw [hUQY]
    unfold metricG_H metricForm harmMean arithMean; rw [dif_pos hQh]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Yt, Matrix.of_apply, map_mul, Complex.conj_ofReal]
    have hmul : TXt i j * ((((q i + q j) / (2 * Real.sqrt (q i * q j)) : ℝ) : ℂ) * (starRingEnd ℂ) (TXt i j)) =
        ((((q i + q j) / (2 * Real.sqrt (q i * q j)) : ℝ) * Complex.normSq (TXt i j) : ℝ) : ℂ) := by
      calc TXt i j * ((((q i + q j) / (2 * Real.sqrt (q i * q j)) : ℝ) : ℂ) * (starRingEnd ℂ) (TXt i j))
          = ((((q i + q j) / (2 * Real.sqrt (q i * q j)) : ℝ) : ℂ)) * (TXt i j * (starRingEnd ℂ) (TXt i j)) := by ring
        _ = _ := by rw [Complex.mul_conj, ← Complex.ofReal_mul]
    rw [hmul, Complex.ofReal_re]
    have hsq : Real.sqrt (q i * q j) * Real.sqrt (q i * q j) = q i * q j :=
      Real.mul_self_sqrt (mul_pos (hq_pos i) (hq_pos j)).le
    have hne : Real.sqrt (q i * q j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hq_pos i) (hq_pos j))).ne'
    have hne2 : q i * q j ≠ 0 := (mul_pos (hq_pos i) (hq_pos j)).ne'
    have hne3 : q i + q j ≠ 0 := (add_pos (hq_pos i) (hq_pos j)).ne'
    have hcoeff : (Real.sqrt (q i * q j))⁻¹ * ((q i + q j) / (2 * Real.sqrt (q i * q j))) =
        (q i * q j / ((q i + q j) / 2))⁻¹ := by
      field_simp [hne, hne2, hne3, (hq_pos i).ne', (hq_pos j).ne']
      nlinarith [hsq]
    rw [← mul_assoc, hcoeff]
  have hGA_Y : metricG_A Q.mat Y = metricG_H Q.mat (T.applyMat X) := by
    unfold metricG_A metricG_H metricForm arithMean harmMean
    rw [dif_pos hQh, dif_pos hQh]
    dsimp only; rw [hUQY]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Yt, Matrix.of_apply, map_mul, Complex.normSq_ofReal]
    have hne : Real.sqrt (q i * q j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hq_pos i) (hq_pos j))).ne'
    have hne2 : q i * q j ≠ 0 := (mul_pos (hq_pos i) (hq_pos j)).ne'
    have hne3 : q i + q j ≠ 0 := (add_pos (hq_pos i) (hq_pos j)).ne'
    have hcoeff : ((q i + q j) / 2)⁻¹ * (((q i + q j) / (2 * Real.sqrt (q i * q j))) *
        ((q i + q j) / (2 * Real.sqrt (q i * q j)))) = (q i * q j / ((q i + q j) / 2))⁻¹ := by
      field_simp [hne, hne2, hne3, (hq_pos i).ne', (hq_pos j).ne']
      nlinarith [Real.mul_self_sqrt (mul_pos (hq_pos i) (hq_pos j)).le]
    rw [← mul_assoc, hcoeff]; rfl
  have hpair_adj : (matInvSqrtPD hQ * T.applyMat X * matInvSqrtPD hQ * Y).trace.re =
      (matInvSqrtPD hP * X * matInvSqrtPD hP * R.applyMat Y).trace.re := by
    apply congrArg Complex.re
    have hRapp : R.applyMat Y = matSqrtPD hP * adjointMat T (matInvSqrtPD hQ * Y * matInvSqrtPD hQ) * matSqrtPD hP :=
      petzReverseChannel_apply T P hP hQ Y
    rw [hRapp]
    calc (matInvSqrtPD hQ * T.applyMat X * matInvSqrtPD hQ * Y).trace
        = (matInvSqrtPD hQ * (T.applyMat X * (matInvSqrtPD hQ * Y))).trace := by simp [Matrix.mul_assoc]
      _ = ((T.applyMat X * (matInvSqrtPD hQ * Y)) * matInvSqrtPD hQ).trace := Matrix.trace_mul_comm _ _
      _ = (T.applyMat X * (matInvSqrtPD hQ * Y * matInvSqrtPD hQ)).trace := by simp [Matrix.mul_assoc]
      _ = ((matInvSqrtPD hQ * Y * matInvSqrtPD hQ) * T.applyMat X).trace := Matrix.trace_mul_comm _ _
      _ = (adjointMat T (matInvSqrtPD hQ * Y * matInvSqrtPD hQ) * X).trace :=
          trace_mul_applyMat T _ X
      _ = (matInvSqrtPD hP * X * matInvSqrtPD hP *
          (matSqrtPD hP * adjointMat T (matInvSqrtPD hQ * Y * matInvSqrtPD hQ) * matSqrtPD hP)).trace := by
          set A := adjointMat T (matInvSqrtPD hQ * Y * matInvSqrtPD hQ)
          calc (A * X).trace
              = (A * ((matSqrtPD hP * matInvSqrtPD hP) * X * (matInvSqrtPD hP * matSqrtPD hP))).trace := by
                rw [matSqrtPD_mul_invSqrtPD hP, matInvSqrtPD_mul_sqrtPD hP, Matrix.one_mul, Matrix.mul_one]
            _ = ((A * matSqrtPD hP * (matInvSqrtPD hP * X * matInvSqrtPD hP)) * matSqrtPD hP).trace := by
                simp [Matrix.mul_assoc]
            _ = (matSqrtPD hP * (A * matSqrtPD hP * (matInvSqrtPD hP * X * matInvSqrtPD hP))).trace :=
                Matrix.trace_mul_comm _ _
            _ = ((matSqrtPD hP * A * matSqrtPD hP) * (matInvSqrtPD hP * X * matInvSqrtPD hP)).trace := by
                simp [Matrix.mul_assoc]
            _ = (matInvSqrtPD hP * X * matInvSqrtPD hP * (matSqrtPD hP * A * matSqrtPD hP)).trace :=
                Matrix.trace_mul_comm _ _
  -- Weighted Cauchy–Schwarz: [X, R Y]_P^2 ≤ G_H(P, X) * G_A(P, R Y)
  have hcs : ((matInvSqrtPD hP * X * matInvSqrtPD hP * R.applyMat Y).trace.re) ^ 2 ≤
      metricG_H P.mat X * metricG_A P.mat (R.applyMat Y) := by
    rw [hpair_eval hP X (R.applyMat Y) hXh (applyMat_isHermitian R hYh)]
    dsimp only
    let UP : Matrix (Fin d₁) (Fin d₁) ℂ := hPh.eigenvectorUnitary
    let p : Fin d₁ → ℝ := hPh.eigenvalues
    let Xt := UPᴴ * X * UP
    let Zt := UPᴴ * R.applyMat Y * UP
    have h1 : |∑ i : Fin d₁, ∑ j : Fin d₁,
        (Real.sqrt (p i * p j))⁻¹ * (Xt i j * (starRingEnd ℂ) (Zt i j)).re| ≤
        ∑ i : Fin d₁, ∑ j : Fin d₁,
          (Real.sqrt ((harmMean (p i) (p j))⁻¹) * ‖Xt i j‖) *
          (Real.sqrt ((arithMean (p i) (p j))⁻¹) * ‖Zt i j‖) := by
      calc |∑ i : Fin d₁, ∑ j : Fin d₁, (Real.sqrt (p i * p j))⁻¹ * (Xt i j * (starRingEnd ℂ) (Zt i j)).re|
          ≤ ∑ i : Fin d₁, |∑ j : Fin d₁, (Real.sqrt (p i * p j))⁻¹ * (Xt i j * (starRingEnd ℂ) (Zt i j)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d₁, ∑ j : Fin d₁, |(Real.sqrt (p i * p j))⁻¹ * (Xt i j * (starRingEnd ℂ) (Zt i j)).re| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d₁, ∑ j : Fin d₁,
              (Real.sqrt ((harmMean (p i) (p j))⁻¹) * ‖Xt i j‖) *
              (Real.sqrt ((arithMean (p i) (p j))⁻¹) * ‖Zt i j‖) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
            have hcoeff : (Real.sqrt (p i * p j))⁻¹ =
                Real.sqrt ((harmMean (p i) (p j))⁻¹) * Real.sqrt ((arithMean (p i) (p j))⁻¹) := by
              unfold harmMean arithMean
              rw [← Real.sqrt_mul (inv_nonneg.mpr (div_pos (mul_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j))
                (div_pos (add_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)) two_pos)).le)]
              have hprod : (p i * p j / ((p i + p j) / 2))⁻¹ * ((p i + p j) / 2)⁻¹ = (p i * p j)⁻¹ := by
                have hpadd : p i + p j ≠ 0 := (add_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)).ne'
                rw [inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ (div_ne_zero hpadd two_ne_zero), one_div]
              rw [hprod, Real.sqrt_inv]
            have hre : |(Xt i j * (starRingEnd ℂ) (Zt i j)).re| ≤ ‖Xt i j‖ * ‖Zt i j‖ := by
              calc |(Xt i j * (starRingEnd ℂ) (Zt i j)).re| ≤ ‖Xt i j * (starRingEnd ℂ) (Zt i j)‖ :=
                    Complex.abs_re_le_norm _
                _ = ‖Xt i j‖ * ‖Zt i j‖ := by rw [norm_mul, Complex.norm_conj]
            calc (Real.sqrt (p i * p j))⁻¹ * |(Xt i j * (starRingEnd ℂ) (Zt i j)).re|
                ≤ (Real.sqrt (p i * p j))⁻¹ * (‖Xt i j‖ * ‖Zt i j‖) :=
                  mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr (Real.sqrt_nonneg _))
              _ = (Real.sqrt ((harmMean (p i) (p j))⁻¹) * ‖Xt i j‖) *
                  (Real.sqrt ((arithMean (p i) (p j))⁻¹) * ‖Zt i j‖) := by rw [hcoeff]; ring
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d₁ × Fin d₁))
      (fun q => Real.sqrt ((harmMean (p q.1) (p q.2))⁻¹) * ‖Xt q.1 q.2‖)
      (fun q => Real.sqrt ((arithMean (p q.1) (p q.2))⁻¹) * ‖Zt q.1 q.2‖)
    have hL : ∑ q : Fin d₁ × Fin d₁,
        (Real.sqrt ((harmMean (p q.1) (p q.2))⁻¹) * ‖Xt q.1 q.2‖) *
        (Real.sqrt ((arithMean (p q.1) (p q.2))⁻¹) * ‖Zt q.1 q.2‖) =
        ∑ i, ∑ j, (Real.sqrt ((harmMean (p i) (p j))⁻¹) * ‖Xt i j‖) *
          (Real.sqrt ((arithMean (p i) (p j))⁻¹) * ‖Zt i j‖) := Fintype.sum_prod_type _
    have hR1 : ∑ q : Fin d₁ × Fin d₁, (Real.sqrt ((harmMean (p q.1) (p q.2))⁻¹) * ‖Xt q.1 q.2‖) ^ 2 =
        metricG_H P.mat X := by
      rw [Fintype.sum_prod_type]; unfold metricG_H metricForm; rw [dif_pos hPh]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      have hhm_nn : 0 ≤ (harmMean (p i) (p j))⁻¹ := by
        unfold harmMean arithMean
        exact inv_nonneg.mpr (div_pos (mul_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j))
          (div_pos (add_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)) two_pos)).le
      rw [mul_pow, Real.sq_sqrt hhm_nn, Complex.normSq_eq_norm_sq]
    have hR2 : ∑ q : Fin d₁ × Fin d₁, (Real.sqrt ((arithMean (p q.1) (p q.2))⁻¹) * ‖Zt q.1 q.2‖) ^ 2 =
        metricG_A P.mat (R.applyMat Y) := by
      rw [Fintype.sum_prod_type]; unfold metricG_A metricForm; rw [dif_pos hPh]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      have ham_nn : 0 ≤ (arithMean (p i) (p j))⁻¹ := by
        unfold arithMean
        exact inv_nonneg.mpr (div_pos (add_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)) two_pos).le
      rw [mul_pow, Real.sq_sqrt ham_nn, Complex.normSq_eq_norm_sq]
    rw [hL, hR1, hR2] at hcs2
    calc (∑ i : Fin d₁, ∑ j : Fin d₁, (Real.sqrt (p i * p j))⁻¹ * (Xt i j * (starRingEnd ℂ) (Zt i j)).re) ^ 2
        = |∑ i : Fin d₁, ∑ j : Fin d₁, (Real.sqrt (p i * p j))⁻¹ * (Xt i j * (starRingEnd ℂ) (Zt i j)).re| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (∑ i : Fin d₁, ∑ j : Fin d₁,
            (Real.sqrt ((harmMean (p i) (p j))⁻¹) * ‖Xt i j‖) *
            (Real.sqrt ((arithMean (p i) (p j))⁻¹) * ‖Zt i j‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ metricG_H P.mat X * metricG_A P.mat (R.applyMat Y) := hcs2
  -- Apply G_A contraction to R at Q in direction Y
  have hGA_R : metricG_A P.mat (R.applyMat Y) ≤ (Real.tanh (Δ / 4)) ^ 2 * metricG_A Q.mat Y := by
    have h := fisher_GA_contraction R hR_diam Q hQ (hR_Q.symm ▸ hP) Y hYh hYtr
    rwa [hR_Q] at h
  rw [← hpair_adj, hpair_Q] at hcs
  rw [hGA_Y] at hGA_R
  have hprod : (metricG_H Q.mat (T.applyMat X)) ^ 2 ≤
      metricG_H P.mat X * ((Real.tanh (Δ / 4)) ^ 2 * metricG_H Q.mat (T.applyMat X)) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hGA_R (hGH_nn hP X))
  have hprod' : metricG_H Q.mat (T.applyMat X) * metricG_H Q.mat (T.applyMat X) ≤
      ((Real.tanh (Δ / 4)) ^ 2 * metricG_H P.mat X) * metricG_H Q.mat (T.applyMat X) := by
    linarith
  exact le_of_mul_le_mul_right hprod' hGH_pos

/-! ### 3. Interpolation to All `c_s` and All Integral Monotone Metrics -/

/-- Exact harmonic-arithmetic interpolation identity (Section IV):
    for `0 < s < 1` and `λ = 4 s / (1 + s)^2`, `1 / c_s(u, v) = λ A(u, v) + (1 - λ) H(u, v)`. -/
lemma inv_cKernel_eq_interp {s u v : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hu : 0 < u) (hv : 0 < v) :
    let lam := 4 * s / (1 + s) ^ 2
    (cKernel s u v)⁻¹ = lam * arithMean u v + (1 - lam) * harmMean u v := by
  intro lam
  simp only [cKernel, harmMean, arithMean]
  have h1s : 1 + s ≠ 0 := by linarith
  have husv : u + s * v ≠ 0 := by nlinarith
  have hvsu : v + s * u ≠ 0 := by nlinarith
  have huv : u + v ≠ 0 := by linarith
  have hnum : (u + s * v)⁻¹ + (v + s * u)⁻¹ = (1 + s) * (u + v) / ((u + s * v) * (v + s * u)) := by
    field_simp [husv, hvsu]; ring
  rw [hnum]
  dsimp [lam]
  field_simp [h1s, husv, hvsu, huv]
  ring

/-- **Theorem 2 (contraction for every extremal kernel `c_s`, `0 ≤ s ≤ 1`):** -/
theorem fisher_cs_contraction {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) {Δ s : ℝ}
    (hT : HasProjDiameterBound T Δ)
    (hpd : ∀ ω : DensityMatrix d₁, (T.applyMat ω.mat).PosDef)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (P : DensityMatrix d₁) (hP : P.mat.PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) (hXh : X.IsHermitian) (hXtr : X.trace = 0) :
    metricForm (cKernel s) (T.applyMat P.mat) (T.applyMat X) ≤
      (Real.tanh (Δ / 4)) ^ 2 * metricForm (cKernel s) P.mat X := by
  let Q := T.applyMat P.mat
  have hQ : Q.PosDef := hpd P
  have hPh := hP.isHermitian
  have hQh := hQ.isHermitian
  rcases eq_or_lt_of_le hs0 with rfl | hs0_lt
  · -- s = 0: c_0 = 1/H
    have hL : metricForm (cKernel 0) Q (T.applyMat X) = metricG_H Q (T.applyMat X) := by
      unfold metricG_H metricForm; rw [dif_pos hQh, dif_pos hQh]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [cKernel_zero (hQ.eigenvalues_pos i) (hQ.eigenvalues_pos j)]
    have hR : metricForm (cKernel 0) P.mat X = metricG_H P.mat X := by
      unfold metricG_H metricForm; rw [dif_pos hPh, dif_pos hPh]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [cKernel_zero (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)]
    rw [hL, hR]; exact fisher_GH_contraction T hT hpd P hP X hXh hXtr
  rcases eq_or_lt_of_le hs1 with rfl | hs1_lt
  · -- s = 1: c_1 = 1/A
    have hL : metricForm (cKernel 1) Q (T.applyMat X) = metricG_A Q (T.applyMat X) := by
      unfold metricG_A metricForm; rw [dif_pos hQh, dif_pos hQh]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [cKernel_one (hQ.eigenvalues_pos i) (hQ.eigenvalues_pos j)]
    have hR : metricForm (cKernel 1) P.mat X = metricG_A P.mat X := by
      unfold metricG_A metricForm; rw [dif_pos hPh, dif_pos hPh]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [cKernel_one (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)]
    rw [hL, hR]; exact fisher_GA_contraction T hT P hP hQ X hXh hXtr
  -- 0 < s < 1: interpolate using λ = 4 s / (1 + s)^2 ∈ (0, 1)
  set lam := 4 * s / (1 + s) ^ 2
  have hlam0 : 0 < lam := div_pos (by linarith) (by positivity)
  have hlam1 : lam < 1 := by
    dsimp [lam]; rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs1_lt.ne)]
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  let UP : Matrix (Fin d₁) (Fin d₁) ℂ := hPh.eigenvectorUnitary
  have hUPL := hermitian_eigenvector_unitary_left hPh
  have hUPR := hermitian_eigenvector_unitary_right hPh
  let p : Fin d₁ → ℝ := hPh.eigenvalues
  let Xt := UPᴴ * X * UP
  have hXt_h : Xt.IsHermitian := by
    change (UPᴴ * X * UP)ᴴ = UPᴴ * X * UP
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hXh.eq, Matrix.mul_assoc]
  -- Optimal input decomposition X = Y + Z in the eigenbasis of P
  let Yt : Matrix (Fin d₁) (Fin d₁) ℂ :=
    Matrix.of fun i j => ((lam * arithMean (p i) (p j) * cKernel s (p i) (p j) : ℝ) : ℂ) * Xt i j
  let Zt : Matrix (Fin d₁) (Fin d₁) ℂ :=
    Matrix.of fun i j => (((1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j) : ℝ) : ℂ) * Xt i j
  let Y := UP * Yt * UPᴴ
  let Z := UP * Zt * UPᴴ
  have hYZ_t : Yt + Zt = Xt := by
    ext i j
    simp only [Matrix.add_apply, Yt, Zt, Matrix.of_apply, ← add_mul, ← Complex.ofReal_add]
    have hc_pos : 0 < cKernel s (p i) (p j) := by
      unfold cKernel; have hp1 := hP.eigenvalues_pos i; have hp2 := hP.eigenvalues_pos j
      exact mul_pos (by linarith) (add_pos (inv_pos.mpr (by nlinarith)) (inv_pos.mpr (by nlinarith)))
    have hsum : (lam * arithMean (p i) (p j) + (1 - lam) * harmMean (p i) (p j)) * cKernel s (p i) (p j) = 1 := by
      have hi := inv_cKernel_eq_interp hs0_lt hs1_lt (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)
      calc (lam * arithMean (p i) (p j) + (1 - lam) * harmMean (p i) (p j)) * cKernel s (p i) (p j)
          = (cKernel s (p i) (p j))⁻¹ * cKernel s (p i) (p j) := by rw [← hi]
        _ = 1 := inv_mul_cancel₀ hc_pos.ne'
    rw [hsum, Complex.ofReal_one, one_mul]
  have hYZ : Y + Z = X := by
    dsimp [Y, Z]
    rw [← Matrix.add_mul, ← Matrix.mul_add, hYZ_t]
    dsimp [Xt]
    calc UP * (UPᴴ * X * UP) * UPᴴ = (UP * UPᴴ) * X * (UP * UPᴴ) := by simp [Matrix.mul_assoc]
      _ = X := by rw [hUPR, Matrix.one_mul, Matrix.mul_one]
  have hYh : Y.IsHermitian := by
    have hYth : Yt.IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, Yt, Matrix.of_apply, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      have hji : (starRingEnd ℂ) (Xt j i) = Xt i j := by
        have := congrFun (congrFun hXt_h i) j; simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
      rw [hji, show arithMean (p j) (p i) = arithMean (p i) (p j) by unfold arithMean; ring,
        cKernel_symm, mul_comm]
    change (UP * Yt * UPᴴ)ᴴ = UP * Yt * UPᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hYth.eq, Matrix.mul_assoc]
  have hZh : Z.IsHermitian := by
    have hZth : Zt.IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, Zt, Matrix.of_apply, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      have hji : (starRingEnd ℂ) (Xt j i) = Xt i j := by
        have := congrFun (congrFun hXt_h i) j; simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
      rw [hji, show harmMean (p j) (p i) = harmMean (p i) (p j) by unfold harmMean arithMean; ring,
        cKernel_symm, mul_comm]
    change (UP * Zt * UPᴴ)ᴴ = UP * Zt * UPᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hZth.eq, Matrix.mul_assoc]
  have hdiag_c : ∀ i : Fin d₁, cKernel s (p i) (p i) = (p i)⁻¹ := by
    intro i; unfold cKernel
    have h1s : 1 + s ≠ 0 := by linarith
    have hp : p i ≠ 0 := (hP.eigenvalues_pos i).ne'
    have h1 : p i + s * p i = (1 + s) * p i := by ring
    rw [h1]; field_simp [h1s, hp]; ring
  have hYtr : Y.trace = 0 := by
    dsimp [Y]; rw [unitary_conj_trace hUPL, Matrix.trace]
    have hd : ∀ i, Yt i i = (lam : ℂ) * Xt i i := fun i => by
      simp only [Yt, Matrix.of_apply, hdiag_c i]
      have ha : arithMean (p i) (p i) = p i := by unfold arithMean; ring
      rw [ha, mul_assoc, mul_inv_cancel₀ (hP.eigenvalues_pos i).ne', mul_one]
    simp_rw [Matrix.diag, hd, ← Finset.mul_sum]
    change (lam : ℂ) * Xt.trace = 0
    have hXt_tr : Xt.trace = 0 := by dsimp [Xt]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUPR, Matrix.one_mul, hXtr]
    rw [hXt_tr, mul_zero]
  have hZtr : Z.trace = 0 := by
    have : Y.trace + Z.trace = 0 := by rw [← Matrix.trace_add, hYZ, hXtr]
    rw [hYtr, zero_add] at this; exact this
  -- Input equality: G_A(P, Y)/λ + G_H(P, Z)/(1-λ) = metricForm (cKernel s) P X
  have hUY : UPᴴ * Y * UP = Yt := by
    dsimp [Y]; calc UPᴴ * (UP * Yt * UPᴴ) * UP = (UPᴴ * UP) * Yt * (UPᴴ * UP) := by simp [Matrix.mul_assoc]
      _ = Yt := by rw [hUPL, Matrix.one_mul, Matrix.mul_one]
  have hUZ : UPᴴ * Z * UP = Zt := by
    dsimp [Z]; calc UPᴴ * (UP * Zt * UPᴴ) * UP = (UPᴴ * UP) * Zt * (UPᴴ * UP) := by simp [Matrix.mul_assoc]
      _ = Zt := by rw [hUPL, Matrix.one_mul, Matrix.mul_one]
  have hin_eq : metricG_A P.mat Y / lam + metricG_H P.mat Z / (1 - lam) = metricForm (cKernel s) P.mat X := by
    unfold metricG_A metricG_H metricForm
    rw [dif_pos hPh, dif_pos hPh, dif_pos hPh]
    dsimp only; rw [hUY, hUZ, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Yt, Zt, Matrix.of_apply, map_mul, Complex.normSq_ofReal]
    have hA_ne : arithMean (p i) (p j) ≠ 0 := (div_pos (add_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)) two_pos).ne'
    have hH_ne : harmMean (p i) (p j) ≠ 0 :=
      (div_pos (mul_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j))
        (div_pos (add_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)) two_pos)).ne'
    have hi := inv_cKernel_eq_interp hs0_lt hs1_lt (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)
    have hc_pos : 0 < cKernel s (p i) (p j) := by
      unfold cKernel; have hp1 := hP.eigenvalues_pos i; have hp2 := hP.eigenvalues_pos j
      exact mul_pos (by linarith) (add_pos (inv_pos.mpr (by nlinarith)) (inv_pos.mpr (by nlinarith)))
    have hcoeff : ((arithMean (p i) (p j))⁻¹ * ((lam * arithMean (p i) (p j) * cKernel s (p i) (p j)) *
        (lam * arithMean (p i) (p j) * cKernel s (p i) (p j)))) / lam +
        ((harmMean (p i) (p j))⁻¹ * (((1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j)) *
        ((1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j)))) / (1 - lam) = cKernel s (p i) (p j) := by
      have h1 : ((arithMean (p i) (p j))⁻¹ * ((lam * arithMean (p i) (p j) * cKernel s (p i) (p j)) *
          (lam * arithMean (p i) (p j) * cKernel s (p i) (p j)))) / lam =
          lam * arithMean (p i) (p j) * (cKernel s (p i) (p j)) ^ 2 := by
        field_simp [hA_ne, hlam0.ne']
      have h2 : ((harmMean (p i) (p j))⁻¹ * (((1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j)) *
          ((1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j)))) / (1 - lam) =
          (1 - lam) * harmMean (p i) (p j) * (cKernel s (p i) (p j)) ^ 2 := by
        field_simp [hH_ne, h1lam.ne']
      rw [h1, h2]
      calc lam * arithMean (p i) (p j) * cKernel s (p i) (p j) ^ 2 +
            (1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j) ^ 2
          = (lam * arithMean (p i) (p j) + (1 - lam) * harmMean (p i) (p j)) * cKernel s (p i) (p j) ^ 2 := by ring
        _ = (cKernel s (p i) (p j))⁻¹ * cKernel s (p i) (p j) ^ 2 := by rw [← hi]
        _ = cKernel s (p i) (p j) := by field_simp [hc_pos.ne']
    calc (arithMean (p i) (p j))⁻¹ * (lam * arithMean (p i) (p j) * cKernel s (p i) (p j) *
            (lam * arithMean (p i) (p j) * cKernel s (p i) (p j)) * Complex.normSq (Xt i j)) / lam +
          (harmMean (p i) (p j))⁻¹ * ((1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j) *
            ((1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j)) * Complex.normSq (Xt i j)) / (1 - lam)
        = (((arithMean (p i) (p j))⁻¹ * ((lam * arithMean (p i) (p j) * cKernel s (p i) (p j)) *
            (lam * arithMean (p i) (p j) * cKernel s (p i) (p j)))) / lam +
          ((harmMean (p i) (p j))⁻¹ * (((1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j)) *
            ((1 - lam) * harmMean (p i) (p j) * cKernel s (p i) (p j)))) / (1 - lam)) *
          Complex.normSq (Xt i j) := by ring
      _ = cKernel s (p i) (p j) * Complex.normSq (Xt i j) := by rw [hcoeff]
  -- Output upper bound via entrywise Titu's lemma: |u + v|^2 / (α + β) ≤ |u|^2 / α + |v|^2 / β
  have hout_le : metricForm (cKernel s) Q (T.applyMat X) ≤
      metricG_A Q (T.applyMat Y) / lam + metricG_H Q (T.applyMat Z) / (1 - lam) := by
    have hTX : T.applyMat X = T.applyMat Y + T.applyMat Z := by rw [← applyMat_add, hYZ]
    unfold metricG_A metricG_H metricForm
    rw [dif_pos hQh, dif_pos hQh, dif_pos hQh]
    dsimp only; rw [hTX, Matrix.mul_add, Matrix.add_mul, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    set α := lam * arithMean (hQh.eigenvalues i) (hQh.eigenvalues j)
    set β := (1 - lam) * harmMean (hQh.eigenvalues i) (hQh.eigenvalues j)
    have hα : 0 < α := mul_pos hlam0 (div_pos (add_pos (hQ.eigenvalues_pos i) (hQ.eigenvalues_pos j)) two_pos)
    have hβ : 0 < β := mul_pos h1lam (div_pos (mul_pos (hQ.eigenvalues_pos i) (hQ.eigenvalues_pos j))
      (div_pos (add_pos (hQ.eigenvalues_pos i) (hQ.eigenvalues_pos j)) two_pos))
    have hc_eq : cKernel s (hQh.eigenvalues i) (hQh.eigenvalues j) = (α + β)⁻¹ := by
      have hi := inv_cKernel_eq_interp hs0_lt hs1_lt (hQ.eigenvalues_pos i) (hQ.eigenvalues_pos j)
      exact (inv_eq_iff_eq_inv.mpr hi.symm).symm
    let u := ((hQh.eigenvectorUnitary : Matrix (Fin d₂) (Fin d₂) ℂ)ᴴ * T.applyMat Y *
      (hQh.eigenvectorUnitary : Matrix (Fin d₂) (Fin d₂) ℂ)) i j
    let v := ((hQh.eigenvectorUnitary : Matrix (Fin d₂) (Fin d₂) ℂ)ᴴ * T.applyMat Z *
      (hQh.eigenvectorUnitary : Matrix (Fin d₂) (Fin d₂) ℂ)) i j
    change cKernel s (hQh.eigenvalues i) (hQh.eigenvalues j) * Complex.normSq (u + v) ≤
      (arithMean (hQh.eigenvalues i) (hQh.eigenvalues j))⁻¹ * Complex.normSq u / lam +
      (harmMean (hQh.eigenvalues i) (hQh.eigenvalues j))⁻¹ * Complex.normSq v / (1 - lam)
    rw [hc_eq]
    have hR : (arithMean (hQh.eigenvalues i) (hQh.eigenvalues j))⁻¹ * Complex.normSq u / lam +
        (harmMean (hQh.eigenvalues i) (hQh.eigenvalues j))⁻¹ * Complex.normSq v / (1 - lam) =
        Complex.normSq u / α + Complex.normSq v / β := by
      dsimp [α, β]; field_simp [hlam0.ne', h1lam.ne', hα.ne', hβ.ne']
    rw [hR, inv_mul_eq_div, div_le_iff₀ (add_pos hα hβ)]
    -- (α + β) * (|u|^2 / α + |v|^2 / β) - |u + v|^2 = |√(β/α) u - √(α/β) v|^2 ≥ 0
    have hsq_nn : 0 ≤ Complex.normSq (((Real.sqrt (β / α) : ℝ) : ℂ) * u - ((Real.sqrt (α / β) : ℝ) : ℂ) * v) :=
      Complex.normSq_nonneg _
    have hexp : Complex.normSq (((Real.sqrt (β / α) : ℝ) : ℂ) * u - ((Real.sqrt (α / β) : ℝ) : ℂ) * v) =
        (α + β) * (Complex.normSq u / α + Complex.normSq v / β) - Complex.normSq (u + v) := by
      have h1 : Complex.normSq (((Real.sqrt (β / α) : ℝ) : ℂ) * u - ((Real.sqrt (α / β) : ℝ) : ℂ) * v) =
          (β / α) * Complex.normSq u + (α / β) * Complex.normSq v - 2 * (u * (starRingEnd ℂ) v).re := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
          Complex.conj_re, Complex.conj_im, mul_neg]
        have hba : Real.sqrt (β / α) * Real.sqrt (β / α) = β / α := Real.mul_self_sqrt (div_pos hβ hα).le
        have hab : Real.sqrt (α / β) * Real.sqrt (α / β) = α / β := Real.mul_self_sqrt (div_pos hα hβ).le
        have h11 : Real.sqrt (β / α) * Real.sqrt (α / β) = 1 := by
          rw [← Real.sqrt_mul (div_pos hβ hα).le, show β / α * (α / β) = 1 by field_simp [hα.ne', hβ.ne'],
            Real.sqrt_one]
        linear_combination (u.re ^ 2 + u.im ^ 2) * hba + (v.re ^ 2 + v.im ^ 2) * hab -
          2 * (u.re * v.re + u.im * v.im) * h11
      have h2 : Complex.normSq (u + v) = Complex.normSq u + Complex.normSq v + 2 * (u * (starRingEnd ℂ) v).re := by
        simp [Complex.normSq_apply, Complex.mul_re]; ring
      rw [h1, h2]; field_simp [hα.ne', hβ.ne']; ring
    linarith
  have hGA := fisher_GA_contraction T hT P hP hQ Y hYh hYtr
  have hGH := fisher_GH_contraction T hT hpd P hP Z hZh hZtr
  calc metricForm (cKernel s) Q (T.applyMat X)
      ≤ metricG_A Q (T.applyMat Y) / lam + metricG_H Q (T.applyMat Z) / (1 - lam) := hout_le
    _ ≤ ((Real.tanh (Δ / 4)) ^ 2 * metricG_A P.mat Y) / lam +
        ((Real.tanh (Δ / 4)) ^ 2 * metricG_H P.mat Z) / (1 - lam) :=
        add_le_add (div_le_div_of_nonneg_right hGA hlam0.le) (div_le_div_of_nonneg_right hGH h1lam.le)
    _ = (Real.tanh (Δ / 4)) ^ 2 * (metricG_A P.mat Y / lam + metricG_H P.mat Z / (1 - lam)) := by ring
    _ = (Real.tanh (Δ / 4)) ^ 2 * metricForm (cKernel s) P.mat X := by rw [hin_eq]

private lemma continuousOn_sum_fin {α : Type*} [Fintype α] {s : Set ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun x => ∑ i, f i x) s := by
  classical
  have : ∀ t : Finset α, ContinuousOn (fun x => ∑ i ∈ t, f i x) s := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a t ha ih =>
      have h : ContinuousOn (fun x => f a x + ∑ i ∈ t, f i x) s := (hf a).add ih
      simpa [Finset.sum_insert ha] using h
  exact this Finset.univ

private lemma continuousOn_sum_fin_complex {α : Type*} [Fintype α] {s : Set ℝ} {f : α → ℝ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun x => ∑ i, f i x) s := by
  classical
  have : ∀ t : Finset α, ContinuousOn (fun x => ∑ i ∈ t, f i x) s := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a t ha ih =>
      have h : ContinuousOn (fun x => f a x + ∑ i ∈ t, f i x) s := (hf a).add ih
      simpa [Finset.sum_insert ha] using h
  exact this Finset.univ

private lemma integrableOn_sum_finset {α : Type*} {s : Set ℝ} {f : α → ℝ → ℝ} (t : Finset α)
    (hf : ∀ i ∈ t, IntegrableOn (f i) s volume) :
    IntegrableOn (fun x => ∑ i ∈ t, f i x) s volume := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : IntegrableOn (fun x => f a x + ∑ i ∈ t, f i x) s volume := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

private lemma integrableOn_sum_fin {α : Type*} [Fintype α] {s : Set ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (f i) s volume) :
    IntegrableOn (fun x => ∑ i, f i x) s volume :=
  integrableOn_sum_finset Finset.univ fun i _ => hf i

private lemma integral_sum_fin {α : Type*} [Fintype α] {s : Set ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (f i) s volume) :
    ∫ x in s, ∑ i, f i x = ∑ i, ∫ x in s, f i x := by
  classical
  have : ∀ t : Finset α, ∫ x in s, ∑ i ∈ t, f i x = ∑ i ∈ t, ∫ x in s, f i x := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hf a) (integrableOn_sum_finset t fun i _ => hf i), ih]
  exact this Finset.univ

private lemma intervalIntegrable_sum_finset {α : Type*} {a b : ℝ} {f : α → ℝ → ℝ} (t : Finset α)
    (hf : ∀ i ∈ t, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert c t hc ih =>
    have h1 := hf c (Finset.mem_insert_self c t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hc] using h1.add h2

private lemma intervalIntegrable_sum_fin {α : Type*} [Fintype α] {a b : ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i, f i x) volume a b :=
  intervalIntegrable_sum_finset Finset.univ fun i _ => hf i

private lemma intervalIntegral_sum_fin {α : Type*} [Fintype α] {a b : ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i, f i x = ∑ i, ∫ x in a..b, f i x := by
  classical
  have : ∀ t : Finset α, ∫ x in a..b, ∑ i ∈ t, f i x = ∑ i ∈ t, ∫ x in a..b, f i x := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert c t hc ih =>
      simp_rw [Finset.sum_insert hc]
      rw [intervalIntegral.integral_add (hf c) (intervalIntegrable_sum_finset t fun i _ => hf i), ih]
  exact this Finset.univ

private lemma continuousOn_cKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {S : Set ℝ}
    (hS : ∀ s ∈ S, 0 ≤ s) : ContinuousOn (fun s : ℝ => cKernel s u v) S := by
  have h1 : ContinuousOn (fun s : ℝ => (1 + s) / 2) S :=
    ((continuous_const.add continuous_id).div_const 2).continuousOn
  have h2b : ContinuousOn (fun s : ℝ => u + s * v) S :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have h3b : ContinuousOn (fun s : ℝ => v + s * u) S :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have h2 : ContinuousOn (fun s : ℝ => (u + s * v)⁻¹) S :=
    h2b.inv₀ (fun s hs => by have := hS s hs; nlinarith)
  have h3 : ContinuousOn (fun s : ℝ => (v + s * u)⁻¹) S :=
    h3b.inv₀ (fun s hs => by have := hS s hs; nlinarith)
  exact h1.mul (h2.add h3)

private lemma continuousOn_two_div_one_add_sq {S : Set ℝ} (hS : ∀ s ∈ S, 0 ≤ s) :
    ContinuousOn (fun s : ℝ => 2 / (1 + s) ^ 2) S := by
  have hbase : ContinuousOn (fun s : ℝ => (1 + s) ^ 2) S :=
    ((continuous_const.add continuous_id).pow 2).continuousOn
  exact continuousOn_const.div hbase (fun s hs => by change (1 + s) ^ 2 ≠ 0; have := hS s hs; positivity)

/-- **Theorem 2 (general symmetric monotone Fisher metrics, eq. (2)):**
    For any finite nonnegative measure `μ` on `ℝ` (in particular any probability measure on `[0, 1]`),
    any channel `T` of projective diameter `≤ Δ` with positive definite outputs, `P > 0`, and
    traceless Hermitian `X`, `G_μ(T P, T X) ≤ tanh^2(Δ / 4) * G_μ(P, X)`. -/
theorem fisher_integral_contraction {d₁ d₂ : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (T : QuantumChannel d₁ d₂) {Δ : ℝ}
    (hT : HasProjDiameterBound T Δ)
    (hpd : ∀ ω : DensityMatrix d₁, (T.applyMat ω.mat).PosDef)
    (P : DensityMatrix d₁) (hP : P.mat.PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) (hXh : X.IsHermitian) (hXtr : X.trace = 0) :
    metricG_integral μ (T.applyMat P.mat) (T.applyMat X) ≤
      (Real.tanh (Δ / 4)) ^ 2 * metricG_integral μ P.mat X := by
  have hcont : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef) (A : Matrix (Fin d) (Fin d) ℂ),
      ContinuousOn (fun s => metricForm (cKernel s) M A) (Set.Icc 0 1) := by
    intro d M hM A
    unfold metricForm
    simp only [dif_pos hM.isHermitian]
    refine continuousOn_sum_fin fun i => continuousOn_sum_fin fun j => ?_
    exact (continuousOn_cKernel (S := Set.Icc 0 1) (hM.eigenvalues_pos i) (hM.eigenvalues_pos j) fun _ hs => hs.1).mul continuousOn_const
  have hint_L : IntegrableOn (fun s => metricForm (cKernel s) (T.applyMat P.mat) (T.applyMat X))
      (Set.Icc 0 1) μ :=
    (hcont (hpd P) (T.applyMat X)).integrableOn_Icc
  have hint_R : IntegrableOn (fun s => (Real.tanh (Δ / 4)) ^ 2 * metricForm (cKernel s) P.mat X)
      (Set.Icc 0 1) μ :=
    ((hcont hP X).integrableOn_Icc).const_mul _
  unfold metricG_integral
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_mono_on hint_L hint_R measurableSet_Icc fun s hs => ?_
  exact fisher_cs_contraction T hT hpd hs.1 hs.2 P hP X hXh hXtr

/-! ### 4. BKM Metric, Integral Formula for Umegaki Relative Entropy, and Contraction -/

/-- Elementary integrability of `u ↦ ((c + u) ^ 2)⁻¹` on `(0, ∞)` for `c > 0`. -/
private lemma integrableOn_Ioi_inv_add_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => ((c + u) ^ 2)⁻¹) (Set.Ioi 0) volume := by
  have hcont : ∀ b : ℝ, 0 ≤ b → ContinuousOn (fun u : ℝ => ((c + u) ^ 2)⁻¹) (Set.Icc 0 b) := fun b _ => by
    have hbase : ContinuousOn (fun u : ℝ => (c + u) ^ 2) (Set.Icc 0 b) :=
      ((continuous_const.add continuous_id).pow 2).continuousOn
    exact hbase.inv₀ fun u hu => pow_ne_zero 2 (by have hu0 : 0 ≤ u := hu.1; linarith)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(c + x)⁻¹) (((c + u) ^ 2)⁻¹) u := fun u hu => by
    have hpos : 0 < c + u := add_pos_of_pos_of_nonneg hc hu
    have h := (((hasDerivAt_id u).const_add c).inv hpos.ne').neg
    convert h using 1
    · funext x; simp
    · dsimp only [id]; field_simp [hpos.ne']
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_tendsto (c⁻¹) 0
    (fun b => ?_) tendsto_id ?_
  · dsimp only [id]
    by_cases hb : 0 ≤ b
    · exact (hcont b hb).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · rw [Set.Ioc_eq_empty (by linarith)]; exact integrableOn_empty
  · have htend : Tendsto (fun b : ℝ => c⁻¹ - (c + b)⁻¹) atTop (𝓝 c⁻¹) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop c tendsto_id))
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    dsimp only [id]
    have h1 : ∀ u ∈ Set.uIcc (0 : ℝ) b, ‖((c + u) ^ 2)⁻¹‖ = ((c + u) ^ 2)⁻¹ := fun u _ =>
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))
    rw [intervalIntegral.integral_congr h1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hderiv u (by rw [Set.uIcc_of_le hb] at hu; exact hu.1))
        (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]; exact (hcont b hb).integrableOn_Icc)]
    simp [add_zero]; ring

/-- Elementary integrability of `u ↦ ((a + u) * (b + u))⁻¹` on `(0, ∞)` for `a, b > 0`. -/
private lemma integrableOn_Ioi_inv_add_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => ((a + u) * (b + u))⁻¹) (Set.Ioi 0) volume := by
  let m := min a b
  have hm : 0 < m := lt_min ha hb
  refine (integrableOn_Ioi_inv_add_sq hm).mono' ?_ ?_
  · exact (((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)).inv₀
      (fun t ht => mul_ne_zero (add_pos ha ht).ne' (add_pos hb ht).ne')).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos (add_pos ha ht) (add_pos hb ht)).le), sq]
    exact inv_anti₀ (mul_pos (add_pos hm ht) (add_pos hm ht))
      (mul_le_mul (by linarith [min_le_left a b]) (by linarith [min_le_right a b])
        (add_pos hm ht).le (add_pos ha ht).le)

/-- Exact integral representation of `1 / logMean u v` as `∫_0^∞ dt / ((u + t)(v + t))`. -/
lemma inv_logMean_eq_improper_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (logMean u v)⁻¹ = ∫ t in Set.Ioi (0 : ℝ), ((u + t) * (v + t))⁻¹ := by
  by_cases huv : u = v
  · subst huv
    simp only [logMean, ↓reduceIte]
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(u + x)⁻¹) (((u + t) * (u + t))⁻¹) t := by
      intro t ht
      have hpos : 0 < u + t := add_pos_of_pos_of_nonneg hu ht
      have h := (((hasDerivAt_id t).const_add u).inv hpos.ne').neg
      convert h using 1
      · funext x; simp
      · dsimp only [id]; field_simp [hpos.ne']
    have htend : Tendsto (fun x : ℝ => -(u + x)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop u tendsto_id)).neg
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_Ioi_inv_add_mul hu hu) htend
    simpa [add_zero] using h.symm
  · unfold logMean; rw [if_neg huv, inv_div]
    -- Antiderivative of 1/((u+t)(v+t)) is (1/(v-u)) * log((u+t)/(v+t))
    let F : ℝ → ℝ := fun x => (v - u)⁻¹ * Real.log ((u + x) / (v + x))
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (((u + t) * (v + t))⁻¹) t := by
      intro t ht
      have hu' : 0 < u + t := add_pos_of_pos_of_nonneg hu ht
      have hv' : 0 < v + t := add_pos_of_pos_of_nonneg hv ht
      have hq : HasDerivAt (fun x : ℝ => (u + x) / (v + x)) ((v - u) / (v + t) ^ 2) t := by
        have h := ((hasDerivAt_id t).const_add u).div ((hasDerivAt_id t).const_add v) hv'.ne'
        convert h using 1
        · funext x; simp
        · dsimp only [id]; ring
      have hlog := hq.log (div_pos hu' hv').ne'
      convert hlog.const_mul (v - u)⁻¹ using 1
      field_simp [hvu, hu'.ne', hv'.ne']
    have htend : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (u + x) / (v + x)) atTop (𝓝 1) := by
        have h2 : Tendsto (fun x : ℝ => (u / x + 1) / (v / x + 1)) atTop (𝓝 ((0 + 1) / (0 + 1))) :=
          ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).div
            ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds) (by norm_num)
        rw [zero_add, div_one] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne', (add_pos hv hx).ne']
      have hlog : Tendsto (fun x => Real.log ((u + x) / (v + x))) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at hlog
      simpa [F] using hlog.const_mul (v - u)⁻¹
    have hint : IntegrableOn (fun t : ℝ => ((u + t) * (v + t))⁻¹) (Set.Ioi 0) volume :=
      integrableOn_Ioi_inv_add_mul hu hv
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    rw [h, zero_sub]
    dsimp [F]
    rw [add_zero, add_zero, Real.log_div hu.ne' hv.ne']
    field_simp [hvu]; ring

/-- BKM kernel `1 / logMean u v` equals `∫_0^1 (2 / (1 + s)^2) * cKernel s u v ds`. -/
lemma inv_logMean_eq_cKernel_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (logMean u v)⁻¹ = ∫ s in (0 : ℝ)..1, (2 / (1 + s) ^ 2) * cKernel s u v := by
  -- Antiderivative on [0, 1] of (2 / (1 + s)^2) * c_s(u, v) = (1/(1+s)) * (1/(u+sv) + 1/(v+su))
  -- Wait: use FTC directly!
  by_cases huv : u = v
  · subst huv
    simp only [logMean, ↓reduceIte]
    have hsimp : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (2 / (1 + s) ^ 2) * cKernel s u u = (2 / (1 + s) ^ 2) * u⁻¹ := by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs'.1
      unfold cKernel
      have h1s : 1 + s ≠ 0 := by linarith
      field_simp [h1s, hu.ne']; ring
    rw [intervalIntegral.integral_congr hsimp, intervalIntegral.integral_mul_const]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => -2 / (1 + x)) (2 / (1 + s) ^ 2) s := by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs'.1
      have h1s : 1 + s ≠ 0 := by linarith
      have h := (((hasDerivAt_id s).const_add 1).inv h1s).const_mul (-2 : ℝ)
      convert h using 1
      · funext x; simp [div_eq_mul_inv]
      · dsimp only [id]; field_simp [h1s]
    have hcont : ContinuousOn (fun s : ℝ => 2 / (1 + s) ^ 2) (Set.uIcc 0 1) :=
      continuousOn_two_div_one_add_sq fun s hs => (by rwa [Set.uIcc_of_le zero_le_one] at hs : s ∈ Set.Icc (0 : ℝ) 1).1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    norm_num
  · unfold logMean; rw [if_neg huv, inv_div]
    -- Antiderivative of (1/(1+s)) * (1/(u+sv) + 1/(v+su)) is
    -- (1/(u-v)) * (log((v + s u) / (u + s v)))!
    -- Check derivative:
    -- d/ds log((v+su)/(u+sv)) = u/(v+su) - v/(u+sv) = (u(u+sv) - v(v+su))/((v+su)(u+sv))
    -- = (u^2 - v^2)/((v+su)(u+sv)) = (u - v)(u + v)/((v+su)(u+sv)).
    -- Dividing by (u - v) gives (u + v)/((v+su)(u+sv)) = (1/(1+s)) * (1/(u+sv) + 1/(v+su))!
    -- At s = 1: log(1) = 0; at s = 0: log(v/u) = log v - log u!
    -- So F(1) - F(0) = -(log v - log u)/(u - v) = (log u - log v)/(u - v)!
    let F : ℝ → ℝ := fun s => (u - v)⁻¹ * Real.log ((v + s * u) / (u + s * v))
    have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((2 / (1 + s) ^ 2) * cKernel s u v) s := by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs'.1
      have hvsu : 0 < v + s * u := by nlinarith
      have husv : 0 < u + s * v := by nlinarith
      have h1s : 1 + s ≠ 0 := by linarith
      have hq : HasDerivAt (fun x : ℝ => (v + x * u) / (u + x * v))
          ((u * (u + s * v) - (v + s * u) * v) / (u + s * v) ^ 2) s := by
        have h1 : HasDerivAt (fun x : ℝ => v + x * u) u s := by
          simpa using ((hasDerivAt_id s).mul_const u).const_add v
        have h2 : HasDerivAt (fun x : ℝ => u + x * v) v s := by
          simpa using ((hasDerivAt_id s).mul_const v).const_add u
        exact h1.div h2 husv.ne'
      have hlog := hq.log (div_pos hvsu husv).ne'
      convert hlog.const_mul (u - v)⁻¹ using 1
      unfold cKernel
      field_simp [huv', hvsu.ne', husv.ne', h1s]
      ring
    have hcont : ContinuousOn (fun s : ℝ => (2 / (1 + s) ^ 2) * cKernel s u v) (Set.uIcc 0 1) :=
      (continuousOn_two_div_one_add_sq fun s hs => (by rwa [Set.uIcc_of_le zero_le_one] at hs : s ∈ Set.Icc (0 : ℝ) 1).1).mul
        (continuousOn_cKernel hu hv fun s hs => (by rwa [Set.uIcc_of_le zero_le_one] at hs : s ∈ Set.Icc (0 : ℝ) 1).1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [F]
    have h1 : (v + 1 * u) / (u + 1 * v) = 1 := by rw [one_mul, one_mul, add_comm, div_self (add_pos hu hv).ne']
    rw [h1, Real.log_one, mul_zero, zero_sub, zero_mul, zero_mul, add_zero, add_zero,
      Real.log_div hv.ne' hu.ne']
    field_simp [huv']; ring

/-- **BKM Fisher metric contraction:** `G_BKM(T P, T X) ≤ tanh^2(Δ / 4) * G_BKM(P, X)`. -/
theorem fisher_BKM_contraction {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) {Δ : ℝ}
    (hT : HasProjDiameterBound T Δ)
    (hpd : ∀ ω : DensityMatrix d₁, (T.applyMat ω.mat).PosDef)
    (P : DensityMatrix d₁) (hP : P.mat.PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) (hXh : X.IsHermitian) (hXtr : X.trace = 0) :
    metricG_BKM (T.applyMat P.mat) (T.applyMat X) ≤
      (Real.tanh (Δ / 4)) ^ 2 * metricG_BKM P.mat X := by
  have hBKM_eq : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef) (A : Matrix (Fin d) (Fin d) ℂ),
      metricG_BKM M A = ∫ s in (0 : ℝ)..1, (2 / (1 + s) ^ 2) * metricForm (cKernel s) M A := by
    intro d M hM A
    unfold metricG_BKM metricForm
    simp only [dif_pos hM.isHermitian]
    have hcont_ij : ∀ i j : Fin d,
        IntervalIntegrable (fun s : ℝ => (2 / (1 + s) ^ 2) * (cKernel s (hM.isHermitian.eigenvalues i)
          (hM.isHermitian.eigenvalues j) * Complex.normSq
          (((hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * A *
            (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i j))) volume 0 1 := by
      intro i j
      have hu := hM.eigenvalues_pos i; have hv := hM.eigenvalues_pos j
      refine ((continuousOn_two_div_one_add_sq fun s hs => (by rwa [Set.uIcc_of_le zero_le_one] at hs : s ∈ Set.Icc (0 : ℝ) 1).1).mul
        ((continuousOn_cKernel hu hv fun s hs => (by rwa [Set.uIcc_of_le zero_le_one] at hs : s ∈ Set.Icc (0 : ℝ) 1).1).mul
          continuousOn_const)).intervalIntegrable
    have hpull : ∀ s : ℝ, (2 / (1 + s) ^ 2) * ∑ i : Fin d, ∑ j : Fin d,
        cKernel s (hM.isHermitian.eigenvalues i) (hM.isHermitian.eigenvalues j) *
        Complex.normSq (((hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * A *
          (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i j) =
        ∑ i : Fin d, ∑ j : Fin d, (2 / (1 + s) ^ 2) *
          (cKernel s (hM.isHermitian.eigenvalues i) (hM.isHermitian.eigenvalues j) *
          Complex.normSq (((hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * A *
            (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i j)) := by
      intro s; simp_rw [Finset.mul_sum]
    simp_rw [hpull]
    rw [intervalIntegral_sum_fin (fun i => intervalIntegrable_sum_fin fun j => hcont_ij i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral_sum_fin (fun j => hcont_ij i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← mul_assoc]
    rw [intervalIntegral.integral_mul_const, inv_logMean_eq_cKernel_integral (hM.eigenvalues_pos i) (hM.eigenvalues_pos j)]
  rw [hBKM_eq (hpd P) (T.applyMat X), hBKM_eq hP X, ← intervalIntegral.integral_const_mul]
  have hint : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef) (A : Matrix (Fin d) (Fin d) ℂ),
      IntervalIntegrable (fun s : ℝ => (2 / (1 + s) ^ 2) * metricForm (cKernel s) M A) volume 0 1 := by
    intro d M hM A
    have hcontM : ContinuousOn (fun s : ℝ => metricForm (cKernel s) M A) (Set.uIcc 0 1) := by
      unfold metricForm; simp only [dif_pos hM.isHermitian]
      refine continuousOn_sum_fin fun i => continuousOn_sum_fin fun j =>
        (continuousOn_cKernel (hM.eigenvalues_pos i) (hM.eigenvalues_pos j) fun s hs =>
          (by rwa [Set.uIcc_of_le zero_le_one] at hs : s ∈ Set.Icc (0 : ℝ) 1).1).mul continuousOn_const
    exact ((continuousOn_two_div_one_add_sq fun s hs =>
      (by rwa [Set.uIcc_of_le zero_le_one] at hs : s ∈ Set.Icc (0 : ℝ) 1).1).mul hcontM).intervalIntegrable
  refine intervalIntegral.integral_mono_on zero_le_one (hint (hpd P) (T.applyMat X))
    ((hint hP X).const_mul _) fun s hs => ?_
  rw [← mul_assoc, mul_comm ((Real.tanh (Δ / 4)) ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (fisher_cs_contraction T hT hpd hs.1 hs.2 P hP X hXh hXtr) (by positivity)

/-- Scalar resolvent identity: for `p > 0`, `Real.log p = ∫_0^∞ ((1 + u)⁻¹ - (p + u)⁻¹) du`. -/
lemma log_eq_resolvent_integral {p : ℝ} (hp : 0 < p) :
    Real.log p = ∫ u in Set.Ioi (0 : ℝ), ((1 + u)⁻¹ - (p + u)⁻¹) := by
  let F : ℝ → ℝ := fun u => Real.log ((1 + u) / (p + u))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F ((1 + u)⁻¹ - (p + u)⁻¹) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have h1u : 0 < 1 + u := by linarith
    have hpu : 0 < p + u := by linarith
    have hq : HasDerivAt (fun x : ℝ => (1 + x) / (p + x)) ((p - 1) / (p + u) ^ 2) u := by
      have h := ((hasDerivAt_id u).const_add 1).div ((hasDerivAt_id u).const_add p) hpu.ne'
      convert h using 1
      · funext x; simp
      · dsimp only [id]; ring
    convert hq.log (div_pos h1u hpu).ne' using 1
    field_simp [h1u.ne', hpu.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 + x) / (p + x)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun x : ℝ => (1 / x + 1) / (p / x + 1)) atTop (𝓝 ((0 + 1) / (0 + 1))) :=
        ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).div
          ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds) (by norm_num)
      rw [zero_add, div_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne', (add_pos hp hx).ne']
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at hlog
    exact hlog
  have hint : IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - (p + u)⁻¹) (Set.Ioi 0) volume := by
    have heq : Set.EqOn (fun u : ℝ => (1 + u)⁻¹ - (p + u)⁻¹)
        (fun u : ℝ => (p - 1) * ((1 + u) * (p + u))⁻¹) (Set.Ioi 0) := by
      intro u hu
      have h1u : 0 < 1 + u := by linarith [Set.mem_Ioi.mp hu]
      have hpu : 0 < p + u := add_pos hp hu
      field_simp [h1u.ne', hpu.ne']; ring
    have hdom : IntegrableOn (fun u : ℝ => ((1 + u) * (p + u))⁻¹) (Set.Ioi 0) volume :=
      integrableOn_Ioi_inv_add_mul zero_lt_one hp
    exact IntegrableOn.congr_fun (hdom.const_mul (p - 1)) (fun u hu => (heq hu).symm) measurableSet_Ioi
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [h, zero_sub]
  dsimp [F]
  rw [add_zero, add_zero, Real.log_div one_ne_zero hp.ne', Real.log_one]; ring

/-- Matrix resolvent inverse `(P + u I)⁻¹` for `P > 0` and `u ≥ 0`. -/
def matResolvent {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) (u : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
  Matrix.diagonal (fun i => (((hP.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) *
  (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma matResolvent_mul_self {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (P + (u : ℂ) • 1) * matResolvent hP u = 1 := by
  have hPh := hP.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hPh.eigenvectorUnitary
  have hPu : P + (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      U * Matrix.diagonal (fun i => ((hPh.eigenvalues i + u : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (u : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin d => (u : ℂ)) = (u : ℂ) • 1 := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hermitian_eigenvector_unitary_right hPh]
    conv_lhs => arg 1; rw [hermitian_spectral_eq hPh]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hPu]; unfold matResolvent
  rw [unitary_conj_mul (hermitian_eigenvector_unitary_left hPh), Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (fun i : Fin d =>
      ((hPh.eigenvalues i + u : ℝ) : ℂ) * (((hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hpos : (hPh.eigenvalues i + u : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (hP.eigenvalues_pos i) hu).ne'
      simp [mul_inv_cancel₀ hpos]
    · simp [hij]
  rw [hdiag, Matrix.mul_one, hermitian_eigenvector_unitary_right hPh]

lemma matResolvent_isHermitian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) (u : ℝ) :
    (matResolvent hP u).IsHermitian := by
  unfold matResolvent Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag : Matrix.diagonal (star fun i => (((hP.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (((hP.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]

lemma matResolvent_frob_le {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) {c u : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (hPc : ∀ i, c ≤ hP.isHermitian.eigenvalues i) :
    frobNormSq (matResolvent hP u) ≤ (d : ℝ) / (c + u) ^ 2 := by
  rw [frobNormSq_eq_trace_mul_herm (matResolvent_isHermitian hP u)]
  unfold matResolvent
  rw [unitary_conj_mul (hermitian_eigenvector_unitary_left hP.isHermitian),
    Matrix.diagonal_mul_diagonal, unitary_conj_trace (hermitian_eigenvector_unitary_left hP.isHermitian),
    Matrix.trace_diagonal, Complex.re_sum]
  calc ∑ i : Fin d, ((((hP.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ) *
        (((hP.isHermitian.eigenvalues i + u)⁻¹ : ℝ) : ℂ)).re
      = ∑ i : Fin d, ((hP.isHermitian.eigenvalues i + u) ^ 2)⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re, ← sq, inv_pow]
    _ ≤ ∑ _i : Fin d, ((c + u) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun i _ => inv_anti₀ (sq_pos_of_pos (add_pos_of_pos_of_nonneg hc hu))
          (pow_le_pow_left₀ (add_pos_of_pos_of_nonneg hc hu).le (by linarith [hPc i]) 2)
    _ = (d : ℝ) / (c + u) ^ 2 := by simp [div_eq_mul_inv]

/-- Resolvent integral for `Re Tr(A * log P)` for any Hermitian `A` and `P > 0`. -/
lemma trace_mul_matNatLog_eq_resolvent_integral {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    (A * matNatLog P).trace.re =
      ∫ u in Set.Ioi (0 : ℝ),
        (A * ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent hP u)).trace.re := by
  have hPh := hP.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hPh.eigenvectorUnitary
  have hUL := hermitian_eigenvector_unitary_left hPh
  have hUR := hermitian_eigenvector_unitary_right hPh
  let At := Uᴴ * A * U
  have hL : (A * matNatLog P).trace.re = ∑ i : Fin d, (At i i).re * Real.log (hPh.eigenvalues i) := by
    unfold matNatLog matRealFunc; rw [dif_pos hPh]
    have htr : (A * (U * Matrix.diagonal (fun i => ((if 0 < hPh.eigenvalues i then Real.log (hPh.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ)).trace =
        (At * Matrix.diagonal (fun i => (Real.log (hPh.eigenvalues i) : ℂ))).trace := by
      have hdiag : Matrix.diagonal (fun i => ((if 0 < hPh.eigenvalues i then Real.log (hPh.eigenvalues i) else 0 : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => (Real.log (hPh.eigenvalues i) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij, hP.eigenvalues_pos]
      rw [hdiag]
      calc (A * (U * Matrix.diagonal (fun i => (Real.log (hPh.eigenvalues i) : ℂ)) * Uᴴ)).trace
          = ((A * (U * Matrix.diagonal (fun i => (Real.log (hPh.eigenvalues i) : ℂ)))) * Uᴴ).trace := by
            simp [Matrix.mul_assoc]
        _ = (Uᴴ * (A * (U * Matrix.diagonal (fun i => (Real.log (hPh.eigenvalues i) : ℂ))))).trace :=
            Matrix.trace_mul_comm _ Uᴴ
        _ = (At * Matrix.diagonal (fun i => (Real.log (hPh.eigenvalues i) : ℂ))).trace := by
            dsimp [At]; simp [Matrix.mul_assoc]
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hR_integrand : ∀ u : ℝ,
      (A * ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent hP u)).trace.re =
      ∑ i : Fin d, (At i i).re * ((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹) := by
    intro u
    have h1 : (((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent hP u =
        U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      unfold matResolvent
      have hI : (((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          U * Matrix.diagonal (fun _ => (((1 + u)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
        have hd : Matrix.diagonal (fun _ : Fin d => (((1 + u)⁻¹ : ℝ) : ℂ)) = (((1 + u)⁻¹ : ℝ) : ℂ) • 1 := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUR]
      rw [hI, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1]
    have htr : (A * (U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ)).trace =
        (At * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ))).trace := by
      calc (A * (U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ)).trace
          = ((A * (U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)))) * Uᴴ).trace := by
            simp [Matrix.mul_assoc]
        _ = (Uᴴ * (A * (U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ))))).trace :=
            Matrix.trace_mul_comm _ Uᴴ
        _ = _ := by dsimp [At]; simp [Matrix.mul_assoc]
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  simp_rw [hR_integrand]
  have hint_i : ∀ i : Fin d, IntegrableOn (fun u : ℝ => (At i i).re * ((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹))
      (Set.Ioi 0) volume := by
    intro i
    have hp := hP.eigenvalues_pos i
    have hdom2 : IntegrableOn (fun u : ℝ => ((1 + u) * (hPh.eigenvalues i + u))⁻¹) (Set.Ioi 0) volume :=
      integrableOn_Ioi_inv_add_mul zero_lt_one hp
    refine IntegrableOn.congr_fun (hdom2.const_mul ((At i i).re * (hPh.eigenvalues i - 1))) (fun u hu => ?_) measurableSet_Ioi
    have h1u : 0 < 1 + u := by linarith [Set.mem_Ioi.mp hu]
    have hpu : 0 < hPh.eigenvalues i + u := add_pos hp hu
    field_simp [h1u.ne', hpu.ne']; ring
  rw [integral_sum_fin hint_i, hL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, ← log_eq_resolvent_integral (hP.eigenvalues_pos i)]

/-- Derivative of `t ↦ Re Tr(A * log γ(t))` along a line segment `γ(t) = (1 - t) σ + t ρ`
    of positive definite states (with `X = ρ - σ`). -/
lemma hasDerivAt_trace_mul_matNatLog {d : ℕ} (ρ σ : DensityMatrix d)
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let γ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s => ((1 - s : ℝ) : ℂ) • σ.mat + (s : ℂ) • ρ.mat
    have hγt : (γ t).PosDef := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simpa [γ] using hσ
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · simpa [γ] using hρ
        · exact (hσ.smul (Complex.zero_lt_real.mpr (sub_pos.mpr ht1'))).add
            (hρ.smul (Complex.zero_lt_real.mpr ht0'))
    HasDerivAt (fun s => (A * matNatLog (γ s)).trace.re)
      (∫ u in Set.Ioi (0 : ℝ), (A * matResolvent hγt u * (ρ.mat - σ.mat) * matResolvent hγt u).trace.re) t := by
  intro γ hγt
  let X := ρ.mat - σ.mat
  have hXh : X.IsHermitian := by
    dsimp [X, Matrix.IsHermitian]; rw [Matrix.conjTranspose_sub, ρ.posSemidef.isHermitian.eq, σ.posSemidef.isHermitian.eq]
  have hγ_eq : ∀ s : ℝ, γ s = γ t + ((s - t : ℝ) : ℂ) • X := by
    intro s; dsimp [γ, X]; rw [smul_sub]; ext i j; simp; push_cast; ring
  -- Uniform lower eigenvalue bound on γ(s) for |s - t| ≤ δ
  obtain ⟨c, δ, hc, hδ, hpert⟩ := posDef_perturbation_bound hγt hXh
  have hγs_pd : ∀ s : ℝ, |s - t| ≤ δ → (γ s).PosDef := by
    intro s hs
    have h1 := hpert (s - t) hs
    rw [← hγ_eq s] at h1
    exact posDef_of_posSemidef_of_le (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hc)) h1
  have hγs_ev_ge : ∀ (s : ℝ) (hs : |s - t| ≤ δ) (i : Fin d), c ≤ (hγs_pd s hs).isHermitian.eigenvalues i := by
    intro s hs i
    have h1 := hpert (s - t) hs
    rw [← hγ_eq s] at h1
    have hev := hermitian_eigenvec_mulVec (hγs_pd s hs).isHermitian i
    let v := fun k => ((hγs_pd s hs).isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) k i
    have hnn := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 v)).1
    have hnorm1 : star v ⬝ᵥ v = 1 := by
      change vecInner v v = 1; rw [vecInner_self, hev.2]; norm_num
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hev.1, dotProduct_smul, smul_eq_mul, hnorm1] at hnn
    simpa using hnn
  -- Helper: submultiplicativity of Frobenius norm squared
  have hfrob_mul : ∀ M N : Matrix (Fin d) (Fin d) ℂ, frobNormSq (M * N) ≤ frobNormSq M * frobNormSq N := by
    intro M N
    unfold frobNormSq
    have hrow : ∀ i j : Fin d, Complex.normSq ((M * N) i j) ≤
        (∑ k : Fin d, Complex.normSq (M i k)) * (∑ k : Fin d, Complex.normSq (N k j)) := by
      intro i j
      rw [Complex.normSq_eq_norm_sq, Matrix.mul_apply]
      calc ‖∑ k : Fin d, M i k * N k j‖ ^ 2
          ≤ (∑ k : Fin d, ‖M i k * N k j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ k : Fin d, ‖M i k‖ * ‖N k j‖) ^ 2 := by simp_rw [norm_mul]
        _ ≤ (∑ k : Fin d, ‖M i k‖ ^ 2) * (∑ k : Fin d, ‖N k j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ k : Fin d, Complex.normSq (M i k)) * (∑ k : Fin d, Complex.normSq (N k j)) := by
            simp_rw [Complex.normSq_eq_norm_sq]
    calc ∑ i : Fin d, ∑ j : Fin d, Complex.normSq ((M * N) i j)
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            (∑ k : Fin d, Complex.normSq (M i k)) * (∑ k : Fin d, Complex.normSq (N k j)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hrow i j
      _ = (∑ i : Fin d, ∑ k : Fin d, Complex.normSq (M i k)) *
          (∑ j : Fin d, ∑ k : Fin d, Complex.normSq (N k j)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin d, ∑ k : Fin d, Complex.normSq (M i k)) *
          (∑ k : Fin d, ∑ j : Fin d, Complex.normSq (N k j)) := by
          rw [Finset.sum_comm (f := fun j k => Complex.normSq (N k j))]
  -- Resolvent difference identity: R(t, u) - R(s, u) = (s - t) • (R(s, u) * X * R(t, u))
  have hres_diff : ∀ (s : ℝ) (hs : |s - t| ≤ δ) (u : ℝ), 0 ≤ u →
      matResolvent hγt u - matResolvent (hγs_pd s hs) u =
        ((s - t : ℝ) : ℂ) • (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u) := by
    intro s hs u hu
    have hRs_l : matResolvent (hγs_pd s hs) u * (γ s + (u : ℂ) • 1) = 1 := by
      have h := congrArg Matrix.conjTranspose (matResolvent_mul_self (hγs_pd s hs) hu)
      rw [Matrix.conjTranspose_mul, (matResolvent_isHermitian (hγs_pd s hs) u).eq,
        Matrix.conjTranspose_add, (hγs_pd s hs).isHermitian.eq, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal] at h
      exact h
    have hRt_r : (γ t + (u : ℂ) • 1) * matResolvent hγt u = 1 := matResolvent_mul_self hγt hu
    have hsub : (γ s + (u : ℂ) • 1) - (γ t + (u : ℂ) • 1) = ((s - t : ℝ) : ℂ) • X := by
      rw [hγ_eq s]; abel
    calc matResolvent hγt u - matResolvent (hγs_pd s hs) u
        = 1 * matResolvent hγt u - matResolvent (hγs_pd s hs) u * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (matResolvent (hγs_pd s hs) u * (γ s + (u : ℂ) • 1)) * matResolvent hγt u -
          matResolvent (hγs_pd s hs) u * ((γ t + (u : ℂ) • 1) * matResolvent hγt u) := by
          rw [hRs_l, hRt_r]
      _ = matResolvent (hγs_pd s hs) u * ((γ s + (u : ℂ) • 1) - (γ t + (u : ℂ) • 1)) * matResolvent hγt u := by
          simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = ((s - t : ℝ) : ℂ) • (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u) := by
          rw [hsub, Matrix.mul_smul, Matrix.smul_mul]
  -- Non-dependent total integrand F s u
  let F : ℝ → ℝ → ℝ := fun s u =>
    if hs : |s - t| ≤ δ then
      (A * matResolvent (hγs_pd s hs) u * X * matResolvent hγt u).trace.re
    else 0
  have hFt : ∀ u, F t u = (A * matResolvent hγt u * X * matResolvent hγt u).trace.re := by
    intro u; dsimp [F]; rw [dif_pos (by simp [hδ.le])]
  -- Bound on ‖F s u‖ for |s - t| ≤ δ and u > 0
  let C_dom : ℝ := Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq X) * (d : ℝ)
  have hC_dom_nn : 0 ≤ C_dom := by positivity
  have hF_bound : ∀ s (hs : |s - t| ≤ δ) u, 0 ≤ u →
      |F s u| ≤ C_dom * ((c + u) ^ 2)⁻¹ := by
    intro s hs u hu
    dsimp [F]; rw [dif_pos hs]
    have hRs := matResolvent_frob_le (hγs_pd s hs) hc hu (hγs_ev_ge s hs)
    have hRt := matResolvent_frob_le hγt hc hu (hγs_ev_ge t (by simp [hδ.le]))
    have h_tr := abs_trace_mul_le_frob A (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u) hA
    rw [show A * matResolvent (hγs_pd s hs) u * X * matResolvent hγt u =
        A * (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u) by simp [Matrix.mul_assoc]]
    have hprod_le : frobNormSq (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u) ≤
        frobNormSq X * ((d : ℝ) / (c + u) ^ 2) ^ 2 := by
      calc frobNormSq (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u)
          ≤ frobNormSq (matResolvent (hγs_pd s hs) u * X) * frobNormSq (matResolvent hγt u) := hfrob_mul _ _
        _ ≤ (frobNormSq (matResolvent (hγs_pd s hs) u) * frobNormSq X) * frobNormSq (matResolvent hγt u) :=
            mul_le_mul_of_nonneg_right (hfrob_mul _ _) (frobNormSq_nonneg _)
        _ ≤ ((d : ℝ) / (c + u) ^ 2 * frobNormSq X) * ((d : ℝ) / (c + u) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hRs (frobNormSq_nonneg _)) hRt
              (frobNormSq_nonneg _) (mul_nonneg (by positivity) (frobNormSq_nonneg _))
        _ = frobNormSq X * ((d : ℝ) / (c + u) ^ 2) ^ 2 := by ring
    calc |(A * (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u)).trace.re|
        ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u)) := h_tr
      _ ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq X * ((d : ℝ) / (c + u) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) (Real.sqrt_nonneg _)
      _ = Real.sqrt (frobNormSq A) * (Real.sqrt (frobNormSq X) * ((d : ℝ) / (c + u) ^ 2)) := by
          rw [Real.sqrt_mul (frobNormSq_nonneg _), Real.sqrt_sq (by positivity)]
      _ = C_dom * ((c + u) ^ 2)⁻¹ := by dsimp [C_dom]; ring
  -- Integrability of the dominating function
  have hint_dom : IntegrableOn (fun u : ℝ => C_dom * ((c + u) ^ 2)⁻¹) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_inv_add_sq hc).const_mul C_dom
  -- Continuity of u ↦ F s u on Ioi 0 (for |s - t| ≤ δ)
  have hF_cont : ∀ s (hs : |s - t| ≤ δ), ContinuousOn (F s) (Set.Ioi 0) := by
    intro s hs
    have hres_cont : ∀ {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) (i j : Fin d),
        ContinuousOn (fun u : ℝ => matResolvent hP u i j) (Set.Ioi 0) := by
      intro P hP i j
      have hfun : (fun u : ℝ => matResolvent hP u i j) =
          fun u => ∑ k : Fin d,
            (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) i k *
            (((hP.isHermitian.eigenvalues k + u)⁻¹ : ℝ) : ℂ) *
            ((hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ k j) := by
        funext u; unfold matResolvent
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_diagonal]
      rw [hfun]
      refine continuousOn_sum_fin_complex fun k => ?_
      refine (continuousOn_const.mul ?_).mul continuousOn_const
      have hbase : ContinuousOn (fun u : ℝ => hP.isHermitian.eigenvalues k + u) (Set.Ioi 0) :=
        (continuous_const.add continuous_id).continuousOn
      exact Complex.continuous_ofReal.comp_continuousOn
        (hbase.inv₀ fun u hu => (add_pos (hP.eigenvalues_pos k) hu).ne')
    have hmat_cont : ∀ i j : Fin d,
        ContinuousOn (fun u : ℝ => (A * matResolvent (hγs_pd s hs) u * X * matResolvent hγt u) i j) (Set.Ioi 0) := by
      intro i j
      have hfun : (fun u : ℝ => (A * matResolvent (hγs_pd s hs) u * X * matResolvent hγt u) i j) =
          fun u => ∑ k3 : Fin d, ∑ k2 : Fin d, ∑ k1 : Fin d,
            A i k1 * matResolvent (hγs_pd s hs) u k1 k2 * X k2 k3 * matResolvent hγt u k3 j := by
        funext u; simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [hfun]
      refine continuousOn_sum_fin_complex fun k3 => continuousOn_sum_fin_complex fun k2 =>
        continuousOn_sum_fin_complex fun k1 =>
          (((continuousOn_const.mul (hres_cont (hγs_pd s hs) k1 k2)).mul continuousOn_const).mul
            (hres_cont hγt k3 j))
    have htr_cont : ContinuousOn (fun u : ℝ => (A * matResolvent (hγs_pd s hs) u * X * matResolvent hγt u).trace.re) (Set.Ioi 0) := by
      simp_rw [Matrix.trace, Matrix.diag, Complex.re_sum]
      exact continuousOn_sum_fin fun i => Complex.continuous_re.comp_continuousOn (hmat_cont i i)
    refine htr_cont.congr fun u _ => by dsimp [F]; rw [dif_pos hs]
  -- Pointwise convergence F s u → F t u as s → t for each u > 0
  have hF_tendsto : ∀ u ∈ Set.Ioi (0 : ℝ), Tendsto (fun s => F s u) (𝓝[≠] t) (𝓝 (F t u)) := by
    intro u hu
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K : ℝ := Real.sqrt (frobNormSq A) * frobNormSq X * ((d : ℝ) / (c + u) ^ 2) * Real.sqrt ((d : ℝ) / (c + u) ^ 2) + 1
    have hK : 0 < K := by
      have hXnn := frobNormSq_nonneg X
      have hBnn : 0 ≤ (d : ℝ) / (c + u) ^ 2 := by positivity
      have : 0 ≤ Real.sqrt (frobNormSq A) * frobNormSq X * ((d : ℝ) / (c + u) ^ 2) * Real.sqrt ((d : ℝ) / (c + u) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hXnn) hBnn) (Real.sqrt_nonneg _)
      dsimp [K]; linarith
    have hnbhd : Set.Ioo (t - min δ (ε / K)) (t + min δ (ε / K)) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [lt_min hδ (div_pos hε hK)]) (by linarith [lt_min hδ (div_pos hε hK)])
    filter_upwards [nhdsWithin_le_nhds hnbhd] with s hs_mem
    have hst_lt : |s - t| < min δ (ε / K) := by
      rw [abs_sub_lt_iff]; constructor <;> linarith [hs_mem.1, hs_mem.2]
    have hs : |s - t| ≤ δ := (lt_of_lt_of_le hst_lt (min_le_left _ _)).le
    have hst_eps : |s - t| < ε / K := lt_of_lt_of_le hst_lt (min_le_right _ _)
    rw [Real.dist_eq, hFt u]; dsimp [F]; rw [dif_pos hs]
    have hdiff_mat : A * matResolvent (hγs_pd s hs) u * X * matResolvent hγt u -
        A * matResolvent hγt u * X * matResolvent hγt u =
        -(((s - t : ℝ) : ℂ) • (A * (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X * matResolvent hγt u))) := by
      have hd := hres_diff s hs u hu0
      have hd' : matResolvent (hγs_pd s hs) u - matResolvent hγt u =
          -(((s - t : ℝ) : ℂ) • (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u)) := by
        rw [← neg_sub, hd]
      calc A * matResolvent (hγs_pd s hs) u * X * matResolvent hγt u -
            A * matResolvent hγt u * X * matResolvent hγt u
          = A * (matResolvent (hγs_pd s hs) u - matResolvent hγt u) * X * matResolvent hγt u := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = A * (-(((s - t : ℝ) : ℂ) • (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u))) * X * matResolvent hγt u := by
            rw [hd']
        _ = -(((s - t : ℝ) : ℂ) • (A * (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X * matResolvent hγt u))) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have hre_sub : (A * matResolvent (hγs_pd s hs) u * X * matResolvent hγt u).trace.re -
        (A * matResolvent hγt u * X * matResolvent hγt u).trace.re =
        -(s - t) * (A * (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X * matResolvent hγt u)).trace.re := by
      rw [← Complex.sub_re, ← Matrix.trace_sub, hdiff_mat, Matrix.trace_neg, Matrix.trace_smul,
        Complex.neg_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; ring
    rw [hre_sub, abs_mul, abs_neg]
    have hRs := matResolvent_frob_le (hγs_pd s hs) hc hu0 (hγs_ev_ge s hs)
    have hRt := matResolvent_frob_le hγt hc hu0 (hγs_ev_ge t (by simp [hδ.le]))
    have htr_le := abs_trace_mul_le_frob A
      (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X * matResolvent hγt u) hA
    have hfrob5 : frobNormSq (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X * matResolvent hγt u) ≤
        (frobNormSq X) ^ 2 * ((d : ℝ) / (c + u) ^ 2) ^ 3 := by
      set B := (d : ℝ) / (c + u) ^ 2
      have hBnn : 0 ≤ B := by positivity
      have hXnn := frobNormSq_nonneg X
      calc frobNormSq (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X * matResolvent hγt u)
          ≤ frobNormSq (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X) * frobNormSq (matResolvent hγt u) := hfrob_mul _ _
        _ ≤ (frobNormSq (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u) * frobNormSq X) * B :=
            mul_le_mul (hfrob_mul _ _) hRt (frobNormSq_nonneg _) (mul_nonneg (frobNormSq_nonneg _) hXnn)
        _ ≤ ((frobNormSq (matResolvent (hγs_pd s hs) u * X) * B) * frobNormSq X) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_trans (hfrob_mul _ _) (mul_le_mul_of_nonneg_left hRt (frobNormSq_nonneg _))) hXnn) hBnn
        _ ≤ (((B * frobNormSq X) * B) * frobNormSq X) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_trans (hfrob_mul _ _) (mul_le_mul_of_nonneg_right hRs hXnn)) hBnn) hXnn) hBnn
        _ = (frobNormSq X) ^ 2 * B ^ 3 := by ring
    have htr_le_K : |(A * (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X * matResolvent hγt u)).trace.re| ≤ K := by
      have hsq : Real.sqrt ((frobNormSq X) ^ 2 * ((d : ℝ) / (c + u) ^ 2) ^ 3) =
          frobNormSq X * ((d : ℝ) / (c + u) ^ 2) * Real.sqrt ((d : ℝ) / (c + u) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (frobNormSq_nonneg _),
          show ((d : ℝ) / (c + u) ^ 2) ^ 3 = ((d : ℝ) / (c + u) ^ 2) ^ 2 * ((d : ℝ) / (c + u) ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_assoc]
      calc |(A * (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X * matResolvent hγt u)).trace.re|
          ≤ Real.sqrt (frobNormSq A) * Real.sqrt ((frobNormSq X) ^ 2 * ((d : ℝ) / (c + u) ^ 2) ^ 3) :=
            le_trans htr_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrob5) (Real.sqrt_nonneg _))
        _ = Real.sqrt (frobNormSq A) * (frobNormSq X * ((d : ℝ) / (c + u) ^ 2) * Real.sqrt ((d : ℝ) / (c + u) ^ 2)) := by
            rw [hsq]
        _ ≤ K := by dsimp [K]; linarith
    calc |s - t| * |(A * (matResolvent (hγs_pd s hs) u * X * matResolvent hγt u * X * matResolvent hγt u)).trace.re|
        ≤ |s - t| * K := mul_le_mul_of_nonneg_left htr_le_K (abs_nonneg _)
      _ < (ε / K) * K := mul_lt_mul_of_pos_right hst_eps hK
      _ = ε := div_mul_cancel₀ ε hK.ne'
  -- Express slope as ∫ F s u for |s - t| ≤ δ, s ≠ t
  rw [hasDerivAt_iff_tendsto_slope]
  have hnbhd_δ : ∀ᶠ s in 𝓝[≠] t, |s - t| ≤ δ ∧ s ≠ t := by
    have h1 : Set.Ioo (t - δ) (t + δ) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs1 hs2
    exact ⟨(abs_sub_lt_iff.mpr ⟨by linarith [hs1.2], by linarith [hs1.1]⟩).le, hs2⟩
  have hslope_eq : ∀ᶠ s in 𝓝[≠] t,
      slope (fun s => (A * matNatLog (γ s)).trace.re) t s = ∫ u in Set.Ioi (0 : ℝ), F s u := by
    filter_upwards [hnbhd_δ] with s ⟨hs, hst⟩
    rw [slope_def_field, trace_mul_matNatLog_eq_resolvent_integral (hγs_pd s hs) A hA,
      trace_mul_matNatLog_eq_resolvent_integral hγt A hA]
    -- Integrability of both resolvent integrands
    have hint_res : ∀ (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.PosDef),
        IntegrableOn (fun u : ℝ => (A * ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent hP u)).trace.re)
          (Set.Ioi 0) volume := by
      intro P hP
      have hPh := hP.isHermitian
      let U : Matrix (Fin d) (Fin d) ℂ := hPh.eigenvectorUnitary
      let At := Uᴴ * A * U
      have heq_f : ∀ u : ℝ, (A * ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent hP u)).trace.re =
          ∑ i : Fin d, (At i i).re * ((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹) := by
        intro u
        have h1 : (((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent hP u =
            U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
          unfold matResolvent
          have hI : (((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
              U * Matrix.diagonal (fun _ => (((1 + u)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
            have hd : Matrix.diagonal (fun _ : Fin d => (((1 + u)⁻¹ : ℝ) : ℂ)) = (((1 + u)⁻¹ : ℝ) : ℂ) • 1 := by
              ext i j; by_cases h : i = j <;> simp [h]
            rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hermitian_eigenvector_unitary_right hPh]
          rw [hI, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
        rw [h1]
        have htr : (A * (U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ)).trace =
            (At * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ))).trace := by
          calc (A * (U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)) * Uᴴ)).trace
              = ((A * (U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)))) * Uᴴ).trace := by
                simp [Matrix.mul_assoc]
            _ = (Uᴴ * (A * (U * Matrix.diagonal (fun i => (((1 + u)⁻¹ - (hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ))))).trace :=
                Matrix.trace_mul_comm _ Uᴴ
            _ = _ := by dsimp [At]; simp [Matrix.mul_assoc]
        rw [htr, Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.diag, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      simp_rw [heq_f]
      refine integrableOn_sum_fin fun i => ?_
      have hp := hP.eigenvalues_pos i
      have hdom2 : IntegrableOn (fun u : ℝ => ((1 + u) * (hPh.eigenvalues i + u))⁻¹) (Set.Ioi 0) volume :=
        integrableOn_Ioi_inv_add_mul zero_lt_one hp
      refine IntegrableOn.congr_fun (hdom2.const_mul ((At i i).re * (hPh.eigenvalues i - 1))) (fun u hu => ?_) measurableSet_Ioi
      have h1u : 0 < 1 + u := by linarith [Set.mem_Ioi.mp hu]
      have hpu : 0 < hPh.eigenvalues i + u := add_pos hp hu
      field_simp [h1u.ne', hpu.ne']; ring
    rw [← MeasureTheory.integral_sub (hint_res _ (hγs_pd s hs)) (hint_res _ hγt),
      div_eq_inv_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    dsimp [F]; rw [dif_pos hs]
    have hsub_tr : (A * ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent (hγs_pd s hs) u)).trace.re -
        (A * ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent hγt u)).trace.re =
        (s - t) * (A * matResolvent (hγs_pd s hs) u * X * matResolvent hγt u).trace.re := by
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
      have hmat : ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent (hγs_pd s hs) u) -
          ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent hγt u) =
          matResolvent hγt u - matResolvent (hγs_pd s hs) u := by abel
      rw [hmat, hres_diff s hs u (Set.mem_Ioi.mp hu).le, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp [Matrix.mul_assoc]
    change (s - t)⁻¹ * ((A * ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent (hγs_pd s hs) u)).trace.re -
      (A * ((((1 + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - matResolvent hγt u)).trace.re) = _
    rw [hsub_tr, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hst), one_mul]
  -- Apply Dominated Convergence Theorem
  have hdct : Tendsto (fun s => ∫ u in Set.Ioi (0 : ℝ), F s u) (𝓝[≠] t)
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), F t u)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u => C_dom * ((c + u) ^ 2)⁻¹) ?_ ?_ hint_dom ?_
    · filter_upwards [hnbhd_δ] with s ⟨hs, _⟩
      exact (hF_cont s hs).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hnbhd_δ] with s ⟨hs, _⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hF_bound s hs u (Set.mem_Ioi.mp hu).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hF_tendsto u hu
  have hlim_eq : ∫ u in Set.Ioi (0 : ℝ), F t u =
      ∫ u in Set.Ioi (0 : ℝ), (A * matResolvent hγt u * X * matResolvent hγt u).trace.re :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => hFt u
  rw [← hlim_eq]
  exact hdct.congr' (hslope_eq.mono fun _ h => h.symm)

/-- Scalar integral `∫_0^∞ p / (p + u)^2 du = 1` for `p > 0`. -/
lemma integral_Ioi_div_add_sq {p : ℝ} (hp : 0 < p) :
    ∫ u in Set.Ioi (0 : ℝ), p * ((p + u) ^ 2)⁻¹ = 1 := by
  let F : ℝ → ℝ := fun u => -(p / (p + u))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (p * ((p + u) ^ 2)⁻¹) u := by
    intro u hu
    have hpu : p + u ≠ 0 := (add_pos_of_pos_of_nonneg hp hu).ne'
    have h1 : HasDerivAt (fun x : ℝ => p + x) 1 u := (hasDerivAt_id u).const_add p
    have h2 := h1.inv hpu
    have h3 := (h2.const_mul p).neg
    convert h3 using 1
    · funext x; dsimp [F]; ring
    · field_simp [hpu]
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => p / (p + x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop p tendsto_id)
    simpa [F] using h1.neg
  have hint : IntegrableOn (fun u : ℝ => p * ((p + u) ^ 2)⁻¹) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_inv_add_sq hp).const_mul p
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [h]; dsimp [F]; rw [add_zero, div_self hp.ne']; ring

/-- Evaluating `∫_0^∞ Re Tr(X * R(P, u) * X * R(P, u)) du = G_BKM(P, X)`. -/
lemma integral_resolvent_eq_BKM {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) :
    (∫ u in Set.Ioi (0 : ℝ), (X * matResolvent hP u * X * matResolvent hP u).trace.re) =
      metricG_BKM P X := by
  have hPh := hP.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hPh.eigenvectorUnitary
  have hUL := hermitian_eigenvector_unitary_left hPh
  have hUR := hermitian_eigenvector_unitary_right hPh
  let Xt := Uᴴ * X * U
  have hXth : Xt.IsHermitian := by
    change (Uᴴ * X * U)ᴴ = Uᴴ * X * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.eq, Matrix.mul_assoc]
  have hint_eq : ∀ u : ℝ, (X * matResolvent hP u * X * matResolvent hP u).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, ((hPh.eigenvalues i + u) * (hPh.eigenvalues j + u))⁻¹ * Complex.normSq (Xt i j) := by
    intro u
    let D := Matrix.diagonal (fun i : Fin d => (((hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ))
    have htr : (X * matResolvent hP u * X * matResolvent hP u).trace = (Xt * D * Xt * D).trace := by
      have hR : matResolvent hP u = U * D * Uᴴ := by dsimp only [matResolvent, U, D]
      rw [hR]
      calc (X * (U * D * Uᴴ) * X * (U * D * Uᴴ)).trace
          = ((X * (U * D * Uᴴ) * X * (U * D)) * Uᴴ).trace := by simp [Matrix.mul_assoc]
        _ = (Uᴴ * (X * (U * D * Uᴴ) * X * (U * D))).trace := Matrix.trace_mul_comm _ Uᴴ
        _ = (Xt * D * Xt * D).trace := by dsimp [Xt]; simp [Matrix.mul_assoc]
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal]
    have hji : Xt j i = (starRingEnd ℂ) (Xt i j) := by
      have := congrFun (congrFun hXth j) i
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
    rw [hji]
    have hnorm : Xt i j * (starRingEnd ℂ) (Xt i j) = (Complex.normSq (Xt i j) : ℂ) := Complex.mul_conj _
    have heq : Xt i j * (((hPh.eigenvalues j + u)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (Xt i j) *
        (((hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ) =
        ((((hPh.eigenvalues i + u) * (hPh.eigenvalues j + u))⁻¹ * Complex.normSq (Xt i j) : ℝ) : ℂ) := by
      calc Xt i j * (((hPh.eigenvalues j + u)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (Xt i j) *
            (((hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ)
          = (Xt i j * (starRingEnd ℂ) (Xt i j)) *
            ((((hPh.eigenvalues i + u)⁻¹ : ℝ) : ℂ) * (((hPh.eigenvalues j + u)⁻¹ : ℝ) : ℂ)) := by ring
        _ = (Complex.normSq (Xt i j) : ℂ) *
            ((((hPh.eigenvalues i + u)⁻¹ * (hPh.eigenvalues j + u)⁻¹ : ℝ) : ℂ)) := by rw [hnorm, Complex.ofReal_mul]
        _ = ((((hPh.eigenvalues i + u) * (hPh.eigenvalues j + u))⁻¹ * Complex.normSq (Xt i j) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, mul_inv]; ring_nf
    rw [heq, Complex.ofReal_re]
  simp_rw [hint_eq]
  have hint_ij : ∀ i j : Fin d, IntegrableOn
      (fun u : ℝ => ((hPh.eigenvalues i + u) * (hPh.eigenvalues j + u))⁻¹ * Complex.normSq (Xt i j))
      (Set.Ioi 0) volume := by
    intro i j
    have hdom2 : IntegrableOn (fun u : ℝ => ((hPh.eigenvalues i + u) * (hPh.eigenvalues j + u))⁻¹) (Set.Ioi 0) volume :=
      integrableOn_Ioi_inv_add_mul (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)
    exact hdom2.mul_const _
  rw [integral_sum_fin (fun i => integrableOn_sum_fin (fun j => hint_ij i j))]
  unfold metricG_BKM metricForm; rw [dif_pos hPh]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sum_fin (fun j => hint_ij i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_mul_const, ← inv_logMean_eq_improper_integral (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)]

private lemma logMean_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < logMean u v := by
  unfold logMean
  split_ifs with h
  · exact hu
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (Real.log_lt_log hu hlt))
    · exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.log_lt_log hv hgt))

/-- Helper: `t ↦ (1 - t) * G_BKM(γ(t), X)` is interval-integrable on `[0, 1]` for positive definite `ρ, σ`. -/
private lemma intervalIntegrable_bkm_segment {d : ℕ} (ρ σ : DensityMatrix d)
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    IntervalIntegrable (fun t : ℝ =>
      (1 - t) * metricG_BKM (((1 - t : ℝ) : ℂ) • σ.mat + (t : ℂ) • ρ.mat) (ρ.mat - σ.mat))
      volume 0 1 := by
  -- Follows from continuity of `metricG_BKM` along the segment (proved inside umegakiRelEnt_eq_bkm_integral).
  -- Actually we prove it directly from `hasDerivAt` + `ContinuousOn` or reuse the fact that
  -- `g'(t) = (1-t) * G_BKM(γ(t), X)` is bounded and measurable, or simply prove `ContinuousOn` once.
  -- Let's prove `IntervalIntegrable` via `ContinuousOn` on `[0, 1]` using the spectral formula!
  -- Wait: `metricG_BKM` is bounded on `[0, 1]` by `frobNormSq X / c_min` and continuous!
  -- Even simpler: we can just use `umegakiRelEnt_eq_bkm_integral`? No, we need `IntervalIntegrable` for `integral_mono`.
  let γ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => ((1 - t : ℝ) : ℂ) • σ.mat + (t : ℂ) • ρ.mat
  let X : Matrix (Fin d) (Fin d) ℂ := ρ.mat - σ.mat
  have hXh : X.IsHermitian := by
    dsimp [X, Matrix.IsHermitian]; rw [Matrix.conjTranspose_sub, ρ.posSemidef.isHermitian.eq, σ.posSemidef.isHermitian.eq]
  have hγ_pd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (γ t).PosDef := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [γ] using hσ
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa [γ] using hρ
      · exact (hσ.smul (Complex.zero_lt_real.mpr (sub_pos.mpr ht1))).add
          (hρ.smul (Complex.zero_lt_real.mpr ht0))
  -- Since `metricG_BKM (γ t) X` is bounded on `[0, 1]` and equals the derivative of a differentiable
  -- function divided by `(1 - t)`, let's just observe: `1 - t` is continuous, and for `t ∈ [0, 1]`,
  -- `metricG_BKM (γ t) X = ∫ u in Ioi 0, (X * R(t, u) * X * R(t, u)).trace.re` is the derivative of
  -- `t ↦ (X * matNatLog (γ t)).trace.re`!
  -- Wait: a derivative of a differentiable function on `[0, 1]` is ALWAYS Borel measurable (`aestronglyMeasurable`)!
  -- And it is bounded on `[0, 1]` by `frobNormSq X / c_min`!
  -- OH! That's 10 lines instead of 100!!
  have hderiv_X : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => (X * matNatLog (γ s)).trace.re) (metricG_BKM (γ t) X) t := by
    intro t ht
    have hγt := hγ_pd t (by rwa [Set.uIcc_of_le zero_le_one])
    have hd := hasDerivAt_trace_mul_matNatLog ρ σ hρ hσ X hXh ht.1 ht.2
    dsimp only [γ, X] at hd ⊢
    rwa [integral_resolvent_eq_BKM hγt X hXh] at hd
  -- Uniform lower bound on eigenvalues of γ(t) for t ∈ [0, 1]: min of min-ev(σ) and min-ev(ρ)
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : ∀ t : ℝ, (1 - t) * metricG_BKM (γ t) X = 0 := fun t => by
      unfold metricG_BKM metricForm; split_ifs
      · rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      · ring
    change IntervalIntegrable (fun t : ℝ => (1 - t) * metricG_BKM (γ t) X) volume 0 1
    simp_rw [h0]; exact intervalIntegrable_const
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    let cσ := (Finset.univ.image σ.posSemidef.isHermitian.eigenvalues).min' (Finset.univ_nonempty.image _)
    let cρ := (Finset.univ.image ρ.posSemidef.isHermitian.eigenvalues).min' (Finset.univ_nonempty.image _)
    let cmin := min cσ cρ
    have hcσ : 0 < cσ := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
        (Finset.min'_mem (Finset.univ.image σ.posSemidef.isHermitian.eigenvalues) (Finset.univ_nonempty.image _))
      dsimp [cσ]; rw [← hi]; exact hσ.eigenvalues_pos i
    have hcρ : 0 < cρ := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
        (Finset.min'_mem (Finset.univ.image ρ.posSemidef.isHermitian.eigenvalues) (Finset.univ_nonempty.image _))
      dsimp [cρ]; rw [← hi]; exact hρ.eigenvalues_pos i
    have hcmin : 0 < cmin := lt_min hcσ hcρ
    have hγ_ge : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), ∀ i : Fin d,
        cmin ≤ (hγ_pd t (by rwa [Set.uIcc_of_le zero_le_one])).isHermitian.eigenvalues i := by
      intro t ht i
      have hσ_ge : (σ.mat - (cmin : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
        have hPh := σ.posSemidef.isHermitian
        let U : Matrix (Fin d) (Fin d) ℂ := hPh.eigenvectorUnitary
        have h1 : σ.mat - (cmin : ℂ) • 1 = U * Matrix.diagonal (fun k => ((hPh.eigenvalues k - cmin : ℝ) : ℂ)) * Uᴴ := by
          have hI : (cmin : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (cmin : ℂ)) * Uᴴ := by
            have hd : Matrix.diagonal (fun _ : Fin d => (cmin : ℂ)) = (cmin : ℂ) • 1 := by ext a b; by_cases h : a = b <;> simp [h]
            rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hermitian_eigenvector_unitary_right hPh]
          conv_lhs => arg 1; rw [hermitian_spectral_eq hPh]
          rw [hI, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext a b; by_cases h : a = b <;> simp [h]
        rw [h1]
        exact (diagonal_real_posSemidef _ fun k => sub_nonneg.mpr (le_trans (min_le_left _ _)
          (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))).mul_mul_conjTranspose_same _
      have hρ_ge : (ρ.mat - (cmin : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
        have hPh := ρ.posSemidef.isHermitian
        let U : Matrix (Fin d) (Fin d) ℂ := hPh.eigenvectorUnitary
        have h1 : ρ.mat - (cmin : ℂ) • 1 = U * Matrix.diagonal (fun k => ((hPh.eigenvalues k - cmin : ℝ) : ℂ)) * Uᴴ := by
          have hI : (cmin : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (cmin : ℂ)) * Uᴴ := by
            have hd : Matrix.diagonal (fun _ : Fin d => (cmin : ℂ)) = (cmin : ℂ) • 1 := by ext a b; by_cases h : a = b <;> simp [h]
            rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hermitian_eigenvector_unitary_right hPh]
          conv_lhs => arg 1; rw [hermitian_spectral_eq hPh]
          rw [hI, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext a b; by_cases h : a = b <;> simp [h]
        rw [h1]
        exact (diagonal_real_posSemidef _ fun k => sub_nonneg.mpr (le_trans (min_le_right _ _)
          (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))).mul_mul_conjTranspose_same _
      have hcomb : (γ t - (cmin : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
        have heq : γ t - (cmin : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
            ((1 - t : ℝ) : ℂ) • (σ.mat - (cmin : ℂ) • 1) + (t : ℂ) • (ρ.mat - (cmin : ℂ) • 1) := by
          dsimp [γ]; ext a b; simp; push_cast; ring
        rw [heq]
        exact (hσ_ge.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht.2))).add
          (hρ_ge.smul (Complex.zero_le_real.mpr ht.1))
      have hev := hermitian_eigenvec_mulVec (hγ_pd t (by rwa [Set.uIcc_of_le zero_le_one])).isHermitian i
      let v := fun k => ((hγ_pd t (by rwa [Set.uIcc_of_le zero_le_one])).isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) k i
      have hnn := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hcomb).2 v)).1
      have hnorm1 : star v ⬝ᵥ v = 1 := by
        change vecInner v v = 1; rw [vecInner_self, hev.2]; norm_num
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hev.1, dotProduct_smul, smul_eq_mul, hnorm1] at hnn
      simpa using hnn
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 - t) * metricG_BKM (γ t) X‖ ≤ frobNormSq X / cmin := by
      intro t ht
      have hγt := hγ_pd t (by rwa [Set.uIcc_of_le zero_le_one])
      have hnn : 0 ≤ metricG_BKM (γ t) X := by
        unfold metricG_BKM metricForm; rw [dif_pos hγt.isHermitian]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (inv_nonneg.mpr (logMean_pos (hγt.eigenvalues_pos i) (hγt.eigenvalues_pos j)).le) (Complex.normSq_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hnn)]
      have hle1 : (1 - t) * metricG_BKM (γ t) X ≤ metricG_BKM (γ t) X := by nlinarith [ht.1]
      refine le_trans hle1 ?_
      unfold metricG_BKM metricForm; rw [dif_pos hγt.isHermitian]
      have hlog_ge : ∀ i j : Fin d, cmin ≤ logMean (hγt.isHermitian.eigenvalues i) (hγt.isHermitian.eigenvalues j) := by
        intro i j
        have hi := hγ_ge t ht i
        have hj := hγ_ge t ht j
        have hpos_i := hγt.eigenvalues_pos i
        have hpos_j := hγt.eigenvalues_pos j
        -- logMean x y ≥ min x y ≥ cmin, since 1 / logMean x y = ∫_0^∞ 1/((x+u)(y+u)) du ≤ ∫_0^∞ 1/(cmin+u)^2 du = 1/cmin
        have hinv_le : (logMean (hγt.isHermitian.eigenvalues i) (hγt.isHermitian.eigenvalues j))⁻¹ ≤ cmin⁻¹ := by
          rw [inv_logMean_eq_improper_integral hpos_i hpos_j]
          have h1 : cmin⁻¹ = ∫ u in Set.Ioi (0 : ℝ), ((cmin + u) ^ 2)⁻¹ := by
            have h := integral_Ioi_div_add_sq hcmin
            rw [MeasureTheory.integral_const_mul] at h
            exact (eq_inv_of_mul_eq_one_right h).symm
          rw [h1]
          have hint_c : IntegrableOn (fun u : ℝ => ((cmin + u) ^ 2)⁻¹) (Set.Ioi 0) volume :=
            integrableOn_Ioi_inv_add_sq hcmin
          have hint_ij : IntegrableOn (fun u : ℝ => ((hγt.isHermitian.eigenvalues i + u) * (hγt.isHermitian.eigenvalues j + u))⁻¹) (Set.Ioi 0) volume :=
            integrableOn_Ioi_inv_add_mul hpos_i hpos_j
          refine MeasureTheory.setIntegral_mono_on hint_ij hint_c measurableSet_Ioi fun u hu => ?_
          rw [sq]; exact inv_anti₀ (mul_pos (add_pos hcmin hu) (add_pos hcmin hu))
            (mul_le_mul (by linarith) (by linarith) (add_pos hcmin hu).le (add_pos hpos_i hu).le)
        exact (inv_le_inv₀ (logMean_pos hpos_i hpos_j) hcmin).mp hinv_le
      calc ∑ i : Fin d, ∑ j : Fin d,
            (logMean (hγt.isHermitian.eigenvalues i) (hγt.isHermitian.eigenvalues j))⁻¹ *
              Complex.normSq (((hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * X *
                (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i j)
          ≤ ∑ i : Fin d, ∑ j : Fin d, cmin⁻¹ *
              Complex.normSq (((hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * X *
                (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i j) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right ((inv_le_inv₀ (logMean_pos (hγt.eigenvalues_pos i) (hγt.eigenvalues_pos j)) hcmin).mpr (hlog_ge i j))
                (Complex.normSq_nonneg _)
        _ = cmin⁻¹ * frobNormSq ((hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * X *
              (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) := by
            unfold frobNormSq; simp_rw [← Finset.mul_sum]
        _ = frobNormSq X / cmin := by
            have hXh_u : ((hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * X *
                (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
              change ((hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * X *
                (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))ᴴ = _
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                hXh.eq, Matrix.mul_assoc]
            rw [frobNormSq_eq_trace_mul_herm hXh_u, frobNormSq_eq_trace_mul_herm hXh]
            have hsq : ((hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * X *
                (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
                ((hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * X *
                (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) =
                (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * (X * X) *
                (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
              have hUR := hermitian_eigenvector_unitary_right hγt.isHermitian
              calc _ = (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * X *
                    ((hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
                    (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ) * X *
                    (hγt.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by simp [Matrix.mul_assoc]
                _ = _ := by rw [hUR, Matrix.mul_one]; simp [Matrix.mul_assoc]
            rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
              hermitian_eigenvector_unitary_right hγt.isHermitian, Matrix.one_mul, div_eq_inv_mul]
    -- Measurability: `metricG_BKM (γ t) X` agrees with `deriv (fun s => (X * matNatLog (γ s)).trace.re) t` on `[0, 1]`
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 - t) * metricG_BKM (γ t) X)
        (volume.restrict (Set.uIoc 0 1)) := by
      have hmeas_deriv : Measurable (deriv (fun s : ℝ => (X * matNatLog (γ s)).trace.re)) :=
        measurable_deriv _
      have hmeas_prod : AEStronglyMeasurable (fun t : ℝ => (1 - t) * deriv (fun s => (X * matNatLog (γ s)).trace.re) t)
          (volume.restrict (Set.uIoc 0 1)) :=
        ((measurable_const.sub measurable_id).mul hmeas_deriv).aestronglyMeasurable
      refine hmeas_prod.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [(hderiv_X t ⟨ht.1.le, ht.2⟩).deriv]
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (C := frobNormSq X / cmin) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    simp only [Set.uIoc, min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    exact hbound t ⟨ht.1.le, ht.2⟩


/-- Exact BKM integral representation of Umegaki relative entropy for positive definite states:
    `D(ρ ‖ σ) = ∫_0^1 (1 - t) G_BKM((1 - t) σ + t ρ, ρ - σ) dt`. -/
theorem umegakiRelEnt_eq_bkm_integral {d : ℕ} (ρ σ : DensityMatrix d)
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    umegakiRelEnt ρ σ =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * metricG_BKM (((1 - t : ℝ) : ℂ) • σ.mat + (t : ℂ) • ρ.mat) (ρ.mat - σ.mat) := by
  let γ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => ((1 - t : ℝ) : ℂ) • σ.mat + (t : ℂ) • ρ.mat
  let X : Matrix (Fin d) (Fin d) ℂ := ρ.mat - σ.mat
  have hXh : X.IsHermitian := by
    dsimp [X, Matrix.IsHermitian]; rw [Matrix.conjTranspose_sub, ρ.posSemidef.isHermitian.eq, σ.posSemidef.isHermitian.eq]
  have hXtr : X.trace.re = 0 := by
    dsimp [X]; rw [Matrix.trace_sub, ρ.trace_one, σ.trace_one, sub_self, Complex.zero_re]
  have hγ_pd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (γ t).PosDef := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [γ] using hσ
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa [γ] using hρ
      · exact (hσ.smul (Complex.zero_lt_real.mpr (sub_pos.mpr ht1))).add
          (hρ.smul (Complex.zero_lt_real.mpr ht0))
  -- Derivative of g(t) = (1 - t) * Re Tr(X log γ(t)) + Re Tr(γ(t) log γ(t))
  let g : ℝ → ℝ := fun t =>
    (1 - t) * (X * matNatLog (γ t)).trace.re + (γ t * matNatLog (γ t)).trace.re
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g ((1 - t) * metricG_BKM (γ t) X) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at ht
    have hγt : (γ t).PosDef := hγ_pd t ht
    have hd_X := hasDerivAt_trace_mul_matNatLog ρ σ hρ hσ X hXh ht'.1 ht'.2
    have hd_σ := hasDerivAt_trace_mul_matNatLog ρ σ hρ hσ σ.mat σ.posSemidef.isHermitian ht'.1 ht'.2
    have hd_ρ := hasDerivAt_trace_mul_matNatLog ρ σ hρ hσ ρ.mat ρ.posSemidef.isHermitian ht'.1 ht'.2
    -- Rewrite (γ s * log γ s).trace.re = (1 - s) * (σ * log γ s).trace.re + s * (ρ * log γ s).trace.re
    have hΦ_eq : (fun s => (γ s * matNatLog (γ s)).trace.re) =
        fun s => (1 - s) * (σ.mat * matNatLog (γ s)).trace.re + s * (ρ.mat * matNatLog (γ s)).trace.re := by
      funext s; dsimp [γ]
      rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
        Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero]
    have hd_1ms : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · funext s; simp
      · ring
    have hd_Φ : HasDerivAt (fun s => (γ s * matNatLog (γ s)).trace.re)
        ((X * matNatLog (γ t)).trace.re +
          (1 - t) * (∫ u in Set.Ioi (0 : ℝ), (σ.mat * matResolvent hγt u * X * matResolvent hγt u).trace.re) +
          t * (∫ u in Set.Ioi (0 : ℝ), (ρ.mat * matResolvent hγt u * X * matResolvent hγt u).trace.re)) t := by
      rw [hΦ_eq]
      have h1 := (hd_1ms.mul hd_σ).add ((hasDerivAt_id t).mul hd_ρ)
      convert h1 using 1
      · funext s; simp [γ]
      · have hXlog : (X * matNatLog (γ t)).trace.re =
            (ρ.mat * matNatLog (γ t)).trace.re - (σ.mat * matNatLog (γ t)).trace.re := by
          dsimp [X]; rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
        dsimp only [id, γ, X] at hXlog ⊢
        rw [hXlog]; ring
    -- Show the combined resolvent integral for γ(t) equals X.trace.re = 0
    have hint_comb : (1 - t) * (∫ u in Set.Ioi (0 : ℝ), (σ.mat * matResolvent hγt u * X * matResolvent hγt u).trace.re) +
        t * (∫ u in Set.Ioi (0 : ℝ), (ρ.mat * matResolvent hγt u * X * matResolvent hγt u).trace.re) = 0 := by
      -- Both integrands are integrable by the exact same bound as in hasDerivAt_trace_mul_matNatLog
      have hint_M : ∀ (M : Matrix (Fin d) (Fin d) ℂ), M.IsHermitian →
          IntegrableOn (fun u : ℝ => (M * matResolvent hγt u * X * matResolvent hγt u).trace.re) (Set.Ioi 0) volume := by
        intro M hM
        have hγh := hγt.isHermitian
        let U : Matrix (Fin d) (Fin d) ℂ := hγh.eigenvectorUnitary
        let Mt := Uᴴ * M * U
        let Xt := Uᴴ * X * U
        have heq_f : ∀ u : ℝ, (M * matResolvent hγt u * X * matResolvent hγt u).trace.re =
            ∑ i : Fin d, ∑ j : Fin d,
              ((hγh.eigenvalues i + u) * (hγh.eigenvalues j + u))⁻¹ * (Mt i j * Xt j i).re := by
          intro u
          let D := Matrix.diagonal (fun i : Fin d => (((hγh.eigenvalues i + u)⁻¹ : ℝ) : ℂ))
          have htr : (M * matResolvent hγt u * X * matResolvent hγt u).trace = (Mt * D * Xt * D).trace := by
            have hR : matResolvent hγt u = U * D * Uᴴ := by dsimp only [matResolvent, U, D]
            rw [hR]
            calc (M * (U * D * Uᴴ) * X * (U * D * Uᴴ)).trace
                = ((M * (U * D * Uᴴ) * X * (U * D)) * Uᴴ).trace := by simp [Matrix.mul_assoc]
              _ = (Uᴴ * (M * (U * D * Uᴴ) * X * (U * D))).trace := Matrix.trace_mul_comm _ Uᴴ
              _ = (Mt * D * Xt * D).trace := by dsimp [Mt, Xt]; simp [Matrix.mul_assoc]
          rw [htr, Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.diag, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_diagonal]
          have hmul : Mt i j * (((hγh.eigenvalues j + u)⁻¹ : ℝ) : ℂ) * Xt j i *
              (((hγh.eigenvalues i + u)⁻¹ : ℝ) : ℂ) =
              ((((hγh.eigenvalues i + u) * (hγh.eigenvalues j + u))⁻¹ : ℝ) : ℂ) * (Mt i j * Xt j i) := by
            rw [mul_inv, Complex.ofReal_mul]; ring
          rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp_rw [heq_f]
        refine integrableOn_sum_fin fun i => integrableOn_sum_fin fun j => ?_
        exact (integrableOn_Ioi_inv_add_mul (hγt.eigenvalues_pos i) (hγt.eigenvalues_pos j)).mul_const _
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add ((hint_M _ σ.posSemidef.isHermitian).const_mul _)
          ((hint_M _ ρ.posSemidef.isHermitian).const_mul _)]
      have hcomb_eq : ∀ u : ℝ,
          (1 - t) * (σ.mat * matResolvent hγt u * X * matResolvent hγt u).trace.re +
          t * (ρ.mat * matResolvent hγt u * X * matResolvent hγt u).trace.re =
          (γ t * matResolvent hγt u * X * matResolvent hγt u).trace.re := by
        intro u; dsimp [γ]
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
          Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero]
      simp_rw [hcomb_eq]
      -- Evaluate in eigenbasis of γ(t)
      have hγh := hγt.isHermitian
      let U : Matrix (Fin d) (Fin d) ℂ := hγh.eigenvectorUnitary
      let Xt := Uᴴ * X * U
      have hdiag_eq : ∀ u : ℝ, (γ t * matResolvent hγt u * X * matResolvent hγt u).trace.re =
          ∑ i : Fin d, (Xt i i).re * (hγh.eigenvalues i * ((hγh.eigenvalues i + u) ^ 2)⁻¹) := by
        intro u
        let D1 := Matrix.diagonal (fun i : Fin d => (hγh.eigenvalues i : ℂ))
        let D2 := Matrix.diagonal (fun i : Fin d => (((hγh.eigenvalues i + u)⁻¹ : ℝ) : ℂ))
        have htr : (γ t * matResolvent hγt u * X * matResolvent hγt u).trace = (D1 * D2 * Xt * D2).trace := by
          have hR : matResolvent hγt u = U * D2 * Uᴴ := by dsimp only [matResolvent, U, D2]
          conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [hermitian_spectral_eq hγh]
          rw [hR]
          calc (U * D1 * Uᴴ * (U * D2 * Uᴴ) * X * (U * D2 * Uᴴ)).trace
              = ((U * D1 * Uᴴ * (U * D2 * Uᴴ) * X * (U * D2)) * Uᴴ).trace := by simp [Matrix.mul_assoc]
            _ = (Uᴴ * (U * D1 * Uᴴ * (U * D2 * Uᴴ) * X * (U * D2))).trace := Matrix.trace_mul_comm _ Uᴴ
            _ = (D1 * D2 * Xt * D2).trace := by
                dsimp [Xt]
                have hUL := hermitian_eigenvector_unitary_left hγh
                calc (Uᴴ * (U * D1 * Uᴴ * (U * D2 * Uᴴ) * X * (U * D2))).trace
                    = ((Uᴴ * U) * D1 * (Uᴴ * U) * D2 * (Uᴴ * X * U) * D2).trace := by simp [Matrix.mul_assoc]
                  _ = (D1 * D2 * (Uᴴ * X * U) * D2).trace := by rw [hUL, Matrix.one_mul, Matrix.mul_one]
        rw [htr, Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdiag : (D1 * D2 * Xt * D2) i i =
            (hγh.eigenvalues i : ℂ) * (((hγh.eigenvalues i + u)⁻¹ : ℝ) : ℂ) * Xt i i *
              (((hγh.eigenvalues i + u)⁻¹ : ℝ) : ℂ) := by
          dsimp [D1, D2]
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul]
        rw [Matrix.diag, hdiag]
        have heq : (hγh.eigenvalues i : ℂ) * (((hγh.eigenvalues i + u)⁻¹ : ℝ) : ℂ) * Xt i i *
            (((hγh.eigenvalues i + u)⁻¹ : ℝ) : ℂ) =
            (((hγh.eigenvalues i * ((hγh.eigenvalues i + u) ^ 2)⁻¹ : ℝ) : ℂ)) * Xt i i := by
          rw [sq, mul_inv]; push_cast; ring
        rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      simp_rw [hdiag_eq]
      have hint_i : ∀ i : Fin d, IntegrableOn
          (fun u : ℝ => (Xt i i).re * (hγh.eigenvalues i * ((hγh.eigenvalues i + u) ^ 2)⁻¹)) (Set.Ioi 0) volume := by
        intro i
        exact ((integrableOn_Ioi_inv_add_sq (hγt.eigenvalues_pos i)).const_mul _).const_mul _
      rw [integral_sum_fin hint_i]
      have hsum_eq : ∑ i : Fin d, ∫ u in Set.Ioi (0 : ℝ),
          (Xt i i).re * (hγh.eigenvalues i * ((hγh.eigenvalues i + u) ^ 2)⁻¹) =
          ∑ i : Fin d, (Xt i i).re := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_const_mul, integral_Ioi_div_add_sq (hγt.eigenvalues_pos i), mul_one]
      rw [hsum_eq, ← Complex.re_sum]
      change Xt.trace.re = 0
      dsimp [Xt]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hermitian_eigenvector_unitary_right hγh, Matrix.one_mul]
      exact hXtr
    rw [add_assoc, hint_comb, add_zero] at hd_Φ
    have hd_g := (hd_1ms.mul hd_X).add hd_Φ
    convert hd_g using 1
    rw [integral_resolvent_eq_BKM hγt X hXh]; ring
  -- Apply Fundamental Theorem of Calculus
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (intervalIntegrable_bkm_segment ρ σ hρ hσ)
  rw [hftc]
  dsimp [g, γ, X]
  simp only [sub_self, zero_mul, zero_add, sub_zero, one_mul, Complex.ofReal_one, Complex.ofReal_zero,
    one_smul, zero_smul, add_zero, zero_add]
  unfold umegakiRelEnt
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re]
  ring

/-- **Theorem 2 (Umegaki contraction for positive definite states):**
    If `T` has projective diameter `≤ Δ` and positive definite outputs, then for `ρ, σ > 0`,
    `D(T ρ ‖ T σ) ≤ tanh^2(Δ / 4) * D(ρ ‖ σ)`. -/
theorem umegaki_contraction_posDef {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) {Δ : ℝ}
    (hT : HasProjDiameterBound T Δ)
    (hpd : ∀ ω : DensityMatrix d₁, (T.applyMat ω.mat).PosDef)
    (ρ σ : DensityMatrix d₁) (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    umegakiRelEnt (applyDensity T ρ) (applyDensity T σ) ≤
      (Real.tanh (Δ / 4)) ^ 2 * umegakiRelEnt ρ σ := by
  let Tρ : DensityMatrix d₂ := applyDensity T ρ
  let Tσ : DensityMatrix d₂ := applyDensity T σ
  rw [umegakiRelEnt_eq_bkm_integral Tρ Tσ (hpd ρ) (hpd σ),
      umegakiRelEnt_eq_bkm_integral ρ σ hρ hσ,
      ← intervalIntegral.integral_const_mul]
  have hintL := intervalIntegrable_bkm_segment Tρ Tσ (hpd ρ) (hpd σ)
  have hintR := (intervalIntegrable_bkm_segment ρ σ hρ hσ).const_mul ((Real.tanh (Δ / 4)) ^ 2)
  refine intervalIntegral.integral_mono_on zero_le_one hintL hintR fun t ht => ?_
  let γt_mat : Matrix (Fin d₁) (Fin d₁) ℂ := ((1 - t : ℝ) : ℂ) • σ.mat + (t : ℂ) • ρ.mat
  have hγt_pd : γt_mat.PosDef := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [γt_mat] using hσ
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa [γt_mat] using hρ
      · exact (hσ.smul (Complex.zero_lt_real.mpr (sub_pos.mpr ht1))).add
          (hρ.smul (Complex.zero_lt_real.mpr ht0))
  let γt : DensityMatrix d₁ :=
    { mat := γt_mat
      posSemidef := hγt_pd.posSemidef
      trace_one := by
        dsimp [γt_mat]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, σ.trace_one,
          ρ.trace_one, Complex.real_smul, Complex.real_smul, mul_one, mul_one]; push_cast; ring }
  have hTγ : T.applyMat γt.mat = ((1 - t : ℝ) : ℂ) • Tσ.mat + (t : ℂ) • Tρ.mat := by
    change T.applyMat (((1 - t : ℝ) : ℂ) • σ.mat + (t : ℂ) • ρ.mat) = _
    rw [applyMat_add, applyMat_smul, applyMat_smul]; rfl
  have hTX : T.applyMat (ρ.mat - σ.mat) = Tρ.mat - Tσ.mat := by
    rw [applyMat_sub]; rfl
  have hXh : (ρ.mat - σ.mat).IsHermitian := by
    change (ρ.mat - σ.mat)ᴴ = ρ.mat - σ.mat
    rw [Matrix.conjTranspose_sub, ρ.posSemidef.isHermitian.eq, σ.posSemidef.isHermitian.eq]
  have hXtr : (ρ.mat - σ.mat).trace = 0 := by
    rw [Matrix.trace_sub, ρ.trace_one, σ.trace_one, sub_self]
  have hbkm := fisher_BKM_contraction T hT hpd γt hγt_pd (ρ.mat - σ.mat) hXh hXtr
  rw [hTγ, hTX] at hbkm
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  calc (1 - t) * metricG_BKM (((1 - t : ℝ) : ℂ) • Tσ.mat + (t : ℂ) • Tρ.mat) (Tρ.mat - Tσ.mat)
      ≤ (1 - t) * ((Real.tanh (Δ / 4)) ^ 2 * metricG_BKM γt.mat (ρ.mat - σ.mat)) :=
        mul_le_mul_of_nonneg_left hbkm h1mt
    _ = (Real.tanh (Δ / 4)) ^ 2 * ((1 - t) * metricG_BKM γt.mat (ρ.mat - σ.mat)) := by ring

/-- Convexity of the negative von Neumann entropy `A ↦ Re Tr(A log A)` on PSD matrices,
    proved via finite Jensen's inequality for `x ↦ x log x` in the eigenbasis. -/
lemma negVonNeumannNat_convex {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    negVonNeumannNat (((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B) ≤
      (1 - t) * negVonNeumannNat A + t * negVonNeumannNat B := by
  let C := ((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B
  have hC : C.PosSemidef :=
    (hA.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht1))).add
      (hB.smul (Complex.zero_le_real.mpr ht0))
  have hCh := hC.isHermitian
  have hAh := hA.isHermitian
  have hBh := hB.isHermitian
  -- Spectral formula for negVonNeumannNat: ∑ i, λ_i * log λ_i
  have hspec : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef),
      negVonNeumannNat M = ∑ i : Fin d, hM.isHermitian.eigenvalues i * Real.log (hM.isHermitian.eigenvalues i) := by
    intro M hM
    unfold negVonNeumannNat matNatLog matRealFunc
    rw [dif_pos hM.isHermitian]
    let U : Matrix (Fin d) (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary
    have hUL := hermitian_eigenvector_unitary_left hM.isHermitian
    conv_lhs => arg 1; arg 1; arg 1; rw [hermitian_spectral_eq hM.isHermitian]
    rw [unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal, unitary_conj_trace hUL,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    dsimp only
    by_cases hp : 0 < hM.isHermitian.eigenvalues i
    · rw [if_pos hp]
    · have h0 : hM.isHermitian.eigenvalues i = 0 :=
        le_antisymm (not_lt.mp hp) (hM.eigenvalues_nonneg i)
      rw [if_neg hp, h0]; simp
  rw [hspec hC, hspec hA, hspec hB]
  -- Eigenbasis of C: u_i
  let UC : Matrix (Fin d) (Fin d) ℂ := hCh.eigenvectorUnitary
  let u : Fin d → (Fin d → ℂ) := fun i k => UC k i
  have hu_ev : ∀ i : Fin d, hCh.eigenvalues i = (star (u i) ⬝ᵥ C.mulVec (u i)).re := by
    intro i
    have hev := hermitian_eigenvec_mulVec hCh i
    have hnorm1 : star (u i) ⬝ᵥ u i = 1 := by
      change vecInner (u i) (u i) = 1
      rw [vecInner_self, hev.2]; norm_num
    rw [hev.1, dotProduct_smul, smul_eq_mul, hnorm1, mul_one, Complex.ofReal_re]
  have hu_lin : ∀ i : Fin d, hCh.eigenvalues i =
      (1 - t) * (star (u i) ⬝ᵥ A.mulVec (u i)).re + t * (star (u i) ⬝ᵥ B.mulVec (u i)).re := by
    intro i; rw [hu_ev i]
    dsimp [C]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero]
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x * Real.log x) := Real.convexOn_mul_log
  -- Step 1: 2-point convexity for each i
  have hstep1 : ∑ i : Fin d, hCh.eigenvalues i * Real.log (hCh.eigenvalues i) ≤
      (1 - t) * (∑ i : Fin d, (star (u i) ⬝ᵥ A.mulVec (u i)).re * Real.log (star (u i) ⬝ᵥ A.mulVec (u i)).re) +
      t * (∑ i : Fin d, (star (u i) ⬝ᵥ B.mulVec (u i)).re * Real.log (star (u i) ⬝ᵥ B.mulVec (u i)).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hu_lin i]
    have ha_nn : 0 ≤ (star (u i) ⬝ᵥ A.mulVec (u i)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (u i))).1
    have hb_nn : 0 ≤ (star (u i) ⬝ᵥ B.mulVec (u i)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (u i))).1
    exact hconv.2 ha_nn hb_nn (sub_nonneg.mpr ht1) ht0 (by ring)
  -- Step 2: Schur-Horn / Peierls-Bogoliubov Jensen in any orthonormal basis:
  -- ∑ i f(⟨u_i, M u_i⟩) ≤ ∑ j f(μ_j) for any PSD M
  have hjensen : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef),
      ∑ i : Fin d, (star (u i) ⬝ᵥ M.mulVec (u i)).re * Real.log (star (u i) ⬝ᵥ M.mulVec (u i)).re ≤
      ∑ j : Fin d, hM.isHermitian.eigenvalues j * Real.log (hM.isHermitian.eigenvalues j) := by
    intro M hM
    let UM : Matrix (Fin d) (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary
    let W : Matrix (Fin d) (Fin d) ℂ := UMᴴ * UC
    have hW_unitL : Wᴴ * W = 1 := by
      dsimp [W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc UCᴴ * UM * (UMᴴ * UC) = UCᴴ * (UM * UMᴴ) * UC := by simp [Matrix.mul_assoc]
        _ = UCᴴ * UC := by rw [hermitian_eigenvector_unitary_right hM.isHermitian, Matrix.mul_one]
        _ = 1 := hermitian_eigenvector_unitary_left hCh
    have hW_unitR : W * Wᴴ = 1 := by
      dsimp [W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc UMᴴ * UC * (UCᴴ * UM) = UMᴴ * (UC * UCᴴ) * UM := by simp [Matrix.mul_assoc]
        _ = UMᴴ * UM := by rw [hermitian_eigenvector_unitary_right hCh, Matrix.mul_one]
        _ = 1 := hermitian_eigenvector_unitary_left hM.isHermitian
    have hcol_sum : ∀ i : Fin d, ∑ j : Fin d, Complex.normSq (W j i) = 1 := by
      intro i
      have h := congrFun (congrFun hW_unitL i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      have hre := congrArg Complex.re h
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hrow_sum : ∀ j : Fin d, ∑ i : Fin d, Complex.normSq (W j i) = 1 := by
      intro j
      have h := congrFun (congrFun hW_unitR j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      have hre := congrArg Complex.re h
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hquad : ∀ i : Fin d, (star (u i) ⬝ᵥ M.mulVec (u i)).re =
        ∑ j : Fin d, Complex.normSq (W j i) * hM.isHermitian.eigenvalues j := by
      intro i
      have h1 : star (u i) ⬝ᵥ M.mulVec (u i) = (UCᴴ * M * UC) i i := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, u, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have h2 : UCᴴ * M * UC = Wᴴ * Matrix.diagonal (fun j => (hM.isHermitian.eigenvalues j : ℂ)) * W := by
        conv_lhs => arg 1; arg 2; rw [hermitian_spectral_eq hM.isHermitian]
        dsimp [W, UM]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp [Matrix.mul_assoc]
      rw [h1, h2, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      have heq : (starRingEnd ℂ) (W j i) * (hM.isHermitian.eigenvalues j : ℂ) * W j i =
          ((Complex.normSq (W j i) * hM.isHermitian.eigenvalues j : ℝ) : ℂ) := by
        calc (starRingEnd ℂ) (W j i) * (hM.isHermitian.eigenvalues j : ℂ) * W j i
            = (W j i * (starRingEnd ℂ) (W j i)) * (hM.isHermitian.eigenvalues j : ℂ) := by ring
          _ = (Complex.normSq (W j i) : ℂ) * (hM.isHermitian.eigenvalues j : ℂ) := by rw [Complex.mul_conj]
          _ = _ := by rw [Complex.ofReal_mul]
      rw [show star (W j i) = (starRingEnd ℂ) (W j i) from rfl, heq, Complex.ofReal_re]
    calc ∑ i : Fin d, (star (u i) ⬝ᵥ M.mulVec (u i)).re * Real.log (star (u i) ⬝ᵥ M.mulVec (u i)).re
        ≤ ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (W j i) *
            (hM.isHermitian.eigenvalues j * Real.log (hM.isHermitian.eigenvalues j)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hquad i]
          exact hconv.map_sum_le (fun j _ => Complex.normSq_nonneg _) (hcol_sum i)
            (fun j _ => hM.eigenvalues_nonneg j)
      _ = ∑ j : Fin d, (∑ i : Fin d, Complex.normSq (W j i)) *
            (hM.isHermitian.eigenvalues j * Real.log (hM.isHermitian.eigenvalues j)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin d, hM.isHermitian.eigenvalues j * Real.log (hM.isHermitian.eigenvalues j) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hrow_sum j, one_mul]
  exact le_trans hstep1 (add_le_add (mul_le_mul_of_nonneg_left (hjensen hA) (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left (hjensen hB) ht0))

/-- Invariance of `Re Tr(ρ (log ρ - log σ))` under isometric conjugation `M ↦ V * M * Vᴴ` (`Vᴴ * V = 1`). -/
lemma umegakiRelEnt_isometry_conj {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℂ) (hV : Vᴴ * V = 1)
    {ρ σ : Matrix (Fin r) (Fin r) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ((V * ρ * Vᴴ) * (matNatLog (V * ρ * Vᴴ) - matNatLog (V * σ * Vᴴ))).trace.re =
      (ρ * (matNatLog ρ - matNatLog σ)).trace.re := by
  -- Helper: matRealFunc f (V * M * Vᴴ) = V * matRealFunc f M * Vᴴ whenever f 0 = 0
  have hfunc : ∀ (f : ℝ → ℝ) (hf0 : f 0 = 0) {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.PosSemidef),
      matRealFunc f (V * M * Vᴴ) = V * matRealFunc f M * Vᴴ := by
    intro f hf0 M hM
    -- Compare via polynomials? No, compare directly on eigenvectors or via:
    -- Let A = V * M * Vᴴ (Hermitian). For any eigenvector v of A with eigenvalue λ:
    -- Case λ ≠ 0: Vᴴ v is an eigenvector of M with eigenvalue λ, and V * Vᴴ v = v!
    -- Wait: even simpler! `matNatLog (V * M * Vᴴ) = V * matNatLog M * Vᴴ` is proved by checking
    -- both sides act identically on every eigenvector of `V * M * Vᴴ`!
    -- Wait: we only need `(V * ρ * Vᴴ * matNatLog (V * M * Vᴴ)).trace = (ρ * matNatLog M).trace`!
    -- Let's prove `matRealFunc f (V * M * Vᴴ) = V * matRealFunc f M * Vᴴ` directly by checking
    -- `A * u = λ • u → (V * matRealFunc f M * Vᴴ) * u = f(λ) • u` for every eigenvector `u` of `A`!
    let A := V * M * Vᴴ
    have hA : A.PosSemidef := hM.mul_mul_conjTranspose_same V
    have hAh := hA.isHermitian
    have hMh := hM.isHermitian
    let UA : Matrix (Fin d) (Fin d) ℂ := hAh.eigenvectorUnitary
    let UM : Matrix (Fin r) (Fin r) ℂ := hMh.eigenvectorUnitary
    -- Show UAᴴ * (V * matRealFunc f M * Vᴴ) * UA = diagonal (fun i => f (hAh.eigenvalues i))
    have hdiag : UAᴴ * (V * matRealFunc f M * Vᴴ) * UA =
        Matrix.diagonal (fun i : Fin d => (f (hAh.eigenvalues i) : ℂ)) := by
      -- For each i, let u_i = col i of UA. It suffices to show
      -- (V * matRealFunc f M * Vᴴ) *ᵥ u_i = f(λ_i) • u_i
      have hact : ∀ i : Fin d, (V * matRealFunc f M * Vᴴ).mulVec (fun k => UA k i) =
          (f (hAh.eigenvalues i) : ℂ) • (fun k => UA k i) := by
        intro i
        let u : Fin d → ℂ := fun k => UA k i
        have hu : A.mulVec u = (hAh.eigenvalues i : ℂ) • u := (hermitian_eigenvec_mulVec hAh i).1
        -- Let w = Vᴴ *ᵥ u. Then M *ᵥ w = λ_i • w!
        let w : Fin r → ℂ := Vᴴ.mulVec u
        have hw_ev : M.mulVec w = (hAh.eigenvalues i : ℂ) • w := by
          dsimp [w]
          calc M.mulVec (Vᴴ.mulVec u) = (1 * M * Vᴴ).mulVec u := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = (Vᴴ * (V * M * Vᴴ)).mulVec u := by rw [← hV]; simp [Matrix.mul_assoc]
            _ = Vᴴ.mulVec (A.mulVec u) := by rw [← Matrix.mulVec_mulVec]
            _ = Vᴴ.mulVec ((hAh.eigenvalues i : ℂ) • u) := by rw [hu]
            _ = (hAh.eigenvalues i : ℂ) • Vᴴ.mulVec u := Matrix.mulVec_smul _ _ _
        -- Therefore (matRealFunc f M) *ᵥ w = f(λ_i) • w!
        have hfw : (matRealFunc f M).mulVec w = (f (hAh.eigenvalues i) : ℂ) • w := by
          unfold matRealFunc; rw [dif_pos hMh]
          have hUL := hermitian_eigenvector_unitary_left hMh
          have hUR := hermitian_eigenvector_unitary_right hMh
          -- Let z = UMᴴ *ᵥ w. Then for each j, μ_j * z_j = λ_i * z_j, so either μ_j = λ_i or z_j = 0!
          let z : Fin r → ℂ := UMᴴ.mulVec w
          have hz : ∀ j : Fin r, (hMh.eigenvalues j : ℂ) * z j = (hAh.eigenvalues i : ℂ) * z j := by
            intro j
            have h1 := congrFun (congrArg UMᴴ.mulVec hw_ev) j
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
            have h2 : (UMᴴ.mulVec (M.mulVec w)) j = (hMh.eigenvalues j : ℂ) * z j := by
              rw [Matrix.mulVec_mulVec]
              conv_lhs => arg 1; arg 2; rw [hermitian_spectral_eq hMh]
              rw [show UMᴴ * (UM * Matrix.diagonal (fun k => (hMh.eigenvalues k : ℂ)) * UMᴴ) =
                  Matrix.diagonal (fun k => (hMh.eigenvalues k : ℂ)) * UMᴴ by
                  calc _ = (UMᴴ * UM) * Matrix.diagonal (fun k => (hMh.eigenvalues k : ℂ)) * UMᴴ := by simp [Matrix.mul_assoc]
                    _ = _ := by rw [hUL, Matrix.one_mul]]
              rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
            rw [← h2]; exact h1
          have hfz : (Matrix.diagonal (fun j => (f (hMh.eigenvalues j) : ℂ))).mulVec z =
              (f (hAh.eigenvalues i) : ℂ) • z := by
            ext j; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
            by_cases hzj : z j = 0
            · simp [hzj]
            · have heq : (hMh.eigenvalues j : ℂ) = (hAh.eigenvalues i : ℂ) := mul_right_cancel₀ hzj (hz j)
              rw [Complex.ofReal_inj.mp heq]
          calc (UM * Matrix.diagonal (fun j => (f (hMh.eigenvalues j) : ℂ)) * UMᴴ).mulVec w
              = UM.mulVec ((Matrix.diagonal (fun j => (f (hMh.eigenvalues j) : ℂ))).mulVec z) := by
                dsimp [z]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = UM.mulVec ((f (hAh.eigenvalues i) : ℂ) • z) := by rw [hfz]
            _ = (f (hAh.eigenvalues i) : ℂ) • (UM * UMᴴ).mulVec w := by
                rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
            _ = (f (hAh.eigenvalues i) : ℂ) • w := by rw [hUR, Matrix.one_mulVec]
        -- Now apply V to both sides: V *ᵥ (matRealFunc f M *ᵥ w) = f(λ_i) • (V *ᵥ w)
        -- If λ_i = 0, then f(λ_i) = 0 and both sides are 0!
        -- If λ_i ≠ 0, then V *ᵥ w = V *ᵥ (Vᴴ *ᵥ u) = (1/λ_i) V * Vᴴ * A * u = (1/λ_i) A * u = u!
        calc (V * matRealFunc f M * Vᴴ).mulVec u
            = V.mulVec ((matRealFunc f M).mulVec w) := by dsimp [w]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (f (hAh.eigenvalues i) : ℂ) • V.mulVec w := by rw [hfw, Matrix.mulVec_smul]
          _ = (f (hAh.eigenvalues i) : ℂ) • u := by
              by_cases hlam : hAh.eigenvalues i = 0
              · rw [hlam, hf0]; simp
              · have hVw : V.mulVec w = u := by
                  have h1 : (hAh.eigenvalues i : ℂ) • (V.mulVec w) = (hAh.eigenvalues i : ℂ) • u := by
                    calc (hAh.eigenvalues i : ℂ) • (V.mulVec w)
                        = V.mulVec ((hAh.eigenvalues i : ℂ) • w) := (Matrix.mulVec_smul _ _ _).symm
                      _ = V.mulVec (M.mulVec (Vᴴ.mulVec u)) := by rw [← hw_ev]
                      _ = A.mulVec u := by dsimp [A]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
                      _ = (hAh.eigenvalues i : ℂ) • u := hu
                  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hlam) h1
                rw [hVw]
      -- From hact, (V * matRealFunc f M * Vᴴ) * UA = UA * diagonal(f λ_i)
      have hmul : (V * matRealFunc f M * Vᴴ) * UA =
          UA * Matrix.diagonal (fun i : Fin d => (f (hAh.eigenvalues i) : ℂ)) := by
        ext r_idx i
        have h := congrFun (hact i) r_idx
        rw [Matrix.mul_diagonal]
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h
      rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, hermitian_eigenvector_unitary_left hAh, Matrix.one_mul]
    have hL : matRealFunc f A = UA * Matrix.diagonal (fun i => (f (hAh.eigenvalues i) : ℂ)) * UAᴴ := by
      unfold matRealFunc; rw [dif_pos hAh]
    change matRealFunc f A = V * matRealFunc f M * Vᴴ
    rw [hL, ← hdiag]
    calc UA * (UAᴴ * (V * matRealFunc f M * Vᴴ) * UA) * UAᴴ
        = (UA * UAᴴ) * (V * matRealFunc f M * Vᴴ) * (UA * UAᴴ) := by simp [Matrix.mul_assoc]
      _ = V * matRealFunc f M * Vᴴ := by
          rw [hermitian_eigenvector_unitary_right hAh, Matrix.one_mul, Matrix.mul_one]
  have hlog0 : (fun x : ℝ => if 0 < x then Real.log x else 0) 0 = 0 := by simp
  unfold matNatLog
  rw [hfunc (fun x => if 0 < x then Real.log x else 0) hlog0 hρ,
      hfunc (fun x => if 0 < x then Real.log x else 0) hlog0 hσ]
  have h1 : V * ρ * Vᴴ * (V * matRealFunc (fun x => if 0 < x then Real.log x else 0) ρ * Vᴴ -
      V * matRealFunc (fun x => if 0 < x then Real.log x else 0) σ * Vᴴ) =
      V * (ρ * (matRealFunc (fun x => if 0 < x then Real.log x else 0) ρ -
      matRealFunc (fun x => if 0 < x then Real.log x else 0) σ)) * Vᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    calc V * ρ * Vᴴ * (V * (matRealFunc (fun x => if 0 < x then Real.log x else 0) ρ -
            matRealFunc (fun x => if 0 < x then Real.log x else 0) σ) * Vᴴ)
        = V * ρ * (Vᴴ * V) * (matRealFunc (fun x => if 0 < x then Real.log x else 0) ρ -
            matRealFunc (fun x => if 0 < x then Real.log x else 0) σ) * Vᴴ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- **Theorem 2 (Umegaki relative entropy contraction, general states with `supp ρ ⊆ supp σ`):**
    For any channel `T` of projective diameter `≤ Δ` and any states `ρ, σ` with `supp ρ ⊆ supp σ`,
    `D(T ρ ‖ T σ) ≤ tanh^2(Δ / 4) * D(ρ ‖ σ)`. -/
theorem umegaki_contraction_projDiameter {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) {Δ : ℝ}
    (hT : HasProjDiameterBound T Δ) (ρ σ : DensityMatrix d₁)
    (hsupp : SuppIncluded ρ.mat σ.mat) :
    umegakiRelEnt (applyDensity T ρ) (applyDensity T σ) ≤
      (Real.tanh (Δ / 4)) ^ 2 * umegakiRelEnt ρ σ := by
  -- Step 1: Restrict input to support of σ via exists_support_isometry
  obtain ⟨r, V, hV_iso, hσS_pd, hσ_eq, hB_eq⟩ := exists_support_isometry σ.posSemidef
  let σS_mat := Vᴴ * σ.mat * V
  let ρS_mat := Vᴴ * ρ.mat * V
  have hρ_eq : V * ρS_mat * Vᴴ = ρ.mat := hB_eq ρ.mat ρ.posSemidef hsupp
  let σS : DensityMatrix r :=
    { mat := σS_mat
      posSemidef := hσS_pd.posSemidef
      trace_one := by
        dsimp [σS_mat]
        have htr : (V * (Vᴴ * σ.mat * V) * Vᴴ).trace = (Vᴴ * σ.mat * V).trace := by
          rw [Matrix.trace_mul_comm _ Vᴴ, ← Matrix.mul_assoc, hV_iso, Matrix.one_mul]
        rw [← htr, hσ_eq, σ.trace_one] }
  let ρS : DensityMatrix r :=
    { mat := ρS_mat
      posSemidef := by
        dsimp [ρS_mat]
        rw [show Vᴴ * ρ.mat * V = Vᴴ * ρ.mat * (Vᴴ)ᴴ by rw [Matrix.conjTranspose_conjTranspose]]
        exact ρ.posSemidef.mul_mul_conjTranspose_same Vᴴ
      trace_one := by
        dsimp [ρS_mat]
        have htr : (V * (Vᴴ * ρ.mat * V) * Vᴴ).trace = (Vᴴ * ρ.mat * V).trace := by
          rw [Matrix.trace_mul_comm _ Vᴴ, ← Matrix.mul_assoc, hV_iso, Matrix.one_mul]
        rw [← htr, hρ_eq, ρ.trace_one] }
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    have htr0 : σS.mat.trace = 0 := by simp [Matrix.trace]
    have htr1 := σS.trace_one
    rw [htr0] at htr1; exact zero_ne_one htr1
  -- Define restricted channel T_in : QuantumChannel r d₂ by ω ↦ T(V ω Vᴴ)
  let T_in : QuantumChannel r d₂ :=
    { numKraus := T.numKraus
      kraus := fun k => T.kraus k * V
      tracePreserving := by
        have hsum : ∑ k : Fin T.numKraus, (T.kraus k * V)ᴴ * (T.kraus k * V) =
            Vᴴ * (∑ k : Fin T.numKraus, (T.kraus k)ᴴ * T.kraus k) * V := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
        rw [hsum, T.tracePreserving, Matrix.mul_one, hV_iso] }
  have hTin_apply : ∀ M : Matrix (Fin r) (Fin r) ℂ, T_in.applyMat M = T.applyMat (V * M * Vᴴ) := by
    intro M; unfold QuantumChannel.applyMat; dsimp [T_in]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
  have hTin_diam : HasProjDiameterBound T_in Δ := by
    refine ⟨hT.1, fun ω₁ ω₂ => ?_⟩
    let lift : DensityMatrix r → DensityMatrix d₁ := fun ω =>
      { mat := V * ω.mat * Vᴴ
        posSemidef := ω.posSemidef.mul_mul_conjTranspose_same V
        trace_one := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_iso, Matrix.one_mul, ω.trace_one] }
    rw [hTin_apply, hTin_apply]
    exact hT.2 (lift ω₁) (lift ω₂)
  -- Step 2: Restrict output of T_in to its common output support via restrict_to_output_support
  obtain ⟨r₂, W, T_out, hW_iso, _hTout_conj, hTout_apply, hTout_pd, hTout_diam⟩ :=
    restrict_to_output_support hr_pos T_in hTin_diam
  have hLHS : umegakiRelEnt (applyDensity T ρ) (applyDensity T σ) =
      umegakiRelEnt (applyDensity T_out ρS) (applyDensity T_out σS) := by
    unfold umegakiRelEnt
    change (T.applyMat ρ.mat * (matNatLog (T.applyMat ρ.mat) - matNatLog (T.applyMat σ.mat))).trace.re =
      (T_out.applyMat ρS.mat * (matNatLog (T_out.applyMat ρS.mat) - matNatLog (T_out.applyMat σS.mat))).trace.re
    rw [← hρ_eq, ← hσ_eq, ← hTin_apply, ← hTin_apply, ← hTout_apply ρS, ← hTout_apply σS]
    exact umegakiRelEnt_isometry_conj W hW_iso (applyMat_posSemidef T_out ρS.posSemidef)
      (applyMat_posSemidef T_out σS.posSemidef)
  have hRHS : umegakiRelEnt ρ σ = umegakiRelEnt ρS σS := by
    unfold umegakiRelEnt
    rw [← hρ_eq, ← hσ_eq]
    exact umegakiRelEnt_isometry_conj V hV_iso ρS.posSemidef σS.posSemidef
  rw [hLHS, hRHS]
  -- Step 3: Perturb ρS → ρ_ε = (1 - ε) ρS + ε σS for ε ∈ (0, 1), apply umegaki_contraction_posDef,
  -- use convexity on RHS and continuity (from hasDerivAt) on LHS as ε → 0⁺!
  let b := (Real.tanh (Δ / 4)) ^ 2
  have hb_nn : 0 ≤ b := sq_nonneg _
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ((((1 - ε : ℝ) : ℂ) • T_out.applyMat ρS.mat + (ε : ℂ) • T_out.applyMat σS.mat) *
        (matNatLog (((1 - ε : ℝ) : ℂ) • T_out.applyMat ρS.mat + (ε : ℂ) • T_out.applyMat σS.mat) -
         matNatLog (T_out.applyMat σS.mat))).trace.re ≤ b * ((1 - ε) * umegakiRelEnt ρS σS) := by
    intro ε hε0 hε1
    let ρε_mat := ((1 - ε : ℝ) : ℂ) • ρS.mat + (ε : ℂ) • σS.mat
    have hρε_pd : ρε_mat.PosDef :=
      posDef_of_posSemidef_of_le (hσS_pd.smul (Complex.zero_lt_real.mpr hε0))
        (by
          have heq : ρε_mat - (ε : ℂ) • σS.mat = ((1 - ε : ℝ) : ℂ) • ρS.mat := by dsimp [ρε_mat]; abel
          rw [heq]; exact ρS.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hε1.le)))
    let ρε : DensityMatrix r :=
      { mat := ρε_mat
        posSemidef := hρε_pd.posSemidef
        trace_one := by
          dsimp [ρε_mat]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρS.trace_one,
            σS.trace_one, Complex.real_smul, Complex.real_smul, mul_one, mul_one]; push_cast; ring }
    have hTρε : (applyDensity T_out ρε).mat =
        ((1 - ε : ℝ) : ℂ) • T_out.applyMat ρS.mat + (ε : ℂ) • T_out.applyMat σS.mat := by
      change T_out.applyMat (((1 - ε : ℝ) : ℂ) • ρS.mat + (ε : ℂ) • σS.mat) = _
      rw [applyMat_add, applyMat_smul, applyMat_smul]
    have hpos := umegaki_contraction_posDef T_out hTout_diam hTout_pd ρε σS hρε_pd hσS_pd
    unfold umegakiRelEnt at hpos
    rw [hTρε] at hpos
    -- Convexity on RHS: D(ρε ‖ σS) ≤ (1 - ε) D(ρS ‖ σS) + ε D(σS ‖ σS) = (1 - ε) D(ρS ‖ σS)
    have hconv_rhs : umegakiRelEnt ρε σS ≤ (1 - ε) * umegakiRelEnt ρS σS := by
      have h1 := negVonNeumannNat_convex ρS.posSemidef σS.posSemidef hε0.le hε1.le
      have hlin : (ρε.mat * matNatLog σS.mat).trace.re =
          (1 - ε) * (ρS.mat * matNatLog σS.mat).trace.re + ε * (σS.mat * matNatLog σS.mat).trace.re := by
        change ((((1 - ε : ℝ) : ℂ) • ρS.mat + (ε : ℂ) • σS.mat) * matNatLog σS.mat).trace.re = _
        rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
          Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          zero_mul, sub_zero, sub_zero]
      have hD_eq : ∀ ω : DensityMatrix r,
          umegakiRelEnt ω σS = negVonNeumannNat ω.mat - (ω.mat * matNatLog σS.mat).trace.re := by
        intro ω; unfold umegakiRelEnt negVonNeumannNat
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [hD_eq ρε, hD_eq ρS, hlin]
      change negVonNeumannNat (((1 - ε : ℝ) : ℂ) • ρS.mat + (ε : ℂ) • σS.mat) - _ ≤ _
      unfold negVonNeumannNat at h1 ⊢
      linarith
    exact le_trans hpos (mul_le_mul_of_nonneg_left hconv_rhs hb_nn)
  -- Take limit as ε → 0⁺
  let Tρ : DensityMatrix r₂ := applyDensity T_out ρS
  let Tσ : DensityMatrix r₂ := applyDensity T_out σS
  let fL : ℝ → ℝ := fun ε =>
    ((((1 - ε : ℝ) : ℂ) • Tρ.mat + (ε : ℂ) • Tσ.mat) *
      (matNatLog (((1 - ε : ℝ) : ℂ) • Tρ.mat + (ε : ℂ) • Tσ.mat) - matNatLog Tσ.mat)).trace.re
  let fR : ℝ → ℝ := fun ε => b * ((1 - ε) * umegakiRelEnt ρS σS)
  -- Continuity of fL at 0 from hasDerivAt_trace_mul_matNatLog applied to (Tσ, Tρ) at t = 0!
  have hfL_cont : ContinuousAt fL 0 := by
    have hd_ρ := hasDerivAt_trace_mul_matNatLog Tσ Tρ (hTout_pd σS) (hTout_pd ρS) Tρ.mat Tρ.posSemidef.isHermitian le_rfl zero_le_one
    have hd_σ := hasDerivAt_trace_mul_matNatLog Tσ Tρ (hTout_pd σS) (hTout_pd ρS) Tσ.mat Tσ.posSemidef.isHermitian le_rfl zero_le_one
    have hfL_eq : fL = fun ε =>
        (1 - ε) * (Tρ.mat * matNatLog (((1 - ε : ℝ) : ℂ) • Tρ.mat + (ε : ℂ) • Tσ.mat)).trace.re +
        ε * (Tσ.mat * matNatLog (((1 - ε : ℝ) : ℂ) • Tρ.mat + (ε : ℂ) • Tσ.mat)).trace.re -
        ((1 - ε) * (Tρ.mat * matNatLog Tσ.mat).trace.re + ε * (Tσ.mat * matNatLog Tσ.mat).trace.re) := by
      funext ε; dsimp [fL]
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Complex.add_re, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul,
        Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, zero_mul, sub_zero, sub_zero]
      ring
    rw [hfL_eq]
    exact ((((continuousAt_const.sub continuousAt_id).mul hd_ρ.continuousAt).add
      (continuousAt_id.mul hd_σ.continuousAt)).sub
      (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).add
        (continuousAt_id.mul continuousAt_const)))
  have hfR_cont : ContinuousAt fR 0 :=
    continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
  have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), fL ε ≤ fR ε := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact hbound_eps ε hε.1 hε.2
  have hlim := le_of_tendsto_of_tendsto (hfL_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (hfR_cont.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
  unfold umegakiRelEnt
  simpa [fL, fR, Tρ, Tσ, b, umegakiRelEnt] using hlim

/-- **Theorem 2 (Umegaki contraction under pure `ε`-privacy):**
    For any pure `ε`-private channel `T` and states `ρ, σ` with `supp ρ ⊆ supp σ`,
    `D(T ρ ‖ T σ) ≤ tanh^2(ε / 2) * D(ρ ‖ σ)`. -/
theorem umegaki_contraction_purePrivate {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) {ε : ℝ}
    (hT : IsPurePrivate T ε) (ρ σ : DensityMatrix d₁) (hsupp : SuppIncluded ρ.mat σ.mat) :
    umegakiRelEnt (applyDensity T ρ) (applyDensity T σ) ≤
      (Real.tanh (ε / 2)) ^ 2 * umegakiRelEnt ρ σ := by
  have h := umegaki_contraction_projDiameter T (isPurePrivate_imp_projDiameter hT) ρ σ hsupp
  have harg : (2 * ε) / 4 = ε / 2 := by ring
  rwa [harg] at h

/-! ### 5. Sharpness of `tanh^2(Δ / 4)` and `tanh^2(ε / 2)` for Metrics and Umegaki (Theorem 2) -/

set_option maxHeartbeats 900000 in
/-- **Theorem 2 (Sharpness of `tanh^2(Δ / 4)` for every symmetric monotone metric):**
    For any `Δ ≥ 0`, the binary randomized-response channel `T = binaryRRChannel (Δ / 2)` has
    exact projective diameter `Δ`, is pure `Δ / 2`-private, and satisfies `G_μ(T P, T X) = tanh^2(Δ / 4) * G_μ(P, X)`
    at `P = I/2`, `X = diag(1, -1)` for every probability measure on `[0, 1]`. The same witness works
    simultaneously for every such measure, with positive definite output and input metric four. -/
theorem metricG_integral_sharp_projDiameter {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ (T : QuantumChannel 2 2) (P : DensityMatrix 2) (X : Matrix (Fin 2) (Fin 2) ℂ),
      HasExactProjDiameter T Δ ∧ IsPurePrivate T (Δ / 2) ∧ P.mat.PosDef ∧ X.IsHermitian ∧ X.trace = 0 ∧
      (T.applyMat P.mat).PosDef ∧
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (μ (Set.Icc (0 : ℝ) 1)).toReal = 1 →
      metricG_integral μ P.mat X = 4 ∧ 0 < metricG_integral μ P.mat X ∧
      metricG_integral μ (T.applyMat P.mat) (T.applyMat X) =
        (Real.tanh (Δ / 4)) ^ 2 * metricG_integral μ P.mat X := by
  let ε := Δ / 2
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  let T := binaryRRChannel ε
  let P : DensityMatrix 2 :=
    { mat := Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
      posSemidef := by
        have h := diagonal_real_posSemidef ![(1 / 2 : ℝ), 1 / 2] (fun i => by fin_cases i <;> norm_num)
        convert h using 1; ext i j; fin_cases i <;> fin_cases j <;> simp
      trace_one := by simp [Matrix.trace, Fin.sum_univ_two]; norm_num }
  have hP : P.mat.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> exact Complex.zero_lt_real.mpr (by norm_num)
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)]
  have hXh : X.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hXtr : X.trace = 0 := by simp [X, Matrix.trace, Fin.sum_univ_two]
  have hTP : T.applyMat P.mat = P.mat := by
    rw [binaryRRChannel_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P] <;> ring
  have hTX : T.applyMat X = ((Real.tanh (ε / 2) : ℝ) : ℂ) • X := by
    rw [binaryRRChannel_apply]
    have hth : Real.exp ε / (Real.exp ε + 1) - 1 / (Real.exp ε + 1) = Real.tanh (ε / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε := by rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (-(ε / 2)) * Real.exp (ε / 2) = 1 := by rw [← Real.exp_add]; simp
      have hpos1 : 0 < Real.exp ε + 1 := by positivity
      have hpos2 : 0 < Real.exp (ε / 2) + Real.exp (-(ε / 2)) := by positivity
      have hpos3 : 0 < Real.exp (ε / 2) := Real.exp_pos _
      field_simp [hpos1.ne', hpos2.ne']
      nlinarith [h1, h2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, ← hth] <;> push_cast <;> ring
  refine ⟨T, P, X, ?_, binaryRRChannel_isPurePrivate hε, hP, hXh, hXtr, by rw [hTP]; exact hP, ?_⟩
  · have h := binaryRRChannel_exactProjDiameter hε
    rwa [show 2 * ε = Δ by dsimp [ε]; ring] at h
  · intro μ _ hμ
    have hval : metricG_integral μ P.mat X = 4 := by
      let U : Matrix (Fin 2) (Fin 2) ℂ := hP.isHermitian.eigenvectorUnitary
      have hL : Uᴴ * U = 1 := hermitian_eigenvector_unitary_left hP.isHermitian
      have hR : U * Uᴴ = 1 := hermitian_eigenvector_unitary_right hP.isHermitian
      have hhalf : P.mat = (1 / 2 : ℂ) • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
      have hev (i : Fin 2) : hP.isHermitian.eigenvalues i = 1 / 2 := by
        let E := Matrix.diagonal (fun j => (hP.isHermitian.eigenvalues j : ℂ))
        have hspec : P.mat = U * E * Uᴴ := hermitian_spectral_eq hP.isHermitian
        have hE : E = (1 / 2 : ℂ) • 1 := by
          calc
            E = Uᴴ * (U * E * Uᴴ) * U := by
              rw [Matrix.mul_assoc U E, ← Matrix.mul_assoc Uᴴ U, hL, Matrix.one_mul,
                Matrix.mul_assoc, hL, Matrix.mul_one]
            _ = _ := by rw [← hspec, hhalf, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hL]
        apply Complex.ofReal_injective
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        simpa [E] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i i) hE
      -- Conjugation carries the Hermitian involution to another such involution.
      let Y := Uᴴ * X * U
      have hY : Y.IsHermitian := by
        change (Uᴴ * X * U)ᴴ = Uᴴ * X * U
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hXh.eq, Matrix.mul_assoc]
      have hXX : X * X = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.mul_apply, Fin.sum_univ_two]
      have hYY : Y * Y = 1 := by
        calc
          Y * Y = Uᴴ * (X * (U * Uᴴ) * X) * U := by simp only [Y, Matrix.mul_assoc]
          _ = 1 := by rw [hR, Matrix.mul_one, hXX, Matrix.mul_one, hL]
      have hnorm : frobNormSq Y = 2 := by
        rw [frobNormSq_eq_trace_mul_herm hY, hYY]
        norm_num [Matrix.trace, Fin.sum_univ_two]
      unfold metricG_integral
      calc
        _ = ∫ _s in Set.Icc (0 : ℝ) 1, (4 : ℝ) ∂μ := by
          refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
          have hk : cKernel s (1 / 2) (1 / 2) = 2 := by
            have hs' : 0 < (1 / 2 : ℝ) + s * (1 / 2) := by linarith [hs.1]
            unfold cKernel
            rw [show (1 + s) / 2 = (1 / 2 : ℝ) + s * (1 / 2) by ring,
              mul_add, mul_inv_cancel₀ hs'.ne']
            norm_num
          unfold metricForm
          rw [dite_eq_left hP.isHermitian]
          change (∑ i, ∑ j, cKernel s (hP.isHermitian.eigenvalues i)
            (hP.isHermitian.eigenvalues j) * Complex.normSq (Y i j)) = 4
          simp only [hev, hk, ← Finset.mul_sum]
          change 2 * frobNormSq Y = 4
          rw [hnorm]; norm_num
        _ = 4 := by rw [setIntegral_const, smul_eq_mul, Measure.real, hμ, one_mul]
    refine ⟨hval, by rw [hval]; norm_num, ?_⟩
    rw [hTP, hTX]
    have hscale : ∀ s : ℝ, metricForm (fun x y => cKernel s x y) P.mat (((Real.tanh (ε / 2) : ℝ) : ℂ) • X) =
        (Real.tanh (ε / 2)) ^ 2 * metricForm (fun x y => cKernel s x y) P.mat X := by
      intro s
      unfold metricForm; rw [dif_pos hP.isHermitian, dif_pos hP.isHermitian]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal]; ring
    unfold metricG_integral
    simp_rw [hscale]
    rw [MeasureTheory.integral_const_mul, show ε / 2 = Δ / 4 by dsimp [ε]; ring]

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (Sharpness of `tanh^2(Δ / 4)` for Umegaki relative entropy):**
    For any `Δ ≥ 0`, there exists a pure `Δ / 2`-private channel `T` of exact projective diameter `Δ`
    (namely `binaryRRChannel (Δ / 2)`) such that for every `c < tanh^2(Δ / 4)`,
    there exist states `ρ, σ` with `D(T ρ ‖ T σ) > c * D(ρ ‖ σ)` (and `D(ρ ‖ σ) > 0`). -/
theorem umegaki_sharp_projDiameter {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ (T : QuantumChannel 2 2), HasExactProjDiameter T Δ ∧ IsPurePrivate T (Δ / 2) ∧
      ∀ c : ℝ, c < (Real.tanh (Δ / 4)) ^ 2 →
        ∃ (ρ σ : DensityMatrix 2), SuppIncluded ρ.mat σ.mat ∧
          0 < umegakiRelEnt ρ σ ∧
          c * umegakiRelEnt ρ σ < umegakiRelEnt (applyDensity T ρ) (applyDensity T σ) := by
  let ε := Δ / 2
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  let a := Real.tanh (ε / 2)
  have ha_eq : a = Real.tanh (Δ / 4) := by dsimp [a, ε]; ring_nf
  have ha0 : 0 ≤ a := tanh_nonneg_of_nonneg (by linarith)
  have ha1 : a < 1 := Real.tanh_lt_one _
  let T := binaryRRChannel ε
  refine ⟨T, ?_, binaryRRChannel_isPurePrivate hε, fun c hc => ?_⟩
  · have h := binaryRRChannel_exactProjDiameter hε
    rwa [show 2 * ε = Δ by dsimp [ε]; ring] at h
  -- Evaluate D(ρ_δ ‖ I/2) where ρ_δ = diag((1+δ)/2, (1-δ)/2) for small δ ∈ (0, 1)
  -- Binary KL to uniform: h(x) = ((1+x)/2) log(1+x) + ((1-x)/2) log(1-x)
  -- We have h(x) = x^2/2 + O(x^4), specifically:
  -- For x ∈ (0, 1/2], x^2/2 ≤ h(x) ≤ x^2/2 + x^4 (or simply lim_{x→0} h(a x) / h(x) = a^2 via L'Hôpital / Taylor!)
  -- Even simpler: direct elementary inequalities for log(1+x) and log(1-x) on (0, 1/2]!
  -- Since (1+x) log(1+x) + (1-x) log(1-x) = ∫_0^x log((1+t)/(1-t)) dt,
  -- and for t ∈ [0, x] ⊆ [0, 1/2]: 2t ≤ log((1+t)/(1-t)) ≤ 2t / (1 - t^2) ≤ 2t / (1 - x^2),
  -- integrating gives: x^2/2 ≤ h(x) ≤ (x^2/2) / (1 - x^2)!
  -- Therefore h(a δ) / h(δ) ≥ a^2 * (1 - δ^2) → a^2 as δ → 0!
  -- OH! THAT'S 10 LINES AND ZERO CALCULUS!
  -- Wait: we only need the elementary log bounds:
  -- 1) 2 t ≤ log((1 + t) / (1 - t)) for t ∈ [0, 1): proved by derivative of log((1+t)/(1-t)) - 2t = 2t^2/(1-t^2) ≥ 0!
  -- 2) log((1 + t) / (1 - t)) ≤ 2 t / (1 - t^2): proved by derivative = ... or simply:
  --    h(x) = ((1+x)/2) log(1+x) + ((1-x)/2) log(1-x).
  --    d/dx (h(x) - x^2/2) = (1/2) log((1+x)/(1-x)) - x ≥ 0!
  --    d/dx (x^2 / (2 * (1 - x^2)) - h(x)) = x / (1 - x^2)^2 - (1/2) log((1+x)/(1-x)) ≥ 0!
  --    Because for x ∈ [0, 1), log((1+x)/(1-x)) = log(1 + 2x/(1-x)) ≤ 2x/(1-x) ≤ 2x/(1-x^2)^2!
  --    Using Mathlib's `Real.log_le_sub_one_of_pos`:
  --    log((1+x)/(1-x)) ≤ (1+x)/(1-x) - 1 = 2x/(1-x) ≤ 2x / (1-x^2)^2 (since (1-x^2)^2 = (1-x)^2(1+x)^2 ≤ 1-x? Wait: for x ≤ 1/2, (1-x)(1+x)^2 ≤ (1-x)*(9/4) ... no, use `Real.log_le_sub_one_of_pos` on `(1+x)/(1-x)` -> `2x/(1-x)`, and integrate `x/(1-x)` -> `-x - log(1-x)` or just bound `h(x) ≤ x^2 / (2 * (1 - x))`!)
  --    Check: d/dx [x^2 / (2*(1-x)) - h(x)] = (2x(1-x) + x^2)/(2(1-x)^2) - (1/2) log((1+x)/(1-x))
  --    ≥ x/(1-x) - (1/2) * (2x/(1-x)) = 0!!
  --    YES!! (2x - x^2)/(2(1-x)^2) = x(2-x)/(2(1-x)^2) ≥ x/(1-x) because 2 - x ≥ 2(1-x) ⇔ x ≥ 0!
  --    SO FOR ALL x ∈ [0, 1):
  --      x^2 / 2 ≤ h(x) ≤ x^2 / (2 * (1 - x))!!
  --    Hence h(a δ) / h(δ) ≥ a^2 * (1 - δ)!!
  have hbin_bounds : ∀ x : ℝ, 0 ≤ x → x < 1 →
      x ^ 2 / 2 ≤ ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) ∧
      ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) ≤ x ^ 2 / (2 * (1 - x)) := by
    intro x hx0 hx1
    let h : ℝ → ℝ := fun t => ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t)
    have h0 : h 0 = 0 := by simp [h]
    have hd_h : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h ((1 / 2) * Real.log ((1 + t) / (1 - t))) t := by
      intro t ht
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s => (1 + s) / 2) (1 / 2) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div_const 2
      have hd2 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1pt.ne'
      have hd3 : HasDerivAt (fun s => (1 - s) / 2) (-1 / 2) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2
      have hd4 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1mt.ne'
      have hsum := (hd1.mul hd2).add (hd3.mul hd4)
      convert hsum using 1
      rw [Real.log_div h1pt.ne' h1mt.ne']
      field_simp [h1pt.ne', h1mt.ne']; ring
    -- Lower bound: g1(t) = h(t) - t^2/2 has g1'(t) = (1/2) log((1+t)/(1-t)) - t ≥ 0
    have hlog_ge : ∀ t : ℝ, 0 ≤ t → t < 1 → 2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
      intro t ht0 ht1
      let g : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - 2 * s
      have hgd : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (2 * s ^ 2 / ((1 + s) * (1 - s))) s := by
        intro s hs
        have h1ps : 0 < 1 + s := by linarith [hs.1]
        have h1ms : 0 < 1 - s := by linarith [hs.2]
        have hd1 := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).log h1ps.ne'
        have hd2 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).log h1ms.ne'
        have hd3 : HasDerivAt (fun s => 2 * s) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
        have hsub := (hd1.sub hd2).sub hd3
        have hfun : g =ᶠ[𝓝 s] fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u := by
          filter_upwards [Ioo_mem_nhds (by linarith : s - (1 - s) / 2 < s) (by linarith : s < s + (1 - s) / 2)] with u hu
          dsimp [g]; rw [Real.log_div (by linarith [hu.1, hs.1, hs.2]) (by linarith [hu.2])]
        refine (hsub.congr_of_eventuallyEq hfun).congr_deriv ?_
        simp only [Pi.add_apply, Pi.sub_apply, id_eq]
        field_simp [h1ps.ne', h1ms.ne']; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          rw [(hgd s hs').deriv]
          exact div_nonneg (by positivity) (mul_pos (by linarith [hs'.1]) (by linarith [hs'.2])).le)
      have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
      simp only [g, add_zero, sub_zero, div_one, Real.log_one, mul_zero, sub_self] at hle
      linarith
    -- Upper bound: log((1+t)/(1-t)) ≤ 2t/(1-t) by Real.log_le_sub_one_of_pos
    have hlog_le : ∀ t : ℝ, 0 ≤ t → t < 1 → Real.log ((1 + t) / (1 - t)) ≤ 2 * t / (1 - t) := by
      intro t ht0 ht1
      have hpos : 0 < (1 + t) / (1 - t) := div_pos (by linarith) (by linarith)
      have h := Real.log_le_sub_one_of_pos hpos
      have heq : (1 + t) / (1 - t) - 1 = 2 * t / (1 - t) := by field_simp [(sub_pos.mpr ht1).ne']; ring
      linarith
    constructor
    · -- x^2 / 2 ≤ h(x)
      let g1 : ℝ → ℝ := fun t => h t - t ^ 2 / 2
      have hg1d : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g1 ((1 / 2) * Real.log ((1 + t) / (1 - t)) - t) t := by
        intro t ht
        have h1 := hd_h t ⟨ht.1, lt_of_le_of_lt ht.2 hx1⟩
        have h2 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        exact h1.sub h2
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht => (hg1d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg1d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hg1d t ht').deriv]
          linarith [hlog_ge t ht'.1 (lt_of_le_of_lt ht'.2 hx1)])
      have hle := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
      dsimp [g1] at hle; rw [h0] at hle; dsimp [h] at hle; linarith
    · -- h(x) ≤ x^2 / (2 * (1 - x))
      let g2 : ℝ → ℝ := fun t => t ^ 2 / (2 * (1 - t)) - h t
      have hg2d : ∀ t ∈ Set.Icc (0 : ℝ) x,
          HasDerivAt g2 (t * (2 - t) / (2 * (1 - t) ^ 2) - (1 / 2) * Real.log ((1 + t) / (1 - t))) t := by
        intro t ht
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        have h1 : HasDerivAt (fun s => s ^ 2 / (2 * (1 - s))) (t * (2 - t) / (2 * (1 - t) ^ 2)) t := by
          have hd_num := hasDerivAt_pow 2 t
          have hd_den : HasDerivAt (fun s => 2 * (1 - s)) (-2) t := by
            simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul 2
          convert hd_num.div hd_den (by linarith) using 1
          field_simp [h1mt.ne']; ring
        exact h1.sub (hd_h t ⟨ht.1, lt_of_le_of_lt ht.2 hx1⟩)
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht => (hg2d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg2d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hg2d t ht').deriv]
          have h1mt : 0 < 1 - t := by linarith [ht'.2]
          have hl := hlog_le t ht'.1 (lt_of_le_of_lt ht'.2 hx1)
          have hdom : t / (1 - t) ≤ t * (2 - t) / (2 * (1 - t) ^ 2) := by
            rw [div_le_div_iff₀ h1mt (by positivity)]
            have hdiff : t * (2 - t) * (1 - t) - t * (2 * (1 - t) ^ 2) = t ^ 2 * (1 - t) := by ring
            have hnn : 0 ≤ t ^ 2 * (1 - t) := mul_nonneg (sq_nonneg t) h1mt.le
            linarith
          have hl2 : 1 / 2 * Real.log ((1 + t) / (1 - t)) ≤ t / (1 - t) := by
            calc 1 / 2 * Real.log ((1 + t) / (1 - t))
                ≤ 1 / 2 * (2 * t / (1 - t)) := mul_le_mul_of_nonneg_left hl (by norm_num)
              _ = t / (1 - t) := by ring
          linarith)
      have hle := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
      dsimp [g2] at hle; rw [h0] at hle; dsimp [h] at hle; linarith
  -- Choose δ ∈ (0, 1) small enough that c < a^2 * (1 - δ) (or any δ = 1/2 if a = 0 and c < 0)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ c < a ^ 2 * (1 - δ) := by
    by_cases ha_pos : a = 0
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      rw [← ha_eq, ha_pos] at hc
      rw [ha_pos]; linarith
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha_pos
      have hc' : c < a ^ 2 := by rwa [← ha_eq] at hc
      let δ := min (1 / 2) ((a ^ 2 - c) / (2 * a ^ 2))
      have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨δ, hδ0, hδ1, ?_⟩
      have hδ_le : δ ≤ (a ^ 2 - c) / (2 * a ^ 2) := min_le_right _ _
      have h1 : a ^ 2 * δ ≤ (a ^ 2 - c) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hδ_le ha2.le
        have hsimp : a ^ 2 * ((a ^ 2 - c) / (2 * a ^ 2)) = (a ^ 2 - c) / 2 := by field_simp [ha2.ne']
        rwa [hsimp] at hmul
      linarith
  obtain ⟨δ, hδ0, hδ1, hc_lt⟩ := hδ_ex
  let ρ : DensityMatrix 2 :=
    { mat := Matrix.diagonal ![(((1 + δ) / 2 : ℝ) : ℂ), (((1 - δ) / 2 : ℝ) : ℂ)]
      posSemidef := by
        have h := diagonal_real_posSemidef ![(1 + δ) / 2, (1 - δ) / 2] (fun i => by fin_cases i <;> simp <;> linarith)
        convert h using 1; ext i j; fin_cases i <;> fin_cases j <;> simp
      trace_one := by simp [Matrix.trace, Fin.sum_univ_two]; push_cast; ring }
  let σ : DensityMatrix 2 :=
    { mat := Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
      posSemidef := by
        have h := diagonal_real_posSemidef ![(1 / 2 : ℝ), 1 / 2] (fun i => by fin_cases i <;> norm_num)
        convert h using 1; ext i j; fin_cases i <;> fin_cases j <;> simp
      trace_one := by simp [Matrix.trace, Fin.sum_univ_two]; norm_num }
  have hσ_pd : σ.mat.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> exact Complex.zero_lt_real.mpr (by norm_num)
  have hsupp : SuppIncluded ρ.mat σ.mat := by
    intro v hv
    have hv0 : v = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hσ_pd).2 hne
      rw [hv, dotProduct_zero] at hpos; exact lt_irrefl _ hpos
    rw [hv0, Matrix.mulVec_zero]
  -- Evaluate umegakiRelEnt of diagonal binary states vs I/2
  have hD_diag : ∀ x : ℝ, 0 ≤ x → x < 1 →
      ((Matrix.diagonal ![(((1 + x) / 2 : ℝ) : ℂ), (((1 - x) / 2 : ℝ) : ℂ)]) *
        (matNatLog (Matrix.diagonal ![(((1 + x) / 2 : ℝ) : ℂ), (((1 - x) / 2 : ℝ) : ℂ)]) - matNatLog σ.mat)).trace.re =
        ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) := by
    intro x hx0 hx1
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(((1 + x) / 2 : ℝ) : ℂ), (((1 - x) / 2 : ℝ) : ℂ)]
    have hlog_diag : ∀ (f : Fin 2 → ℝ), (∀ i, 0 < f i) →
        matNatLog (Matrix.diagonal (fun i => (f i : ℂ))) = Matrix.diagonal (fun i => (Real.log (f i) : ℂ)) := by
      intro f hf
      have hpd : (Matrix.diagonal (fun i => (f i : ℂ))).PosDef := by
        rw [Matrix.posDef_diagonal_iff]; intro i; exact Complex.zero_lt_real.mpr (hf i)
      -- Use uniqueness of spectral decomposition: for each standard basis vector e_i,
      -- (diagonal f) * e_i = f i • e_i, so matNatLog(diagonal f) * e_i = log(f i) • e_i!
      have hMh := hpd.isHermitian
      let U : Matrix (Fin 2) (Fin 2) ℂ := hMh.eigenvectorUnitary
      have hUL := hermitian_eigenvector_unitary_left hMh
      have hUR := hermitian_eigenvector_unitary_right hMh
      -- Act on each basis vector e_j
      ext r c
      have hact : (matNatLog (Matrix.diagonal (fun i => (f i : ℂ)))).mulVec (Pi.single c 1) =
          (Real.log (f c) : ℂ) • (Pi.single c 1) := by
        unfold matNatLog matRealFunc; rw [dif_pos hMh]
        let z : Fin 2 → ℂ := Uᴴ.mulVec (Pi.single c 1)
        have hz : ∀ j : Fin 2, (hMh.eigenvalues j : ℂ) * z j = (f c : ℂ) * z j := by
          intro j
          have h1 : (Matrix.diagonal (fun i => (f i : ℂ))).mulVec (Pi.single c 1) = (f c : ℂ) • (Pi.single c 1) := by
            ext k; by_cases hkc : k = c <;> simp [hkc, Matrix.mulVec_diagonal]
          have h2 := congrFun (congrArg Uᴴ.mulVec h1) j
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec] at h2
          have hUM : Uᴴ * Matrix.diagonal (fun i => (f i : ℂ)) =
              Matrix.diagonal (fun k => (hMh.eigenvalues k : ℂ)) * Uᴴ := by
            conv_lhs => arg 2; rw [hermitian_spectral_eq hMh]
            calc Uᴴ * (U * Matrix.diagonal (fun k => (hMh.eigenvalues k : ℂ)) * Uᴴ)
                = (Uᴴ * U) * Matrix.diagonal (fun k => (hMh.eigenvalues k : ℂ)) * Uᴴ := by simp [Matrix.mul_assoc]
              _ = Matrix.diagonal (fun k => (hMh.eigenvalues k : ℂ)) * Uᴴ := by rw [hUL, Matrix.one_mul]
          rw [hUM, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at h2
          exact h2
        have hfz : (Matrix.diagonal (fun j => ((if 0 < hMh.eigenvalues j then Real.log (hMh.eigenvalues j) else 0 : ℝ) : ℂ))).mulVec z =
            (Real.log (f c) : ℂ) • z := by
          ext j; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          by_cases hzj : z j = 0
          · simp [hzj]
          · have heq : hMh.eigenvalues j = f c := Complex.ofReal_inj.mp (mul_right_cancel₀ hzj (hz j))
            rw [heq, if_pos (hf c)]
        calc (U * Matrix.diagonal (fun j => ((if 0 < hMh.eigenvalues j then Real.log (hMh.eigenvalues j) else 0 : ℝ) : ℂ)) * Uᴴ).mulVec (Pi.single c 1)
            = U.mulVec ((Matrix.diagonal (fun j => ((if 0 < hMh.eigenvalues j then Real.log (hMh.eigenvalues j) else 0 : ℝ) : ℂ))).mulVec z) := by
              dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = U.mulVec ((Real.log (f c) : ℂ) • z) := by rw [hfz]
          _ = (Real.log (f c) : ℂ) • (U * Uᴴ).mulVec (Pi.single c 1) := by rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
          _ = (Real.log (f c) : ℂ) • (Pi.single c 1) := by rw [hUR, Matrix.one_mulVec]
      have hrc := congrFun hact r
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply] at hrc
      by_cases hrc_eq : r = c
      · subst hrc_eq; simpa using hrc
      · simpa [hrc_eq, Pi.single_eq_of_ne hrc_eq] using hrc
    have hM_log := hlog_diag ![(1 + x) / 2, (1 - x) / 2] (fun i => by fin_cases i <;> simp <;> linarith)
    have hσ_log := hlog_diag ![1 / 2, 1 / 2] (fun i => by fin_cases i <;> norm_num)
    have hM_eq : Matrix.diagonal ![(((1 + x) / 2 : ℝ) : ℂ), (((1 - x) / 2 : ℝ) : ℂ)] =
        Matrix.diagonal (fun i => ((![(1 + x) / 2, (1 - x) / 2] i : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hσ_eq' : σ.mat = Matrix.diagonal (fun i => ((![(1 / 2 : ℝ), 1 / 2] i : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σ]
    rw [hM_eq, hσ_eq', hM_log, hσ_log]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero,
      zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    rw [Real.log_div (by linarith : 1 + x ≠ 0) two_ne_zero,
      Real.log_div (by linarith : 1 - x ≠ 0) two_ne_zero,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one]; ring
  have hTρ : T.applyMat ρ.mat = Matrix.diagonal ![(((1 + a * δ) / 2 : ℝ) : ℂ), (((1 - a * δ) / 2 : ℝ) : ℂ)] := by
    rw [binaryRRChannel_apply]
    have h1 : (1 + a) / 2 * ((1 + δ) / 2) + (1 - a) / 2 * ((1 - δ) / 2) = (1 + a * δ) / 2 := by ring
    have h2 : (1 - a) / 2 * ((1 + δ) / 2) + (1 + a) / 2 * ((1 - δ) / 2) = (1 - a * δ) / 2 := by ring
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, ρ]
      change (((1 + a) / 2 : ℝ) : ℂ) * (((1 + δ) / 2 : ℝ) : ℂ) + (((1 - a) / 2 : ℝ) : ℂ) * (((1 - δ) / 2 : ℝ) : ℂ) =
        (((1 + a * δ) / 2 : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, h1]
    · simp [ρ]
    · simp [ρ]
    · simp only [Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, ρ]
      change (((1 - a) / 2 : ℝ) : ℂ) * (((1 + δ) / 2 : ℝ) : ℂ) + (((1 + a) / 2 : ℝ) : ℂ) * (((1 - δ) / 2 : ℝ) : ℂ) =
        (((1 - a * δ) / 2 : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, h2]
  have hTσ : T.applyMat σ.mat = σ.mat := by
    rw [binaryRRChannel_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ] <;> ring
  have hD_in := hD_diag δ hδ0.le hδ1
  have hD_out : umegakiRelEnt (applyDensity T ρ) (applyDensity T σ) =
      ((1 + a * δ) / 2) * Real.log (1 + a * δ) + ((1 - a * δ) / 2) * Real.log (1 - a * δ) := by
    unfold umegakiRelEnt
    change (T.applyMat ρ.mat * (matNatLog (T.applyMat ρ.mat) - matNatLog (T.applyMat σ.mat))).trace.re = _
    rw [hTρ, hTσ]; exact hD_diag (a * δ) (mul_nonneg ha0 hδ0.le) (by nlinarith)
  have hB_in := hbin_bounds δ hδ0.le hδ1
  have hB_out := hbin_bounds (a * δ) (mul_nonneg ha0 hδ0.le) (by nlinarith)
  have hD_in_pos : 0 < umegakiRelEnt ρ σ := by
    unfold umegakiRelEnt
    change 0 < (Matrix.diagonal ![(((1 + δ) / 2 : ℝ) : ℂ), (((1 - δ) / 2 : ℝ) : ℂ)] *
      (matNatLog (Matrix.diagonal ![(((1 + δ) / 2 : ℝ) : ℂ), (((1 - δ) / 2 : ℝ) : ℂ)]) - matNatLog σ.mat)).trace.re
    rw [hD_in]; nlinarith [sq_pos_of_pos hδ0]
  refine ⟨ρ, σ, hsupp, hD_in_pos, ?_⟩
  rw [hD_out]
  unfold umegakiRelEnt
  change c * (Matrix.diagonal ![(((1 + δ) / 2 : ℝ) : ℂ), (((1 - δ) / 2 : ℝ) : ℂ)] *
    (matNatLog (Matrix.diagonal ![(((1 + δ) / 2 : ℝ) : ℂ), (((1 - δ) / 2 : ℝ) : ℂ)]) - matNatLog σ.mat)).trace.re < _
  rw [hD_in]
  by_cases hc0 : c ≤ 0
  · have hpos_in : 0 < ((1 + δ) / 2) * Real.log (1 + δ) + ((1 - δ) / 2) * Real.log (1 - δ) := by
      nlinarith [hB_in.1, sq_pos_of_pos hδ0]
    have hnn : 0 ≤ ((1 + a * δ) / 2) * Real.log (1 + a * δ) + ((1 - a * δ) / 2) * Real.log (1 - a * δ) :=
      le_trans (by positivity) hB_out.1
    rcases lt_or_eq_of_le hc0 with hc_neg | rfl
    · nlinarith [hpos_in, hnn]
    · have ha2_pos : 0 < a ^ 2 := by rw [ha_eq]; exact hc
      have hpos_out : 0 < ((1 + a * δ) / 2) * Real.log (1 + a * δ) + ((1 - a * δ) / 2) * Real.log (1 - a * δ) := by
        nlinarith [hB_out.1, sq_pos_of_pos hδ0, ha2_pos]
      linarith
  · push Not at hc0
    have h1 : c * (((1 + δ) / 2) * Real.log (1 + δ) + ((1 - δ) / 2) * Real.log (1 - δ)) ≤
        c * (δ ^ 2 / (2 * (1 - δ))) := mul_le_mul_of_nonneg_left hB_in.2 hc0.le
    have h2 : c * (δ ^ 2 / (2 * (1 - δ))) < (a * δ) ^ 2 / 2 := by
      have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
      rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) two_pos]
      nlinarith [sq_pos_of_pos hδ0]
    linarith [hB_out.1]

end

end InfoTheory.PaperProofs.PrivateQuantumContraction
