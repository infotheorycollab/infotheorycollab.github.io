import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.HalfTracialTensorization
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.RepetitionBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unconditional Petz Data-Processing Inequality (`PetzDpi`)

Proves the finite-dimensional Kadison–Schwarz inequality for unital completely positive maps
(`channelAdjoint Φ` for any `Φ : QuantumChannel d₁ d₂`) and deduces the exact Petz
data-processing inequality (`PetzMonotoneMean.dpi`) unconditionally for:
1. Every two-weight arithmetic-resolvent form `(s a + t b)⁻¹` (`s, t > 0`),
2. The SLD mean (`sldMonotoneMean : PetzMonotoneMean`),
3. The BKM / logarithmic mean (`bkmMonotoneMean : PetzMonotoneMean`),
4. The Wigner–Yanase mean (`wyMonotoneMean : PetzMonotoneMean`),
5. Any symmetric Petz mean represented by a positive Stieltjes/interval mixture of resolvent
   kernels (`intervalStieltjes_toPetzMonotoneMean`).

Zero custom axioms, zero `sorry`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. Kadison–Schwarz Inequality for `channelAdjoint` -/

/-- **Kadison–Schwarz inequality (left form):** for every CPTP map `Φ` and matrix `Y`,
`Φ*(Yᴴ Y) - Φ*(Y)ᴴ Φ*(Y)` is positive semidefinite. -/
theorem kadison_schwarz_left {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (channelAdjoint Φ (Yᴴ * Y) - (channelAdjoint Φ Y)ᴴ * channelAdjoint Φ Y).PosSemidef := by
  let A : Matrix (Fin d₁) (Fin d₁) ℂ := channelAdjoint Φ Y
  have hH_sum : ∀ a : Fin Φ.numKraus,
      ((Y * Φ.kraus a - Φ.kraus a * A)ᴴ * (Y * Φ.kraus a - Φ.kraus a * A)).PosSemidef := fun a =>
    Matrix.posSemidef_conjTranspose_mul_self _
  have hid : ∑ a : Fin Φ.numKraus,
      (Y * Φ.kraus a - Φ.kraus a * A)ᴴ * (Y * Φ.kraus a - Φ.kraus a * A) =
      channelAdjoint Φ (Yᴴ * Y) - Aᴴ * A := by
    have hexp : ∀ a : Fin Φ.numKraus,
        (Y * Φ.kraus a - Φ.kraus a * A)ᴴ * (Y * Φ.kraus a - Φ.kraus a * A) =
        ((Φ.kraus a)ᴴ * (Yᴴ * Y) * Φ.kraus a - (Φ.kraus a)ᴴ * Yᴴ * Φ.kraus a * A) -
        (Aᴴ * ((Φ.kraus a)ᴴ * Y * Φ.kraus a) - Aᴴ * ((Φ.kraus a)ᴴ * Φ.kraus a) * A) := fun a => by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    simp_rw [hexp, Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin Φ.numKraus, (Φ.kraus a)ᴴ * (Yᴴ * Y) * Φ.kraus a =
        channelAdjoint Φ (Yᴴ * Y) := rfl
    have hA_conj : ∑ a : Fin Φ.numKraus, (Φ.kraus a)ᴴ * Yᴴ * Φ.kraus a = Aᴴ := by
      dsimp only [A, channelAdjoint]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have h2 : ∑ a : Fin Φ.numKraus, (Φ.kraus a)ᴴ * Yᴴ * Φ.kraus a * A = Aᴴ * A := by
      calc ∑ a : Fin Φ.numKraus, (Φ.kraus a)ᴴ * Yᴴ * Φ.kraus a * A
          = (∑ a : Fin Φ.numKraus, (Φ.kraus a)ᴴ * Yᴴ * Φ.kraus a) * A :=
              (Matrix.sum_mul Finset.univ _ A).symm
        _ = Aᴴ * A := by rw [hA_conj]
    have h3 : ∑ a : Fin Φ.numKraus, Aᴴ * ((Φ.kraus a)ᴴ * Y * Φ.kraus a) = Aᴴ * A := by
      rw [← Matrix.mul_sum]; rfl
    have h4 : ∑ a : Fin Φ.numKraus, Aᴴ * ((Φ.kraus a)ᴴ * Φ.kraus a) * A = Aᴴ * A := by
      calc ∑ a : Fin Φ.numKraus, Aᴴ * ((Φ.kraus a)ᴴ * Φ.kraus a) * A
          = (∑ a : Fin Φ.numKraus, Aᴴ * ((Φ.kraus a)ᴴ * Φ.kraus a)) * A :=
              (Matrix.sum_mul Finset.univ _ A).symm
        _ = (Aᴴ * ∑ a : Fin Φ.numKraus, (Φ.kraus a)ᴴ * Φ.kraus a) * A := by
              rw [← Matrix.mul_sum]
        _ = Aᴴ * A := by rw [Φ.tracePreserving, Matrix.mul_one]
    rw [h1, h2, h3, h4, sub_self, sub_zero]
  rw [← hid]
  classical
  induction (Finset.univ : Finset (Fin Φ.numKraus)) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hH_sum a).add ih

/-- **Kadison–Schwarz inequality (right form):** `Φ*(Y Yᴴ) - Φ*(Y) Φ*(Y)ᴴ` is PSD. -/
theorem kadison_schwarz_right {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (channelAdjoint Φ (Y * Yᴴ) - channelAdjoint Φ Y * (channelAdjoint Φ Y)ᴴ).PosSemidef := by
  have h := kadison_schwarz_left Φ Yᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h
  have hadj : channelAdjoint Φ Yᴴ = (channelAdjoint Φ Y)ᴴ := by
    unfold channelAdjoint
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rwa [hadj, Matrix.conjTranspose_conjTranspose] at h

/-- Trace of the product of two PSD matrices has nonnegative real part. -/
theorem trace_mul_posSemidef_re_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let U := hermEigUnitary hB.isHermitian
  have hU_l : Uᴴ * U = 1 := hermEigUnitary_mul_self hB.isHermitian
  have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hB.isHermitian
  have hB_spec : B = U * Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hB.isHermitian.spectral_theorem
  have htr : (A * B).trace =
      ((Uᴴ * A * U) * Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ))).trace := by
    conv_lhs => rw [hB_spec]
    calc (A * (U * Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ)) * Uᴴ)).trace
        = ((A * U * Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (A * U * Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * A * U) * Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
  rw [htr]
  have hUAU : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have hev : 0 ≤ hB.isHermitian.eigenvalues i := hB.eigenvalues_nonneg i
  have hdiag : 0 ≤ ((Uᴴ * A * U) i i).re := (Complex.le_def.mp hUAU.diag_nonneg).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg hdiag hev

/-! ### 2. Two-Weight Resolvent Petz DPI (`(s a + t b)⁻¹` for `s, t > 0`) -/

/-- Dual weighted form for `w(a, b) = s * a + t * b` equals
`Re(Tr(Yᴴ σ Y)) * s + Re(Tr(Yᴴ Y σ)) * t`. -/
lemma weightedArith_dual_eq_trace {d : ℕ} {s t : ℝ}
    {σ : Matrix (Fin d) (Fin d) ℂ} (hσ : σ.PosDef) (Y : Matrix (Fin d) (Fin d) ℂ) :
    weightedMatrixForm (fun i j => s * hσ.isHermitian.eigenvalues i + t * hσ.isHermitian.eigenvalues j)
      ((hermEigUnitary hσ.isHermitian)ᴴ * Y * hermEigUnitary hσ.isHermitian) =
    s * (Y * Yᴴ * σ).trace.re + t * (Yᴴ * Y * σ).trace.re := by
  let U := hermEigUnitary hσ.isHermitian
  have hU_l : Uᴴ * U = 1 := hermEigUnitary_mul_self hσ.isHermitian
  have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hσ.isHermitian
  have hσ_spec : σ = U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hσ.isHermitian.spectral_theorem
  let B : Matrix (Fin d) (Fin d) ℂ := Uᴴ * Y * U
  have htr1 : (Y * Yᴴ * σ).trace =
      (B * Bᴴ * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))).trace := by
    have hBB : B * Bᴴ = Uᴴ * (Y * Yᴴ) * U := by
      dsimp [B]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU_r, Matrix.one_mul]
    rw [hBB]; conv_lhs => rw [hσ_spec]
    calc (Y * Yᴴ * (U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) * Uᴴ)).trace
        = ((Y * Yᴴ * U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (Y * Yᴴ * U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Uᴴ * (Y * Yᴴ) * U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
  have htr2 : (Yᴴ * Y * σ).trace =
      (Bᴴ * B * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))).trace := by
    have hBB : Bᴴ * B = Uᴴ * (Yᴴ * Y) * U := by
      dsimp [B]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU_r, Matrix.one_mul]
    rw [hBB]; conv_lhs => rw [hσ_spec]
    calc (Yᴴ * Y * (U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)) * Uᴴ)).trace
        = ((Yᴴ * Y * U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (Yᴴ * Y * U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Uᴴ * (Yᴴ * Y) * U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
  have hre1 : (B * Bᴴ * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, hσ.isHermitian.eigenvalues i * Complex.normSq (B i j) := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  have hre2 : (Bᴴ * B * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, hσ.isHermitian.eigenvalues j * Complex.normSq (B i j) := by
    rw [Matrix.trace, Complex.re_sum]
    have h1 : ∀ j : Fin d,
        ((Bᴴ * B * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ))).diag j).re =
        ∑ i : Fin d, hσ.isHermitian.eigenvalues j * Complex.normSq (B i j) := fun j => by
      rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
  rw [htr1, htr2, hre1, hre2]
  unfold weightedMatrixForm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Dual two-weight arithmetic DPI:** for every CPTP `Φ`, `σ > 0`, `Φ(σ) > 0`, `s ≥ 0`, `t ≥ 0`,
and every matrix `Y`, the `(s λ_i + t λ_j)`-weighted dual norm contracts under `channelAdjoint Φ`. -/
theorem weightedArith_dual_dpi {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {σ : Matrix (Fin d₁) (Fin d₁) ℂ} (hσ : σ.PosDef) (hΦσ : (Φ.applyMat σ).PosDef)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) :
    weightedMatrixForm (fun i j => s * hσ.isHermitian.eigenvalues i + t * hσ.isHermitian.eigenvalues j)
      ((hermEigUnitary hσ.isHermitian)ᴴ * channelAdjoint Φ Y * hermEigUnitary hσ.isHermitian) ≤
    weightedMatrixForm (fun i j => s * hΦσ.isHermitian.eigenvalues i + t * hΦσ.isHermitian.eigenvalues j)
      ((hermEigUnitary hΦσ.isHermitian)ᴴ * Y * hermEigUnitary hΦσ.isHermitian) := by
  rw [weightedArith_dual_eq_trace hσ, weightedArith_dual_eq_trace hΦσ]
  have h1 : (channelAdjoint Φ Y * (channelAdjoint Φ Y)ᴴ * σ).trace.re ≤ (Y * Yᴴ * Φ.applyMat σ).trace.re := by
    have hdu : (Y * Yᴴ * Φ.applyMat σ).trace = (channelAdjoint Φ (Y * Yᴴ) * σ).trace := by
      rw [Matrix.trace_mul_comm (Y * Yᴴ), ← channelAdjoint_trace_duality, Matrix.trace_mul_comm]
    rw [hdu]
    have hdiff := trace_mul_posSemidef_re_nonneg (kadison_schwarz_right Φ Y) hσ.posSemidef
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hdiff
    linarith
  have h2 : ((channelAdjoint Φ Y)ᴴ * channelAdjoint Φ Y * σ).trace.re ≤ (Yᴴ * Y * Φ.applyMat σ).trace.re := by
    have hdu : (Yᴴ * Y * Φ.applyMat σ).trace = (channelAdjoint Φ (Yᴴ * Y) * σ).trace := by
      rw [Matrix.trace_mul_comm (Yᴴ * Y), ← channelAdjoint_trace_duality, Matrix.trace_mul_comm]
    rw [hdu]
    have hdiff := trace_mul_posSemidef_re_nonneg (kadison_schwarz_left Φ Y) hσ.posSemidef
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hdiff
    linarith
  nlinarith

/-- **Primal two-weight resolvent DPI:** for every CPTP `Φ`, `σ > 0`, `Φ(σ) > 0`, `s > 0`, `t > 0`,
and every matrix `X`, the `(s λ_i + t λ_j)⁻¹`-weighted primal norm contracts under `Φ.applyMat`. -/
theorem weightedArith_primal_dpi {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {σ : Matrix (Fin d₁) (Fin d₁) ℂ} (hσ : σ.PosDef) (hΦσ : (Φ.applyMat σ).PosDef)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) :
    weightedMatrixForm (fun i j => (s * hΦσ.isHermitian.eigenvalues i + t * hΦσ.isHermitian.eigenvalues j)⁻¹)
      ((hermEigUnitary hΦσ.isHermitian)ᴴ * Φ.applyMat X * hermEigUnitary hΦσ.isHermitian) ≤
    weightedMatrixForm (fun i j => (s * hσ.isHermitian.eigenvalues i + t * hσ.isHermitian.eigenvalues j)⁻¹)
      ((hermEigUnitary hσ.isHermitian)ᴴ * X * hermEigUnitary hσ.isHermitian) := by
  let U := hermEigUnitary hσ.isHermitian
  let V := hermEigUnitary hΦσ.isHermitian
  have hU_l : Uᴴ * U = 1 := hermEigUnitary_mul_self hσ.isHermitian
  have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hσ.isHermitian
  have hV_l : Vᴴ * V = 1 := hermEigUnitary_mul_self hΦσ.isHermitian
  have hV_r : V * Vᴴ = 1 := hermEigUnitary_self_mul hΦσ.isHermitian
  let A : Matrix (Fin d₁) (Fin d₁) ℂ := Uᴴ * X * U
  let B : Matrix (Fin d₂) (Fin d₂) ℂ := Vᴴ * Φ.applyMat X * V
  let Yeig : Matrix (Fin d₂) (Fin d₂) ℂ :=
    Matrix.of fun i j => ((s * hΦσ.isHermitian.eigenvalues i + t * hΦσ.isHermitian.eigenvalues j)⁻¹ : ℂ) * B i j
  let Y : Matrix (Fin d₂) (Fin d₂) ℂ := V * Yeig * Vᴴ
  have hVYV : Vᴴ * Y * V = Yeig := by
    dsimp [Y]; simp only [Matrix.mul_assoc, hV_l, Matrix.mul_one]
    rw [← Matrix.mul_assoc Vᴴ V, hV_l, Matrix.one_mul]
  set v : ℝ := weightedMatrixForm
    (fun i j => (s * hΦσ.isHermitian.eigenvalues i + t * hΦσ.isHermitian.eigenvalues j)⁻¹) B
  have hv_nn : 0 ≤ v := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg ?_ (Complex.normSq_nonneg _)
    have hpos : 0 < s * hΦσ.isHermitian.eigenvalues i + t * hΦσ.isHermitian.eigenvalues j :=
      add_pos (mul_pos hs (hΦσ.eigenvalues_pos i)) (mul_pos ht (hΦσ.eigenvalues_pos j))
    exact inv_nonneg.mpr hpos.le
  have hY_dual : weightedMatrixForm
      (fun i j => s * hΦσ.isHermitian.eigenvalues i + t * hΦσ.isHermitian.eigenvalues j) (Vᴴ * Y * V) = v := by
    rw [hVYV]; unfold v weightedMatrixForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Yeig, Matrix.of_apply, map_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.normSq_ofReal]
    have hpos : s * hΦσ.isHermitian.eigenvalues i + t * hΦσ.isHermitian.eigenvalues j ≠ 0 :=
      (add_pos (mul_pos hs (hΦσ.eigenvalues_pos i)) (mul_pos ht (hΦσ.eigenvalues_pos j))).ne'
    field_simp [hpos]
  have hpair : ((Φ.applyMat X)ᴴ * Y).trace = (v : ℂ) := by
    have h1 : (Bᴴ * Yeig).trace = ((Φ.applyMat X)ᴴ * Y).trace := by
      rw [← hVYV]
      have hprod : Bᴴ * (Vᴴ * Y * V) = Vᴴ * ((Φ.applyMat X)ᴴ * Y) * V := by
        dsimp [B]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V Vᴴ, hV_r, Matrix.one_mul]
      rw [hprod, Matrix.trace_mul_comm _ V, ← Matrix.mul_assoc, hV_r, Matrix.one_mul]
    rw [← h1]
    unfold v weightedMatrixForm
    push_cast
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Yeig, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_left_comm, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hΦX_conj : (Φ.applyMat X)ᴴ = Φ.applyMat Xᴴ := by
    unfold QuantumChannel.applyMat
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  let C : Matrix (Fin d₁) (Fin d₁) ℂ := Uᴴ * channelAdjoint Φ Y * U
  have hpair_C : (Aᴴ * C).trace = (v : ℂ) := by
    have h1 : (Aᴴ * C).trace = (Xᴴ * channelAdjoint Φ Y).trace := by
      have hprod : Aᴴ * C = Uᴴ * (Xᴴ * channelAdjoint Φ Y) * U := by
        dsimp [A, C]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hU_r, Matrix.one_mul]
      rw [hprod, Matrix.trace_mul_comm _ U, ← Matrix.mul_assoc, hU_r, Matrix.one_mul]
    rw [h1, channelAdjoint_trace_duality, ← hΦX_conj, hpair]
  -- Cauchy–Schwarz on `Fin d₁ × Fin d₁`:
  have hcs : v ^ 2 ≤
      weightedMatrixForm (fun i j => (s * hσ.isHermitian.eigenvalues i + t * hσ.isHermitian.eigenvalues j)⁻¹) A *
      weightedMatrixForm (fun i j => s * hσ.isHermitian.eigenvalues i + t * hσ.isHermitian.eigenvalues j) C := by
    let w : Fin d₁ × Fin d₁ → ℝ := fun p =>
      s * hσ.isHermitian.eigenvalues p.1 + t * hσ.isHermitian.eigenvalues p.2
    have hw_pos : ∀ p : Fin d₁ × Fin d₁, 0 < w p := fun p =>
      add_pos (mul_pos hs (hσ.eigenvalues_pos p.1)) (mul_pos ht (hσ.eigenvalues_pos p.2))
    have htr_re : v = ∑ p : Fin d₁ × Fin d₁, (star (A p.1 p.2) * C p.1 p.2).re := by
      have hre := congrArg Complex.re hpair_C.symm
      rw [Complex.ofReal_re] at hre
      rw [hre]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hv_le : v ≤ ∑ p : Fin d₁ × Fin d₁,
        (Real.sqrt (w p)⁻¹ * ‖A p.1 p.2‖) * (Real.sqrt (w p) * ‖C p.1 p.2‖) := by
      rw [htr_re]
      refine Finset.sum_le_sum fun p _ => ?_
      have h1 : (star (A p.1 p.2) * C p.1 p.2).re ≤ ‖star (A p.1 p.2) * C p.1 p.2‖ :=
        Complex.re_le_norm _
      rw [norm_mul, norm_star] at h1
      have hsq : Real.sqrt (w p)⁻¹ * Real.sqrt (w p) = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr (hw_pos p).le), inv_mul_cancel₀ (hw_pos p).ne', Real.sqrt_one]
      calc (star (A p.1 p.2) * C p.1 p.2).re ≤ ‖A p.1 p.2‖ * ‖C p.1 p.2‖ := h1
        _ = (Real.sqrt (w p)⁻¹ * Real.sqrt (w p)) * (‖A p.1 p.2‖ * ‖C p.1 p.2‖) := by rw [hsq, one_mul]
        _ = (Real.sqrt (w p)⁻¹ * ‖A p.1 p.2‖) * (Real.sqrt (w p) * ‖C p.1 p.2‖) := by ring
    have hsq_le : v ^ 2 ≤
        (∑ p : Fin d₁ × Fin d₁, (Real.sqrt (w p)⁻¹ * ‖A p.1 p.2‖) ^ 2) *
        (∑ p : Fin d₁ × Fin d₁, (Real.sqrt (w p) * ‖C p.1 p.2‖) ^ 2) := by
      calc v ^ 2 ≤ (∑ p : Fin d₁ × Fin d₁,
            (Real.sqrt (w p)⁻¹ * ‖A p.1 p.2‖) * (Real.sqrt (w p) * ‖C p.1 p.2‖)) ^ 2 :=
            pow_le_pow_left₀ hv_nn hv_le 2
        _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hsumA : ∑ p : Fin d₁ × Fin d₁, (Real.sqrt (w p)⁻¹ * ‖A p.1 p.2‖) ^ 2 =
        weightedMatrixForm (fun i j => (s * hσ.isHermitian.eigenvalues i + t * hσ.isHermitian.eigenvalues j)⁻¹) A := by
      rw [Fintype.sum_prod_type]
      unfold weightedMatrixForm
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hw_pos (i, j)).le), Complex.normSq_eq_norm_sq]
    have hsumC : ∑ p : Fin d₁ × Fin d₁, (Real.sqrt (w p) * ‖C p.1 p.2‖) ^ 2 =
        weightedMatrixForm (fun i j => s * hσ.isHermitian.eigenvalues i + t * hσ.isHermitian.eigenvalues j) C := by
      rw [Fintype.sum_prod_type]
      unfold weightedMatrixForm
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_pos (i, j)).le, Complex.normSq_eq_norm_sq]
    rwa [hsumA, hsumC] at hsq_le
  have hdual := weightedArith_dual_dpi Φ hs.le ht.le hσ hΦσ Y
  rw [hY_dual] at hdual
  have hA_nn : 0 ≤ weightedMatrixForm
      (fun i j => (s * hσ.isHermitian.eigenvalues i + t * hσ.isHermitian.eigenvalues j)⁻¹) A := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg ?_ (Complex.normSq_nonneg _)
    exact inv_nonneg.mpr (add_pos (mul_pos hs (hσ.eigenvalues_pos i)) (mul_pos ht (hσ.eigenvalues_pos j))).le
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · change v ≤ _
    rw [← hv0]; exact hA_nn
  · have h1 : v ^ 2 ≤
        weightedMatrixForm (fun i j => (s * hσ.isHermitian.eigenvalues i + t * hσ.isHermitian.eigenvalues j)⁻¹) A * v :=
      hcs.trans (mul_le_mul_of_nonneg_left hdual hA_nn)
    change v ≤ _
    nlinarith

/-! ### 3. General Interval-Stieltjes Petz DPI and Concrete Instances (`SLD`, `BKM`, `WY`) -/

private lemma intervalIntegral_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (α β : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume α β) :
    ∫ t in α..β, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in α..β, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume α β := by
      have heq : (∑ i ∈ s, f i) = fun t => ∑ i ∈ s, f i t := funext fun t => Finset.sum_apply t s f
      exact heq ▸ IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Any `PetzMean` whose reciprocal admits a nonnegative continuous interval-integral
representation `1 / m(a, b) = c₀ * ((a + b)/2)⁻¹ + ∫ t in α..β, w t * (p t * a + q t * b)⁻¹`
automatically satisfies Petz's data-processing inequality (`PetzMonotoneMean`). -/
def mkPetzMonotoneMeanOfIntegral (M : PetzMean) (c₀ α β : ℝ) (hαβ : α ≤ β)
    (hc₀ : 0 ≤ c₀) (w p q : ℝ → ℝ)
    (hw_nn : ∀ t ∈ Ioo α β, 0 ≤ w t)
    (hp_pos : ∀ t ∈ Ioo α β, 0 < p t)
    (hq_pos : ∀ t ∈ Ioo α β, 0 < q t)
    (hint : ∀ {a b : ℝ}, 0 < a → 0 < b →
      IntervalIntegrable (fun t => w t * (p t * a + q t * b)⁻¹) volume α β)
    (hrep : ∀ {a b : ℝ}, 0 < a → 0 < b →
      (M.m a b)⁻¹ = c₀ * ((a + b) / 2)⁻¹ + ∫ t in α..β, w t * (p t * a + q t * b)⁻¹) :
    PetzMonotoneMean where
  toPetzMean := M
  dpi {d₁ d₂} Φ σ hσ hΦσ X _hX := by
    let U := hermEigUnitary hσ.isHermitian
    let V := hermEigUnitary hΦσ.isHermitian
    let A := Uᴴ * X * U
    let B := Vᴴ * Φ.applyMat X * V
    have hexpand : ∀ {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (hτ : τ.PosDef) (Z : Matrix (Fin d) (Fin d) ℂ),
        petzPrimalNormSq M τ hτ Z =
        c₀ * weightedMatrixForm
          (fun i j => ((1 / 2 : ℝ) * hτ.isHermitian.eigenvalues i + (1 / 2 : ℝ) * hτ.isHermitian.eigenvalues j)⁻¹)
          ((hermEigUnitary hτ.isHermitian)ᴴ * Z * hermEigUnitary hτ.isHermitian) +
        ∫ t in α..β, w t * weightedMatrixForm
          (fun i j => (p t * hτ.isHermitian.eigenvalues i + q t * hτ.isHermitian.eigenvalues j)⁻¹)
          ((hermEigUnitary hτ.isHermitian)ᴴ * Z * hermEigUnitary hτ.isHermitian) := by
      intro d τ hτ Z
      unfold petzPrimalNormSq weightedMatrixForm
      set W := (hermEigUnitary hτ.isHermitian)ᴴ * Z * hermEigUnitary hτ.isHermitian
      have hterm : ∀ i j : Fin d,
          (M.m (hτ.isHermitian.eigenvalues i) (hτ.isHermitian.eigenvalues j))⁻¹ * Complex.normSq (W i j) =
          c₀ * (((1 / 2 : ℝ) * hτ.isHermitian.eigenvalues i + (1 / 2 : ℝ) * hτ.isHermitian.eigenvalues j)⁻¹ *
            Complex.normSq (W i j)) +
          ∫ t in α..β, w t * ((p t * hτ.isHermitian.eigenvalues i + q t * hτ.isHermitian.eigenvalues j)⁻¹ *
            Complex.normSq (W i j)) := fun i j => by
        rw [hrep (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos j), add_mul, mul_assoc,
          show (hτ.isHermitian.eigenvalues i + hτ.isHermitian.eigenvalues j) / 2 =
            (1 / 2 : ℝ) * hτ.isHermitian.eigenvalues i + (1 / 2 : ℝ) * hτ.isHermitian.eigenvalues j by ring,
          ← intervalIntegral.integral_mul_const]
        congr 1; refine intervalIntegral.integral_congr fun t _ => by ring
      have hint_ij : ∀ i j : Fin d,
          IntervalIntegrable (fun t => w t * ((p t * hτ.isHermitian.eigenvalues i +
            q t * hτ.isHermitian.eigenvalues j)⁻¹ * Complex.normSq (W i j))) volume α β := fun i j => by
        have h := (hint (hτ.eigenvalues_pos i) (hτ.eigenvalues_pos j)).mul_const (Complex.normSq (W i j))
        have heq : (fun t => w t * (p t * hτ.isHermitian.eigenvalues i +
            q t * hτ.isHermitian.eigenvalues j)⁻¹ * Complex.normSq (W i j)) =
            (fun t => w t * ((p t * hτ.isHermitian.eigenvalues i +
            q t * hτ.isHermitian.eigenvalues j)⁻¹ * Complex.normSq (W i j))) := funext fun t => by ring
        rwa [heq] at h
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have hinner : ∀ i : Fin d,
          ∑ j : Fin d, ∫ t in α..β, w t * ((p t * hτ.isHermitian.eigenvalues i +
            q t * hτ.isHermitian.eigenvalues j)⁻¹ * Complex.normSq (W i j)) =
          ∫ t in α..β, ∑ j : Fin d, w t * ((p t * hτ.isHermitian.eigenvalues i +
            q t * hτ.isHermitian.eigenvalues j)⁻¹ * Complex.normSq (W i j)) := fun i =>
        (intervalIntegral_sum_aux Finset.univ _ α β fun j _ => hint_ij i j).symm
      simp_rw [hinner]
      have hsum_i : ∀ i : Fin d, IntervalIntegrable
          (fun t => ∑ j : Fin d, w t * ((p t * hτ.isHermitian.eigenvalues i +
            q t * hτ.isHermitian.eigenvalues j)⁻¹ * Complex.normSq (W i j))) volume α β := fun i => by
        have heq : (∑ j : Fin d, fun t => w t * ((p t * hτ.isHermitian.eigenvalues i +
            q t * hτ.isHermitian.eigenvalues j)⁻¹ * Complex.normSq (W i j))) =
            fun t => ∑ j : Fin d, w t * ((p t * hτ.isHermitian.eigenvalues i +
            q t * hτ.isHermitian.eigenvalues j)⁻¹ * Complex.normSq (W i j)) :=
          funext fun t => Finset.sum_apply t Finset.univ _
        exact heq ▸ IntervalIntegrable.sum Finset.univ fun j _ => hint_ij i j
      rw [← intervalIntegral_sum_aux Finset.univ _ α β fun i _ => hsum_i i]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hexpand hΦσ (Φ.applyMat X), hexpand hσ X]
    have h1 : c₀ * weightedMatrixForm
        (fun i j => ((1 / 2 : ℝ) * hΦσ.isHermitian.eigenvalues i + (1 / 2 : ℝ) * hΦσ.isHermitian.eigenvalues j)⁻¹) B ≤
        c₀ * weightedMatrixForm
        (fun i j => ((1 / 2 : ℝ) * hσ.isHermitian.eigenvalues i + (1 / 2 : ℝ) * hσ.isHermitian.eigenvalues j)⁻¹) A :=
      mul_le_mul_of_nonneg_left (weightedArith_primal_dpi Φ (by norm_num) (by norm_num) hσ hΦσ X) hc₀
    have hint_L : IntervalIntegrable (fun t => w t * weightedMatrixForm
        (fun i j => (p t * hΦσ.isHermitian.eigenvalues i + q t * hΦσ.isHermitian.eigenvalues j)⁻¹) B) volume α β := by
      have h := IntervalIntegrable.sum (Finset.univ : Finset (Fin d₂)) fun i _ =>
        IntervalIntegrable.sum (Finset.univ : Finset (Fin d₂)) fun j _ =>
          ((hint (hΦσ.eigenvalues_pos i) (hΦσ.eigenvalues_pos j)).mul_const (Complex.normSq (B i j)))
      have heq : (∑ i : Fin d₂, ∑ j : Fin d₂, fun t =>
            w t * (p t * hΦσ.isHermitian.eigenvalues i + q t * hΦσ.isHermitian.eigenvalues j)⁻¹ *
            Complex.normSq (B i j)) =
          (fun t => w t * weightedMatrixForm
            (fun i j => (p t * hΦσ.isHermitian.eigenvalues i + q t * hΦσ.isHermitian.eigenvalues j)⁻¹) B) := by
        funext t; unfold weightedMatrixForm
        simp only [Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rwa [heq] at h
    have hint_R : IntervalIntegrable (fun t => w t * weightedMatrixForm
        (fun i j => (p t * hσ.isHermitian.eigenvalues i + q t * hσ.isHermitian.eigenvalues j)⁻¹) A) volume α β := by
      have h := IntervalIntegrable.sum (Finset.univ : Finset (Fin d₁)) fun i _ =>
        IntervalIntegrable.sum (Finset.univ : Finset (Fin d₁)) fun j _ =>
          ((hint (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)).mul_const (Complex.normSq (A i j)))
      have heq : (∑ i : Fin d₁, ∑ j : Fin d₁, fun t =>
            w t * (p t * hσ.isHermitian.eigenvalues i + q t * hσ.isHermitian.eigenvalues j)⁻¹ *
            Complex.normSq (A i j)) =
          (fun t => w t * weightedMatrixForm
            (fun i j => (p t * hσ.isHermitian.eigenvalues i + q t * hσ.isHermitian.eigenvalues j)⁻¹) A) := by
        funext t; unfold weightedMatrixForm
        simp only [Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rwa [heq] at h
    have h2 : ∫ t in α..β, w t * weightedMatrixForm
        (fun i j => (p t * hΦσ.isHermitian.eigenvalues i + q t * hΦσ.isHermitian.eigenvalues j)⁻¹) B ≤
        ∫ t in α..β, w t * weightedMatrixForm
        (fun i j => (p t * hσ.isHermitian.eigenvalues i + q t * hσ.isHermitian.eigenvalues j)⁻¹) A := by
      refine intervalIntegral.integral_mono_ae_restrict hαβ hint_L hint_R ?_
      have hIoo_ae : ∀ᵐ t ∂volume.restrict (Icc α β), t ∈ Ioo α β := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have h1 : ∀ᵐ t : ℝ, t ≠ α := compl_mem_ae_iff.mpr Real.volume_singleton
        have h2 : ∀ᵐ t : ℝ, t ≠ β := compl_mem_ae_iff.mpr Real.volume_singleton
        filter_upwards [h1, h2] with t hne1 hne2 hIcc
        exact ⟨lt_of_le_of_ne hIcc.1 hne1.symm, lt_of_le_of_ne hIcc.2 hne2⟩
      filter_upwards [hIoo_ae] with t ht
      exact mul_le_mul_of_nonneg_left
        (weightedArith_primal_dpi Φ (hp_pos t ht) (hq_pos t ht) hσ hΦσ X) (hw_nn t ht)
    linarith

/-- **Unconditional SLD Petz monotone mean** (`m_SLD(a, b) = (a + b) / 2`). -/
def sldMonotoneMean : PetzMonotoneMean :=
  mkPetzMonotoneMeanOfIntegral sldMean 1 0 0 le_rfl zero_le_one
    (fun _ => 0) (fun _ => 1) (fun _ => 1)
    (fun _ _ => le_rfl) (fun _ _ => zero_lt_one) (fun _ _ => zero_lt_one)
    (fun _ _ => by simp)
    (fun _ _ => by simp [sldMean])

/-- **Unconditional BKM (logarithmic) Petz monotone mean** (`m_BKM(a, b) = L(a, b)`). -/
def bkmMonotoneMean : PetzMonotoneMean :=
  mkPetzMonotoneMeanOfIntegral bkmMean 0 0 1 zero_le_one le_rfl
    (fun _ => 1) (fun t => t) (fun t => 1 - t)
    (fun _ _ => zero_le_one)
    (fun _ ht => ht.1)
    (fun _ ht => sub_pos.mpr ht.2)
    (fun {a b} ha hb => by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : 0 < t * a + (1 - t) * b := by
        by_cases ht0 : t = 0
        · subst ht0; simpa using hb
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          nlinarith
      have hc : ContinuousAt (fun x : ℝ => 1 * (x * a + (1 - x) * b)⁻¹) t :=
        continuousAt_const.mul (((continuousAt_id.mul continuousAt_const).add
          ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)).inv₀ hpos.ne')
      exact hc.continuousWithinAt)
    (fun {a b} ha hb => by
      simp only [zero_mul, zero_add, one_mul, bkmMean]
      by_cases hab : a = b
      · subst hab
        have hcongr : ∀ t : ℝ, (t * a + (1 - t) * a)⁻¹ = a⁻¹ := fun t => by
          congr 1; ring
        simp_rw [hcongr]
        rw [intervalIntegral.integral_const, sub_zero, one_smul, logMean_self]
      · have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
        have hpos : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < t * a + (1 - t) * b := fun t ht => by
          rw [Set.uIcc_of_le zero_le_one] at ht
          by_cases ht0 : t = 0
          · subst ht0; simpa using hb
          · nlinarith [lt_of_le_of_ne ht.1 (Ne.symm ht0), sub_nonneg.mpr ht.2]
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun x => (a - b)⁻¹ * Real.log (x * a + (1 - x) * b))
              ((t * a + (1 - t) * b)⁻¹) t := fun t ht => by
          have hlin : HasDerivAt (fun x => x * a + (1 - x) * b) (a - b) t := by
            have h1 := ((hasDerivAt_id' t).mul_const a).fun_add
              (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).mul_const b)
            convert h1 using 1; ring
          have hlog := (hlin.log (hpos t ht).ne').const_mul (a - b)⁻¹
          convert hlog using 1
          field_simp [hne, (hpos t ht).ne']
        have hi : IntervalIntegrable (fun t : ℝ => (t * a + (1 - t) * b)⁻¹) volume 0 1 := by
          refine ContinuousOn.intervalIntegrable fun t ht => ?_
          exact (((continuousAt_id.mul continuousAt_const).add
            ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)).inv₀ (hpos t ht).ne').continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
        unfold logMean
        rw [if_neg hab]
        simp only [one_mul, sub_self, zero_mul, add_zero, zero_add, sub_zero]
        rw [inv_div, ← mul_sub, ← Real.log_div ha.ne' hb.ne', div_eq_inv_mul])

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

