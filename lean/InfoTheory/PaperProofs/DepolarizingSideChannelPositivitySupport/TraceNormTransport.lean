import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.CitedInputs
import Mathlib.Tactic.NoncommRing

/-! Trace-norm bounds for the positive maps used in the finite-block recovery argument. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped BigOperators Matrix ComplexOrder
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem traceNorm_positive_difference {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    ∃ P Q : Matrix I I ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      P - Q = X ∧ P.trace.re + Q.trace.re = traceNorm X := by
  let U : Matrix I I ℂ := hX.eigenvectorUnitary
  let P₀ := Matrix.diagonal fun i : I => ((max (hX.eigenvalues i) 0 : ℝ) : ℂ)
  let Q₀ := Matrix.diagonal fun i : I => ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ)
  have hP₀ : P₀.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.zero_le_real.mpr (le_max_right (hX.eigenvalues i) 0)
  have hQ₀ : Q₀.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.zero_le_real.mpr (le_max_right (-hX.eigenvalues i) 0)
  have hU : Uᴴ * U = 1 := hX.eigenvectorUnitary.2.1
  have hdiff : P₀ - Q₀ = Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) := by
    unfold P₀ Q₀
    rw [Matrix.diagonal_sub]
    apply congrArg Matrix.diagonal
    funext i
    rw [← Complex.ofReal_sub]
    apply congrArg Complex.ofReal
    by_cases hi : 0 ≤ hX.eigenvalues i
    · rw [max_eq_left hi, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (le_of_not_ge hi), max_eq_left (by linarith)]
      ring
  refine ⟨U * P₀ * Uᴴ, U * Q₀ * Uᴴ, hP₀.mul_mul_conjTranspose_same U,
    hQ₀.mul_mul_conjTranspose_same U, ?_, ?_⟩
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiff]
    exact (spectral_decomp_mat hX).symm
  · rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    simp only [P₀, Q₀, Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum,
      Complex.ofReal_re, traceNorm, dif_pos hX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 ≤ hX.eigenvalues i
    · rw [max_eq_left hi, max_eq_right (by linarith), abs_of_nonneg hi, add_zero]
    · rw [max_eq_right (le_of_not_ge hi), max_eq_left (by linarith),
        abs_of_nonpos (le_of_not_ge hi), zero_add]

/-- Any difference of positive matrices bounds its trace norm by their total trace. -/
theorem traceNorm_le_trace_of_positive_difference {P Q : Matrix I I ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    traceNorm (P - Q) ≤ P.trace.re + Q.trace.re := by
  have hX := hP.isHermitian.sub hQ.isHermitian
  let U : Matrix I I ℂ := hX.eigenvectorUnitary
  have hU₁ : Uᴴ * U = 1 := hX.eigenvectorUnitary.2.1
  have hU₂ : U * Uᴴ = 1 := hX.eigenvectorUnitary.2.2
  let P₀ := Uᴴ * P * U
  let Q₀ := Uᴴ * Q * U
  have hP₀ : P₀.PosSemidef := hP.conjTranspose_mul_mul_same U
  have hQ₀ : Q₀.PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hDiag : P₀ - Q₀ = Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) := by
    let D := Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))
    have hspec : P - Q = U * D * Uᴴ := spectral_decomp_mat hX
    calc
      P₀ - Q₀ = Uᴴ * (P - Q) * U := by simp [P₀, Q₀, Matrix.mul_sub, Matrix.sub_mul]
      _ = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hspec]; noncomm_ring
      _ = D := by simp [hU₁]
  have hEntries (i : I) : hX.eigenvalues i = (P₀ i i).re - (Q₀ i i).re := by
    have h := congrArg (fun X : Matrix I I ℂ => (X i i).re) hDiag
    simpa using h.symm
  have hTraceP : P₀.trace = P.trace := by
    unfold P₀
    rw [Matrix.trace_mul_cycle, hU₂, Matrix.one_mul]
  have hTraceQ : Q₀.trace = Q.trace := by
    unfold Q₀
    rw [Matrix.trace_mul_cycle, hU₂, Matrix.one_mul]
  rw [traceNorm, dif_pos hX, ← hTraceP, ← hTraceQ]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hEntries, abs_le]
  have hpi : 0 ≤ (P₀ i i).re := (Complex.le_def.mp (hP₀.diag_nonneg (i := i))).1
  have hqi : 0 ≤ (Q₀ i i).re := (Complex.le_def.mp (hQ₀.diag_nonneg (i := i))).1
  exact ⟨by linarith, by linarith⟩

private theorem traceNorm_neg_le {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    traceNorm (-X) ≤ traceNorm X := by
  obtain ⟨P, Q, hP, hQ, hX_eq, htrace⟩ := traceNorm_positive_difference hX
  rw [← htrace, ← hX_eq, neg_sub, add_comm]
  exact traceNorm_le_trace_of_positive_difference hQ hP

/-- Negation preserves the trace norm of a Hermitian matrix. -/
theorem traceNorm_hermitian_neg {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    traceNorm (-X) = traceNorm X :=
  le_antisymm (traceNorm_neg_le hX) (by simpa only [neg_neg] using traceNorm_neg_le hX.neg)

/-- A positive map with trace gain bounded by `c` on positive inputs has the same trace-norm
gain on all Hermitian inputs. -/
theorem traceNorm_positive_map_le (L : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (c : ℝ)
    (hL : ∀ {P}, P.PosSemidef → (L P).PosSemidef)
    (htrace : ∀ {P}, P.PosSemidef → (L P).trace.re ≤ c * P.trace.re)
    {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    traceNorm (L X) ≤ c * traceNorm X := by
  obtain ⟨P, Q, hP, hQ, hX_eq, hTrace⟩ := traceNorm_positive_difference hX
  rw [← hX_eq, map_sub]
  calc
    traceNorm (L P - L Q) ≤ (L P).trace.re + (L Q).trace.re :=
      traceNorm_le_trace_of_positive_difference (hL hP) (hL hQ)
    _ ≤ c * traceNorm (P - Q) := by
      rw [← hX_eq] at hTrace
      rw [← hTrace, mul_add]
      exact add_le_add (htrace hP) (htrace hQ)

private theorem traceNorm_real_smul_le {c : ℝ} (hc : 0 ≤ c)
    {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    traceNorm ((c : ℂ) • X) ≤ c * traceNorm X := by
  let L : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ := (c : ℂ) • LinearMap.id
  have hPos {P : Matrix I I ℂ} (hP : P.PosSemidef) : (L P).PosSemidef :=
    hP.smul (Complex.zero_le_real.mpr hc)
  have hTrace {P : Matrix I I ℂ} (_ : P.PosSemidef) :
      (L P).trace.re ≤ c * P.trace.re := by
    change (((c : ℂ) • P).trace.re) ≤ c * P.trace.re
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact traceNorm_positive_map_le L c hPos hTrace hX

/-- Positive scalar multiplication scales the trace norm exactly. -/
theorem traceNorm_real_smul {c : ℝ} (hc : 0 ≤ c) {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    traceNorm ((c : ℂ) • X) = c * traceNorm X := by
  refine le_antisymm (traceNorm_real_smul_le hc hX) ?_
  rcases eq_or_lt_of_le hc with heq | hpos
  · simpa only [← heq, Complex.ofReal_zero, zero_mul] using traceNorm_nonneg ((0 : ℂ) • X)
  · have hscaled : ((c : ℂ) • X).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
    have h := traceNorm_real_smul_le (inv_nonneg.mpr hpos.le) hscaled
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul] at h
    have h' := mul_le_mul_of_nonneg_left h hc
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h'

/-- Positive complex-linear maps preserve Hermitian matrices. -/
theorem positive_map_hermitian (L : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (hL : ∀ {P}, P.PosSemidef → (L P).PosSemidef) {X : Matrix I I ℂ}
    (hX : X.IsHermitian) : (L X).IsHermitian := by
  obtain ⟨P, Q, hP, hQ, hX_eq, _⟩ := traceNorm_positive_difference hX
  rw [← hX_eq, map_sub]
  exact (hL hP).isHermitian.sub (hL hQ).isHermitian

/-- The triangle inequality on Hermitian matrices. -/
theorem traceNorm_hermitian_add_le {X Y : Matrix I I ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨P, Q, hP, hQ, hX_eq, hX_tr⟩ := traceNorm_positive_difference hX
  obtain ⟨R, S, hR, hS, hY_eq, hY_tr⟩ := traceNorm_positive_difference hY
  have hsum : X + Y = (P + R) - (Q + S) := by rw [← hX_eq, ← hY_eq]; abel
  rw [hsum, ← hX_tr, ← hY_tr]
  linarith only [traceNorm_le_trace_of_positive_difference (hP.add hR) (hQ.add hS),
    show (P + R).trace.re = P.trace.re + R.trace.re by simp [Matrix.trace_add, Complex.add_re],
    show (Q + S).trace.re = Q.trace.re + S.trace.re by simp [Matrix.trace_add, Complex.add_re]]

/-- Conjugation by `S`, as a complex-linear map. -/
def matrixConjugation (S : Matrix J I ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ where
  toFun X := S * X * Sᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp]
lemma matrixConjugation_apply (S : Matrix J I ℂ) (X : Matrix I I ℂ) :
    matrixConjugation S X = S * X * Sᴴ :=
  rfl

/-- The trace-norm gain under congruence is bounded by the scalar upper bound on `Sᴴ * S`. -/
theorem traceNorm_conjugation_le (S : Matrix J I ℂ) (c : ℝ)
    (hS : (c • (1 : Matrix I I ℂ) - Sᴴ * S).PosSemidef)
    {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    traceNorm (S * X * Sᴴ) ≤ c * traceNorm X := by
  have htrace {P : Matrix I I ℂ} (hP : P.PosSemidef) :
      (matrixConjugation S P).trace.re ≤ c * P.trace.re := by
    have h := posSemidef_trace_mul_re_nonneg hS hP
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul] at h
    rw [matrixConjugation_apply, Matrix.trace_mul_cycle]
    apply sub_nonneg.mp
    simpa [Complex.sub_re, Complex.real_smul, Complex.mul_re] using h
  exact traceNorm_positive_map_le (matrixConjugation S) c
    (fun h => h.mul_mul_conjTranspose_same S) htrace hX

/-- A trace-preserving map with a replacement floor contracts traceless Hermitian inputs. -/
theorem traceNorm_doeblin_contraction
    (L : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) {τ : Matrix I I ℂ} (hτ : τ.trace = 1)
    (d : ℝ) (htrace : ∀ X, (L X).trace = X.trace)
    (hfloor : ∀ {P}, P.PosSemidef → (L P - ((d : ℂ) * P.trace) • τ).PosSemidef)
    {X : Matrix I I ℂ} (hX : X.IsHermitian) (hXtrace : X.trace = 0) :
    traceNorm (L X) ≤ (1 - d) * traceNorm X := by
  let residual : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
    L - (((d : ℂ) • Matrix.traceLinearMap I ℂ ℂ).smulRight τ)
  have hresidual (P : Matrix I I ℂ) : residual P = L P - ((d : ℂ) * P.trace) • τ := rfl
  have htr {P : Matrix I I ℂ} (_ : P.PosSemidef) :
      (residual P).trace.re ≤ (1 - d) * P.trace.re := by
    rw [hresidual, Matrix.trace_sub, Matrix.trace_smul, hτ, htrace]
    simp only [smul_eq_mul, mul_one, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  have h := traceNorm_positive_map_le residual (1 - d)
    (fun {P} hP => by rw [hresidual]; exact hfloor hP) htr hX
  rw [hresidual, hXtrace, mul_zero, zero_smul, sub_zero] at h
  exact h

run_cmd do
  for result in #[``traceNorm_le_trace_of_positive_difference,
      ``traceNorm_hermitian_neg,
      ``traceNorm_positive_map_le,
      ``traceNorm_real_smul,
      ``positive_map_hermitian,
      ``traceNorm_hermitian_add_le,
      ``matrixConjugation_apply,
      ``traceNorm_conjugation_le,
      ``traceNorm_doeblin_contraction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
