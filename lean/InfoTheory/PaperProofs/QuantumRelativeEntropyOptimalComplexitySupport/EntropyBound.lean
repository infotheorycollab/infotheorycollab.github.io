import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Moment
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.FidelityAndChernoff
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Hellinger
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Theorem 1(a). Natural logarithms restricted to the support, with
the operator set to zero on the orthogonal complement. Dominance gives
zero coefficient to every excluded reference eigenvector. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

def basis (ρ : DensityMatrix d) : M := ρ.posSemidef.isHermitian.eigenvectorUnitary
def eig (ρ : DensityMatrix d) := ρ.posSemidef.isHermitian.eigenvalues
def diagR (x : Fin d → ℝ) : M := Matrix.diagonal (fun i => (x i : ℂ))
def stateLog (ρ : DensityMatrix d) : M :=
  basis ρ * diagR (fun i => log (eig ρ i)) * (basis ρ)ᴴ
def logVariance (ρ σ : DensityMatrix d) :=
  (ρ.mat * (stateLog ρ - stateLog σ)^2).trace.re -
    (ρ.mat * (stateLog ρ - stateLog σ)).trace.re ^ 2

lemma basis_left (ρ : DensityMatrix d) : (basis ρ)ᴴ * basis ρ = 1 :=
  hermitian_eigenvector_unitary_left _
lemma basis_right (ρ : DensityMatrix d) : basis ρ * (basis ρ)ᴴ = 1 :=
  hermitian_eigenvector_unitary_right _
lemma basis_diag (ρ : DensityMatrix d) : ρ.mat = basis ρ * diagR (eig ρ) * (basis ρ)ᴴ :=
  hermitian_spectral_eq _
lemma eig_sum (ρ : DensityMatrix d) : ∑ i, eig ρ i = 1 := by
  have he := ρ.trace_one
  rw [basis_diag ρ, unitary_conj_trace (basis_left ρ), diagR, Matrix.trace_diagonal,
    ← Complex.ofReal_sum] at he
  exact_mod_cast he

lemma diagR_herm (x : Fin d → ℝ) : (diagR x).IsHermitian := by
  ext i j
  by_cases he : i = j
  · subst j; simp [diagR]
  · simp [diagR, Matrix.diagonal_apply, he, Ne.symm he]

lemma stateLog_herm (ρ : DensityMatrix d) : (stateLog ρ).IsHermitian := by
  unfold stateLog
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, (diagR_herm _).eq, Matrix.mul_assoc]

def changeBasis (ρ σ : DensityMatrix d) := (basis σ)ᴴ * basis ρ

lemma changeBasis_left (ρ σ : DensityMatrix d) : (changeBasis ρ σ)ᴴ * changeBasis ρ σ = 1 := by
  rw [changeBasis, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (basis σ), basis_right, Matrix.one_mul, basis_left]

lemma basis_col_norm {U : M} (hu : Uᴴ * U = 1) (j : Fin d) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have he := congr_fun (congr_fun hu j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at he
  have he' : ((∑ i, Complex.normSq (U i j) : ℝ) : ℂ) = 1 := by
    simpa only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      Matrix.conjTranspose_apply, Complex.star_def] using he
  exact_mod_cast he'

lemma basis_row_norm (ρ σ : DensityMatrix d) (i : Fin d) :
    ∑ j, Complex.normSq (changeBasis ρ σ i j) = 1 := by
  have he : changeBasis σ ρ = (changeBasis ρ σ)ᴴ := by simp [changeBasis]
  have hu := basis_col_norm (changeBasis_left σ ρ) i
  simpa [he, Matrix.conjTranspose_apply, Complex.star_def] using hu

lemma diagR_inner (x : Fin d → ℝ) (v : Fin d → ℂ) :
    vecInner v (diagR x *ᵥ v) = ((∑ i, x i * Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [vecInner, diagR, Matrix.mulVec_diagonal, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma state_inner (ρ : DensityMatrix d) (v : Fin d → ℂ) :
    vecInner v (ρ.mat *ᵥ v) =
    ((∑ i, eig ρ i * Complex.normSq (((basis ρ)ᴴ *ᵥ v) i) : ℝ) : ℂ) := by
  rw [basis_diag ρ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecInner_mulVec, diagR_inner]

lemma dominated_spectral (ρ σ : DensityMatrix d) {κ : ℝ} (h : ρ.mat ≤ (κ : ℂ) • σ.mat) :
    spectralDominance (eig ρ) (eig σ) (changeBasis ρ σ) κ := by
  intro z
  let v := basis σ *ᵥ z
  have he := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at he
  change 0 ≤ (κ : ℂ) * vecInner v (σ.mat *ᵥ v) - vecInner v (ρ.mat *ᵥ v) at he
  have hu : (basis σ)ᴴ *ᵥ v = z := by
    unfold v; rw [Matrix.mulVec_mulVec, basis_left, Matrix.one_mulVec]
  have hv : (basis ρ)ᴴ *ᵥ v = (changeBasis ρ σ)ᴴ *ᵥ z := by
    unfold v; rw [Matrix.mulVec_mulVec]; simp [changeBasis]
  rw [state_inner, state_inner, hu, hv, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.zero_le_real] at he
  simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using sub_nonneg.mp he

lemma trace_weighted_sq (W : M) (x : Fin d → ℝ) :
    (Wᴴ * W * diagR x).trace.re = ∑ i, ∑ j, Complex.normSq (W i j) * x j := by
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, diagR, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Finset.sum_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

lemma trace_moment (ρ σ : DensityMatrix d) :
    (ρ.mat * (stateLog ρ - stateLog σ)^2).trace.re =
      secondMoment (eig ρ) (eig σ) (changeBasis ρ σ) := by
  let L := stateLog ρ - stateLog σ
  have hL : L.IsHermitian := (stateLog_herm ρ).sub (stateLog_herm σ)
  let W := (basis σ)ᴴ * L * basis ρ
  have he : Wᴴ * W = (basis ρ)ᴴ * (L^2) * basis ρ := by
    unfold W
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL.eq,
      Matrix.conjTranspose_conjTranspose, sq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (basis σ), basis_right, Matrix.one_mul]
  have ht : (ρ.mat * L^2).trace = (Wᴴ * W * diagR (eig ρ)).trace := by
    rw [he, basis_diag ρ]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc (basis ρ)ᴴ]
    rw [Matrix.trace_mul_comm (diagR (eig ρ))]; simp only [Matrix.mul_assoc]
  have hW : W = changeBasis ρ σ * diagR (fun i => log (eig ρ i)) -
      diagR (fun i => log (eig σ i)) * changeBasis ρ σ := by
    unfold W L stateLog changeBasis
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [basis_left, Matrix.mul_one, ← Matrix.mul_assoc (basis σ)ᴴ (basis σ),
      basis_left, Matrix.one_mul]
  have hw (i j : Fin d) : W i j = changeBasis ρ σ i j *
      ((log (eig ρ j) - log (eig σ i) : ℝ) : ℂ) := by
    rw [hW, Matrix.sub_apply, diagR, diagR, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Complex.ofReal_sub]; ring
  change (ρ.mat * L^2).trace.re = _
  rw [ht, trace_weighted_sq]
  unfold secondMoment
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hw, Complex.normSq_mul, Complex.normSq_ofReal]; ring

theorem varentropy (ρ σ : DensityMatrix d) {κ : ℝ} (hk : 0 ≤ κ)
    (h : ρ.mat ≤ (κ : ℂ) • σ.mat) :
    logVariance ρ σ ≤ (ρ.mat * (stateLog ρ - stateLog σ)^2).trace.re ∧
    (ρ.mat * (stateLog ρ - stateLog σ)^2).trace.re ≤ 4 / exp 1 ^ 2 + log (exp 1 + κ)^2 := by
  refine ⟨sub_le_self _ (sq_nonneg _),?_⟩
  rw [trace_moment]
  exact spectral_second_moment _ _ _ _ hk ρ.posSemidef.eigenvalues_nonneg
    σ.posSemidef.eigenvalues_nonneg (eig_sum ρ) (eig_sum σ) (basis_row_norm ρ σ)
    (basis_col_norm (changeBasis_left ρ σ)) (dominated_spectral ρ σ h)

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
end

/-! Fidelity and the trace affinity. All roots are the positive matrix
square roots. No simultaneous diagonalization is used. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

lemma frob_adjoint (A : M) : frob Aᴴ = frob A := by
  rw [frob, frob, hs, hs, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

lemma hs_columns (A : M) : hs A A = ∑ j, vecNormSq (fun i => A i j) := by
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, vecNormSq]

lemma frob_contract {U : M} (hu : opNorm U ≤ 1) (X : M) :
    frob (U * X) ≤ frob X := by
  apply sqrt_le_sqrt
  rw [hs_columns, hs_columns]
  apply Finset.sum_le_sum
  intro j _
  apply le_trans (vecNormSq_mulVec_le_opNorm U (fun i => X i j))
  exact mul_le_of_le_one_left (vecNormSq_nonneg _) (by
    simpa using pow_le_pow_left₀ (opNorm_nonneg _) hu 2)

lemma quarter_product (P Q U : M) (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    hs (Q * U * P) (Q * U * P) = hs (P * P) (Uᴴ * (Q * Q) * U) := by
  simp only [hs, Matrix.conjTranspose_mul, hp.isHermitian.eq, hq.isHermitian.eq,
    Matrix.mul_assoc]
  let Z := Uᴴ * (Q * (Q * U))
  have hh : (P * (Z * P)).trace = (P * (P * Z)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P * Z)]
  simpa only [Z, Matrix.mul_assoc] using congrArg Complex.re hh

lemma quarter_pair (P Q U : M) :
    hs (Q * U * P)ᴴ (P * Q) = (U * (P * P * (Q * Q))).trace.re := by
  rw [hs, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [Matrix.mul_assoc]

theorem fidelity_sq_le_affinity (ρ σ : DensityMatrix d) :
    rootFidelity ρ σ ^ 2 ≤ (CFC.sqrt ρ.mat * CFC.sqrt σ.mat).trace.re := by
  let P := CFC.sqrt (CFC.sqrt ρ.mat)
  let Q := CFC.sqrt (CFC.sqrt σ.mat)
  have hP : P.PosSemidef := sqrt_psd _
  have hQ : Q.PosSemidef := sqrt_psd _
  have hA : P * P = CFC.sqrt ρ.mat :=
    CFC.sqrt_mul_sqrt_self _ (sqrt_psd _).nonneg
  have hB : Q * Q = CFC.sqrt σ.mat :=
    CFC.sqrt_mul_sqrt_self _ (sqrt_psd _).nonneg
  obtain ⟨U,hu,ht⟩ := exists_opNorm_le_one_trace_eq_traceNorm
    (CFC.sqrt ρ.mat * CFC.sqrt σ.mat)
  have hρ : frob (CFC.sqrt ρ.mat) = 1 := by
    simp [frob, sqrt_hs ρ.posSemidef, ρ.trace_one]
  have hσ : frob (CFC.sqrt σ.mat) = 1 := by
    simp [frob, sqrt_hs σ.posSemidef, σ.trace_one]
  have hc : frob (Uᴴ * CFC.sqrt σ.mat * U) ≤ 1 := by
    have hh : opNorm Uᴴ ≤ 1 := (opNorm_conjTranspose U).trans_le hu
    rw [Matrix.mul_assoc]
    apply (frob_contract hh _).trans
    rw [← frob_adjoint, Matrix.conjTranspose_mul, (sqrt_psd σ.mat).isHermitian.eq]
    exact (frob_contract hh _).trans hσ.le
  have hb : frob (Q * U * P) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [frob_sq, quarter_product P Q U hP hQ, hA, hB]
    apply (hs_bound _ _).trans
    simpa [hρ] using hc
  have he := hs_bound (Q * U * P)ᴴ (P * Q)
  rw [quarter_pair, hA, hB, ht, Complex.ofReal_re, frob_adjoint] at he
  have hf : rootFidelity ρ σ ≤ frob (P * Q) :=
    he.trans (mul_le_of_le_one_left (frob_nn _) hb)
  apply (pow_le_pow_left₀ (rootFidelity_nonneg _ _) hf 2).trans
  rw [frob_sq, hs, Matrix.conjTranspose_mul, hP.isHermitian.eq, hQ.isHermitian.eq,
    Matrix.mul_assoc, Matrix.trace_mul_comm Q, ← hA, ← hB]
  simp only [Matrix.mul_assoc, le_refl]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
end

/-! Theorem 1(b), the lower spectral bound on the second argument
gives a dimension-free conversion from infidelity to relative entropy. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

def gap (C t : ℝ) := C * (t-1)^2 - (2*t^2*log t + 1 - t^2)

lemma gap_deriv (C : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gap C) (2*(C*(t-1) - 2*t*log t)) t := by
  unfold gap
  have h := hasDerivAt_id' t
  convert (((h.sub_const 1).pow 2).const_mul C).sub
    (((((h.pow 2).const_mul 2).mul (hasDerivAt_log ht.ne')).add_const 1).sub (h.pow 2)) using 1
  simp only [Pi.pow_apply]
  field_simp; ring

lemma gap_nonneg {C t : ℝ} (ht : 0 < t) (hC : 2 ≤ C) (hlog : 2 + 2*log t ≤ C) :
    0 ≤ gap C t := by
  have h1 : gap C 1 = 0 := by simp [gap]
  let g := fun x => 2*(C*(x-1)-2*x*log x)
  rcases lt_trichotomy t 1 with h|h|h
  · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (gap C) g h
      (fun x hx => (gap_deriv C (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => gap_deriv C (ht.trans hx.1))
    have hp := ht.trans hu.1
    have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv, ← one_div] at hl
    have hh := (le_div_iff₀ hp).mp (le_sub_iff_add_le.mp hl)
    have hn : g u ≤ 0 := by
      unfold g
      nlinarith only [hh, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hC)
        (sub_nonpos.mpr hu.2.le)]
    rw [he,h1] at hn
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hn]
  · rw [h,h1]
  · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (gap C) g h
      (fun x hx => (gap_deriv C (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => gap_deriv C (zero_lt_one.trans hx.1))
    have hp := zero_lt_one.trans hu.1
    have hc : 2+2*log u ≤ C := by linarith only [hlog, log_le_log hp hu.2.le]
    have hn : 0 ≤ g u := by
      unfold g
      nlinarith only [log_le_sub_one_of_pos hp, mul_nonneg (sub_nonneg.mpr hc)
        (sub_nonneg.mpr hu.1.le)]
    rw [he,h1,sub_zero] at hn
    simpa using (le_div_iff₀ (sub_pos.mpr h)).mp hn

lemma bounded_scalar {x y a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hx : 0 ≤ x)
    (hx' : x ≤ 1) (hy : a ≤ y) :
    x * (log x - log y) + y - x ≤ (2-log a) * (√x - √y)^2 := by
  have hp := ha.trans_le hy
  have hl := Real.log_nonpos ha.le ha'
  rcases hx.eq_or_lt with h|h
  · rw [← h, sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hp.le, zero_mul, zero_add, sub_zero]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hl hp.le]
  let t := √x / √y
  have hsy := Real.sqrt_pos_of_pos hp
  have ht : 0 < t := div_pos (Real.sqrt_pos_of_pos h) hsy
  have ht' : t^2 * y = x := by
    unfold t; rw [div_pow, sq_sqrt h.le, sq_sqrt hp.le]
    field_simp
  have he : log x - log y = 2 * log t := by
    have he' := congrArg log ht'
    rw [log_mul (pow_ne_zero _ ht.ne') hp.ne', log_pow] at he'
    push_cast at he'; linarith
  have hn : 2 + 2 * log t ≤ 2 - log a := by
    linarith only [he,log_le_log ha hy, Real.log_nonpos h.le hx']
  have hh := gap_nonneg ht (by linarith only [hl] : 2 ≤ 2-log a) hn
  have hz : (√x - √y)^2 = (t-1)^2*y := by
    rw [show √x - √y = (t-1)*√y by unfold t; field_simp, mul_pow, sq_sqrt hp.le]
  rw [he,hz,← ht']
  unfold gap at hh
  linarith only [mul_nonneg hh hp.le]

lemma rotated_trace (ρ σ : DensityMatrix d) (x y : Fin d → ℝ) :
    (basis ρ * diagR x * (basis ρ)ᴴ * (basis σ * diagR y * (basis σ)ᴴ)).trace.re =
      ∑ i, ∑ j, Complex.normSq (changeBasis ρ σ i j) * x j * y i := by
  let U := changeBasis ρ σ
  have he : (basis ρ * diagR x * (basis ρ)ᴴ * (basis σ * diagR y * (basis σ)ᴴ)).trace =
      (U * diagR x * Uᴴ * diagR y).trace := by
    rw [← Matrix.mul_assoc _ _ (basis σ)ᴴ, Matrix.trace_mul_comm _ (basis σ)ᴴ]
    simp only [U, changeBasis, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [he, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag, diagR, Matrix.mul_diagonal]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show U i j * (x j : ℂ) * star (U i j) * (y i : ℂ) =
    ((Complex.normSq (U i j) * x j * y i : ℝ) : ℂ) by
    simp only [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]; ring]
  rfl

lemma ns_entropy (ρ σ : DensityMatrix d) :
    (ρ.mat * (stateLog ρ - stateLog σ)).trace.re =
      ∑ i, ∑ j, Complex.normSq (changeBasis ρ σ i j) * eig ρ j *
        (log (eig ρ j) - log (eig σ i)) := by
  have hself : (ρ.mat * stateLog ρ).trace.re = ∑ j, eig ρ j * log (eig ρ j) := by
    rw [basis_diag ρ, stateLog, unitary_conj_mul (basis_left ρ),
      unitary_conj_trace (basis_left ρ), diagR, diagR, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Complex.re_sum]
    simp
  have hc : (ρ.mat * stateLog σ).trace.re =
      ∑ i, ∑ j, Complex.normSq (changeBasis ρ σ i j) * eig ρ j * log (eig σ i) := by
    rw [basis_diag ρ]
    exact rotated_trace ρ σ (eig ρ) _
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hself, hc]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, ← Finset.sum_mul, basis_col_norm (changeBasis_left ρ σ), one_mul]

lemma eig_min (σ : DensityMatrix d) {a : ℝ} (h : (a : ℂ) • (1 : M) ≤ σ.mat)
    (i : Fin d) : a ≤ eig σ i := by
  have hh := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same (basis σ)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    basis_left, basis_diag σ, ← Matrix.mul_assoc (basis σ)ᴴ, ← Matrix.mul_assoc (basis σ)ᴴ,
    basis_left, Matrix.one_mul, Matrix.mul_assoc, basis_left, Matrix.mul_one] at hh
  have he := hh.diag_nonneg (i := i)
  simpa [diagR, ← Complex.ofReal_sub] using he

theorem fidelity_to_relative_entropy (ρ σ : DensityMatrix d) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (h : (a : ℂ) • (1 : M) ≤ σ.mat) :
    (ρ.mat * (stateLog ρ - stateLog σ)).trace.re ≤
      4 * log (exp 1 ^ 2 / a) * (1 - rootFidelity ρ σ) := by
  let C := 2 - log a
  have hc : 0 ≤ C := by unfold C; linarith [Real.log_nonpos ha.le ha']
  let w := fun i j => Complex.normSq (changeBasis ρ σ i j)
  let x := eig ρ
  let y := eig σ
  let F := (CFC.sqrt ρ.mat * CFC.sqrt σ.mat).trace.re
  have hm : F = ∑ i, ∑ j, w i j * √(x j) * √(y i) := by
    unfold F
    have he (A : DensityMatrix d) : CFC.sqrt A.mat =
        basis A * diagR (fun j => √(eig A j)) * (basis A)ᴴ := by
      apply CFC.sqrt_unique
      · rw [unitary_conj_mul (basis_left A), diagR, Matrix.diagonal_mul_diagonal]
        have hh : (fun j => (↑(√(eig A j)) : ℂ) * ↑(√(eig A j))) =
            (fun j => (eig A j : ℂ)) := by
          funext j
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (show 0 ≤ eig A j from A.posSemidef.eigenvalues_nonneg j)]
        rw [hh]
        exact (basis_diag A).symm
      · exact ((diagonal_real_posSemidef (fun j => √(eig A j))
          (fun _ => sqrt_nonneg _)).mul_mul_conjTranspose_same (basis A)).nonneg
    rw [he ρ, he σ]
    exact rotated_trace ρ σ (fun j => √(x j)) (fun i => √(y i))
  have hx : ∑ i, ∑ j, w i j * x j = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, show ∀ j, ∑ i, w i j = 1 from
      basis_col_norm (changeBasis_left ρ σ), one_mul]
    exact eig_sum ρ
  have hy : ∑ i, ∑ j, w i j * y i = 1 := by
    simp_rw [← Finset.sum_mul, show ∀ i, ∑ j, w i j = 1 from basis_row_norm ρ σ, one_mul]
    exact eig_sum σ
  have h₀ (j : Fin d) : 0 ≤ x j := ρ.posSemidef.eigenvalues_nonneg _
  have hu (j : Fin d) : x j ≤ 1 :=
    (Finset.single_le_sum (f := x) (fun i _ => h₀ i) (Finset.mem_univ j)).trans (eig_sum ρ).le
  have hl (i : Fin d) : a ≤ y i := eig_min σ h i
  have hen : (ρ.mat * (stateLog ρ - stateLog σ)).trace.re ≤ 2*C*(1-F) := by
    rw [ns_entropy]
    calc
      _ ≤ ∑ i, ∑ j, (C * (w i j * x j + w i j * y i -
          2 * (w i j * √(x j) * √(y i))) + w i j * x j - w i j * y i) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hs := bounded_scalar ha ha' (h₀ j) (hu j) (hl i)
        change _ ≤ C * _ ^ 2 at hs
        rw [sub_sq, sq_sqrt (h₀ j), sq_sqrt (ha.le.trans (hl i))] at hs
        change w i j * x j * (log (x j) - log (y i)) ≤ _
        linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ w i j from Complex.normSq_nonneg _)]
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hx,hy,← hm]; ring
  rw [log_div (by positivity) ha.ne', log_pow, log_exp]
  push_cast
  have hf : 1-F ≤ 2*(1-rootFidelity ρ σ) := by
    unfold F
    nlinarith only [fidelity_sq_le_affinity ρ σ, sq_nonneg (1-rootFidelity ρ σ)]
  apply hen.trans
  change 2*C*(1-F) ≤ 4*(2*1-log a)*(1-rootFidelity ρ σ)
  rw [mul_one]
  change 2*C*(1-F) ≤ 4*C*(1-rootFidelity ρ σ)
  linarith only [mul_le_mul_of_nonneg_left hf hc]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
