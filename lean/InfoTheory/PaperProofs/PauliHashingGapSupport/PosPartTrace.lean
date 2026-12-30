import InfoTheory.PaperProofs.PauliHashingGapSupport.CitedInputs
import InfoTheory.PaperProofs.PauliHashingGapSupport.ChainAndEntropy

/-!
# Positive-Part Trace Properties and Sylvester Inertia for Lemma 2

Establishes the concrete matrix properties of `posPartTrace A = ∑_i max(λ_i(A), 0)`:
- Unitary invariance (`posPartTrace_unitary_conj`).
- Variational characterization: `Tr(P A).re ≤ posPartTrace A` for every orthogonal projection `P`,
  with equality at the positive spectral projection `posSpectralProj A`.
- Weighted Cauchy–Schwarz bound: `posPartTrace (J - t • diag(w)) ≤ arithForm w J / (4 * t)`.
- Convexity and antitonicity of `t ↦ posPartTrace (J - t • W)` for `W ≥ 0`.
- Sylvester inertia for positive eigenvalue counts under congruence by an invertible Hermitian
  matrix (`posEigCount_congr`).
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-- Unitary conjugation preserves `posPartTrace` (via characteristic polynomial equality). -/
theorem posPartTrace_unitary_conj {d : ℕ} (U A : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (hA : A.IsHermitian) :
    posPartTrace (U * A * Uᴴ) = posPartTrace A := by
  have hUAU : (U * A * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hchar : (U * A * Uᴴ).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [posPartTrace_eq_sum hUAU, posPartTrace_eq_sum hA]
  exact hermitian_sum_eigenvalues_eq_of_charpoly_eq hUAU hA hchar (fun x => max x 0)

/-- The positive spectral projection `P_+(A) = U diag(1_{λ_i > 0}) Uᴴ` of a Hermitian matrix `A`. -/
def posSpectralProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  U * Matrix.diagonal (fun i => if 0 < hA.eigenvalues i then (1 : ℂ) else 0) * Uᴴ

theorem posSpectralProj_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (posSpectralProj hA).IsHermitian := by
  unfold posSpectralProj
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => if 0 < hA.eigenvalues i then (1 : ℂ) else 0)
  have hD : D.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  change (U * D * Uᴴ).IsHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]

theorem posSpectralProj_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    posSpectralProj hA * posSpectralProj hA = posSpectralProj hA := by
  unfold posSpectralProj
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => if 0 < hA.eigenvalues i then (1 : ℂ) else 0)
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hDD : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> simp
  change (U * D * Uᴴ) * (U * D * Uᴴ) = U * D * Uᴴ
  calc (U * D * Uᴴ) * (U * D * Uᴴ)
      = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
    _ = U * (D * D) * Uᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]
    _ = U * D * Uᴴ := by rw [hDD]

theorem trace_posSpectralProj_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ((posSpectralProj hA * A).trace).re = posPartTrace A := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hAspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  let Dp : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => if 0 < hA.eigenvalues i then (1 : ℂ) else 0)
  let Da : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hprod : posSpectralProj hA * A = U * (Dp * Da) * Uᴴ := by
    unfold posSpectralProj
    change (U * Dp * Uᴴ) * A = U * (Dp * Da) * Uᴴ
    conv_lhs => rw [hAspec]
    calc (U * Dp * Uᴴ) * (U * Da * Uᴴ)
        = U * Dp * (Uᴴ * U) * Da * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Dp * Da) * Uᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Complex.re_sum, posPartTrace_eq_sum hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp [max_eq_left h.le]
  · push_neg at h; simp [max_eq_right h]

/-- Variational upper bound: for any orthogonal projection `P` and Hermitian `A`,
`Tr(P A).re ≤ posPartTrace A`. -/
theorem trace_proj_mul_le_posPartTrace {d : ℕ} {P A : Matrix (Fin d) (Fin d) ℂ}
    (hPH : P.IsHermitian) (hPP : P * P = P) (hA : A.IsHermitian) :
    ((P * A).trace).re ≤ posPartTrace A := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hAspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  let Q : Matrix (Fin d) (Fin d) ℂ := Uᴴ * P * U
  have hQH : Q.IsHermitian := by
    change (Uᴴ * P * U).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hPH.eq, Matrix.mul_assoc]
  have hQQ : Q * Q = Q := by
    calc Q * Q
        = Uᴴ * P * (U * Uᴴ) * P * U := by dsimp [Q]; simp [Matrix.mul_assoc]
      _ = Uᴴ * (P * P) * U := by rw [hUU]; simp [Matrix.mul_assoc]
      _ = Q := by rw [hPP]
  have htr : (P * A).trace = (Q * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
    conv_lhs => rw [hAspec]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    dsimp [Q]; simp [Matrix.mul_assoc]
  rw [htr, posPartTrace_eq_sum hA]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hQii_nn : 0 ≤ (Q i i).re := by
    rw [← proj_row_normSq_sum Q hQH hQQ i]
    exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hQii_le1 : (Q i i).re ≤ 1 := by
    have h1Q : (1 - Q).IsHermitian := Matrix.isHermitian_one.sub hQH
    have h1Q_sq : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hQQ, sub_self, sub_zero]
    have hnn : 0 ≤ ((1 - Q) i i).re := by
      rw [← proj_row_normSq_sum (1 - Q) h1Q h1Q_sq i]
      exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hnn
    linarith
  have hre : (Q i i * (hA.eigenvalues i : ℂ)).re = (Q i i).re * hA.eigenvalues i := by
    simp [Complex.mul_re]
  rw [hre]
  by_cases hpos : 0 ≤ hA.eigenvalues i
  · rw [max_eq_left hpos]
    nlinarith
  · push_neg at hpos
    rw [max_eq_right hpos.le]
    nlinarith

/-- **Quadratic upper bound on `F_±(t)`** (Lemma 2):
for diagonal `W = diag(w)` with `w_i > 0`, Hermitian `J`, and `t > 0`,
`posPartTrace (J - t • W) ≤ arithForm w J / (4 * t)`. -/
theorem posPartTrace_le_arithForm_div {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (J : Matrix (Fin d) (Fin d) ℂ) (hJ : J.IsHermitian) {t : ℝ} (ht : 0 < t) :
    posPartTrace (J - (t : ℂ) • Matrix.diagonal (fun i => (w i : ℂ))) ≤
      arithForm w J / (4 * t) := by
  let W : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (w i : ℂ))
  have hWH : W.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [W]
    · simp [W, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hA : (J - (t : ℂ) • W).IsHermitian := by
    apply hJ.sub
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hWH.eq]
  let P := posSpectralProj hA
  have hPH : P.IsHermitian := posSpectralProj_isHermitian hA
  have hPP : P * P = P := posSpectralProj_mul_self hA
  rw [← trace_posSpectralProj_mul hA]
  have hsplit : ((P * (J - (t : ℂ) • W)).trace).re =
      ((P * J).trace).re - t * ∑ i : Fin d, w i * (P i i).re := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    congr 2
    simp only [W, Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, mul_comm]
  rw [hsplit]
  have hcs := trace_proj_mul_le_sqrt_arithForm w hw P J hPH hPP hJ
  have hT_nn : 0 ≤ arithForm w J := by
    unfold arithForm
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact div_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (add_pos (hw i) (hw j)).le
  have hx_nn : 0 ≤ ∑ i : Fin d, w i * (P i i).re := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le ?_
    rw [← proj_row_normSq_sum P hPH hPP i]
    exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hle1 : ((P * J).trace).re ≤ Real.sqrt (arithForm w J * ∑ i : Fin d, w i * (P i i).re) :=
    (le_abs_self _).trans hcs
  calc ((P * J).trace).re - t * ∑ i : Fin d, w i * (P i i).re
      ≤ Real.sqrt (arithForm w J * ∑ i : Fin d, w i * (P i i).re) -
        t * ∑ i : Fin d, w i * (P i i).re := by linarith
    _ ≤ arithForm w J / (4 * t) := sqrt_mul_sub_le_div_four hT_nn hx_nn ht

/-- Convexity of `t ↦ posPartTrace (J - t • W)` on any convex set `S`. -/
theorem posPartTrace_convexOn {d : ℕ} {J W : Matrix (Fin d) (Fin d) ℂ}
    (hJ : J.IsHermitian) (hW : W.IsHermitian) (S : Set ℝ) (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun t : ℝ => posPartTrace (J - (t : ℂ) • W)) := by
  refine ⟨hS, fun t₁ _ t₂ _ a b ha hb hab => ?_⟩
  have hAt : ∀ t : ℝ, (J - (t : ℂ) • W).IsHermitian := fun t => by
    apply hJ.sub
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hW.eq]
  set t := a * t₁ + b * t₂
  let P := posSpectralProj (hAt t)
  have hPH : P.IsHermitian := posSpectralProj_isHermitian (hAt t)
  have hPP : P * P = P := posSpectralProj_mul_self (hAt t)
  have hlin : J - (t : ℂ) • W =
      (a : ℂ) • (J - (t₁ : ℂ) • W) + (b : ℂ) • (J - (t₂ : ℂ) • W) := by
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have htC : (t : ℂ) = (a : ℂ) * (t₁ : ℂ) + (b : ℂ) * (t₂ : ℂ) := by
      simp [t]
    rw [htC, smul_sub, smul_sub, smul_smul, smul_smul]
    calc J - ((a : ℂ) * (t₁ : ℂ) + (b : ℂ) * (t₂ : ℂ)) • W
        = ((a : ℂ) + (b : ℂ)) • J - ((a : ℂ) * (t₁ : ℂ)) • W - ((b : ℂ) * (t₂ : ℂ)) • W := by
          rw [habC, one_smul, add_smul, sub_sub]
      _ = (a : ℂ) • J - ((a : ℂ) * (t₁ : ℂ)) • W + ((b : ℂ) • J - ((b : ℂ) * (t₂ : ℂ)) • W) := by
          rw [add_smul]; abel
  have htr : posPartTrace (J - (t : ℂ) • W) =
      a * ((P * (J - (t₁ : ℂ) • W)).trace).re + b * ((P * (J - (t₂ : ℂ) • W)).trace).re := by
    have htr0 : ((P * (J - (t : ℂ) • W)).trace).re = posPartTrace (J - (t : ℂ) • W) :=
      trace_posSpectralProj_mul (hAt t)
    rw [← htr0, hlin, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [smul_eq_mul]
  rw [show a * t₁ + b * t₂ = t from rfl, htr]
  have h1 := trace_proj_mul_le_posPartTrace hPH hPP (hAt t₁)
  have h2 := trace_proj_mul_le_posPartTrace hPH hPP (hAt t₂)
  nlinarith

/-- Antitonicity of `t ↦ posPartTrace (J - t • W)` for `W ≥ 0` (implies interval integrability). -/
theorem posPartTrace_antitone {d : ℕ} {J W : Matrix (Fin d) (Fin d) ℂ}
    (hJ : J.IsHermitian) (hW : W.PosSemidef) :
    Antitone (fun t : ℝ => posPartTrace (J - (t : ℂ) • W)) := by
  intro t₁ t₂ hle
  have hAt : ∀ t : ℝ, (J - (t : ℂ) • W).IsHermitian := fun t => by
    apply hJ.sub
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hW.isHermitian.eq]
  let P := posSpectralProj (hAt t₂)
  have hPH : P.IsHermitian := posSpectralProj_isHermitian (hAt t₂)
  have hPP : P * P = P := posSpectralProj_mul_self (hAt t₂)
  have hP_psd : P.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hPH, fun x => ?_⟩
    have h1 : star x ⬝ᵥ P.mulVec x = star (P.mulVec x) ⬝ᵥ (P.mulVec x) := by
      calc star x ⬝ᵥ P.mulVec x = star x ⬝ᵥ (P * P).mulVec x := by rw [hPP]
        _ = star x ⬝ᵥ (Pᴴ * P).mulVec x := by rw [hPH.eq]
        _ = Matrix.vecMul (star x) Pᴴ ⬝ᵥ (P.mulVec x) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = star (P.mulVec x) ⬝ᵥ (P.mulVec x) := by
            congr 1; ext i
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
              Complex.star_def, mul_comm]
    rw [h1]
    exact Finset.sum_nonneg fun i _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.le_def]
      exact ⟨sq_nonneg _, rfl⟩
  have hPW_nn : 0 ≤ ((P * W).trace).re := by
    -- Tr(P W) = ∑_i (Uᴴ P U)_{ii} λ_i(W) ≥ 0
    let U : Matrix (Fin d) (Fin d) ℂ := hW.isHermitian.eigenvectorUnitary
    have hWspec : W = U * Matrix.diagonal (fun i => (hW.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      have h := hW.isHermitian.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have htr : (P * W).trace =
        ((Uᴴ * P * U) * Matrix.diagonal (fun i => (hW.isHermitian.eigenvalues i : ℂ))).trace := by
      conv_lhs => rw [hWspec]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hre : ((Uᴴ * P * U) i i * (hW.isHermitian.eigenvalues i : ℂ)).re =
        ((Uᴴ * P * U) i i).re * hW.isHermitian.eigenvalues i := by simp [Complex.mul_re]
    rw [hre]
    have hQ_psd : (Uᴴ * P * U).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using hP_psd.conjTranspose_mul_mul_same U
    have hQii_nn : 0 ≤ ((Uᴴ * P * U) i i).re := by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ_psd).2 (Pi.single i 1)
      have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ * P * U).mulVec (Pi.single i 1) =
          (Uᴴ * P * U) i i := by simp [Matrix.mulVec_single]
      rw [hdot] at hv
      exact (Complex.le_def.mp hv).1
    exact mul_nonneg hQii_nn (hW.eigenvalues_nonneg i)
  have hdiff : ((P * (J - (t₂ : ℂ) • W)).trace).re ≤ ((P * (J - (t₁ : ℂ) • W)).trace).re := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Complex.sub_re, Complex.sub_re, smul_eq_mul, smul_eq_mul,
      Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  calc posPartTrace (J - (t₂ : ℂ) • W)
      = ((P * (J - (t₂ : ℂ) • W)).trace).re := (trace_posSpectralProj_mul (hAt t₂)).symm
    _ ≤ ((P * (J - (t₁ : ℂ) • W)).trace).re := hdiff
    _ ≤ posPartTrace (J - (t₁ : ℂ) • W) := trace_proj_mul_le_posPartTrace hPH hPP (hAt t₁)

/-! ### Sylvester's law of inertia for positive eigenvalue count -/

/-- Number of strictly positive eigenvalues of a Hermitian matrix `A`. -/
def posEigCount {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℕ := by
  classical
  exact if hA : A.IsHermitian then
    (Finset.univ.filter fun i : Fin d => 0 < hA.eigenvalues i).card
  else 0

theorem posEigCount_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    posEigCount A = (Finset.univ.filter fun i : Fin d => 0 < hA.eigenvalues i).card := by
  unfold posEigCount; exact dite_eq_left hA

/-- Columns of a unitary matrix indexed by any subset `S` are linearly independent. -/
theorem unitary_cols_linearIndependent {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : Uᴴ * U = 1) (S : Finset (Fin d)) :
    LinearIndependent ℂ (fun i : S => (fun r : Fin d => U r i.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hmul : (Uᴴ.mulVec (∑ j : S, g j • (fun r : Fin d => U r j.1))) i.1 = 0 := by
    rw [hg, Matrix.mulVec_zero, Pi.zero_apply]
  have hsum : (Uᴴ.mulVec (∑ j : S, g j • (fun r : Fin d => U r j.1))) i.1 = g i := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : S, ∑ r : Fin d, Uᴴ i.1 r * (g j * U r j.1) = g j * (Uᴴ * U) i.1 j.1 := by
      intro j; rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hterm, hU]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum] at hmul
  exact hmul

/-- One direction of Sylvester's inertia: if `B = C * A * Cᴴ` with `C` invertible (`C * Cinv = 1`),
then `posEigCount A ≤ posEigCount B`. -/
theorem posEigCount_le_congr {d : ℕ} {A C Cinv : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hCCinv : C * Cinv = 1) (hCinvC : Cinv * C = 1) :
    posEigCount A ≤ posEigCount (C * A * Cᴴ) := by
  have hB : (C * A * Cᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  rw [posEigCount_eq hA, posEigCount_eq hB]
  -- Let V_+ = span of positive eigenvectors of A, mapped by (Cᴴ)⁻¹ = Cinvᴴ;
  -- Let W_- = span of nonpositive eigenvectors of B = C A Cᴴ.
  -- Show their intersection is {0}, so dim V_+ + dim W_- ≤ d.
  let UA : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let UB : Matrix (Fin d) (Fin d) ℂ := hB.eigenvectorUnitary
  have hUA'UA : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hUB'UB : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  let colA : Fin d → (Fin d → ℂ) := fun i r => UA r i
  let colB : Fin d → (Fin d → ℂ) := fun j r => UB r j
  let S_pos := Finset.univ.filter fun i : Fin d => 0 < hA.eigenvalues i
  let T_nonpos := Finset.univ.filter fun j : Fin d => hB.eigenvalues j ≤ 0
  let f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := Matrix.toLin' Cinvᴴ
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hCinvH : Cᴴ * Cinvᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hCinvC, Matrix.conjTranspose_one]
    have := congrArg (Matrix.mulVec Cᴴ) hxy
    simpa [f, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hCinvH] using this
  let V : Submodule ℂ (Fin d → ℂ) :=
    Submodule.span ℂ ((fun i : Fin d => f (colA i)) '' (S_pos : Set (Fin d)))
  let W : Submodule ℂ (Fin d → ℂ) :=
    Submodule.span ℂ (colB '' (T_nonpos : Set (Fin d)))
  have hdisj : V ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvV, hvW⟩
    by_contra hv0
    have hV_eq : V = Submodule.map f (Submodule.span ℂ (colA '' (S_pos : Set (Fin d)))) := by
      rw [Submodule.map_span, Set.image_image]
    have hvV' : v ∈ Submodule.map f (Submodule.span ℂ (colA '' (S_pos : Set (Fin d)))) := by
      rwa [← hV_eq]
    rw [Submodule.mem_map] at hvV'
    rcases hvV' with ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := fun h => hv0 (by simp [h])
    have hCinv_C : Cᴴ * Cinvᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hCinvC, Matrix.conjTranspose_one]
    have hvBv : star (f u) ⬝ᵥ (C * A * Cᴴ).mulVec (f u) = star u ⬝ᵥ A.mulVec u := by
      have h1 : Cᴴ.mulVec (f u) = u := by
        simp [f, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hCinv_C]
      have h2 : (C * A * Cᴴ).mulVec (f u) = C.mulVec (A.mulVec u) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
      rw [h2, Matrix.dotProduct_mulVec]
      have h3 : Matrix.vecMul (star (f u)) C = star u := by
        ext k
        simp only [f, Matrix.toLin'_apply, Matrix.vecMul, dotProduct, Pi.star_apply,
          Matrix.mulVec, Complex.star_def, map_sum, map_mul, Matrix.conjTranspose_apply,
          Complex.conj_conj]
        calc ∑ x, (∑ x_1, Cinv x_1 x * (starRingEnd ℂ) (u x_1)) * C x k
            = ∑ x_1, (starRingEnd ℂ) (u x_1) * ∑ x, Cinv x_1 x * C x k := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x_1 _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ x_1, (starRingEnd ℂ) (u x_1) * (1 : Matrix (Fin d) (Fin d) ℂ) x_1 k := by
              refine Finset.sum_congr rfl fun x_1 _ => ?_
              rw [← Matrix.mul_apply, hCinvC]
          _ = (starRingEnd ℂ) (u k) := by
              simp [Matrix.one_apply]
      rw [h3]
    have hpos_re : 0 < (star u ⬝ᵥ A.mulVec u).re := by
      have hAspec : A = UA * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * UAᴴ := by
        have h := hA.spectral_theorem
        simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using h
      let c : Fin d → ℂ := UAᴴ.mulVec u
      have hc_eq : star u ⬝ᵥ A.mulVec u = ∑ i : Fin d, ((Complex.normSq (c i) : ℝ) : ℂ) * (hA.eigenvalues i : ℂ) := by
        conv_lhs => rw [hAspec]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change star u ⬝ᵥ UA.mulVec ((Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).mulVec c) = _
        have hdot : star u ⬝ᵥ UA.mulVec ((Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).mulVec c) =
            star c ⬝ᵥ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).mulVec c := by
          rw [Matrix.dotProduct_mulVec]
          congr 1; ext j
          simp [c, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            Complex.star_def, mul_comm]
        rw [hdot]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc (starRingEnd ℂ) (c i) * ((hA.eigenvalues i : ℂ) * c i)
            = ((starRingEnd ℂ) (c i) * c i) * (hA.eigenvalues i : ℂ) := by ring
          _ = ((Complex.normSq (c i) : ℝ) : ℂ) * (hA.eigenvalues i : ℂ) := by
              rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      have hc_zero : ∀ i ∉ S_pos, c i = 0 := by
        intro i hi
        refine Submodule.span_induction (p := fun w _ => (UAᴴ.mulVec w) i = 0) ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => hi (h ▸ hj)
          have hcol : (UAᴴ.mulVec (colA j)) i = (UAᴴ * UA) i j := by
            simp [colA, Matrix.mulVec, Matrix.mul_apply, dotProduct]
          rw [hcol, hUA'UA, Matrix.one_apply_ne hij]
        · simp
        · intro x y _ _ hx hy; rw [Matrix.mulVec_add, Pi.add_apply, hx, hy, add_zero]
        · intro a x _ hx; rw [Matrix.mulVec_smul, Pi.smul_apply, hx, smul_zero]
      have hc_ne : ∃ i ∈ S_pos, c i ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hc0 : c = 0 := by
          ext i; by_cases hi : i ∈ S_pos
          · exact hall i hi
          · exact hc_zero i hi
        have hu' : u = UA.mulVec c := by
          have hUU : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
          simp [c, Matrix.mulVec_mulVec, hUU]
        rw [hc0, Matrix.mulVec_zero] at hu'
        exact hu0 hu'
      rw [hc_eq, Complex.re_sum]
      rcases hc_ne with ⟨i₀, hi₀, hci₀⟩
      have hterm_nn : ∀ i : Fin d, 0 ≤ (((Complex.normSq (c i) : ℝ) : ℂ) * (hA.eigenvalues i : ℂ)).re := by
        intro i
        by_cases hi : i ∈ S_pos
        · simp only [← Complex.ofReal_mul, Complex.ofReal_re]
          exact mul_nonneg (Complex.normSq_nonneg _) (Finset.mem_filter.mp hi).2.le
        · simp [hc_zero i hi]
      have hterm_pos : 0 < (((Complex.normSq (c i₀) : ℝ) : ℂ) * (hA.eigenvalues i₀ : ℂ)).re := by
        simp only [← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_pos (Complex.normSq_pos.mpr hci₀) (Finset.mem_filter.mp hi₀).2
      exact Finset.sum_pos' (fun i _ => hterm_nn i) ⟨i₀, Finset.mem_univ _, hterm_pos⟩
    have hnonpos_re : (star (f u) ⬝ᵥ (C * A * Cᴴ).mulVec (f u)).re ≤ 0 := by
      have hBspec : C * A * Cᴴ = UB * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) * UBᴴ := by
        have h := hB.spectral_theorem
        simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using h
      let cB : Fin d → ℂ := UBᴴ.mulVec (f u)
      have hcB_eq : star (f u) ⬝ᵥ (C * A * Cᴴ).mulVec (f u) =
          ∑ j : Fin d, ((Complex.normSq (cB j) : ℝ) : ℂ) * (hB.eigenvalues j : ℂ) := by
        conv_lhs => rw [hBspec]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change star (f u) ⬝ᵥ UB.mulVec ((Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))).mulVec cB) = _
        have hdot : star (f u) ⬝ᵥ UB.mulVec ((Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))).mulVec cB) =
            star cB ⬝ᵥ (Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))).mulVec cB := by
          rw [Matrix.dotProduct_mulVec]
          congr 1; ext j
          simp [cB, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            Complex.star_def, mul_comm]
        rw [hdot]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc (starRingEnd ℂ) (cB j) * ((hB.eigenvalues j : ℂ) * cB j)
            = ((starRingEnd ℂ) (cB j) * cB j) * (hB.eigenvalues j : ℂ) := by ring
          _ = ((Complex.normSq (cB j) : ℝ) : ℂ) * (hB.eigenvalues j : ℂ) := by
              rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      have hcB_zero : ∀ j ∉ T_nonpos, cB j = 0 := by
        intro j hj
        refine Submodule.span_induction (p := fun w _ => (UBᴴ.mulVec w) j = 0) ?_ ?_ ?_ ?_ hvW
        · rintro _ ⟨k, hk, rfl⟩
          have hjk : j ≠ k := fun h => hj (h ▸ hk)
          have hcol : (UBᴴ.mulVec (colB k)) j = (UBᴴ * UB) j k := by
            simp [colB, Matrix.mulVec, Matrix.mul_apply, dotProduct]
          rw [hcol, hUB'UB, Matrix.one_apply_ne hjk]
        · simp
        · intro x y _ _ hx hy; rw [Matrix.mulVec_add, Pi.add_apply, hx, hy, add_zero]
        · intro a x _ hx; rw [Matrix.mulVec_smul, Pi.smul_apply, hx, smul_zero]
      rw [hcB_eq, Complex.re_sum]
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hj : j ∈ T_nonpos
      · simp only [← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (Finset.mem_filter.mp hj).2
      · simp [hcB_zero j hj]
    rw [hvBv] at hnonpos_re
    linarith
  have hfin_V : Module.finrank ℂ V = S_pos.card := by
    have hli : LinearIndependent ℂ (fun i : S_pos => f (colA i.1)) :=
      (unitary_cols_linearIndependent hUA'UA S_pos).map' f (LinearMap.ker_eq_bot.mpr hf_inj)
    have hspan : V = Submodule.span ℂ (Set.range (fun i : S_pos => f (colA i.1))) := by
      dsimp [V]; congr 1; ext x; simp
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
  have hfin_W : Module.finrank ℂ W = T_nonpos.card := by
    have hli : LinearIndependent ℂ (fun j : T_nonpos => colB j.1) :=
      unitary_cols_linearIndependent hUB'UB T_nonpos
    have hspan : W = Submodule.span ℂ (Set.range (fun j : T_nonpos => colB j.1)) := by
      dsimp [W]; congr 1; ext x; simp
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
  have hsum_le : Module.finrank ℂ V + Module.finrank ℂ W ≤ d := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hdisj, finrank_bot, add_zero] at hmod
    have hle : Module.finrank ℂ ↥(V ⊔ W) ≤ Module.finrank ℂ (Fin d → ℂ) := Submodule.finrank_le _
    rw [Module.finrank_pi_fintype] at hle
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hle
    omega
  have hpart : (Finset.univ.filter fun j : Fin d => 0 < hB.eigenvalues j).card + T_nonpos.card = d := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun j : Fin d => 0 < hB.eigenvalues j)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  change S_pos.card ≤ (Finset.univ.filter fun j : Fin d => 0 < hB.eigenvalues j).card
  omega

/-- **Sylvester's law of inertia for positive eigenvalue count**: congruence by an invertible
matrix `C` preserves the number of strictly positive eigenvalues. -/
theorem posEigCount_congr {d : ℕ} {A C Cinv : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hCCinv : C * Cinv = 1) (hCinvC : Cinv * C = 1) :
    posEigCount (C * A * Cᴴ) = posEigCount A := by
  have hB : (C * A * Cᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  apply le_antisymm
  · have hback : Cinv * (C * A * Cᴴ) * Cinvᴴ = A := by
      have hCH : Cᴴ * Cinvᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hCinvC, Matrix.conjTranspose_one]
      calc Cinv * (C * A * Cᴴ) * Cinvᴴ
          = (Cinv * C) * A * (Cᴴ * Cinvᴴ) := by simp [Matrix.mul_assoc]
        _ = A := by rw [hCinvC, hCH, Matrix.one_mul, Matrix.mul_one]
    have hle := posEigCount_le_congr hB hCinvC hCCinv
    rwa [hback] at hle
  · exact posEigCount_le_congr hA hCCinv hCinvC

end

end InfoTheory.PaperProofs.PauliHashingGap
