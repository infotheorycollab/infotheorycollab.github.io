import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv

/-!
# Von Neumann Entropy & Purification Toolkit (`vnEntropyNat`)

Self-contained spectral identities for `vnEntropyNat` (in nats) used by Theorem 3
(`AsymPositivityFull.lean`) and Theorem 5 (`FiniteBlockChannels.lean`):

1. `vnEntropyNat_eq_neg_trace_mul_log`: `S(ρ) = -Re Tr(ρ ln ρ)` for `ρ ⪰ 0`.
2. `vnEntropyNat_unitary_conj`, `vnEntropyNat_reindex`: unitary and permutation invariance.
3. `vnEntropyNat_fromBlocks_diag`: `S(A ⊕ B) = S(A) + S(B)` for `A, B ⪰ 0`.
4. `vnEntropyNat_smul`: `S(c • ρ) = -c ln c + c S(ρ)` for `c > 0`, `ρ ⪰ 0`, `Tr ρ = 1`.
5. `vnEntropyNat_mul_conjTranspose_eq`: `S(A Aᴴ) = S(Aᴴ A)` for any rectangular matrix `A`
   (Schmidt purification equality `S(ρ_A) = S(ρ_B)` for pure bipartite states).
6. `holevoNat_eq_vnEntropyNat`: `χ({p_x, ρ_x}) = S(∑ p_x ρ_x) - ∑ p_x S(ρ_x)`.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

/-- The matrix logarithm of a positive scalar multiple of the identity. -/
lemma matLogNat_smul_one {I : Type*} [Fintype I] [DecidableEq I] {μ : ℝ} (hμ : 0 < μ) :
    matLogNat ((μ : ℂ) • (1 : Matrix I I ℂ)) = (Real.log μ : ℂ) • 1 := by
  let M := (μ : ℂ) • (1 : Matrix I I ℂ)
  have hH : M.IsHermitian :=
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hμ.le)).isHermitian
  have heig (i : I) : hH.eigenvalues i = μ := by
    let u : I → ℂ := fun j => (hH.eigenvectorUnitary : Matrix I I ℂ) j i
    have hu := eigenvec_norm_one hH i
    have hMu : M.mulVec u = (μ : ℂ) • u := by
      rw [show M = (μ : ℂ) • 1 from rfl, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hdot := congrArg (fun z => star u ⬝ᵥ z) ((eigenvec_mulVec hH i).symm.trans hMu)
    rw [dotProduct_smul, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hdot
    exact Complex.ofReal_injective hdot
  change matLogNat M = (Real.log μ : ℂ) • 1
  rw [matLogNat, matFunc_eq_of_isHermitian _ hH]
  have hD : Matrix.diagonal (fun i : I =>
      ((if 0 < hH.eigenvalues i then Real.log (hH.eigenvalues i) else 0 : ℝ) : ℂ)) =
        (Real.log μ : ℂ) • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [heig, hμ, Matrix.diagonal_apply, Matrix.one_apply, hij]
  rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, eigenvectorUnitary_mul_right hH]

/-- `vnEntropyNat ρ = -(ρ * matLogNat ρ).trace.re` for every Hermitian `ρ`. -/
lemma vnEntropyNat_eq_neg_trace_mul_log {I : Type*} [Fintype I] [DecidableEq I]
    {ρ : Matrix I I ℂ} (hH : ρ.IsHermitian) :
    vnEntropyNat ρ = -(ρ * matLogNat ρ).trace.re := by
  unfold vnEntropyNat matLogNat
  rw [dif_pos hH, matFunc_eq_of_isHermitian _ hH]
  have hspec := spectral_decomp_mat hH
  have hU1 : (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hH.eigenvectorUnitary.2.1
  have hU2 : (hH.eigenvectorUnitary : Matrix I I ℂ) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hH.eigenvectorUnitary.2.2
  generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU1 hU2
  have hprod : ρ * (U * Matrix.diagonal (fun i => ((if 0 < hH.eigenvalues i then Real.log (hH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => ((if 0 < hH.eigenvalues i then hH.eigenvalues i * Real.log (hH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => arg 1; rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      split_ifs <;> simp [Complex.ofReal_mul]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hprod, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum, Complex.ofReal_re]

/-- Helper: `matFunc f (U * ρ * Uᴴ) = U * matFunc f ρ * Uᴴ` for unitary `U` and Hermitian `ρ`. -/
private lemma matFunc_unitary_conj {I : Type*} [Fintype I] [DecidableEq I]
    (f : ℝ → ℝ) {ρ U : Matrix I I ℂ} (hH : ρ.IsHermitian)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    matFunc f (U * ρ * Uᴴ) = U * matFunc f ρ * Uᴴ := by
  have hUH : (U * ρ * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  rw [matFunc_eq_of_isHermitian f hUH, matFunc_eq_of_isHermitian f hH]
  -- Both sides are Hermitian and agree on every eigenvector of `ρ` mapped by `U`:
  -- Use uniqueness of `matFunc` on spectral projections:
  have hspec1 := spectral_decomp_mat hH
  have hspec2 := spectral_decomp_mat hUH
  have hV1 : (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hH.eigenvectorUnitary.2.1
  have hV2 : (hH.eigenvectorUnitary : Matrix I I ℂ) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hH.eigenvectorUnitary.2.2
  have hW1 : (hUH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hUH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hUH.eigenvectorUnitary.2.1
  have hW2 : (hUH.eigenvectorUnitary : Matrix I I ℂ) * (hUH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hUH.eigenvectorUnitary.2.2
  generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = V at hspec1 hV1 hV2
  generalize (hUH.eigenvectorUnitary : Matrix I I ℂ) = W at hspec2 hW1 hW2
  -- Let `Q := Wᴴ * U * V`. Then `Q` is unitary and commutes with the diagonal eigenvalue matrices:
  -- `Q * diag(λ_ρ) = diag(λ_{UρUᴴ}) * Q`, so `Q i j ≠ 0 → λ_{UρUᴴ} i = λ_ρ j`!
  set Q : Matrix I I ℂ := Wᴴ * U * V
  have hQ_comm : Q * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) =
      Matrix.diagonal (fun i => (hUH.eigenvalues i : ℂ)) * Q := by
    have h1 : Wᴴ * (U * ρ * Uᴴ) * (U * V) = Wᴴ * (U * ρ * Uᴴ) * (U * V) := rfl
    have hL : Wᴴ * (U * ρ * Uᴴ) * (U * V) = Matrix.diagonal (fun i => (hUH.eigenvalues i : ℂ)) * Q := by
      conv_lhs => rw [hspec2]
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul]
    have hR : Wᴴ * (U * ρ * Uᴴ) * (U * V) = Q * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by
      conv_lhs => rw [hspec1]
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, hV1, Matrix.mul_one]
    rw [← hR, hL]
  have hQ_f : Q * Matrix.diagonal (fun j => (f (hH.eigenvalues j) : ℂ)) =
      Matrix.diagonal (fun i => (f (hUH.eigenvalues i) : ℂ)) * Q := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hQ0 : Q i j = 0
    · simp [hQ0]
    · have hij := congrFun (congrFun hQ_comm i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      have heig : (hH.eigenvalues j : ℂ) = (hUH.eigenvalues i : ℂ) := by
        apply mul_left_cancel₀ hQ0
        rw [hij, mul_comm]
      have heigR : hH.eigenvalues j = hUH.eigenvalues i := Complex.ofReal_injective heig
      rw [heigR, mul_comm]
  have hQ_unit : W * Q * Vᴴ = U := by
    simp only [Q, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul, hV2, Matrix.mul_one]
  calc W * Matrix.diagonal (fun i => (f (hUH.eigenvalues i) : ℂ)) * Wᴴ
      = W * Matrix.diagonal (fun i => (f (hUH.eigenvalues i) : ℂ)) * (Q * Vᴴ * Uᴴ) := by
          have h1 : Q * Vᴴ * Uᴴ = Wᴴ := by
            simp only [Q, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc V Vᴴ, hV2, Matrix.one_mul, hU1, Matrix.mul_one]
          rw [h1]
    _ = W * (Matrix.diagonal (fun i => (f (hUH.eigenvalues i) : ℂ)) * Q) * Vᴴ * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = W * (Q * Matrix.diagonal (fun j => (f (hH.eigenvalues j) : ℂ))) * Vᴴ * Uᴴ := by
          rw [← hQ_f]
    _ = (W * Q * Vᴴ) * (V * Matrix.diagonal (fun j => (f (hH.eigenvalues j) : ℂ)) * Vᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Vᴴ V, hV1, Matrix.one_mul]
    _ = U * (V * Matrix.diagonal (fun j => (f (hH.eigenvalues j) : ℂ)) * Vᴴ) * Uᴴ := by rw [hQ_unit]

/-- Unitary invariance of `vnEntropyNat`. -/
lemma vnEntropyNat_unitary_conj {I : Type*} [Fintype I] [DecidableEq I]
    {ρ U : Matrix I I ℂ} (hH : ρ.IsHermitian) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    vnEntropyNat (U * ρ * Uᴴ) = vnEntropyNat ρ := by
  have hUH : (U * ρ * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  rw [vnEntropyNat_eq_neg_trace_mul_log hUH, vnEntropyNat_eq_neg_trace_mul_log hH]
  unfold matLogNat
  rw [matFunc_unitary_conj _ hH hU1 hU2]
  have hprod : (U * ρ * Uᴴ) * (U * matFunc (fun x => if 0 < x then Real.log x else 0) ρ * Uᴴ) =
      U * (ρ * matFunc (fun x => if 0 < x then Real.log x else 0) ρ) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]

/-- Permutation/reindexing invariance of `vnEntropyNat`. -/
lemma vnEntropyNat_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : J ≃ I) {ρ : Matrix I I ℂ} (hH : ρ.IsHermitian) :
    vnEntropyNat (ρ.submatrix e e) = vnEntropyNat ρ := by
  have hH' : (ρ.submatrix e e).IsHermitian := by
    ext a b; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hH.eq (e a)) (e b)
  -- `matFunc f (ρ.submatrix e e) = (matFunc f ρ).submatrix e e` by spectral transport!
  rw [vnEntropyNat_eq_neg_trace_mul_log hH', vnEntropyNat_eq_neg_trace_mul_log hH]
  let f : ℝ → ℝ := fun x => if 0 < x then Real.log x else 0
  have hlog_ρ : matLogNat ρ = (hH.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ :=
    matFunc_eq_of_isHermitian f hH
  have hlog_ρ' : matLogNat (ρ.submatrix e e) = (hH'.eigenvectorUnitary : Matrix J J ℂ) *
      Matrix.diagonal (fun j => (f (hH'.eigenvalues j) : ℂ)) * (hH'.eigenvectorUnitary : Matrix J J ℂ)ᴴ :=
    matFunc_eq_of_isHermitian f hH'
  have hspec := spectral_decomp_mat hH
  have hU1 : (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hH.eigenvectorUnitary.2.1
  have hU2 : (hH.eigenvectorUnitary : Matrix I I ℂ) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hH.eigenvectorUnitary.2.2
  generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU1 hU2 hlog_ρ
  have hspec' := spectral_decomp_mat hH'
  have hW1 : (hH'.eigenvectorUnitary : Matrix J J ℂ)ᴴ * (hH'.eigenvectorUnitary : Matrix J J ℂ) = 1 :=
    hH'.eigenvectorUnitary.2.1
  have hW2 : (hH'.eigenvectorUnitary : Matrix J J ℂ) * (hH'.eigenvectorUnitary : Matrix J J ℂ)ᴴ = 1 :=
    hH'.eigenvectorUnitary.2.2
  generalize (hH'.eigenvectorUnitary : Matrix J J ℂ) = W at hspec' hW1 hW2 hlog_ρ'
  -- Define unitary `P : Matrix J I ℂ` with `P j i = if e j = i then 1 else 0`, so `ρ.submatrix e e = P * ρ * Pᴴ`!
  let P : Matrix J I ℂ := Matrix.of fun j i => if e j = i then 1 else 0
  have hPP : P * Pᴴ = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e a)]
    · by_cases h : a = b
      · subst h; simp
      · have he : e b ≠ e a := fun h' => h (e.injective h').symm
        simp [h, he]
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP'P : Pᴴ * P = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm a)]
    · by_cases h : a = b
      · subst h; simp
      · simp [h]
    · intro j _ hj; have : e j ≠ a := fun h' => hj (by rw [← h', Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub_eq : ρ.submatrix e e = P * ρ * Pᴴ := by
    ext a b; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e b)]
    · rw [Finset.sum_eq_single (e a)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  set Q : Matrix J I ℂ := Wᴴ * P * U
  have hQ_comm : Q * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun j => (hH'.eigenvalues j : ℂ)) * Q := by
    have hL : Wᴴ * (P * ρ * Pᴴ) * (P * U) = Matrix.diagonal (fun j => (hH'.eigenvalues j : ℂ)) * Q := by
      rw [← hsub_eq]; conv_lhs => rw [hspec']
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul]
    have hR : Wᴴ * (P * ρ * Pᴴ) * (P * U) = Q * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hspec]
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᴴ P, hP'P, Matrix.one_mul, hU1, Matrix.mul_one]
    rw [← hR, hL]
  have hQ_f : Q * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun j => (f (hH'.eigenvalues j) : ℂ)) * Q := by
    ext j i
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hQ0 : Q j i = 0
    · simp [hQ0]
    · have hij := congrFun (congrFun hQ_comm j) i
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      have heig : hH.eigenvalues i = hH'.eigenvalues j :=
        Complex.ofReal_injective (mul_left_cancel₀ hQ0 (by rw [hij, mul_comm]))
      rw [heig, mul_comm]
  have hlog : matLogNat (ρ.submatrix e e) = P * matLogNat ρ * Pᴴ := by
    rw [hlog_ρ', hlog_ρ]
    have hWQU : W * Q * Uᴴ = P := by
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul, hU2, Matrix.mul_one]
    have hQUP : Q * Uᴴ * Pᴴ = Wᴴ := by
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul, hPP, Matrix.mul_one]
    calc W * Matrix.diagonal (fun j => (f (hH'.eigenvalues j) : ℂ)) * Wᴴ
        = W * Matrix.diagonal (fun j => (f (hH'.eigenvalues j) : ℂ)) * (Q * Uᴴ * Pᴴ) := by rw [hQUP]
      _ = W * (Matrix.diagonal (fun j => (f (hH'.eigenvalues j) : ℂ)) * Q) * Uᴴ * Pᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (Q * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ))) * Uᴴ * Pᴴ := by rw [← hQ_f]
      _ = (W * Q * Uᴴ) * (U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ) * Pᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
      _ = P * (U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ) * Pᴴ := by rw [hWQU]
  rw [hlog, hsub_eq]
  have hprod : (P * ρ * Pᴴ) * (P * matLogNat ρ * Pᴴ) = P * (ρ * matLogNat ρ) * Pᴴ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pᴴ P, hP'P, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hP'P, Matrix.one_mul]

/-- Additivity of `vnEntropyNat` on block-diagonal Hermitian matrices:
`vnEntropyNat (Matrix.fromBlocks S₁ 0 0 S₂) = vnEntropyNat S₁ + vnEntropyNat S₂`. -/
lemma vnEntropyNat_fromBlocks_diag {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] {S₁ : Matrix I₁ I₁ ℂ} {S₂ : Matrix I₂ I₂ ℂ}
    (h1 : S₁.IsHermitian) (h2 : S₂.IsHermitian) :
    vnEntropyNat (Matrix.fromBlocks S₁ 0 0 S₂) = vnEntropyNat S₁ + vnEntropyNat S₂ := by
  have h12 : (Matrix.fromBlocks S₁ 0 0 S₂).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, h1.eq, h2.eq]
  rw [vnEntropyNat_eq_neg_trace_mul_log h12, vnEntropyNat_eq_neg_trace_mul_log h1,
      vnEntropyNat_eq_neg_trace_mul_log h2]
  have hlog : matLogNat (Matrix.fromBlocks S₁ 0 0 S₂) =
      Matrix.fromBlocks (matLogNat S₁) 0 0 (matLogNat S₂) := by
    unfold matLogNat
    let f : ℝ → ℝ := fun x => if 0 < x then Real.log x else 0
    have hlog1 : matFunc f S₁ = (h1.eigenvectorUnitary : Matrix I₁ I₁ ℂ) *
        Matrix.diagonal (fun i => (f (h1.eigenvalues i) : ℂ)) * (h1.eigenvectorUnitary : Matrix I₁ I₁ ℂ)ᴴ :=
      matFunc_eq_of_isHermitian f h1
    have hlog2 : matFunc f S₂ = (h2.eigenvectorUnitary : Matrix I₂ I₂ ℂ) *
        Matrix.diagonal (fun j => (f (h2.eigenvalues j) : ℂ)) * (h2.eigenvectorUnitary : Matrix I₂ I₂ ℂ)ᴴ :=
      matFunc_eq_of_isHermitian f h2
    have hsp1 := spectral_decomp_mat h1
    have hU1a : (h1.eigenvectorUnitary : Matrix I₁ I₁ ℂ)ᴴ * (h1.eigenvectorUnitary : Matrix I₁ I₁ ℂ) = 1 := h1.eigenvectorUnitary.2.1
    have hU1b : (h1.eigenvectorUnitary : Matrix I₁ I₁ ℂ) * (h1.eigenvectorUnitary : Matrix I₁ I₁ ℂ)ᴴ = 1 := h1.eigenvectorUnitary.2.2
    have hsp2 := spectral_decomp_mat h2
    have hU2a : (h2.eigenvectorUnitary : Matrix I₂ I₂ ℂ)ᴴ * (h2.eigenvectorUnitary : Matrix I₂ I₂ ℂ) = 1 := h2.eigenvectorUnitary.2.1
    have hU2b : (h2.eigenvectorUnitary : Matrix I₂ I₂ ℂ) * (h2.eigenvectorUnitary : Matrix I₂ I₂ ℂ)ᴴ = 1 := h2.eigenvectorUnitary.2.2
    generalize (h1.eigenvectorUnitary : Matrix I₁ I₁ ℂ) = U1 at hsp1 hU1a hU1b hlog1
    generalize (h2.eigenvectorUnitary : Matrix I₂ I₂ ℂ) = U2 at hsp2 hU2a hU2b hlog2
    set U : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ := Matrix.fromBlocks U1 0 0 U2
    have hUU : U * Uᴴ = 1 := by
      simp only [U, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        hU1b, hU2b, Matrix.fromBlocks_one]
    have hU'U : Uᴴ * U = 1 := by
      simp only [U, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        hU1a, hU2a, Matrix.fromBlocks_one]
    let d : I₁ ⊕ I₂ → ℝ := Sum.elim h1.eigenvalues h2.eigenvalues
    have hblk : Matrix.fromBlocks S₁ 0 0 S₂ = U * Matrix.diagonal (fun x => (d x : ℂ)) * Uᴴ := by
      rw [hsp1, hsp2]
      have hd : Matrix.diagonal (fun x => (d x : ℂ)) =
          Matrix.fromBlocks (Matrix.diagonal fun i => (h1.eigenvalues i : ℂ)) 0 0
            (Matrix.diagonal fun j => (h2.eigenvalues j : ℂ)) := by
        ext x y; cases x <;> cases y <;> simp [d, Matrix.diagonal_apply]
      rw [hd]
      simp only [U, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hdiagH : (Matrix.diagonal (fun x : I₁ ⊕ I₂ => (d x : ℂ))).IsHermitian := by
      ext x y; by_cases h : x = y
      · subst h; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
    have hmf_diag : matFunc f (Matrix.diagonal (fun x : I₁ ⊕ I₂ => (d x : ℂ))) =
        Matrix.diagonal (fun x => (f (d x) : ℂ)) := by
      rw [matFunc_eq_of_isHermitian f hdiagH]
      have hspD := spectral_decomp_mat hdiagH
      have hW1 : (hdiagH.eigenvectorUnitary : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ)ᴴ * (hdiagH.eigenvectorUnitary : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ) = 1 :=
        hdiagH.eigenvectorUnitary.2.1
      have hW2 : (hdiagH.eigenvectorUnitary : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ) * (hdiagH.eigenvectorUnitary : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ)ᴴ = 1 :=
        hdiagH.eigenvectorUnitary.2.2
      generalize (hdiagH.eigenvectorUnitary : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℂ) = W at hspD hW1 hW2
      have hcomm : Matrix.diagonal (fun x => (d x : ℂ)) * W = W * Matrix.diagonal (fun x => (hdiagH.eigenvalues x : ℂ)) := by
        conv_lhs => arg 1; rw [hspD]
        simp only [Matrix.mul_assoc]; rw [hW1, Matrix.mul_one]
      have hfcomm : Matrix.diagonal (fun x => (f (d x) : ℂ)) * W = W * Matrix.diagonal (fun x => (f (hdiagH.eigenvalues x) : ℂ)) := by
        ext a b; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hW0 : W a b = 0
        · simp [hW0]
        · have hab := congrFun (congrFun hcomm a) b
          simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hab
          have heq : d a = hdiagH.eigenvalues b :=
            Complex.ofReal_injective (mul_right_cancel₀ hW0 (by rw [hab, mul_comm]))
          rw [heq, mul_comm]
      calc W * Matrix.diagonal (fun x => (f (hdiagH.eigenvalues x) : ℂ)) * Wᴴ
          = (Matrix.diagonal (fun x => (f (d x) : ℂ)) * W) * Wᴴ := by rw [← hfcomm]
        _ = Matrix.diagonal (fun x => (f (d x) : ℂ)) := by rw [Matrix.mul_assoc, hW2, Matrix.mul_one]
    rw [hblk, matFunc_unitary_conj f hdiagH hUU hU'U, hmf_diag, hlog1, hlog2]
    have hfd : Matrix.diagonal (fun x => (f (d x) : ℂ)) =
        Matrix.fromBlocks (Matrix.diagonal fun i => (f (h1.eigenvalues i) : ℂ)) 0 0
          (Matrix.diagonal fun j => (f (h2.eigenvalues j) : ℂ)) := by
      ext x y; cases x <;> cases y <;> simp [d, Matrix.diagonal_apply]
    rw [hfd]
    simp only [U, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  simp only [hlog, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have htr : (Matrix.fromBlocks (S₁ * matLogNat S₁) 0 0 (S₂ * matLogNat S₂)).trace =
      (S₁ * matLogNat S₁).trace + (S₂ * matLogNat S₂).trace := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  rw [htr, Complex.add_re]; ring

/-- Scaling law for `vnEntropyNat`:
for `c > 0`, `ρ.PosSemidef`, `ρ.trace = 1`, `vnEntropyNat (c • ρ) = -(c * ln c) + c * vnEntropyNat ρ`. -/
lemma vnEntropyNat_smul {I : Type*} [Fintype I] [DecidableEq I]
    {ρ : Matrix I I ℂ} {c : ℝ} (hc : 0 < c) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vnEntropyNat ((c : ℂ) • ρ) = -(c * Real.log c) + c * vnEntropyNat ρ := by
  have hH := hρ.1
  have hcH : ((c : ℂ) • ρ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]
  rw [vnEntropyNat_eq_neg_trace_mul_log hcH, vnEntropyNat_eq_neg_trace_mul_log hH]
  let f : ℝ → ℝ := fun x => if 0 < x then Real.log x else 0
  have hlog_ρ : matLogNat ρ = (hH.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ :=
    matFunc_eq_of_isHermitian f hH
  have hspec := spectral_decomp_mat hH
  have hU1 : (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hH.eigenvectorUnitary.2.1
  have hU2 : (hH.eigenvectorUnitary : Matrix I I ℂ) * (hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hH.eigenvectorUnitary.2.2
  generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU1 hU2 hlog_ρ
  -- `(c • ρ) = U * diag(c * λ_i) * Uᴴ`
  have hc_diag : (c : ℂ) • ρ = U * Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hdiagH : (Matrix.diagonal (fun i : I => ((c * hH.eigenvalues i : ℝ) : ℂ))).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hmf_diag : matFunc f (Matrix.diagonal (fun i : I => ((c * hH.eigenvalues i : ℝ) : ℂ))) =
      Matrix.diagonal (fun i => (f (c * hH.eigenvalues i) : ℂ)) := by
    rw [matFunc_eq_of_isHermitian f hdiagH]
    have hspD := spectral_decomp_mat hdiagH
    have hW1 : (hdiagH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hdiagH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
      hdiagH.eigenvectorUnitary.2.1
    have hW2 : (hdiagH.eigenvectorUnitary : Matrix I I ℂ) * (hdiagH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
      hdiagH.eigenvectorUnitary.2.2
    generalize (hdiagH.eigenvectorUnitary : Matrix I I ℂ) = W at hspD hW1 hW2
    have hcomm : Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) * W =
        W * Matrix.diagonal (fun i => (hdiagH.eigenvalues i : ℂ)) := by
      conv_lhs => arg 1; rw [hspD]
      simp only [Matrix.mul_assoc]; rw [hW1, Matrix.mul_one]
    have hfcomm : Matrix.diagonal (fun i => (f (c * hH.eigenvalues i) : ℂ)) * W =
        W * Matrix.diagonal (fun i => (f (hdiagH.eigenvalues i) : ℂ)) := by
      ext a b; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hW0 : W a b = 0
      · simp [hW0]
      · have hab := congrFun (congrFun hcomm a) b
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hab
        have heq : c * hH.eigenvalues a = hdiagH.eigenvalues b :=
          Complex.ofReal_injective (mul_right_cancel₀ hW0 (by rw [hab, mul_comm]))
        rw [heq, mul_comm]
    calc W * Matrix.diagonal (fun i => (f (hdiagH.eigenvalues i) : ℂ)) * Wᴴ
        = (Matrix.diagonal (fun i => (f (c * hH.eigenvalues i) : ℂ)) * W) * Wᴴ := by rw [← hfcomm]
      _ = Matrix.diagonal (fun i => (f (c * hH.eigenvalues i) : ℂ)) := by rw [Matrix.mul_assoc, hW2, Matrix.mul_one]
  have hsum_eig : ∑ i : I, hH.eigenvalues i = 1 := by
    have h1 := congrArg Matrix.trace hspec
    rw [htr, Matrix.trace_mul_cycle, hU1, Matrix.one_mul] at h1
    have hre := congrArg Complex.re h1
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hre.symm
  rw [hlog_ρ]
  unfold matLogNat
  rw [hc_diag, matFunc_unitary_conj f hdiagH hU2 hU1, hmf_diag]
  have hL : (U * Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ *
      (U * Matrix.diagonal (fun i => (f (c * hH.eigenvalues i) : ℂ)) * Uᴴ)).trace.re =
      ∑ i : I, c * hH.eigenvalues i * f (c * hH.eigenvalues i) := by
    have hp : U * Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (f (c * hH.eigenvalues i) : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i => ((c * hH.eigenvalues i * f (c * hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_mul]
    rw [hp, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  have hR : (ρ * (U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ)).trace.re =
      ∑ i : I, hH.eigenvalues i * f (hH.eigenvalues i) := by
    have hmul : ρ * (U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ) := by rw [← hspec]
    rw [hmul]
    have hp : U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i * f (hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_mul]
    rw [hp, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [hL, hR]
  have hterm : ∀ i : I, c * hH.eigenvalues i * f (c * hH.eigenvalues i) =
      c * Real.log c * hH.eigenvalues i + c * (hH.eigenvalues i * f (hH.eigenvalues i)) := fun i => by
    have hnn := hρ.eigenvalues_nonneg i
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · simp [← h0, f]
    · have hcp : 0 < c * hH.eigenvalues i := mul_pos hc hpos
      simp only [f, hcp, hpos, ↓reduceIte, Real.log_mul hc.ne' hpos.ne']
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_eig, mul_one]
  ring

/-- **Schmidt purification symmetry (`S(A Aᴴ) = S(Aᴴ A)`)**:
For any rectangular complex matrix `A : Matrix I J ℂ`, `vnEntropyNat (A * Aᴴ) = vnEntropyNat (Aᴴ * A)`.
In particular, for any pure bipartite state `|ψ⟩ ∈ I ⊗ J`, the two reduced density matrices
`Tr_J(|ψ⟩⟨ψ|)` and `Tr_I(|ψ⟩⟨ψ|)` have identical von Neumann entropies. -/
theorem vnEntropyNat_mul_conjTranspose_eq {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I J ℂ) :
    vnEntropyNat (A * Aᴴ) = vnEntropyNat (Aᴴ * A) := by
  have h1 : (A * Aᴴ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_mul], fun x => ?_⟩
    have : star x ⬝ᵥ (A * Aᴴ).mulVec x = star (Aᴴ.mulVec x) ⬝ᵥ Aᴴ.mulVec x := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    rw [this]; exact Finset.sum_nonneg fun j _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
  have h2 : (Aᴴ * A).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_mul], fun x => ?_⟩
    have : star x ⬝ᵥ (Aᴴ * A).mulVec x = star (A.mulVec x) ⬝ᵥ A.mulVec x := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    rw [this]; exact Finset.sum_nonneg fun i _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
  have hH1 := h1.1; have hH2 := h2.1
  have hsp1 := spectral_decomp_mat hH1
  have hU1 : (hH1.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hH1.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hH1.eigenvectorUnitary.2.1
  have hU2 : (hH1.eigenvectorUnitary : Matrix I I ℂ) * (hH1.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hH1.eigenvectorUnitary.2.2
  have hsp2 := spectral_decomp_mat hH2
  have hV1 : (hH2.eigenvectorUnitary : Matrix J J ℂ)ᴴ * (hH2.eigenvectorUnitary : Matrix J J ℂ) = 1 :=
    hH2.eigenvectorUnitary.2.1
  have hV2 : (hH2.eigenvectorUnitary : Matrix J J ℂ) * (hH2.eigenvectorUnitary : Matrix J J ℂ)ᴴ = 1 :=
    hH2.eigenvectorUnitary.2.2
  generalize (hH1.eigenvectorUnitary : Matrix I I ℂ) = U at hsp1 hU1 hU2
  generalize (hH2.eigenvectorUnitary : Matrix J J ℂ) = V at hsp2 hV1 hV2
  set B : Matrix I J ℂ := Uᴴ * A * V
  have hBB : B * Bᴴ = Matrix.diagonal (fun i => (hH1.eigenvalues i : ℂ)) := by
    have h1' : Uᴴ * (A * Aᴴ) * U = Matrix.diagonal (fun i => (hH1.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hsp1]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, Matrix.mul_one]
    rw [← h1']; simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, hV2, Matrix.one_mul]
  have hB'B : Bᴴ * B = Matrix.diagonal (fun j => (hH2.eigenvalues j : ℂ)) := by
    have h2' : Vᴴ * (Aᴴ * A) * V = Matrix.diagonal (fun j => (hH2.eigenvalues j : ℂ)) := by
      conv_lhs => rw [hsp2]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV1, Matrix.one_mul, Matrix.mul_one]
    rw [← h2']; simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
  have hcomm : Matrix.diagonal (fun i => (hH1.eigenvalues i : ℂ)) * B =
      B * Matrix.diagonal (fun j => (hH2.eigenvalues j : ℂ)) := by
    rw [← hBB, ← hB'B, Matrix.mul_assoc]
  have hlam : ∀ i : I, hH1.eigenvalues i = ∑ j : J, ‖B i j‖ ^ 2 := fun i => by
    have hii := congrArg Complex.re (congrFun (congrFun hBB i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
      Complex.ofReal_re, Complex.re_sum] at hii
    rw [← hii]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hmu : ∀ j : J, hH2.eigenvalues j = ∑ i : I, ‖B i j‖ ^ 2 := fun j => by
    have hjj := congrArg Complex.re (congrFun (congrFun hB'B j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
      Complex.ofReal_re, Complex.re_sum] at hjj
    rw [← hjj]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  let f : ℝ → ℝ := fun x => if 0 < x then Real.log x else 0
  unfold vnEntropyNat
  rw [dif_pos hH1, dif_pos hH2]
  congr 1
  have hL : ∑ i : I, (if 0 < hH1.eigenvalues i then hH1.eigenvalues i * Real.log (hH1.eigenvalues i) else 0) =
      ∑ i : I, ∑ j : J, ‖B i j‖ ^ 2 * f (hH1.eigenvalues i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← hlam i]
    by_cases hp : 0 < hH1.eigenvalues i <;> simp [f, hp]
  have hR : ∑ j : J, (if 0 < hH2.eigenvalues j then hH2.eigenvalues j * Real.log (hH2.eigenvalues j) else 0) =
      ∑ j : J, ∑ i : I, ‖B i j‖ ^ 2 * f (hH2.eigenvalues j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← hmu j]
    by_cases hp : 0 < hH2.eigenvalues j <;> simp [f, hp]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hB0 : B i j = 0
  · simp [hB0]
  · have hij := congrFun (congrFun hcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have heig : hH1.eigenvalues i = hH2.eigenvalues j :=
      Complex.ofReal_injective (mul_right_cancel₀ hB0 (by rw [hij, mul_comm]))
    rw [heig]

/-- **Holevo–von Neumann identity**:
For any finite ensemble `{(p_x, ρ_x)}` with `p_x ≥ 0`, `∑ p_x = 1`, `ρ_x ⪰ 0`, `Tr ρ_x = 1`,
and average state `ρ̄ := ∑ p_x • ρ_x`,
`holevoNat p ρ = vnEntropyNat ρ̄ - ∑ x, p x * vnEntropyNat (ρ x)`. -/
theorem holevoNat_eq_vnEntropyNat {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    {p : X → ℝ} {ρ : X → Matrix I I ℂ}
    (hp0 : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef) :
    let ρbar := ∑ x : X, (p x : ℂ) • ρ x
    holevoNat p ρ = vnEntropyNat ρbar - ∑ x : X, p x * vnEntropyNat (ρ x) := by
  dsimp only
  set ρbar := ∑ x : X, (p x : ℂ) • ρ x
  have hbar_psd : ρbar.PosSemidef := by
    have hsum_psd : ∀ s : Finset X, (∑ x ∈ s, (p x : ℂ) • ρ x).PosSemidef := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((hρ a).smul (Complex.zero_le_real.mpr (hp0 a))).add ih
    exact hsum_psd Finset.univ
  -- For every `x` with `p x > 0`, `suppIncluded (ρ x) ρbar` holds!
  have hsupp : ∀ x : X, 0 < p x → suppIncluded (ρ x) ρbar := by
    intro x hpx v hv
    have hq_bar : (star v ⬝ᵥ ρbar.mulVec v).re = 0 := by
      have : ρbar.mulVec v = 0 := hv
      rw [this, dotProduct_zero, Complex.zero_re]
    have hsum : ∑ y : X, p y * (star v ⬝ᵥ (ρ y).mulVec v).re = 0 := by
      have h1 : star v ⬝ᵥ ρbar.mulVec v = ∑ y : X, (p y : ℂ) * (star v ⬝ᵥ (ρ y).mulVec v) := by
        simp only [ρbar, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      have hre := congrArg Complex.re h1
      rw [Complex.re_sum] at hre
      have hterm : ∀ y : X, ((p y : ℂ) * (star v ⬝ᵥ (ρ y).mulVec v)).re = p y * (star v ⬝ᵥ (ρ y).mulVec v).re :=
        fun y => by simp [Complex.mul_re]
      simp_rw [hterm] at hre; linarith
    have hnn : ∀ y : X, 0 ≤ p y * (star v ⬝ᵥ (ρ y).mulVec v).re := fun y =>
      mul_nonneg (hp0 y) (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hρ y)).2 v)).1
    have h0 : p x * (star v ⬝ᵥ (ρ x).mulVec v).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn y).mp hsum x (Finset.mem_univ x)
    have hqx0 : (star v ⬝ᵥ (ρ x).mulVec v).re = 0 := (mul_eq_zero.mp h0).resolve_left hpx.ne'
    have hqx_im : (star v ⬝ᵥ (ρ x).mulVec v).im = 0 :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hρ x)).2 v)).2.symm
    have hqx : star v ⬝ᵥ (ρ x).mulVec v = 0 := Complex.ext hqx0 hqx_im
    exact (Matrix.PosSemidef.dotProduct_mulVec_zero_iff (hρ x)).mp hqx
  -- Express `p x * relEntNat (ρ x) ρbar = p x * ((ρ x * matLogNat (ρ x)).trace.re - (ρ x * matLogNat ρbar).trace.re)`!
  have hterm : ∀ x : X, p x * relEntNat (ρ x) ρbar =
      p x * ((ρ x * matLogNat (ρ x)).trace.re - (ρ x * matLogNat ρbar).trace.re) := fun x => by
    rcases eq_or_lt_of_le (hp0 x) with h0 | hpx
    · simp [← h0]
    · congr 1
      rw [relEntNat, qRelEnt_eq_trace_log (hρ x) hbar_psd (hsupp x hpx),
        matLog_eq_smul_matLogNat (ρ x), matLog_eq_smul_matLogNat ρbar,
        ← smul_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← mul_assoc, mul_inv_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', one_mul,
        Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  unfold holevoNat
  change ∑ x : X, p x * relEntNat (ρ x) ρbar = _
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  rw [vnEntropyNat_eq_neg_trace_mul_log hbar_psd.1]
  have hsum_ent : ∑ x : X, p x * (ρ x * matLogNat (ρ x)).trace.re = -∑ x : X, p x * vnEntropyNat (ρ x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [vnEntropyNat_eq_neg_trace_mul_log (hρ x).1]; ring
  have hsum_bar : ∑ x : X, p x * (ρ x * matLogNat ρbar).trace.re = (ρbar * matLogNat ρbar).trace.re := by
    simp only [ρbar, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => by simp [Complex.mul_re]
  rw [hsum_ent, hsum_bar]; ring

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
