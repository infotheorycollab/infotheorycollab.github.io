import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Purification

/-!
# Coherent information through the reference–output state

For a Kraus family `K_i : ℂ^a → ℂ^b` and a factor `X : ℂ^c → ℂ^a` of the input (`ρ = X Xᴴ`), the
joint reference–output state is `Ω = Σ_i |vec(K_i X)⟩⟨vec(K_i X)|` on `ℂ^c ⊗ ℂ^b` (reference
first). Its `B`-marginal is the channel output and, by Gram symmetry, its entropy is the entropy of
the complementary output. Hence the Core coherent information is `S(Tr_R Ω) - S(Ω)`
(`coherentInfoN_eq_famInfo`), for any factor `X` with any number of columns.
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open Known.Certificates.QuantumCapacitySingleLetter (gramMat channelPowerCompApply_eq
  kraus_power_complete)

/-- Vectorization with the reference index first: `vecR X (r, β) = X β r`. -/
def vecR {b c : ℕ} (X : Matrix (Fin b) (Fin c) ℂ) : Fin (c * b) → ℂ :=
  fun i => X (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1

/-- The joint reference–output state `Σ_i |vec(K_i X)⟩⟨vec(K_i X)|`. -/
def jointState {ι : Type*} [Fintype ι] {a b c : ℕ} (K : ι → Matrix (Fin b) (Fin a) ℂ)
    (X : Matrix (Fin a) (Fin c) ℂ) : Matrix (Fin (c * b)) (Fin (c * b)) ℂ :=
  ∑ i, vecMulVec (vecR (K i * X)) (star (vecR (K i * X)))

/-- `S(Tr_R Ω) - S(Ω)` for the family `K` on the factor `X`. -/
noncomputable def famInfo {ι : Type*} [Fintype ι] {a b c : ℕ} (K : ι → Matrix (Fin b) (Fin a) ℂ)
    (X : Matrix (Fin a) (Fin c) ℂ) : ℝ :=
  matEntropy (partialTraceA (jointState K X)) - matEntropy (jointState K X)

theorem finProd_mk_eq {b c : ℕ} (r : Fin c) (β : Fin b) (h : r.1 * b + β.1 < c * b) :
    (⟨r.1 * b + β.1, h⟩ : Fin (c * b)) = finProdFinEquiv (r, β) := by
  ext
  simp [finProdFinEquiv_apply_val]
  ring

theorem vecR_mk {b c : ℕ} (X : Matrix (Fin b) (Fin c) ℂ) (r : Fin c) (β : Fin b)
    (h : r.1 * b + β.1 < c * b) : vecR X ⟨r.1 * b + β.1, h⟩ = X β r := by
  rw [finProd_mk_eq r β h]
  simp [vecR]

section Family

variable {ι : Type*} [Fintype ι] {a b c : ℕ} (K : ι → Matrix (Fin b) (Fin a) ℂ)
  (X : Matrix (Fin a) (Fin c) ℂ)

/-- The `B`-marginal of the joint state is the channel output. -/
theorem partialTraceA_jointState :
    partialTraceA (jointState K X) = ∑ i, K i * (X * Xᴴ) * (K i)ᴴ := by
  ext β₁ β₂
  simp only [partialTraceA, jointState, Matrix.of_apply, Matrix.sum_apply, vecMulVec_apply,
    Pi.star_apply, vecR_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : K i * (X * Xᴴ) * (K i)ᴴ = (K i * X) * (K i * X)ᴴ := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.mul_apply]
  rfl

theorem jointState_posSemidef : (jointState K X).PosSemidef :=
  posSemidef_sum _ fun i _ => posSemidef_vecMulVec_self_star _

/-- The rows `vec(K_i X)` stacked into a matrix. -/
def stackMat {m : ℕ} (e : ι ≃ Fin m) : Matrix (Fin m) (Fin (c * b)) ℂ :=
  Matrix.of fun j x => vecR (K (e.symm j) * X) x

theorem sum_finProd {M : Type*} [AddCommMonoid M] (f : Fin (c * b) → M) :
    ∑ x, f x = ∑ r : Fin c, ∑ β : Fin b, f (finProdFinEquiv (r, β)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem stackMat_mul_conj {m : ℕ} (e : ι ≃ Fin m) :
    stackMat K X e * (stackMat K X e)ᴴ = (gramMat K (X * Xᴴ)).submatrix e.symm e.symm := by
  ext j l
  simp only [Matrix.mul_apply, stackMat, conjTranspose_apply, Matrix.of_apply, gramMat,
    submatrix_apply, vecR]
  rw [sum_finProd]
  simp only [Equiv.symm_apply_apply]
  have : K (e.symm j) * (X * Xᴴ) * (K (e.symm l))ᴴ =
      (K (e.symm j) * X) * (K (e.symm l) * X)ᴴ := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]

theorem conj_mul_stackMat {m : ℕ} (e : ι ≃ Fin m) :
    (stackMat K X e)ᴴ * stackMat K X e = (jointState K X)ᵀ := by
  ext x y
  simp only [Matrix.mul_apply, stackMat, conjTranspose_apply, Matrix.of_apply, transpose_apply,
    jointState, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The joint state and the complementary output have the same entropy. -/
theorem matEntropy_jointState {m : ℕ} (e : ι ≃ Fin m) :
    matEntropy (jointState K X) = matEntropy ((gramMat K (X * Xᴴ)).submatrix e.symm e.symm) := by
  rw [← Bridge.matEntropy_transpose (jointState K X), ← conj_mul_stackMat K X e,
    ← Bridge.matEntropy_mul_conjTranspose_eq_conjTranspose_mul, stackMat_mul_conj]

theorem jointState_trace (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (jointState K X).trace = (X * Xᴴ).trace := by
  rw [← Bridge.partialTraceA_trace, partialTraceA_jointState, Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_cycle _ (X * Xᴴ)]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

theorem jointState_zero : jointState K (0 : Matrix (Fin a) (Fin c) ℂ) = 0 := by
  ext x y
  simp only [jointState, Matrix.mul_zero, Matrix.sum_apply, vecMulVec_apply, vecR,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

theorem jointState_smul (t : ℝ) :
    jointState K (((t : ℝ) : ℂ) • X) = ((t ^ 2 : ℝ) : ℂ) • jointState K X := by
  ext x y
  simp only [jointState, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    vecR, Matrix.mul_smul, smul_eq_mul, Finset.mul_sum, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- Reindexing the Kraus family does not change the joint state. -/
theorem jointState_comp {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) :
    jointState (fun j => K (σ j)) X = jointState K X := by
  unfold jointState
  exact σ.sum_comp (fun i => vecMulVec (vecR (K i * X)) (star (vecR (K i * X))))

end Family

/-! ### Isometries on the output -/

/-- Conjugation by an isometry preserves the entropy of a positive semidefinite matrix. -/
theorem matEntropy_isometry_conj {b b' : ℕ} (W : Matrix (Fin b') (Fin b) ℂ) (hW : Wᴴ * W = 1)
    {M : Matrix (Fin b) (Fin b) ℂ} (hM : M.PosSemidef) : matEntropy (W * M * Wᴴ) = matEntropy M := by
  obtain ⟨S, rfl⟩ := exists_mul_conjTranspose hM
  have h1 : W * (S * Sᴴ) * Wᴴ = (W * S) * (W * S)ᴴ := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h2 : (W * S)ᴴ * (W * S) = Sᴴ * S := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  rw [h1, Bridge.matEntropy_mul_conjTranspose_eq_conjTranspose_mul, h2,
    ← Bridge.matEntropy_mul_conjTranspose_eq_conjTranspose_mul]

theorem gramMat_isometry {ι : Type*} {a b b' : ℕ} (W : Matrix (Fin b') (Fin b) ℂ)
    (hW : Wᴴ * W = 1) (K : ι → Matrix (Fin b) (Fin a) ℂ) (ρ : Matrix (Fin a) (Fin a) ℂ) :
    gramMat (fun i => W * K i) ρ = gramMat K ρ := by
  ext i j
  simp only [gramMat, Matrix.of_apply, conjTranspose_mul]
  rw [show W * K i * ρ * ((K j)ᴴ * Wᴴ) = W * (K i * ρ * (K j)ᴴ * Wᴴ) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm W, Matrix.mul_assoc _ Wᴴ W, hW,
    Matrix.mul_one]

/-- An isometry on the output does not change `famInfo`. -/
theorem famInfo_isometry {ι : Type*} [Fintype ι] {a b b' c : ℕ} (W : Matrix (Fin b') (Fin b) ℂ)
    (hW : Wᴴ * W = 1) (K : ι → Matrix (Fin b) (Fin a) ℂ) (X : Matrix (Fin a) (Fin c) ℂ) :
    famInfo (fun i => W * K i) X = famInfo K X := by
  unfold famInfo
  have hout : partialTraceA (jointState (fun i => W * K i) X) =
      W * partialTraceA (jointState K X) * Wᴴ := by
    rw [partialTraceA_jointState, partialTraceA_jointState, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hpsd : (partialTraceA (jointState K X)).PosSemidef :=
    Bridge.partialTraceA_posSemidef (jointState_posSemidef K X)
  rw [hout, matEntropy_isometry_conj W hW hpsd,
    matEntropy_jointState (fun i => W * K i) X (Fintype.equivFin ι),
    matEntropy_jointState K X (Fintype.equivFin ι), gramMat_isometry W hW]

/-! ### The Core coherent information -/

/-- The `n`-fold Kraus family of a channel, indexed by Kraus strings. -/
def krausN {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ) (s : Fin n → Fin N.numKraus) :
    Matrix (Fin (d₂ ^ n)) (Fin (d₁ ^ n)) ℂ :=
  kronPowerMat n (fun i => N.kraus (s i))

/-- The Core coherent information equals `S(Tr_R Ω) - S(Ω)` for any factor `ρ = X Xᴴ`. -/
theorem coherentInfoN_eq_famInfo {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (ρ : DensityMatrix (d₁ ^ n)) {c : ℕ} (X : Matrix (Fin (d₁ ^ n)) (Fin c) ℂ)
    (hX : ρ.mat = X * Xᴴ) : coherentInfoN N n ρ = famInfo (krausN N n) X := by
  unfold coherentInfoN famInfo
  congr 1
  · rw [partialTraceA_jointState, ← hX]
    rfl
  · rw [channelPowerCompApply_eq, matEntropy_jointState (krausN N n) X finFunctionFinEquiv, ← hX]
    rfl

theorem krausN_complete {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ) :
    ∑ s, (krausN N n s)ᴴ * krausN N n s = 1 :=
  kraus_power_complete N n

/-- `Tr(Y Yᴴ) = Σ |Y_ij|²`. -/
theorem trace_mul_conjTranspose_eq {m p : ℕ} (Y : Matrix (Fin m) (Fin p) ℂ) :
    (Y * Yᴴ).trace = ((∑ i, ∑ j, ‖Y i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- The density matrix `X Xᴴ` of a factor with unit Frobenius norm. -/
noncomputable def factorState {a c : ℕ} (X : Matrix (Fin a) (Fin c) ℂ)
    (hX : ∑ i, ∑ j, ‖X i j‖ ^ 2 = 1) : DensityMatrix a where
  mat := X * Xᴴ
  posSemidef := posSemidef_self_mul_conjTranspose X
  trace_one := by rw [trace_mul_conjTranspose_eq, hX]; simp

/-! ### One-column factors -/

theorem matEntropy_partialTraceA_one {b : ℕ} (M : Matrix (Fin (1 * b)) (Fin (1 * b)) ℂ) :
    matEntropy (partialTraceA M) = matEntropy M := by
  have e : partialTraceA M = M.submatrix (finCongr (one_mul b).symm) (finCongr (one_mul b).symm) := by
    ext β₁ β₂
    simp only [partialTraceA, Matrix.of_apply, submatrix_apply, Fin.sum_univ_one]
    congr 1 <;> ext <;> simp
  rw [e, matEntropy_submatrix_equiv']

/-- A one-column factor (pure input) has `famInfo = 0`. -/
theorem famInfo_one_col {ι : Type*} [Fintype ι] {a b : ℕ} (K : ι → Matrix (Fin b) (Fin a) ℂ)
    (X : Matrix (Fin a) (Fin 1) ℂ) : famInfo K X = 0 := by
  unfold famInfo
  rw [matEntropy_partialTraceA_one, sub_self]

end InfoTheory.PaperProofs.QubitUnboundedHorizon
