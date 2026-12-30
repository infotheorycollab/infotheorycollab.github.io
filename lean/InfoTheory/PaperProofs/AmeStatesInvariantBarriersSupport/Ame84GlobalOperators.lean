import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.Ame84Barrier

/-!
# Theorem 5: Global 8-Party Operators, Faithfulness, and Artin–Wedderburn Riesz Reduction

Formalizes the global 8-party operator layer of Theorem 5 (`thm:ame84-barrier`) of
`paper/ame-states-invariant-barriers/main.tex`:
1. Unified local Artin–Wedderburn `*`-isomorphism structure `LocalAW4` on `(ℂ^4)^{⊗ 3}` (`Q4Triple`),
   instantiated for both `ℂ[S_3]` (`κ = 3`, traces `(20, 4, 40)`) and `B_{2,1}(4)` (`κ = 15`, traces `(36, 20, 8)`).
2. Hilbert–Schmidt orthogonality of the 6 Artin–Wedderburn basis matrices `{E0, E1, I2, Z, X, Y}`,
   exact basis inversion, and **faithfulness** of the global 8-party representations
   `Φ : ℂ[S_3]^{⊗ 8} → End((ℂ^4)^{⊗ 24})` and `Ψ : B_{2,1}(4)^{⊗ 8} → End((ℂ^4)^{⊗ 24})`.
3. Existence and uniqueness of the 8-party witness operator `σ8 ∈ range Φ` representing `L_8`,
   with proved operator-level properties:
   - (1) `Tr(σ8) = 1`, pure-state Bose symmetry `W_g * σ8 = σ8 * W_h = σ8`, and reality `σ8^* = σ8 = σ8ᴴ`;
   - (2) exact 4-party maximally mixed marginals `Tr_{Rᶜ}(σ8) = (I_{4^{|R|}} / 4^{|R|})^{⊗ 3}` for all `|R| ≤ 4`;
   - partial-transpose duality `σ8^{T_2} ∈ range Ψ` with `Tr(Ψ(Q_π) * σ8^{T_2}) = L_8(π)`.
4. Global Artin–Wedderburn reduction: for both `σ8` (in `ℂ[S_3]^{⊗ 8}`) and `σ8^{T_2}` (in `B_{2,1}(4)^{⊗ 8}`),
   if all 45 Riesz matrices `M_{k_0, k_1, k_2}` (`k_0 + k_1 + k_2 = 8`) are positive semidefinite,
   then `σ8.PosSemidef` (resp. `σ8^{T_2}.PosSemidef`), and consequently `Tr(Y * σ8) ≥ 0` and
   `Tr(Z * σ8^{T_2}) ≥ 0` for all PSD `Y, Z`.
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

noncomputable section

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: 8-Party 3-Copy Ququart Space & Tensor Products -/

/-- 8-party 3-copy ququart basis index `Fin 8 → Fin 3 → Fin 4` (cardinality `4^24`). -/
abbrev Q4_8 := Fin 8 → Q4Triple

/-- Canonical equivalence `Q4_8 ≃ (Fin 3 → Fin 8 → Fin 4)` matching `bose_symmetric_copy_ppt_all`. -/
def q4_8Equiv : Q4_8 ≃ (Fin 3 → Fin 8 → Fin 4) where
  toFun a c j := a j c
  invFun a j c := a c j
  left_inv _ := rfl
  right_inv _ := rfl

/-- Complexified single-ququart permutation operator `P_p` on `Q4Triple`. -/
def localPC (p : S3) : Matrix Q4Triple Q4Triple ℂ :=
  Matrix.of fun a b => (localP p a b : ℂ)

/-- Complexified single-ququart walled-Brauer generator `Q_p = P_p^{T_2}` on `Q4Triple`. -/
def localQC (p : S3) : Matrix Q4Triple Q4Triple ℂ :=
  Matrix.of fun a b => (localQ p a b : ℂ)

/-- Tensor product of 8 single-ququart operators on `Q4_8`. -/
def tensorQ4 (M : Fin 8 → Matrix Q4Triple Q4Triple ℂ) : Matrix Q4_8 Q4_8 ℂ :=
  Matrix.of fun a b => ∏ j : Fin 8, M j (a j) (b j)

/-- Tensor product over a subset `R : Finset (Fin 8)` of parties. -/
def tensorQ4Sub (R : Finset (Fin 8)) (M : {j : Fin 8 // j ∈ R} → Matrix Q4Triple Q4Triple ℂ) :
    Matrix ({j : Fin 8 // j ∈ R} → Q4Triple) ({j : Fin 8 // j ∈ R} → Q4Triple) ℂ :=
  Matrix.of fun a b => ∏ j : {j : Fin 8 // j ∈ R}, M j (a j) (b j)

/-- Global 8-party representation `Φ : ℂ[S_3]^{⊗ 8} → End((ℂ^4)^{⊗ 24})`. -/
def Phi8 (X : (Fin 8 → S3) → ℂ) : Matrix Q4_8 Q4_8 ℂ :=
  ∑ π : Fin 8 → S3, X π • tensorQ4 (fun j => localPC (π j))

/-- Global 8-party representation `Ψ : B_{2,1}(4)^{⊗ 8} → End((ℂ^4)^{⊗ 24})`. -/
def Psi8 (X : (Fin 8 → S3) → ℂ) : Matrix Q4_8 Q4_8 ℂ :=
  ∑ π : Fin 8 → S3, X π • tensorQ4 (fun j => localQC (π j))

/-- Global copy-permutation operator `W_g = P_{(g, ..., g)}` on `Q4_8`. -/
def globalW (g : S3) : Matrix Q4_8 Q4_8 ℂ :=
  tensorQ4 (fun _ => localPC g)

/-- Partial transpose on copy 2 of an 8-party 3-copy operator on `Q4_8`. -/
def ptCopy2_8 (M : Matrix Q4_8 Q4_8 ℂ) : Matrix Q4_8 Q4_8 ℂ :=
  Matrix.of fun a b =>
    M (fun j c => if c = 2 then b j 2 else a j c)
      (fun j c => if c = 2 then a j 2 else b j c)

/-- Partial trace over `Rᶜ` of an 8-party operator on `Q4_8`. -/
def partialTraceCompl (R : Finset (Fin 8)) (M : Matrix Q4_8 Q4_8 ℂ) :
    Matrix ({j : Fin 8 // j ∈ R} → Q4Triple) ({j : Fin 8 // j ∈ R} → Q4Triple) ℂ :=
  Matrix.of fun aR bR =>
    ∑ cRc : {j : Fin 8 // j ∉ R} → Q4Triple,
      M (fun j => if h : j ∈ R then aR ⟨j, h⟩ else cRc ⟨j, h⟩)
        (fun j => if h : j ∈ R then bR ⟨j, h⟩ else cRc ⟨j, h⟩)

lemma tensorQ4_mul (A B : Fin 8 → Matrix Q4Triple Q4Triple ℂ) :
    tensorQ4 A * tensorQ4 B = tensorQ4 (fun j => A j * B j) := by
  ext a b
  symm
  simp only [Matrix.mul_apply, tensorQ4, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro c _
  exact Finset.prod_mul_distrib

lemma tensorQ4_conjTranspose (A : Fin 8 → Matrix Q4Triple Q4Triple ℂ) :
    (tensorQ4 A)ᴴ = tensorQ4 (fun j => (A j)ᴴ) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, tensorQ4, Matrix.of_apply, star_prod]

lemma tensorQ4_trace (A : Fin 8 → Matrix Q4Triple Q4Triple ℂ) :
    (tensorQ4 A).trace = ∏ j : Fin 8, (A j).trace := by
  symm
  simp only [Matrix.trace, Matrix.diag, tensorQ4, Matrix.of_apply]
  exact Fintype.prod_sum (fun j a => A j a a)

lemma localPC_mul (p q : S3) : localPC p * localPC q = localPC (p * q) := by
  ext a b
  have h := congrArg (Rat.cast (K := ℂ)) (localP_mul p q a b)
  simp only [matMul4, Rat.cast_sum, Rat.cast_mul] at h
  simpa [Matrix.mul_apply, localPC] using h

lemma localPC_conjTranspose (p : S3) : (localPC p)ᴴ = localPC p⁻¹ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, localPC, Matrix.of_apply]
  rw [localP_transpose p a b]
  simp

lemma localPC_trace (p : S3) : (localPC p).trace = (4 : ℂ) ^ cycleCount p := by
  have h := congrArg (Rat.cast (K := ℂ)) (matTrace4_localP p)
  simp only [matTrace4, Rat.cast_sum, Rat.cast_pow, Rat.cast_ofNat] at h
  simpa [Matrix.trace, Matrix.diag, localPC] using h

lemma localQC_mul (p q : S3) :
    localQC p * localQC q = ∑ r : S3, (wbMulCoeff p q r : ℂ) • localQC r := by
  ext a b
  have h := congrArg (Rat.cast (K := ℂ)) (localQ_mul_eq_wbMulCoeff p q a b)
  simp only [matMul4, Rat.cast_sum, Rat.cast_mul] at h
  simpa [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, localQC] using h

lemma localQC_conjTranspose (p : S3) : (localQC p)ᴴ = localQC p⁻¹ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, localQC, localQ, ptCopy2, Matrix.of_apply]
  have h := localP_transpose p (fun c => if c = 2 then b 2 else a c) (fun c => if c = 2 then a 2 else b c)
  rw [← h]; simp

lemma localQC_trace (p : S3) : (localQC p).trace = (4 : ℂ) ^ cycleCount p := by
  have h := congrArg (Rat.cast (K := ℂ)) (matTrace4_localQ p)
  simp only [matTrace4, Rat.cast_sum, Rat.cast_pow, Rat.cast_ofNat] at h
  simpa [Matrix.trace, Matrix.diag, localQC] using h

lemma localPC_e : localPC s3_e = 1 := by
  ext a b
  simp only [localPC, localP, Matrix.of_apply, Matrix.one_apply, s3_e, Equiv.Perm.coe_one, id_eq]
  have h : (∀ c : Fin 3, a c = b c) ↔ a = b := ⟨funext, fun h c => congrFun h c⟩
  by_cases hab : a = b
  · subst hab; simp
  · have hnot : ¬ (∀ c : Fin 3, a c = b c) := mt h.mp hab
    simp [hab, hnot]

lemma localQC_e : localQC s3_e = 1 := by
  ext a b
  have hq : localQ s3_e a b = if a = b then 1 else 0 := by
    unfold localQ ptCopy2 localP
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; ext c; have hc := h1 c
      simp only [s3_e, Equiv.Perm.coe_one, id_eq] at hc
      by_cases h3 : c = 2 <;> simp_all
    · exfalso; apply h1; intro c; subst h2
      simp only [s3_e, Equiv.Perm.coe_one, id_eq]
      rfl
    · rfl
  simp only [localQC, Matrix.of_apply, Matrix.one_apply, hq]
  split_ifs <;> simp

/-! ### Part 2: Unified Local Artin–Wedderburn Basis `LocalAW4` & Faithfulness -/

/-- Six Artin–Wedderburn basis indices: `0 = E0`, `1 = E1`, `2 = I2`, `3 = Z`, `4 = X`, `5 = Y`. -/
abbrev AWIdx := Fin 6

/-- Four Pauli indices: `0 = I`, `1 = X`, `2 = Y`, `3 = Z`. -/
abbrev PauliIdx := Fin 4

/-- Standard `2 × 2` Pauli matrices over `ℂ`. -/
def pauliMat : PauliIdx → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Unified local Artin–Wedderburn data on `Q4Triple` (`ℂ[S_3]` with `κ = 3`, or `B_{2,1}(4)` with `κ = 15`). -/
structure LocalAW4 where
  basis : S3 → Matrix Q4Triple Q4Triple ℂ
  w0 : S3 → ℚ
  w1 : S3 → ℚ
  wI : S3 → ℚ
  wZ : S3 → ℚ
  wXr : S3 → ℚ
  wYr : S3 → ℚ
  κ : ℕ
  hκ : 0 < κ
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  hd0 : 0 < d0
  hd1 : 0 < d1
  hd2 : 0 < d2
  /-- Linear combination in `basis`. -/
  eval : (S3 → ℂ) → Matrix Q4Triple Q4Triple ℂ := fun f => ∑ p : S3, f p • basis p
  hB_herm : ∀ p, (basis p)ᴴ = basis p⁻¹
  hB_e : basis s3_e = 1
  -- Exact Artin–Wedderburn algebra relations on `Q4Triple`
  hE0_sq : (∑ p, (w0 p : ℂ) • basis p) * (∑ p, (w0 p : ℂ) • basis p) = ∑ p, (w0 p : ℂ) • basis p
  hE1_sq : (∑ p, (w1 p : ℂ) • basis p) * (∑ p, (w1 p : ℂ) • basis p) = ∑ p, (w1 p : ℂ) • basis p
  hI2_sq : (∑ p, (wI p : ℂ) • basis p) * (∑ p, (wI p : ℂ) • basis p) = ∑ p, (wI p : ℂ) • basis p
  hsum : (∑ p, (w0 p : ℂ) • basis p) + (∑ p, (w1 p : ℂ) • basis p) + (∑ p, (wI p : ℂ) • basis p) = 1
  h01 : (∑ p, (w0 p : ℂ) • basis p) * (∑ p, (w1 p : ℂ) • basis p) = 0
  h0I : (∑ p, (w0 p : ℂ) • basis p) * (∑ p, (wI p : ℂ) • basis p) = 0
  h1I : (∑ p, (w1 p : ℂ) • basis p) * (∑ p, (wI p : ℂ) • basis p) = 0
  hIZ : (∑ p, (wI p : ℂ) • basis p) * (∑ p, (wZ p : ℂ) • basis p) = ∑ p, (wZ p : ℂ) • basis p
  hIX : (∑ p, (wI p : ℂ) • basis p) * (∑ p, (wXr p : ℂ) • basis p) = ∑ p, (wXr p : ℂ) • basis p
  hIY : (∑ p, (wI p : ℂ) • basis p) * (∑ p, (wYr p : ℂ) • basis p) = ∑ p, (wYr p : ℂ) • basis p
  hZZ : (∑ p, (wZ p : ℂ) • basis p) * (∑ p, (wZ p : ℂ) • basis p) = ∑ p, (wI p : ℂ) • basis p
  hXX : (∑ p, (wXr p : ℂ) • basis p) * (∑ p, (wXr p : ℂ) • basis p) = (κ : ℂ) • ∑ p, (wI p : ℂ) • basis p
  hYY : (∑ p, (wYr p : ℂ) • basis p) * (∑ p, (wYr p : ℂ) • basis p) = (-(κ : ℂ)) • ∑ p, (wI p : ℂ) • basis p
  hXY : (∑ p, (wXr p : ℂ) • basis p) * (∑ p, (wYr p : ℂ) • basis p) = (κ : ℂ) • ∑ p, (wZ p : ℂ) • basis p
  hinv : ∀ p, w0 p⁻¹ = w0 p ∧ w1 p⁻¹ = w1 p ∧ wI p⁻¹ = wI p ∧ wZ p⁻¹ = wZ p ∧ wXr p⁻¹ = wXr p ∧ wYr p⁻¹ = -wYr p
  htr0 : (∑ p, (w0 p : ℂ) • basis p).trace = (d0 : ℂ)
  htr1 : (∑ p, (w1 p : ℂ) • basis p).trace = (d1 : ℂ)
  htrI : (∑ p, (wI p : ℂ) • basis p).trace = 2 * (d2 : ℂ)
  /-- Inverse coefficients expressing each `basis p` as a rational linear combination of `(w0, w1, wI, wZ, wXr, wYr)`. -/
  invC : S3 → AWIdx → ℚ
  hinv_eq : ∀ p q : S3,
    invC p 0 * w0 q + invC p 1 * w1 q + invC p 2 * wI q +
    invC p 3 * wZ q + invC p 4 * wXr q + invC p 5 * wYr q = if q = p then 1 else 0

namespace LocalAW4

noncomputable def sqrtK (A : LocalAW4) : ℂ := ((Real.sqrt (A.κ : ℝ) : ℝ) : ℂ)

lemma sqrtK_sq (A : LocalAW4) : A.sqrtK * A.sqrtK = (A.κ : ℂ) := by
  unfold sqrtK
  have h : (Real.sqrt (A.κ : ℝ)) * (Real.sqrt (A.κ : ℝ)) = (A.κ : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  exact_mod_cast h

lemma sqrtK_ne_zero (A : LocalAW4) : A.sqrtK ≠ 0 := by
  unfold sqrtK
  have h : 0 < Real.sqrt (A.κ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast A.hκ)
  exact_mod_cast ne_of_gt h

lemma star_sqrtK (A : LocalAW4) : star A.sqrtK = A.sqrtK := by simp [sqrtK]

/-- The 6 normalized Artin–Wedderburn basis matrices `{E0, E1, I2, Z, X, Y}` on `Q4Triple`. -/
noncomputable def awMat (A : LocalAW4) : AWIdx → Matrix Q4Triple Q4Triple ℂ
  | 0 => ∑ p, (A.w0 p : ℂ) • A.basis p
  | 1 => ∑ p, (A.w1 p : ℂ) • A.basis p
  | 2 => ∑ p, (A.wI p : ℂ) • A.basis p
  | 3 => ∑ p, (A.wZ p : ℂ) • A.basis p
  | 4 => A.sqrtK⁻¹ • ∑ p, (A.wXr p : ℂ) • A.basis p
  | 5 => (Complex.I * A.sqrtK⁻¹) • ∑ p, (A.wYr p : ℂ) • A.basis p

/-- Coefficient vector `S3 → ℂ` of each normalized basis matrix `awMat i`. -/
noncomputable def awCoeff (A : LocalAW4) : AWIdx → S3 → ℂ
  | 0, p => (A.w0 p : ℂ)
  | 1, p => (A.w1 p : ℂ)
  | 2, p => (A.wI p : ℂ)
  | 3, p => (A.wZ p : ℂ)
  | 4, p => A.sqrtK⁻¹ * (A.wXr p : ℂ)
  | 5, p => Complex.I * A.sqrtK⁻¹ * (A.wYr p : ℂ)

lemma awMat_eq_sum (A : LocalAW4) (i : AWIdx) :
    A.awMat i = ∑ p : S3, A.awCoeff i p • A.basis p := by
  fin_cases i <;> simp [awMat, awCoeff, Finset.smul_sum, smul_smul]

/-- Hilbert–Schmidt squared norm `Tr(awMat i * awMat i)` of each basis matrix. -/
def hsNorm (A : LocalAW4) : AWIdx → ℂ
  | 0 => (A.d0 : ℂ)
  | 1 => (A.d1 : ℂ)
  | _ => 2 * (A.d2 : ℂ)

lemma hsNorm_ne_zero (A : LocalAW4) (i : AWIdx) : A.hsNorm i ≠ 0 := by
  fin_cases i
  · change (A.d0 : ℂ) ≠ 0; exact_mod_cast ne_of_gt A.hd0
  · change (A.d1 : ℂ) ≠ 0; exact_mod_cast ne_of_gt A.hd1
  all_goals
    change 2 * (A.d2 : ℂ) ≠ 0
    exact mul_ne_zero (by norm_num) (by exact_mod_cast ne_of_gt A.hd2)

lemma awMat_hermitian (A : LocalAW4) (i : AWIdx) : (A.awMat i)ᴴ = A.awMat i := by
  have hsum_herm : ∀ (w : S3 → ℚ) (s : ℂ), (∀ p, w p⁻¹ = w p) → star s = s →
      (s • ∑ p : S3, (w p : ℂ) • A.basis p)ᴴ = s • ∑ p : S3, (w p : ℂ) • A.basis p := by
    intro w s hw hs
    rw [Matrix.conjTranspose_smul, hs, Matrix.conjTranspose_sum]
    congr 1
    rw [← Equiv.sum_comp invPerm]
    apply Finset.sum_congr rfl; intro p _
    rw [Matrix.conjTranspose_smul, A.hB_herm, invPerm, Equiv.coe_fn_mk, hw p]
    simp
  have hsum_skew : ∀ (w : S3 → ℚ) (s : ℂ), (∀ p, w p⁻¹ = -w p) → star s = -s →
      (s • ∑ p : S3, (w p : ℂ) • A.basis p)ᴴ = s • ∑ p : S3, (w p : ℂ) • A.basis p := by
    intro w s hw hs
    rw [Matrix.conjTranspose_smul, hs, Matrix.conjTranspose_sum]
    rw [← Equiv.sum_comp invPerm]
    have hneg : ∑ p : S3, ((w (invPerm p) : ℂ) • A.basis (invPerm p))ᴴ =
        -(∑ p : S3, (w p : ℂ) • A.basis p) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro p _
      rw [Matrix.conjTranspose_smul, A.hB_herm, invPerm, Equiv.coe_fn_mk, hw p]
      simp [neg_smul]
    rw [hneg, neg_smul, smul_neg, neg_neg]
  fin_cases i
  · simpa [awMat] using hsum_herm A.w0 1 (fun p => (A.hinv p).1) (by simp)
  · simpa [awMat] using hsum_herm A.w1 1 (fun p => (A.hinv p).2.1) (by simp)
  · simpa [awMat] using hsum_herm A.wI 1 (fun p => (A.hinv p).2.2.1) (by simp)
  · simpa [awMat] using hsum_herm A.wZ 1 (fun p => (A.hinv p).2.2.2.1) (by simp)
  · exact hsum_herm A.wXr A.sqrtK⁻¹ (fun p => (A.hinv p).2.2.2.2.1) (by simp [star_sqrtK])
  · exact hsum_skew A.wYr (Complex.I * A.sqrtK⁻¹) (fun p => (A.hinv p).2.2.2.2.2) (by
      simp [star_mul', star_sqrtK])

/-- Pauli `*`-homomorphism `α : M_2(ℂ) → End((ℂ^4)^{⊗ 3})` mapped onto `I2`-block. -/
noncomputable def pauliMap (A : LocalAW4) : PauliIdx → Matrix Q4Triple Q4Triple ℂ
  | 0 => A.awMat 2 -- I2
  | 1 => A.awMat 4 -- X
  | 2 => A.awMat 5 -- Y
  | 3 => A.awMat 3 -- Z

lemma pauliMap_mul_table (A : LocalAW4) :
    (A.pauliMap 0 * A.pauliMap 0 = A.pauliMap 0) ∧
    (A.pauliMap 0 * A.pauliMap 1 = A.pauliMap 1) ∧
    (A.pauliMap 0 * A.pauliMap 2 = A.pauliMap 2) ∧
    (A.pauliMap 0 * A.pauliMap 3 = A.pauliMap 3) ∧
    (A.pauliMap 1 * A.pauliMap 0 = A.pauliMap 1) ∧
    (A.pauliMap 2 * A.pauliMap 0 = A.pauliMap 2) ∧
    (A.pauliMap 3 * A.pauliMap 0 = A.pauliMap 3) ∧
    (A.pauliMap 1 * A.pauliMap 1 = A.pauliMap 0) ∧
    (A.pauliMap 2 * A.pauliMap 2 = A.pauliMap 0) ∧
    (A.pauliMap 3 * A.pauliMap 3 = A.pauliMap 0) ∧
    (A.pauliMap 1 * A.pauliMap 2 = Complex.I • A.pauliMap 3) ∧
    (A.pauliMap 2 * A.pauliMap 1 = (-Complex.I) • A.pauliMap 3) ∧
    (A.pauliMap 2 * A.pauliMap 3 = Complex.I • A.pauliMap 1) ∧
    (A.pauliMap 3 * A.pauliMap 2 = (-Complex.I) • A.pauliMap 1) ∧
    (A.pauliMap 3 * A.pauliMap 1 = Complex.I • A.pauliMap 2) ∧
    (A.pauliMap 1 * A.pauliMap 3 = (-Complex.I) • A.pauliMap 2) := by
  have hk := A.sqrtK_sq
  have hkne := A.sqrtK_ne_zero
  have hinv_sq : A.sqrtK⁻¹ * A.sqrtK⁻¹ * (A.κ : ℂ) = 1 := by
    rw [← hk]; field_simp [hkne]
  have hI0 : A.pauliMap 0 * A.pauliMap 0 = A.pauliMap 0 := A.hI2_sq
  have hI1 : A.pauliMap 0 * A.pauliMap 1 = A.pauliMap 1 := by
    simp only [pauliMap, awMat, Matrix.mul_smul, A.hIX]
  have hI2 : A.pauliMap 0 * A.pauliMap 2 = A.pauliMap 2 := by
    simp only [pauliMap, awMat, Matrix.mul_smul, A.hIY]
  have hI3 : A.pauliMap 0 * A.pauliMap 3 = A.pauliMap 3 := A.hIZ
  have hpm_h0 : (A.pauliMap 0)ᴴ = A.pauliMap 0 := A.awMat_hermitian 2
  have hpm_h1 : (A.pauliMap 1)ᴴ = A.pauliMap 1 := A.awMat_hermitian 4
  have hpm_h2 : (A.pauliMap 2)ᴴ = A.pauliMap 2 := A.awMat_hermitian 5
  have hpm_h3 : (A.pauliMap 3)ᴴ = A.pauliMap 3 := A.awMat_hermitian 3
  have h1I : A.pauliMap 1 * A.pauliMap 0 = A.pauliMap 1 := by
    have h := congrArg Matrix.conjTranspose hI1
    rw [Matrix.conjTranspose_mul, hpm_h1, hpm_h0] at h
    exact h
  have h2I : A.pauliMap 2 * A.pauliMap 0 = A.pauliMap 2 := by
    have h := congrArg Matrix.conjTranspose hI2
    rw [Matrix.conjTranspose_mul, hpm_h2, hpm_h0] at h
    exact h
  have h3I : A.pauliMap 3 * A.pauliMap 0 = A.pauliMap 3 := by
    have h := congrArg Matrix.conjTranspose hI3
    rw [Matrix.conjTranspose_mul, hpm_h3, hpm_h0] at h
    exact h
  have h11 : A.pauliMap 1 * A.pauliMap 1 = A.pauliMap 0 := by
    simp only [pauliMap, awMat, Matrix.smul_mul, Matrix.mul_smul, A.hXX, smul_smul]
    rw [← mul_assoc, hinv_sq, one_smul]
  have h22 : A.pauliMap 2 * A.pauliMap 2 = A.pauliMap 0 := by
    simp only [pauliMap, awMat, Matrix.smul_mul, Matrix.mul_smul, A.hYY, smul_smul]
    have hc : Complex.I * A.sqrtK⁻¹ * (Complex.I * A.sqrtK⁻¹ * -(A.κ : ℂ)) = 1 := by
      calc Complex.I * A.sqrtK⁻¹ * (Complex.I * A.sqrtK⁻¹ * -(A.κ : ℂ))
          = -(Complex.I * Complex.I) * (A.sqrtK⁻¹ * A.sqrtK⁻¹ * (A.κ : ℂ)) := by ring
        _ = 1 := by rw [Complex.I_mul_I, hinv_sq]; ring
    rw [hc, one_smul]
  have h33 : A.pauliMap 3 * A.pauliMap 3 = A.pauliMap 0 := A.hZZ
  have h12 : A.pauliMap 1 * A.pauliMap 2 = Complex.I • A.pauliMap 3 := by
    simp only [pauliMap, awMat, Matrix.smul_mul, Matrix.mul_smul, A.hXY, smul_smul]
    have hc : Complex.I * A.sqrtK⁻¹ * (A.sqrtK⁻¹ * (A.κ : ℂ)) = Complex.I := by
      calc Complex.I * A.sqrtK⁻¹ * (A.sqrtK⁻¹ * (A.κ : ℂ))
          = Complex.I * (A.sqrtK⁻¹ * A.sqrtK⁻¹ * (A.κ : ℂ)) := by ring
        _ = Complex.I := by rw [hinv_sq, mul_one]
    rw [hc]
  have h21 : A.pauliMap 2 * A.pauliMap 1 = (-Complex.I) • A.pauliMap 3 := by
    have h := congrArg Matrix.conjTranspose h12
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hpm_h2, hpm_h1, hpm_h3] at h
    simpa using h
  have h23 : A.pauliMap 2 * A.pauliMap 3 = Complex.I • A.pauliMap 1 := by
    calc A.pauliMap 2 * A.pauliMap 3
        = A.pauliMap 2 * ((-Complex.I) • (A.pauliMap 1 * A.pauliMap 2)) := by
          rw [h12, smul_smul]; simp [Complex.I_mul_I]
      _ = (-Complex.I) • ((A.pauliMap 2 * A.pauliMap 1) * A.pauliMap 2) := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (-Complex.I) • (((-Complex.I) • A.pauliMap 3) * A.pauliMap 2) := by rw [h21]
      _ = (-1 : ℂ) • (A.pauliMap 3 * A.pauliMap 2) := by
          rw [Matrix.smul_mul, smul_smul]; simp [Complex.I_mul_I]
      _ = Complex.I • A.pauliMap 1 := by
          -- Compute `1 * 3` directly from `1 * (1 * 2)`!
          have h13 : A.pauliMap 1 * A.pauliMap 3 = (-Complex.I) • A.pauliMap 2 := by
            calc A.pauliMap 1 * A.pauliMap 3
                = A.pauliMap 1 * ((-Complex.I) • (A.pauliMap 1 * A.pauliMap 2)) := by
                  rw [h12, smul_smul]; simp [Complex.I_mul_I]
              _ = (-Complex.I) • ((A.pauliMap 1 * A.pauliMap 1) * A.pauliMap 2) := by
                  rw [Matrix.mul_smul, Matrix.mul_assoc]
              _ = (-Complex.I) • A.pauliMap 2 := by rw [h11, hI2]
          have h32 : A.pauliMap 3 * A.pauliMap 2 = (-Complex.I) • A.pauliMap 1 := by
            calc A.pauliMap 3 * A.pauliMap 2
                = ((-Complex.I) • (A.pauliMap 1 * A.pauliMap 2)) * A.pauliMap 2 := by
                  rw [h12, smul_smul]; simp [Complex.I_mul_I]
              _ = (-Complex.I) • (A.pauliMap 1 * (A.pauliMap 2 * A.pauliMap 2)) := by
                  rw [Matrix.smul_mul, Matrix.mul_assoc]
              _ = (-Complex.I) • A.pauliMap 1 := by rw [h22, h1I]
          rw [h32, smul_smul]; simp
  have h32 : A.pauliMap 3 * A.pauliMap 2 = (-Complex.I) • A.pauliMap 1 := by
    have h := congrArg Matrix.conjTranspose h23
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hpm_h3, hpm_h2, hpm_h1] at h
    simpa using h
  have h13 : A.pauliMap 1 * A.pauliMap 3 = (-Complex.I) • A.pauliMap 2 := by
    calc A.pauliMap 1 * A.pauliMap 3
        = A.pauliMap 1 * ((-Complex.I) • (A.pauliMap 1 * A.pauliMap 2)) := by
          rw [h12, smul_smul]; simp [Complex.I_mul_I]
      _ = (-Complex.I) • ((A.pauliMap 1 * A.pauliMap 1) * A.pauliMap 2) := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (-Complex.I) • A.pauliMap 2 := by rw [h11, hI2]
  have h31 : A.pauliMap 3 * A.pauliMap 1 = Complex.I • A.pauliMap 2 := by
    have h := congrArg Matrix.conjTranspose h13
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hpm_h3, hpm_h1, hpm_h2] at h
    simpa using h
  exact ⟨hI0, hI1, hI2, hI3, h1I, h2I, h3I, h11, h22, h33, h12, h21, h23, h32, h31, h13⟩

/-- Exact Hilbert–Schmidt orthogonality of the 6 Artin–Wedderburn basis matrices `{E0, E1, I2, Z, X, Y}`. -/
lemma awMat_hs_orth (A : LocalAW4) (i j : AWIdx) :
    (A.awMat i * A.awMat j).trace = if i = j then A.hsNorm i else 0 := by
  have hpt := A.pauliMap_mul_table
  have h10 : A.awMat 1 * A.awMat 0 = 0 := by
    have h := congrArg Matrix.conjTranspose A.h01
    change (A.awMat 0 * A.awMat 1)ᴴ = (0 : Matrix Q4Triple Q4Triple ℂ)ᴴ at h
    rw [Matrix.conjTranspose_mul, A.awMat_hermitian 1, A.awMat_hermitian 0, Matrix.conjTranspose_zero] at h
    exact h
  have hI0 : A.awMat 2 * A.awMat 0 = 0 := by
    have h := congrArg Matrix.conjTranspose A.h0I
    change (A.awMat 0 * A.awMat 2)ᴴ = (0 : Matrix Q4Triple Q4Triple ℂ)ᴴ at h
    rw [Matrix.conjTranspose_mul, A.awMat_hermitian 2, A.awMat_hermitian 0, Matrix.conjTranspose_zero] at h
    exact h
  have hI1 : A.awMat 2 * A.awMat 1 = 0 := by
    have h := congrArg Matrix.conjTranspose A.h1I
    change (A.awMat 1 * A.awMat 2)ᴴ = (0 : Matrix Q4Triple Q4Triple ℂ)ᴴ at h
    rw [Matrix.conjTranspose_mul, A.awMat_hermitian 2, A.awMat_hermitian 1, Matrix.conjTranspose_zero] at h
    exact h
  have hpm_herm : ∀ m : PauliIdx, (A.pauliMap m)ᴴ = A.pauliMap m := by
    intro m; fin_cases m
    · exact A.awMat_hermitian 2
    · exact A.awMat_hermitian 4
    · exact A.awMat_hermitian 5
    · exact A.awMat_hermitian 3
  have hkill0 : ∀ m : PauliIdx, A.awMat 0 * A.pauliMap m = 0 ∧ A.pauliMap m * A.awMat 0 = 0 := by
    intro m
    have hL : A.awMat 0 * A.pauliMap m = 0 := by
      have hm : A.pauliMap 0 * A.pauliMap m = A.pauliMap m := by
        fin_cases m
        · exact hpt.1
        · exact hpt.2.1
        · exact hpt.2.2.1
        · exact hpt.2.2.2.1
      rw [← hm, ← Matrix.mul_assoc]; change (A.awMat 0 * A.awMat 2) * _ = 0
      unfold awMat; rw [A.h0I, Matrix.zero_mul]
    have hR : A.pauliMap m * A.awMat 0 = 0 := by
      have h := congrArg Matrix.conjTranspose hL
      rw [Matrix.conjTranspose_mul, hpm_herm m, A.awMat_hermitian 0, Matrix.conjTranspose_zero] at h
      exact h
    exact ⟨hL, hR⟩
  have hkill1 : ∀ m : PauliIdx, A.awMat 1 * A.pauliMap m = 0 ∧ A.pauliMap m * A.awMat 1 = 0 := by
    intro m
    have hL : A.awMat 1 * A.pauliMap m = 0 := by
      have hm : A.pauliMap 0 * A.pauliMap m = A.pauliMap m := by
        fin_cases m
        · exact hpt.1
        · exact hpt.2.1
        · exact hpt.2.2.1
        · exact hpt.2.2.2.1
      rw [← hm, ← Matrix.mul_assoc]; change (A.awMat 1 * A.awMat 2) * _ = 0
      unfold awMat; rw [A.h1I, Matrix.zero_mul]
    have hR : A.pauliMap m * A.awMat 1 = 0 := by
      have h := congrArg Matrix.conjTranspose hL
      rw [Matrix.conjTranspose_mul, hpm_herm m, A.awMat_hermitian 1, Matrix.conjTranspose_zero] at h
      exact h
    exact ⟨hL, hR⟩
  have htrZ : (A.pauliMap 3).trace = 0 := by
    have h1 : (A.pauliMap 1 * A.pauliMap 2).trace = (A.pauliMap 2 * A.pauliMap 1).trace :=
      Matrix.trace_mul_comm _ _
    rw [hpt.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2.1, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (2 * Complex.I) * (A.pauliMap 3).trace = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
  have htrX : (A.pauliMap 1).trace = 0 := by
    have h1 : (A.pauliMap 2 * A.pauliMap 3).trace = (A.pauliMap 3 * A.pauliMap 2).trace :=
      Matrix.trace_mul_comm _ _
    rw [hpt.2.2.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (2 * Complex.I) * (A.pauliMap 1).trace = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
  have htrY : (A.pauliMap 2).trace = 0 := by
    have h1 : (A.pauliMap 3 * A.pauliMap 1).trace = (A.pauliMap 1 * A.pauliMap 3).trace :=
      Matrix.trace_mul_comm _ _
    rw [hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (2 * Complex.I) * (A.pauliMap 2).trace = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
  have hpm_orth : ∀ m n : PauliIdx,
      (A.pauliMap m * A.pauliMap n).trace = if m = n then 2 * (A.d2 : ℂ) else 0 := by
    intro m n
    match m, n with
    | 0, 0 => rw [hpt.1]; simpa [pauliMap, awMat] using A.htrI
    | 0, 1 => rw [hpt.2.1]; simpa using htrX
    | 0, 2 => rw [hpt.2.2.1]; simpa using htrY
    | 0, 3 => rw [hpt.2.2.2.1]; simpa using htrZ
    | 1, 0 => rw [hpt.2.2.2.2.1]; simpa using htrX
    | 1, 1 => rw [hpt.2.2.2.2.2.2.2.1]; simpa [pauliMap, awMat] using A.htrI
    | 1, 2 => rw [hpt.2.2.2.2.2.2.2.2.2.2.1, Matrix.trace_smul, smul_eq_mul, htrZ, mul_zero]; rfl
    | 1, 3 => rw [hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, Matrix.trace_smul, smul_eq_mul, htrY, mul_zero]; rfl
    | 2, 0 => rw [hpt.2.2.2.2.2.1]; simpa using htrY
    | 2, 1 => rw [hpt.2.2.2.2.2.2.2.2.2.2.2.1, Matrix.trace_smul, smul_eq_mul, htrZ, mul_zero]; rfl
    | 2, 2 => rw [hpt.2.2.2.2.2.2.2.2.1]; simpa [pauliMap, awMat] using A.htrI
    | 2, 3 => rw [hpt.2.2.2.2.2.2.2.2.2.2.2.2.1, Matrix.trace_smul, smul_eq_mul, htrX, mul_zero]; rfl
    | 3, 0 => rw [hpt.2.2.2.2.2.2.1]; simpa using htrZ
    | 3, 1 => rw [hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Matrix.trace_smul, smul_eq_mul, htrY, mul_zero]; rfl
    | 3, 2 => rw [hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Matrix.trace_smul, smul_eq_mul, htrX, mul_zero]; rfl
    | 3, 3 => rw [hpt.2.2.2.2.2.2.2.2.2.1]; simpa [pauliMap, awMat] using A.htrI
  have hE0_sq' : A.awMat 0 * A.awMat 0 = A.awMat 0 := A.hE0_sq
  have hE1_sq' : A.awMat 1 * A.awMat 1 = A.awMat 1 := A.hE1_sq
  have h01' : A.awMat 0 * A.awMat 1 = 0 := A.h01
  match i, j with
  | 0, 0 => simp only [↓reduceIte, hsNorm]; rw [hE0_sq']; exact A.htr0
  | 0, 1 => simp only [Fin.reduceEq, ↓reduceIte]; rw [h01', Matrix.trace_zero]
  | 0, 2 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill0 0).1
  | 0, 3 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill0 3).1
  | 0, 4 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill0 1).1
  | 0, 5 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill0 2).1
  | 1, 0 => simp only [Fin.reduceEq, ↓reduceIte]; rw [h10, Matrix.trace_zero]
  | 1, 1 => simp only [↓reduceIte, hsNorm]; rw [hE1_sq']; exact A.htr1
  | 1, 2 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill1 0).1
  | 1, 3 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill1 3).1
  | 1, 4 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill1 1).1
  | 1, 5 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill1 2).1
  | 2, 0 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill0 0).2
  | 2, 1 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill1 0).2
  | 2, 2 => simpa [pauliMap, hsNorm] using hpm_orth 0 0
  | 2, 3 => simpa [pauliMap] using hpm_orth 0 3
  | 2, 4 => simpa [pauliMap] using hpm_orth 0 1
  | 2, 5 => simpa [pauliMap] using hpm_orth 0 2
  | 3, 0 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill0 3).2
  | 3, 1 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill1 3).2
  | 3, 2 => simpa [pauliMap] using hpm_orth 3 0
  | 3, 3 => simpa [pauliMap, hsNorm] using hpm_orth 3 3
  | 3, 4 => simpa [pauliMap] using hpm_orth 3 1
  | 3, 5 => simpa [pauliMap] using hpm_orth 3 2
  | 4, 0 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill0 1).2
  | 4, 1 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill1 1).2
  | 4, 2 => simpa [pauliMap] using hpm_orth 1 0
  | 4, 3 => simpa [pauliMap] using hpm_orth 1 3
  | 4, 4 => simpa [pauliMap, hsNorm] using hpm_orth 1 1
  | 4, 5 => simpa [pauliMap] using hpm_orth 1 2
  | 5, 0 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill0 2).2
  | 5, 1 => simp only [Fin.reduceEq, ↓reduceIte]; simpa only [pauliMap, Matrix.trace_zero] using congrArg Matrix.trace (hkill1 2).2
  | 5, 2 => simpa [pauliMap] using hpm_orth 2 0
  | 5, 3 => simpa [pauliMap] using hpm_orth 2 3
  | 5, 4 => simpa [pauliMap] using hpm_orth 2 1
  | 5, 5 => simpa [pauliMap, hsNorm] using hpm_orth 2 2

/-- Normalized inverse coefficients expressing `basis p` in the `awMat` basis. -/
noncomputable def basisToAW (A : LocalAW4) (p : S3) : AWIdx → ℂ
  | 0 => (A.invC p 0 : ℂ)
  | 1 => (A.invC p 1 : ℂ)
  | 2 => (A.invC p 2 : ℂ)
  | 3 => (A.invC p 3 : ℂ)
  | 4 => (A.invC p 4 : ℂ) * A.sqrtK
  | 5 => (A.invC p 5 : ℂ) * (-Complex.I * A.sqrtK)

lemma basis_eq_sum_awMat (A : LocalAW4) (p : S3) :
    A.basis p = ∑ i : AWIdx, A.basisToAW p i • A.awMat i := by
  have hkne := A.sqrtK_ne_zero
  rw [Fin.sum_univ_six]
  simp only [basisToAW, awMat, smul_smul]
  have hc4 : (A.invC p 4 : ℂ) * A.sqrtK * A.sqrtK⁻¹ = (A.invC p 4 : ℂ) := by
    rw [mul_assoc, mul_inv_cancel₀ hkne, mul_one]
  have hc5 : (A.invC p 5 : ℂ) * (-Complex.I * A.sqrtK) * (Complex.I * A.sqrtK⁻¹) = (A.invC p 5 : ℂ) := by
    calc (A.invC p 5 : ℂ) * (-Complex.I * A.sqrtK) * (Complex.I * A.sqrtK⁻¹)
        = (A.invC p 5 : ℂ) * (-(Complex.I * Complex.I)) * (A.sqrtK * A.sqrtK⁻¹) := by ring
      _ = (A.invC p 5 : ℂ) := by rw [Complex.I_mul_I, mul_inv_cancel₀ hkne]; ring
  rw [hc4, hc5]
  simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
  have hcomb : ∀ q : S3,
      ((A.invC p 0 : ℂ) * (A.w0 q : ℂ)) • A.basis q +
      ((A.invC p 1 : ℂ) * (A.w1 q : ℂ)) • A.basis q +
      ((A.invC p 2 : ℂ) * (A.wI q : ℂ)) • A.basis q +
      ((A.invC p 3 : ℂ) * (A.wZ q : ℂ)) • A.basis q +
      ((A.invC p 4 : ℂ) * (A.wXr q : ℂ)) • A.basis q +
      ((A.invC p 5 : ℂ) * (A.wYr q : ℂ)) • A.basis q =
      (if q = p then (1 : ℂ) else 0) • A.basis q := by
    intro q
    simp_rw [← add_smul]
    congr 1
    have hq := congrArg (Rat.cast (K := ℂ)) (A.hinv_eq p q)
    push_cast at hq
    split_ifs at hq ⊢ <;> simpa using hq
  simp_rw [hcomb]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [hqp]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- 8-party HS-orthogonality of the `6^8` tensor basis `⊗_j awMat (α j)`. -/
lemma tensor_awMat_hs_orth (A : LocalAW4) (α β : Fin 8 → AWIdx) :
    (tensorQ4 (fun j => A.awMat (α j)) * tensorQ4 (fun j => A.awMat (β j))).trace =
      if α = β then ∏ j : Fin 8, A.hsNorm (α j) else 0 := by
  rw [tensorQ4_mul, tensorQ4_trace]
  simp_rw [A.awMat_hs_orth]
  by_cases h : α = β
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : Fin 8, α j ≠ β j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- **Faithfulness of the 8-party representation `X ↦ ∑ π, X π • ⊗_j basis (π j)`** (applies to
both `Φ : ℂ[S_3]^{⊗ 8} → End((ℂ^4)^{⊗ 24})` and `Ψ : B_{2,1}(4)^{⊗ 8} → End((ℂ^4)^{⊗ 24})`). -/
theorem global_rep_injective (A : LocalAW4) :
    Function.Injective (fun X : (Fin 8 → S3) → ℂ =>
      ∑ π : Fin 8 → S3, X π • tensorQ4 (fun j => A.basis (π j))) := by
  -- First show `awMat` tensor products are linearly independent by HS orthogonality
  have haw_inj : Function.Injective (fun c : (Fin 8 → AWIdx) → ℂ =>
      ∑ α : Fin 8 → AWIdx, c α • tensorQ4 (fun j => A.awMat (α j))) := by
    intro c₁ c₂ h
    funext α
    have htr := congrArg (fun M => (tensorQ4 (fun j => A.awMat (α j)) * M).trace) h
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, A.tensor_awMat_hs_orth] at htr
    rw [Finset.sum_eq_single α, Finset.sum_eq_single α] at htr
    · simp only [↓reduceIte] at htr
      have hne : (∏ j : Fin 8, A.hsNorm (α j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => A.hsNorm_ne_zero (α j))
      exact mul_right_cancel₀ hne (by simpa [mul_comm] using htr)
    · intro β _ hβα; simp [Ne.symm hβα]
    · intro hm; exact absurd (Finset.mem_univ α) hm
    · intro β _ hβα; simp [Ne.symm hβα]
    · intro hm; exact absurd (Finset.mem_univ α) hm
  -- Next show the 6x6 matrix `basisToAW` is invertible (its inverse is `awCoeff`)!
  have hinv_mat : ∀ (p q : S3), ∑ i : AWIdx, A.basisToAW p i * A.awCoeff i q = if q = p then 1 else 0 := by
    intro p q
    rw [Fin.sum_univ_six]
    simp only [basisToAW, awCoeff]
    have hkne := A.sqrtK_ne_zero
    have hc4 : (A.invC p 4 : ℂ) * A.sqrtK * (A.sqrtK⁻¹ * (A.wXr q : ℂ)) = (A.invC p 4 : ℂ) * (A.wXr q : ℂ) := by
      calc (A.invC p 4 : ℂ) * A.sqrtK * (A.sqrtK⁻¹ * (A.wXr q : ℂ))
          = (A.invC p 4 : ℂ) * (A.sqrtK * A.sqrtK⁻¹) * (A.wXr q : ℂ) := by ring
        _ = (A.invC p 4 : ℂ) * (A.wXr q : ℂ) := by rw [mul_inv_cancel₀ hkne, mul_one]
    have hc5 : (A.invC p 5 : ℂ) * (-Complex.I * A.sqrtK) * (Complex.I * A.sqrtK⁻¹ * (A.wYr q : ℂ)) =
        (A.invC p 5 : ℂ) * (A.wYr q : ℂ) := by
      calc (A.invC p 5 : ℂ) * (-Complex.I * A.sqrtK) * (Complex.I * A.sqrtK⁻¹ * (A.wYr q : ℂ))
          = (A.invC p 5 : ℂ) * (-(Complex.I * Complex.I)) * (A.sqrtK * A.sqrtK⁻¹) * (A.wYr q : ℂ) := by ring
        _ = (A.invC p 5 : ℂ) * (A.wYr q : ℂ) := by rw [Complex.I_mul_I, mul_inv_cancel₀ hkne]; ring
    rw [hc4, hc5]
    have hq := congrArg (Rat.cast (K := ℂ)) (A.hinv_eq p q)
    push_cast at hq
    split_ifs at hq ⊢ <;> simpa using hq
  -- Express `∑ π, X π • tensorQ4 (basis ∘ π)` in the `awMat` tensor basis
  have hexpand : ∀ X : (Fin 8 → S3) → ℂ,
      ∑ π : Fin 8 → S3, X π • tensorQ4 (fun j => A.basis (π j)) =
      ∑ α : Fin 8 → AWIdx, (∑ π : Fin 8 → S3, X π * ∏ j : Fin 8, A.basisToAW (π j) (α j)) •
        tensorQ4 (fun j => A.awMat (α j)) := by
    intro X
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, tensorQ4, Matrix.of_apply, smul_eq_mul]
    have hterm : ∀ π : Fin 8 → S3,
        ∏ j : Fin 8, A.basis (π j) (a j) (b j) =
        ∑ α : Fin 8 → AWIdx, (∏ j : Fin 8, A.basisToAW (π j) (α j)) *
          ∏ j : Fin 8, A.awMat (α j) (a j) (b j) := by
      intro π
      have h1 : ∀ j : Fin 8, A.basis (π j) (a j) (b j) =
          ∑ i : AWIdx, A.basisToAW (π j) i * A.awMat i (a j) (b j) := by
        intro j
        have := congrFun (congrFun (A.basis_eq_sum_awMat (π j)) (a j)) (b j)
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
      simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro π _; ring
  intro X₁ X₂ h
  change ∑ π : Fin 8 → S3, X₁ π • tensorQ4 (fun j => A.basis (π j)) =
      ∑ π : Fin 8 → S3, X₂ π • tensorQ4 (fun j => A.basis (π j)) at h
  rw [hexpand X₁, hexpand X₂] at h
  have hc := haw_inj h
  funext π₀
  -- Multiply by `∏ j, awCoeff (α j) (π₀ j)` and sum over `α`
  have hsum := congrArg (fun c : (Fin 8 → AWIdx) → ℂ =>
    ∑ α : Fin 8 → AWIdx, c α * ∏ j : Fin 8, A.awCoeff (α j) (π₀ j)) hc
  have hcollapse : ∀ X : (Fin 8 → S3) → ℂ,
      ∑ α : Fin 8 → AWIdx,
        (∑ π : Fin 8 → S3, X π * ∏ j : Fin 8, A.basisToAW (π j) (α j)) *
          ∏ j : Fin 8, A.awCoeff (α j) (π₀ j) = X π₀ := by
    intro X
    have hprod_col : ∀ π : Fin 8 → S3,
        ∑ α : Fin 8 → AWIdx, (∏ j : Fin 8, A.basisToAW (π j) (α j)) * (∏ j : Fin 8, A.awCoeff (α j) (π₀ j)) =
        ∏ j : Fin 8, (if π₀ j = π j then (1 : ℂ) else 0) := by
      intro π
      trans (∏ j : Fin 8, ∑ i : AWIdx, A.basisToAW (π j) i * A.awCoeff i (π₀ j))
      · rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro α _; exact Finset.prod_mul_distrib.symm
      · apply Finset.prod_congr rfl; intro j _; exact hinv_mat (π j) (π₀ j)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single π₀]
    · simp_rw [mul_assoc, ← Finset.mul_sum, hprod_col]
      simp
    · intro π _ hπ
      simp_rw [mul_assoc, ← Finset.mul_sum, hprod_col]
      have hex : ∃ j : Fin 8, π₀ j ≠ π j := by
        by_contra hall; push Not at hall; exact hπ (funext fun j => (hall j).symm)
      rcases hex with ⟨j, hj⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ π₀) hm
  rw [hcollapse X₁, hcollapse X₂] at hsum
  exact hsum

/-- Unique operator `σ_A` in `span {⊗_j basis (π j)}` representing a linear functional `L : (Fin 8 → S3) → ℂ`,
constructed explicitly via the HS-orthogonal Artin–Wedderburn tensor basis. -/
noncomputable def repOp (A : LocalAW4) (L : (Fin 8 → S3) → ℂ) : Matrix Q4_8 Q4_8 ℂ :=
  ∑ α : Fin 8 → AWIdx,
    ((∑ π : Fin 8 → S3, (∏ j : Fin 8, A.awCoeff (α j) (π j)) * L π) /
      ∏ j : Fin 8, A.hsNorm (α j)) • tensorQ4 (fun j => A.awMat (α j))

lemma repOp_mem_range (A : LocalAW4) (L : (Fin 8 → S3) → ℂ) :
    ∃ X : (Fin 8 → S3) → ℂ,
      A.repOp L = ∑ π : Fin 8 → S3, X π • tensorQ4 (fun j => A.basis (π j)) := by
  refine ⟨fun π => ∑ α : Fin 8 → AWIdx,
    ((∑ π' : Fin 8 → S3, (∏ j : Fin 8, A.awCoeff (α j) (π' j)) * L π') /
      ∏ j : Fin 8, A.hsNorm (α j)) * ∏ j : Fin 8, A.awCoeff (α j) (π j), ?_⟩
  ext a b
  simp only [repOp, Matrix.sum_apply, Matrix.smul_apply, tensorQ4, Matrix.of_apply, smul_eq_mul]
  have hterm : ∀ α : Fin 8 → AWIdx,
      ∏ j : Fin 8, A.awMat (α j) (a j) (b j) =
      ∑ π : Fin 8 → S3, (∏ j : Fin 8, A.awCoeff (α j) (π j)) *
        ∏ j : Fin 8, A.basis (π j) (a j) (b j) := by
    intro α
    have h1 : ∀ j : Fin 8, A.awMat (α j) (a j) (b j) =
        ∑ p : S3, A.awCoeff (α j) p * A.basis p (a j) (b j) := by
      intro j
      have := congrFun (congrFun (A.awMat_eq_sum (α j)) (a j)) (b j)
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
    simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro π _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro α _; ring

/-- Exact trace representation property: `Tr((⊗_j basis (π j)) * repOp L) = L π` for all `π`. -/
theorem trace_basis_repOp (A : LocalAW4) (L : (Fin 8 → S3) → ℂ) (π : Fin 8 → S3) :
    (tensorQ4 (fun j => A.basis (π j)) * A.repOp L).trace = L π := by
  -- First check on `awMat` tensor basis
  have haw : ∀ α : Fin 8 → AWIdx,
      (tensorQ4 (fun j => A.awMat (α j)) * A.repOp L).trace =
        ∑ π' : Fin 8 → S3, (∏ j : Fin 8, A.awCoeff (α j) (π' j)) * L π' := by
    intro α
    unfold repOp
    rw [Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_eq_single α]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, A.tensor_awMat_hs_orth, if_pos rfl]
      have hne : (∏ j : Fin 8, A.hsNorm (α j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => A.hsNorm_ne_zero (α j))
      exact div_mul_cancel₀ _ hne
    · intro β _ hβα
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, A.tensor_awMat_hs_orth, if_neg (Ne.symm hβα), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ α) hm
  -- Expand `tensorQ4 (basis ∘ π)` in `awMat` basis
  have hten : tensorQ4 (fun j => A.basis (π j)) =
      ∑ α : Fin 8 → AWIdx, (∏ j : Fin 8, A.basisToAW (π j) (α j)) • tensorQ4 (fun j => A.awMat (α j)) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, tensorQ4, Matrix.of_apply, smul_eq_mul]
    have h1 : ∀ j : Fin 8, A.basis (π j) (a j) (b j) =
        ∑ i : AWIdx, A.basisToAW (π j) i * A.awMat i (a j) (b j) := by
      intro j
      have := congrFun (congrFun (A.basis_eq_sum_awMat (π j)) (a j)) (b j)
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
    simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [hten, Matrix.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, haw]
  -- Collapse using `∑ i, basisToAW p i * awCoeff i q = δ_{p, q}`
  have hinv_mat : ∀ (p q : S3), ∑ i : AWIdx, A.basisToAW p i * A.awCoeff i q = if q = p then 1 else 0 := by
    intro p q
    rw [Fin.sum_univ_six]; simp only [basisToAW, awCoeff]
    have hkne := A.sqrtK_ne_zero
    have hc4 : (A.invC p 4 : ℂ) * A.sqrtK * (A.sqrtK⁻¹ * (A.wXr q : ℂ)) = (A.invC p 4 : ℂ) * (A.wXr q : ℂ) := by
      calc (A.invC p 4 : ℂ) * A.sqrtK * (A.sqrtK⁻¹ * (A.wXr q : ℂ))
          = (A.invC p 4 : ℂ) * (A.sqrtK * A.sqrtK⁻¹) * (A.wXr q : ℂ) := by ring
        _ = (A.invC p 4 : ℂ) * (A.wXr q : ℂ) := by rw [mul_inv_cancel₀ hkne, mul_one]
    have hc5 : (A.invC p 5 : ℂ) * (-Complex.I * A.sqrtK) * (Complex.I * A.sqrtK⁻¹ * (A.wYr q : ℂ)) =
        (A.invC p 5 : ℂ) * (A.wYr q : ℂ) := by
      calc (A.invC p 5 : ℂ) * (-Complex.I * A.sqrtK) * (Complex.I * A.sqrtK⁻¹ * (A.wYr q : ℂ))
          = (A.invC p 5 : ℂ) * (-(Complex.I * Complex.I)) * (A.sqrtK * A.sqrtK⁻¹) * (A.wYr q : ℂ) := by ring
        _ = (A.invC p 5 : ℂ) * (A.wYr q : ℂ) := by rw [Complex.I_mul_I, mul_inv_cancel₀ hkne]; ring
    rw [hc4, hc5]
    have hq := congrArg (Rat.cast (K := ℂ)) (A.hinv_eq p q)
    push_cast at hq; split_ifs at hq ⊢ <;> simpa using hq
  have hprod_col : ∀ π' : Fin 8 → S3,
      ∑ α : Fin 8 → AWIdx, (∏ j : Fin 8, A.basisToAW (π j) (α j)) * (∏ j : Fin 8, A.awCoeff (α j) (π' j)) =
      ∏ j : Fin 8, (if π' j = π j then (1 : ℂ) else 0) := by
    intro π'
    trans (∏ j : Fin 8, ∑ i : AWIdx, A.basisToAW (π j) i * A.awCoeff i (π' j))
    · rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl; intro α _; exact Finset.prod_mul_distrib.symm
    · apply Finset.prod_congr rfl; intro j _; exact hinv_mat (π j) (π' j)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single π]
  · simp_rw [← mul_assoc, ← Finset.sum_mul, hprod_col]
    simp
  · intro π' _ hπ'
    simp_rw [← mul_assoc, ← Finset.sum_mul, hprod_col]
    have hex : ∃ j : Fin 8, π' j ≠ π j := by
      by_contra hall; push Not at hall; exact hπ' (funext hall)
    rcases hex with ⟨j, hj⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ π) hm

/-- Uniqueness of `repOp L` in the range of the 8-party representation (HS non-degeneracy). -/
theorem repOp_unique (A : LocalAW4) (L : (Fin 8 → S3) → ℂ)
    (M : Matrix Q4_8 Q4_8 ℂ)
    (hmem : ∃ X : (Fin 8 → S3) → ℂ, M = ∑ π : Fin 8 → S3, X π • tensorQ4 (fun j => A.basis (π j)))
    (htr : ∀ π : Fin 8 → S3, (tensorQ4 (fun j => A.basis (π j)) * M).trace = L π) :
    M = A.repOp L := by
  obtain ⟨X, rfl⟩ := hmem
  -- Express `M` in `awMat` basis and compare traces against each `tensorQ4 (awMat ∘ α)`
  have hM_aw : ∀ α : Fin 8 → AWIdx,
      (tensorQ4 (fun j => A.awMat (α j)) *
        ∑ π : Fin 8 → S3, X π • tensorQ4 (fun j => A.basis (π j))).trace =
      (tensorQ4 (fun j => A.awMat (α j)) * A.repOp L).trace := by
    intro α
    have hten : tensorQ4 (fun j => A.awMat (α j)) =
        ∑ π : Fin 8 → S3, (∏ j : Fin 8, A.awCoeff (α j) (π j)) • tensorQ4 (fun j => A.basis (π j)) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, tensorQ4, Matrix.of_apply, smul_eq_mul]
      have h1 : ∀ j : Fin 8, A.awMat (α j) (a j) (b j) =
          ∑ p : S3, A.awCoeff (α j) p * A.basis p (a j) (b j) := by
        intro j
        have := congrFun (congrFun (A.awMat_eq_sum (α j)) (a j)) (b j)
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
      simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
    rw [hten, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro π _
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
        htr π, A.trace_basis_repOp L π]
  -- Expand `M` in `awMat` basis and use HS orthogonality
  have hexpand : ∑ π : Fin 8 → S3, X π • tensorQ4 (fun j => A.basis (π j)) =
      ∑ α : Fin 8 → AWIdx, (∑ π : Fin 8 → S3, X π * ∏ j : Fin 8, A.basisToAW (π j) (α j)) •
        tensorQ4 (fun j => A.awMat (α j)) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, tensorQ4, Matrix.of_apply, smul_eq_mul]
    have hterm : ∀ π : Fin 8 → S3,
        ∏ j : Fin 8, A.basis (π j) (a j) (b j) =
        ∑ α : Fin 8 → AWIdx, (∏ j : Fin 8, A.basisToAW (π j) (α j)) *
          ∏ j : Fin 8, A.awMat (α j) (a j) (b j) := by
      intro π
      have h1 : ∀ j : Fin 8, A.basis (π j) (a j) (b j) =
          ∑ i : AWIdx, A.basisToAW (π j) i * A.awMat i (a j) (b j) := by
        intro j
        have := congrFun (congrFun (A.basis_eq_sum_awMat (π j)) (a j)) (b j)
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
      simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
    simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro π _; ring
  rw [hexpand]; unfold repOp
  apply Finset.sum_congr rfl; intro α _
  apply congrArg (· • tensorQ4 (fun j => A.awMat (α j)))
  have hα := hM_aw α
  rw [hexpand] at hα
  unfold repOp at hα
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, A.tensor_awMat_hs_orth] at hα
  rw [Finset.sum_eq_single α, Finset.sum_eq_single α] at hα
  · simp only [↓reduceIte] at hα
    have hne : (∏ j : Fin 8, A.hsNorm (α j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => A.hsNorm_ne_zero (α j))
    exact mul_right_cancel₀ hne (by simpa [mul_comm] using hα)
  · intro β _ hβα; simp [Ne.symm hβα]
  · intro hm; exact absurd (Finset.mem_univ α) hm
  · intro β _ hβα; simp [Ne.symm hβα]
  · intro hm; exact absurd (Finset.mem_univ α) hm

/-! ### Part 3: Global Artin–Wedderburn Reduction to the 45 Riesz Matrices `M_{k_0, k_1, k_2}` -/

/-- `k`-qubit Pauli tensor product `⊗_j pauliMat (P j)` on `(Fin k → Fin 2)`. -/
def tensorPauli {k : ℕ} (P : Fin k → PauliIdx) : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ :=
  Matrix.of fun a b => ∏ j : Fin k, pauliMat (P j) (a j) (b j)

/-- Exact Riesz matrix `M_{k_0, k_1, k_2}` (Eq. (23)) of order `2^{k_2} × 2^{k_2}` for a
linear functional `L : (Fin 8 → S3) → ℂ` and `k_0 + k_1 + k_2 = 8`. -/
noncomputable def rieszMatrix (A : LocalAW4) (L : (Fin 8 → S3) → ℂ)
    (k0 k1 k2 : ℕ) (hsum : k0 + k1 + k2 = 8) :
    Matrix (Fin k2 → Fin 2) (Fin k2 → Fin 2) ℂ :=
  (2 : ℂ)⁻¹ ^ k2 • ∑ P : Fin k2 → PauliIdx,
    (∑ π : Fin 8 → S3,
      (∏ j : Fin 8,
        if _ : j.val < k0 then A.awCoeff 0 (π j)
        else if _ : j.val < k0 + k1 then A.awCoeff 1 (π j)
        else
          let idx : PauliIdx := P ⟨j.val - k0 - k1, by omega⟩
          match idx with
          | 0 => A.awCoeff 2 (π j)
          | 1 => A.awCoeff 4 (π j)
          | 2 => A.awCoeff 5 (π j)
          | 3 => A.awCoeff 3 (π j)) * L π) • tensorPauli P

/-- Map `M_2(ℂ)` into `End(Q4Triple)` via the Pauli `*`-homomorphism `α`. -/
noncomputable def liftM2 (A : LocalAW4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix Q4Triple Q4Triple ℂ :=
  (2 : ℂ)⁻¹ • ∑ p : PauliIdx, (pauliMat p * M).trace • A.pauliMap p

lemma pauliMat_hs_orth (p q : PauliIdx) :
    (pauliMat p * pauliMat q).trace = if p = q then 2 else 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] <;>
    norm_num

lemma pauliMat_expand (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = (2 : ℂ)⁻¹ • ∑ p : PauliIdx, (pauliMat p * M).trace • pauliMat p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma liftM2_pauli (A : LocalAW4) (p : PauliIdx) : A.liftM2 (pauliMat p) = A.pauliMap p := by
  unfold liftM2
  rw [Finset.sum_eq_single p]
  · rw [pauliMat_hs_orth, if_pos rfl, smul_smul]; norm_num
  · intro q _ hqp; rw [pauliMat_hs_orth, if_neg hqp, zero_smul]
  · intro h; exact absurd (Finset.mem_univ p) h

lemma liftM2_mul (A : LocalAW4) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    A.liftM2 (M * N) = A.liftM2 M * A.liftM2 N := by
  have hmul_p : ∀ p q : PauliIdx, A.liftM2 (pauliMat p * pauliMat q) = A.pauliMap p * A.pauliMap q := by
    have hpt := A.pauliMap_mul_table
    intro p q
    have hlin : ∀ (c : ℂ) (r : PauliIdx), A.liftM2 (c • pauliMat r) = c • A.pauliMap r := by
      intro c r
      unfold liftM2
      simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_comm (2 : ℂ)⁻¹ c]
      exact congrArg (c • ·) (A.liftM2_pauli r)
    have hpm : ∀ p q : PauliIdx,
        (pauliMat p * pauliMat q = pauliMat 0 ∧ A.pauliMap p * A.pauliMap q = A.pauliMap 0) ∨
        (pauliMat p * pauliMat q = pauliMat 1 ∧ A.pauliMap p * A.pauliMap q = A.pauliMap 1) ∨
        (pauliMat p * pauliMat q = pauliMat 2 ∧ A.pauliMap p * A.pauliMap q = A.pauliMap 2) ∨
        (pauliMat p * pauliMat q = pauliMat 3 ∧ A.pauliMap p * A.pauliMap q = A.pauliMap 3) ∨
        (pauliMat p * pauliMat q = Complex.I • pauliMat 1 ∧ A.pauliMap p * A.pauliMap q = Complex.I • A.pauliMap 1) ∨
        (pauliMat p * pauliMat q = Complex.I • pauliMat 2 ∧ A.pauliMap p * A.pauliMap q = Complex.I • A.pauliMap 2) ∨
        (pauliMat p * pauliMat q = Complex.I • pauliMat 3 ∧ A.pauliMap p * A.pauliMap q = Complex.I • A.pauliMap 3) ∨
        (pauliMat p * pauliMat q = (-Complex.I) • pauliMat 1 ∧ A.pauliMap p * A.pauliMap q = (-Complex.I) • A.pauliMap 1) ∨
        (pauliMat p * pauliMat q = (-Complex.I) • pauliMat 2 ∧ A.pauliMap p * A.pauliMap q = (-Complex.I) • A.pauliMap 2) ∨
        (pauliMat p * pauliMat q = (-Complex.I) • pauliMat 3 ∧ A.pauliMap p * A.pauliMap q = (-Complex.I) • A.pauliMap 3) := by
      intro p q
      have hmat : ∀ (a b c : PauliIdx), (∀ i j, (pauliMat a * pauliMat b) i j = pauliMat c i j) →
          pauliMat a * pauliMat b = pauliMat c := fun _ _ _ h => Matrix.ext h
      fin_cases p <;> fin_cases q
      · exact Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.1⟩
      · exact Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.1⟩
      · exact Or.inr <| Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.1⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.1⟩
      · exact Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.1⟩
      · exact Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.2.2.1⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.2.2.2.2.2.1⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · exact Or.inr <| Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.1⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · exact Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I], hpt.2.2.2.2.2.2.2.2.1⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.2.1⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · exact Or.inl ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two], hpt.2.2.2.2.2.2.2.2.2.1⟩
    rcases hpm p q with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, A.liftM2_pauli]
    · rw [h1, h2, A.liftM2_pauli]
    · rw [h1, h2, A.liftM2_pauli]
    · rw [h1, h2, A.liftM2_pauli]
    · rw [h1, h2, hlin]
    · rw [h1, h2, hlin]
    · rw [h1, h2, hlin]
    · rw [h1, h2, hlin]
    · rw [h1, h2, hlin]
    · rw [h1, h2, hlin]
  have hlin_add : ∀ X Y, A.liftM2 (X + Y) = A.liftM2 X + A.liftM2 Y := by
    intro X Y; unfold liftM2
    simp_rw [Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib, smul_add]
  have hlin_smul : ∀ (c : ℂ) X, A.liftM2 (c • X) = c • A.liftM2 X := by
    intro c X; unfold liftM2
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_comm (2 : ℂ)⁻¹ c]
  have hlin_sum : ∀ (s : Finset PauliIdx) (f : PauliIdx → Matrix (Fin 2) (Fin 2) ℂ),
      A.liftM2 (∑ i ∈ s, f i) = ∑ i ∈ s, A.liftM2 (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => unfold liftM2; simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hlin_add, ih]
  conv_lhs => rw [pauliMat_expand M, pauliMat_expand N]
  rw [Matrix.smul_mul, Matrix.mul_smul, hlin_smul, hlin_smul]
  rw [Finset.sum_mul, hlin_sum]
  simp_rw [Finset.mul_sum, hlin_sum, Matrix.smul_mul, Matrix.mul_smul, hlin_smul, hmul_p]
  unfold liftM2
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul]
  apply congrArg ((2 : ℂ)⁻¹ • ·); apply congrArg ((2 : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [Matrix.smul_mul, Matrix.mul_smul]

lemma liftM2_conjTranspose (A : LocalAW4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (A.liftM2 M)ᴴ = A.liftM2 Mᴴ := by
  have hP_herm : ∀ p : PauliIdx, (pauliMat p)ᴴ = pauliMat p := by
    intro p; fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMat]
  unfold liftM2
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
  rw [h2]; congr 1
  apply Finset.sum_congr rfl; intro p _
  rw [Matrix.conjTranspose_smul]
  have hp : (A.pauliMap p)ᴴ = A.pauliMap p := by
    fin_cases p <;> exact A.awMat_hermitian _
  rw [hp]; congr 1
  have htr : star (pauliMat p * M).trace = (Mᴴ * pauliMat p).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP_herm]
  rw [htr, Matrix.trace_mul_comm]

/-- `k`-qubit Pauli `*`-homomorphism `α^{⊗ k} : M_{2^k}(ℂ) → End((ℂ^4)^{⊗ 3k})`. -/
noncomputable def liftM2Tensor (A : LocalAW4) {k : ℕ}
    (M : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :
    Matrix (Fin k → Q4Triple) (Fin k → Q4Triple) ℂ :=
  (2 : ℂ)⁻¹ ^ k • ∑ P : Fin k → PauliIdx,
    (tensorPauli P * M).trace • Matrix.of (fun a b => ∏ j : Fin k, A.pauliMap (P j) (a j) (b j))

/-- Spectral Cholesky factorization: every complex PSD matrix `M` equals `Rᴴ * R`. -/
lemma posSemidef_exists_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    ∃ R : Matrix ι ι ℂ, M = Rᴴ * R := by
  let U : Matrix ι ι ℂ := (hM.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ))
  refine ⟨D * Uᴴ, ?_⟩
  have hD : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDsq : D * D = Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply]
      have hsq : Real.sqrt (hM.1.eigenvalues i) * Real.sqrt (hM.1.eigenvalues i) = hM.1.eigenvalues i :=
        Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
      simpa using congrArg (fun r : ℝ => (r : ℂ)) hsq
    · simp [D, Matrix.mul_diagonal, hij]
  calc M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.1.spectral_theorem
    _ = U * (D * D) * Uᴴ := by rw [hDsq]
    _ = (U * D) * (D * Uᴴ) := by simp [Matrix.mul_assoc]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD]

/-- `*`-homomorphism preserves positive semidefiniteness: `M.PosSemidef → (A.liftM2Tensor M).PosSemidef`. -/
theorem liftM2Tensor_posSemidef (A : LocalAW4) {k : ℕ}
    (M : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) (hM : M.PosSemidef) :
    (A.liftM2Tensor M).PosSemidef := by
  obtain ⟨R, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hM
  -- Show `liftM2Tensor (Rᴴ * R) = (liftM2Tensor R)ᴴ * (liftM2Tensor R)`!
  have hmul : ∀ X Y : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ,
      A.liftM2Tensor (X * Y) = A.liftM2Tensor X * A.liftM2Tensor Y := by
    intro X Y
    -- Expand `X` and `Y` in the `tensorPauli` basis and use `liftM2_mul` coordinatewise!
    have hP_orth : ∀ P Q : Fin k → PauliIdx,
        (tensorPauli P * tensorPauli Q).trace = if P = Q then (2 : ℂ) ^ k else 0 := by
      intro P Q
      have h1 : (tensorPauli P * tensorPauli Q).trace = ∏ j : Fin k, (pauliMat (P j) * pauliMat (Q j)).trace := by
        symm
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPauli, Matrix.of_apply]
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro b _
        exact Finset.prod_mul_distrib
      rw [h1]; simp_rw [pauliMat_hs_orth]
      by_cases h : P = Q
      · subst h; simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ j : Fin k, P j ≠ Q j := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    have hP_exp : ∀ Z : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ,
        Z = (2 : ℂ)⁻¹ ^ k • ∑ P : Fin k → PauliIdx, (tensorPauli P * Z).trace • tensorPauli P := by
      intro Z
      -- Check by taking inner product with each `E_{u,v}` or expanding coordinatewise via `pauliMat_expand`
      have hcoord : ∀ u v : Fin k → Fin 2,
          Z u v = (2 : ℂ)⁻¹ ^ k * ∑ P : Fin k → PauliIdx, (tensorPauli P * Z).trace * tensorPauli P u v := by
        intro u v
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPauli, Matrix.of_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_rhs => arg 2; arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        rw [Finset.sum_eq_single v]
        · rw [Finset.mul_sum, Finset.sum_eq_single u]
          · have hfac : ∑ P : Fin k → PauliIdx,
                (∏ j : Fin k, pauliMat (P j) (v j) (u j)) * Z u v * ∏ j : Fin k, pauliMat (P j) (u j) (v j) =
                Z u v * ∏ j : Fin k, ∑ p : PauliIdx, pauliMat p (v j) (u j) * pauliMat p (u j) (v j) := by
              rw [Fintype.prod_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro P _
              rw [Finset.prod_mul_distrib]; ring
            rw [hfac]
            have h2 : ∀ j : Fin k, ∑ p : PauliIdx, pauliMat p (v j) (u j) * pauliMat p (u j) (v j) = 2 := by
              intro j
              generalize u j = uj; generalize v j = vj
              fin_cases uj <;> fin_cases vj <;>
                simp [pauliMat, Fin.sum_univ_four, Complex.I_mul_I] <;> norm_num
            simp_rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hinv : (2 : ℂ)⁻¹ ^ k * (2 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
            symm
            calc (2 : ℂ)⁻¹ ^ k * (Z u v * (2 : ℂ) ^ k) = Z u v * ((2 : ℂ)⁻¹ ^ k * (2 : ℂ) ^ k) := by ring
              _ = Z u v := by rw [hinv, mul_one]
          · intro x _ hxu
            have hfac : ∑ P : Fin k → PauliIdx,
                (∏ j : Fin k, pauliMat (P j) (v j) (x j)) * Z x v * ∏ j : Fin k, pauliMat (P j) (u j) (v j) =
                Z x v * ∏ j : Fin k, ∑ p : PauliIdx, pauliMat p (v j) (x j) * pauliMat p (u j) (v j) := by
              rw [Fintype.prod_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro P _; rw [Finset.prod_mul_distrib]; ring
            rw [hfac]
            have hex : ∃ j : Fin k, x j ≠ u j := by
              by_contra hall; push Not at hall; exact hxu (funext hall)
            rcases hex with ⟨j, hj⟩
            have h0 : ∑ p : PauliIdx, pauliMat p (v j) (x j) * pauliMat p (u j) (v j) = 0 := by
              generalize v j = vj; generalize x j = xj at hj ⊢; generalize u j = uj at hj ⊢
              fin_cases vj <;> fin_cases xj <;> fin_cases uj <;>
                simp_all [pauliMat, Fin.sum_univ_four, Complex.I_mul_I]
            rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ u) hm
        · intro y _ hyv
          rw [Finset.mul_sum]
          apply Finset.sum_eq_zero; intro x _
          have hfac : ∑ P : Fin k → PauliIdx,
              (∏ j : Fin k, pauliMat (P j) (y j) (x j)) * Z x y * ∏ j : Fin k, pauliMat (P j) (u j) (v j) =
              Z x y * ∏ j : Fin k, ∑ p : PauliIdx, pauliMat p (y j) (x j) * pauliMat p (u j) (v j) := by
            rw [Fintype.prod_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro P _; rw [Finset.prod_mul_distrib]; ring
          rw [hfac]
          have hex : ∃ j : Fin k, y j ≠ v j := by
            by_contra hall; push Not at hall; exact hyv (funext hall)
          rcases hex with ⟨j, hj⟩
          have h0 : ∑ p : PauliIdx, pauliMat p (y j) (x j) * pauliMat p (u j) (v j) = 0 := by
            generalize y j = yj at hj ⊢; generalize x j = xj; generalize u j = uj; generalize v j = vj at hj ⊢
            fin_cases yj <;> fin_cases xj <;> fin_cases uj <;> fin_cases vj <;>
              simp_all [pauliMat, Fin.sum_univ_four, Complex.I_mul_I]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ v) hm
      ext u v
      simpa [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using hcoord u v
    -- Show `liftM2Tensor (tensorPauli P * tensorPauli Q) = liftM2Tensor (tensorPauli P) * liftM2Tensor (tensorPauli Q)`
    have hmul_ten : ∀ P Q : Fin k → PauliIdx,
        A.liftM2Tensor (tensorPauli P * tensorPauli Q) =
        Matrix.of (fun a b => ∏ j : Fin k, (A.pauliMap (P j) * A.pauliMap (Q j)) (a j) (b j)) := by
      intro P Q
      ext a b
      simp only [liftM2Tensor, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      have hfac : (tensorPauli P * tensorPauli Q) =
          Matrix.of (fun u v => ∏ j : Fin k, (pauliMat (P j) * pauliMat (Q j)) (u j) (v j)) := by
        ext u v; symm; simp only [Matrix.mul_apply, tensorPauli, Matrix.of_apply]
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro w _; exact Finset.prod_mul_distrib
      have htr : ∀ R : Fin k → PauliIdx,
          (tensorPauli R * (tensorPauli P * tensorPauli Q)).trace =
          ∏ j : Fin k, (pauliMat (R j) * (pauliMat (P j) * pauliMat (Q j))).trace := by
        intro R
        rw [hfac]; symm
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPauli, Matrix.of_apply]
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro u _
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro v _
        exact Finset.prod_mul_distrib
      simp_rw [htr]
      have hsumprod : ∑ R : Fin k → PauliIdx,
          (∏ j : Fin k, (pauliMat (R j) * (pauliMat (P j) * pauliMat (Q j))).trace) *
            (∏ j : Fin k, A.pauliMap (R j) (a j) (b j)) =
          ∏ j : Fin k, ∑ r : PauliIdx,
            (pauliMat r * (pauliMat (P j) * pauliMat (Q j))).trace * A.pauliMap r (a j) (b j) := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro R _; exact Finset.prod_mul_distrib.symm
      rw [hsumprod]
      have hpow : (2 : ℂ)⁻¹ ^ k = ∏ _j : Fin k, (2 : ℂ)⁻¹ := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      have hlj := congrFun (congrFun (A.liftM2_mul (pauliMat (P j)) (pauliMat (Q j))) (a j)) (b j)
      rw [A.liftM2_pauli, A.liftM2_pauli] at hlj
      simpa [liftM2, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using hlj
    have hlin_add : ∀ U V : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ,
        A.liftM2Tensor (U + V) = A.liftM2Tensor U + A.liftM2Tensor V := by
      intro U V; unfold liftM2Tensor
      simp_rw [Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib, smul_add]
    have hlin_smul : ∀ (c : ℂ) (U : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ),
        A.liftM2Tensor (c • U) = c • A.liftM2Tensor U := by
      intro c U; unfold liftM2Tensor
      simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_comm ((2 : ℂ)⁻¹ ^ k) c]
    have hlin_sum : ∀ (s : Finset (Fin k → PauliIdx)) (f : (Fin k → PauliIdx) → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ),
        A.liftM2Tensor (∑ i ∈ s, f i) = ∑ i ∈ s, A.liftM2Tensor (f i) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => unfold liftM2Tensor; simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hlin_add, ih]
    conv_lhs => rw [hP_exp X, hP_exp Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, hlin_smul, hlin_smul, Finset.sum_mul, hlin_sum]
    simp_rw [Finset.mul_sum, hlin_sum, Matrix.smul_mul, Matrix.mul_smul, hlin_smul, hmul_ten]
    unfold liftM2Tensor
    rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul]
    apply congrArg ((2 : ℂ)⁻¹ ^ k • ·); apply congrArg ((2 : ℂ)⁻¹ ^ k • ·)
    apply Finset.sum_congr rfl; intro P _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro Q _
    rw [Matrix.smul_mul, Matrix.mul_smul]
    apply congrArg ((tensorPauli P * X).trace • ·); apply congrArg ((tensorPauli Q * Y).trace • ·)
    ext a b; symm
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro c _
    exact (Finset.prod_mul_distrib (f := fun j => A.pauliMap (P j) (a j) (c j))
      (g := fun j => A.pauliMap (Q j) (c j) (b j))).symm
  have hconj : ∀ X : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ,
      (A.liftM2Tensor X)ᴴ = A.liftM2Tensor Xᴴ := by
    intro X
    have hP_herm : ∀ P : Fin k → PauliIdx, (tensorPauli P)ᴴ = tensorPauli P := by
      intro P; ext u v
      simp only [Matrix.conjTranspose_apply, tensorPauli, Matrix.of_apply, star_prod]
      apply Finset.prod_congr rfl; intro j _
      have : (pauliMat (P j))ᴴ = pauliMat (P j) := by
        generalize P j = pj
        fin_cases pj <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp [pauliMat]
      exact congrFun (congrFun this (u j)) (v j)
    unfold liftM2Tensor
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have h2 : star ((2 : ℂ)⁻¹ ^ k) = (2 : ℂ)⁻¹ ^ k := by simp
    rw [h2]; apply congrArg ((2 : ℂ)⁻¹ ^ k • ·)
    apply Finset.sum_congr rfl; intro P _
    rw [Matrix.conjTranspose_smul]
    have hten_herm : (Matrix.of (fun a b : Fin k → Q4Triple => ∏ j : Fin k, A.pauliMap (P j) (a j) (b j)))ᴴ =
        Matrix.of (fun a b => ∏ j : Fin k, A.pauliMap (P j) (a j) (b j)) := by
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
      apply Finset.prod_congr rfl; intro j _
      have hp : (A.pauliMap (P j))ᴴ = A.pauliMap (P j) := by
        generalize P j = pj; fin_cases pj <;> exact A.awMat_hermitian _
      exact congrFun (congrFun hp (a j)) (b j)
    rw [hten_herm]
    apply congrArg (· • Matrix.of (fun a b : Fin k → Q4Triple => ∏ j : Fin k, A.pauliMap (P j) (a j) (b j)))
    have htr : star (tensorPauli P * X).trace = (Xᴴ * tensorPauli P).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP_herm]
    rw [htr, Matrix.trace_mul_comm]
  rw [hmul, ← hconj]
  exact Matrix.posSemidef_conjTranspose_mul_self _

set_option maxHeartbeats 800000 in
/-- **Global Artin–Wedderburn PSD Reduction (Theorem 5, Parts 3 & 4)**:
For any `S_8`-invariant linear functional `L : (Fin 8 → S3) → ℂ`, if all 45 Riesz matrices
`M_{k_0, k_1, k_2}` (`k_0 + k_1 + k_2 = 8`) are positive semidefinite, then `A.repOp L` is
positive semidefinite on `(ℂ^4)^{⊗ 24}`. -/
theorem global_artin_wedderburn_psd (A : LocalAW4) (L : (Fin 8 → S3) → ℂ)
    (hS8 : ∀ (π : Fin 8 → S3) (τ : Equiv.Perm (Fin 8)), L (π ∘ τ) = L π)
    (hriesz : ∀ (k0 k1 k2 : ℕ) (hsum : k0 + k1 + k2 = 8),
      (A.rieszMatrix L k0 k1 k2 hsum).PosSemidef) :
    (A.repOp L).PosSemidef := by
  -- Group `α : Fin 8 → AWIdx` by sector `s : Fin 8 → Fin 3` (`0 ↦ E0`, `1 ↦ E1`, `2 ↦ {I2,Z,X,Y}`).
  let sectorOf (i : AWIdx) : Fin 3 :=
    match i with
    | 0 => 0
    | 1 => 1
    | _ => 2
  let secOp (s : Fin 8 → Fin 3) : Matrix Q4_8 Q4_8 ℂ :=
    ∑ α ∈ Finset.univ.filter (fun α : Fin 8 → AWIdx => (fun j => sectorOf (α j)) = s),
      ((∑ π : Fin 8 → S3, (∏ j : Fin 8, A.awCoeff (α j) (π j)) * L π) /
        ∏ j : Fin 8, A.hsNorm (α j)) • tensorQ4 (fun j => A.awMat (α j))
  have hdecomp : A.repOp L = ∑ s : Fin 8 → Fin 3, secOp s := by
    unfold repOp secOp
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hdecomp]
  -- Sum of PSD matrices is PSD; prove each `secOp s` is PSD!
  suffices hsec : ∀ s : Fin 8 → Fin 3, (secOp s).PosSemidef by
    have hsum_psd : ∀ (S : Finset (Fin 8 → Fin 3)), (∑ s ∈ S, secOp s).PosSemidef := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | cons s S hs ih => rw [Finset.sum_cons]; exact (hsec s).add ih
    exact hsum_psd Finset.univ
  intro s
  -- Count `k0, k1, k2` for sector `s` and pick a party permutation `τ : Equiv.Perm (Fin 8)`
  -- sorting `s` into `[0...0, 1...1, 2...2]`.
  let S0 : Finset (Fin 8) := Finset.univ.filter (fun j => s j = 0)
  let S1 : Finset (Fin 8) := Finset.univ.filter (fun j => s j = 1)
  let S2 : Finset (Fin 8) := Finset.univ.filter (fun j => s j = 2)
  let k0 := S0.card
  let k1 := S1.card
  let k2 := S2.card
  have hsum : k0 + k1 + k2 = 8 := by
    have h12 : Disjoint S0 S1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by simp [h0] at h1)
    have h02 : Disjoint S0 S2 := Finset.disjoint_filter.mpr (fun _ _ h0 h2 => by simp [h0] at h2)
    have h12' : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by simp [h1] at h2)
    have hunion : S0 ∪ S1 ∪ S2 = Finset.univ := by
      ext j; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      generalize s j = sj; fin_cases sj <;> simp
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12'⟩),
        Finset.card_union_of_disjoint h12, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  -- Pick a permutation `τ : Equiv.Perm (Fin 8)` sending `{j | j < k0}` to `S0`, `{j | k0 ≤ j < k0+k1}` to `S1`, `{j | k0+k1 ≤ j}` to `S2`
  let T0 : Finset (Fin 8) := Finset.univ.filter (fun j => j.val < k0)
  let T1 : Finset (Fin 8) := Finset.univ.filter (fun j => k0 ≤ j.val ∧ j.val < k0 + k1)
  let T2 : Finset (Fin 8) := Finset.univ.filter (fun j => k0 + k1 ≤ j.val)
  have hT0_card : T0.card = k0 := by
    have : T0 = (Finset.range k0).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext j; simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
      constructor
      · intro hj; exact ⟨j.val, Finset.mem_range.mpr hj, rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact Finset.mem_range.mp hm
    rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
  have hT1_card : T1.card = k1 := by
    have : T1 = (Finset.range k1).attach.image (fun x => ⟨k0 + x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext j; simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
      constructor
      · intro ⟨h1, h2⟩; refine ⟨j.val - k0, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨m, hm, rfl⟩; have := Finset.mem_range.mp hm; dsimp only; omega
    rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
        Finset.card_attach, Finset.card_range]
  have hT2_card : T2.card = k2 := by
    have : T2 = (Finset.range k2).attach.image (fun x => ⟨k0 + k1 + x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext j; simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
      constructor
      · intro h1; refine ⟨j.val - k0 - k1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨m, hm, rfl⟩; have := Finset.mem_range.mp hm; dsimp only; omega
    rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
        Finset.card_attach, Finset.card_range]
  have e0 : {j : Fin 8 // j ∈ T0} ≃ {j : Fin 8 // j ∈ S0} :=
    Fintype.equivOfCardEq (by simp [hT0_card, k0])
  have e1 : {j : Fin 8 // j ∈ T1} ≃ {j : Fin 8 // j ∈ S1} :=
    Fintype.equivOfCardEq (by simp [hT1_card, k1])
  have e2 : {j : Fin 8 // j ∈ T2} ≃ {j : Fin 8 // j ∈ S2} :=
    Fintype.equivOfCardEq (by simp [hT2_card, k2])
  let τFun : Fin 8 → Fin 8 := fun j =>
    if h0 : j.val < k0 then (e0 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩).1
    else if h1 : j.val < k0 + k1 then (e1 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h1⟩⟩).1
    else (e2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩).1
  let τInv : Fin 8 → Fin 8 := fun j =>
    if h0 : s j = 0 then (e0.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩).1
    else if h1 : s j = 1 then (e1.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).1
    else (e2.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : s j = 0 ∨ s j = 1 ∨ s j = 2 := by generalize s j = sj; fin_cases sj <;> simp
      tauto⟩⟩).1
  let τ : Equiv.Perm (Fin 8) :=
    { toFun := τFun
      invFun := τInv
      left_inv := fun j => by
        dsimp only [τFun, τInv]
        by_cases h0 : j.val < k0
        · simp only [h0, ↓reduceDIte]
          have hm := (Finset.mem_filter.mp (e0 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩).2).2
          simp [hm]
        · by_cases h1 : j.val < k0 + k1
          · simp only [h0, h1, ↓reduceDIte]
            have hm := (Finset.mem_filter.mp (e1 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h1⟩⟩).2).2
            simp [hm]
          · simp only [h0, h1, ↓reduceDIte]
            have hm := (Finset.mem_filter.mp (e2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩).2).2
            simp [hm]
      right_inv := fun j => by
        dsimp only [τFun, τInv]
        by_cases h0 : s j = 0
        · simp only [h0, ↓reduceDIte]
          have hm := (Finset.mem_filter.mp (e0.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩).2).2
          simp [hm]
        · by_cases h1 : s j = 1
          · simp only [h0, h1, ↓reduceDIte]
            have hm := (Finset.mem_filter.mp (e1.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).2).2
            simp [hm.2, show ¬ (e1.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).1.val < k0 by omega]
          · simp only [h0, h1, ↓reduceDIte]
            have hm := (Finset.mem_filter.mp (e2.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have : s j = 0 ∨ s j = 1 ∨ s j = 2 := by generalize s j = sj; fin_cases sj <;> simp
              tauto⟩⟩).2).2
            have hnot0 : ¬ (e2.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have : s j = 0 ∨ s j = 1 ∨ s j = 2 := by generalize s j = sj; fin_cases sj <;> simp
              tauto⟩⟩).1.val < k0 := by omega
            have hnot1 : ¬ (e2.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have : s j = 0 ∨ s j = 1 ∨ s j = 2 := by generalize s j = sj; fin_cases sj <;> simp
              tauto⟩⟩).1.val < k0 + k1 := by omega
            simp [hnot0, hnot1] }
  have hτ_s : ∀ j : Fin 8, s (τ j) = if j.val < k0 then 0 else if j.val < k0 + k1 then 1 else 2 := by
    intro j
    dsimp only [τ, Equiv.coe_fn_mk, τFun]
    split_ifs with h0 h1
    · exact (Finset.mem_filter.mp (e0 _).2).2
    · exact (Finset.mem_filter.mp (e1 _).2).2
    · exact (Finset.mem_filter.mp (e2 _).2).2
  -- Show `secOp s` is a positive scalar times a permutation-conjugate of `E0^{⊗ k0} ⊗ E1^{⊗ k1} ⊗ liftM2Tensor (rieszMatrix L k0 k1 k2)`!
  have hM_psd : (A.liftM2Tensor (A.rieszMatrix L k0 k1 k2 hsum)).PosSemidef :=
    A.liftM2Tensor_posSemidef _ (hriesz k0 k1 k2 hsum)
  -- Express `secOp s` directly as `c • (U * (E0^{⊗ k0} ⊗ E1^{⊗ k1} ⊗ liftM2Tensor M) * Uᴴ)`!
  -- Actually, proving `∀ v : Q4_8 → ℂ, 0 ≤ star v ⬝ᵥ (secOp s).mulVec v` directly via
  -- `E0 = E0ᴴ * E0`, `E1 = E1ᴴ * E1`, and `liftM2Tensor M = Rᴴ * R` is even shorter!
  obtain ⟨R, hR⟩ := posSemidef_exists_conjTranspose_mul_self hM_psd
  -- Factor `secOp s = scale • (Bᴴ * B)` where `B` acts as `E0` on `S0`, `E1` on `S1`, and `R` on `S2`!
  let scale : ℝ := ((A.d0 : ℝ) ^ k0 * (A.d1 : ℝ) ^ k1 * (A.d2 : ℝ) ^ k2)⁻¹
  have hscale_pos : 0 < scale := by
    have h0 : 0 < (A.d0 : ℝ) := by exact_mod_cast A.hd0
    have h1 : 0 < (A.d1 : ℝ) := by exact_mod_cast A.hd1
    have h2 : 0 < (A.d2 : ℝ) := by exact_mod_cast A.hd2
    positivity
  -- Define `B : Matrix Q4_8 Q4_8 ℂ` via `τ`
  let B : Matrix Q4_8 Q4_8 ℂ := Matrix.of fun a b =>
    (∏ j : Fin k0, A.awMat 0 (a (τ ⟨j.val, by omega⟩)) (b (τ ⟨j.val, by omega⟩))) *
    (∏ j : Fin k1, A.awMat 1 (a (τ ⟨k0 + j.val, by omega⟩)) (b (τ ⟨k0 + j.val, by omega⟩))) *
    R (fun j : Fin k2 => a (τ ⟨k0 + k1 + j.val, by omega⟩))
      (fun j : Fin k2 => b (τ ⟨k0 + k1 + j.val, by omega⟩))
  have hsec_eq : secOp s = (scale : ℂ) • (Bᴴ * B) := by
    -- Expand `Bᴴ * B` using `E0ᴴ * E0 = E0`, `E1ᴴ * E1 = E1`, `Rᴴ * R = liftM2Tensor (rieszMatrix)`
    have hBB : Bᴴ * B = Matrix.of fun a b =>
        (∏ j : Fin k0, A.awMat 0 (a (τ ⟨j.val, by omega⟩)) (b (τ ⟨j.val, by omega⟩))) *
        (∏ j : Fin k1, A.awMat 1 (a (τ ⟨k0 + j.val, by omega⟩)) (b (τ ⟨k0 + j.val, by omega⟩))) *
        (A.liftM2Tensor (A.rieszMatrix L k0 k1 k2 hsum))
          (fun j : Fin k2 => a (τ ⟨k0 + k1 + j.val, by omega⟩))
          (fun j : Fin k2 => b (τ ⟨k0 + k1 + j.val, by omega⟩)) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply, star_mul', star_prod]
      -- Split sum over `c : Q4_8` into `c0 : Fin k0 → Q4Triple`, `c1 : Fin k1 → Q4Triple`, `c2 : Fin k2 → Q4Triple`
      let eSplit : Q4_8 ≃ (Fin k0 → Q4Triple) × (Fin k1 → Q4Triple) × (Fin k2 → Q4Triple) :=
        { toFun := fun c =>
            (fun j => c (τ ⟨j.val, by omega⟩),
             fun j => c (τ ⟨k0 + j.val, by omega⟩),
             fun j => c (τ ⟨k0 + k1 + j.val, by omega⟩))
          invFun := fun ⟨c0, c1, c2⟩ j =>
            let i := τ.symm j
            if h0 : i.val < k0 then c0 ⟨i.val, h0⟩
            else if h1 : i.val < k0 + k1 then c1 ⟨i.val - k0, by omega⟩
            else c2 ⟨i.val - k0 - k1, by omega⟩
          left_inv := fun c => by
            ext j; dsimp only
            split_ifs with h0 h1
            · congr 1; simp
            · congr 1; have : (⟨k0 + ((τ.symm j).val - k0), by omega⟩ : Fin 8) = τ.symm j := Fin.ext (by dsimp only; omega)
              rw [this]; simp
            · congr 1; have : (⟨k0 + k1 + ((τ.symm j).val - k0 - k1), by omega⟩ : Fin 8) = τ.symm j := Fin.ext (by dsimp only; omega)
              rw [this]; simp
          right_inv := fun ⟨c0, c1, c2⟩ => by
            refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
            · simp [j.isLt]
            · have hnot0 : ¬ k0 + j.val < k0 := by omega
              have hlt1 : k0 + j.val < k0 + k1 := by omega
              simp only [Equiv.symm_apply_apply, hnot0, hlt1, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega)
            · have hnot0 : ¬ k0 + k1 + j.val < k0 := by omega
              have hnot1 : ¬ k0 + k1 + j.val < k0 + k1 := by omega
              simp only [Equiv.symm_apply_apply, hnot0, hnot1, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega) }
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ (c0 : Fin k0 → Q4Triple) (c1 : Fin k1 → Q4Triple) (c2 : Fin k2 → Q4Triple),
          star (R c2 (fun j => a (τ ⟨k0 + k1 + j.val, by omega⟩))) *
          ((∏ j : Fin k1, star (A.awMat 1 (c1 j) (a (τ ⟨k0 + j.val, by omega⟩)))) *
           (∏ j : Fin k0, star (A.awMat 0 (c0 j) (a (τ ⟨j.val, by omega⟩))))) *
          ((∏ j : Fin k0, A.awMat 0 (c0 j) (b (τ ⟨j.val, by omega⟩))) *
           (∏ j : Fin k1, A.awMat 1 (c1 j) (b (τ ⟨k0 + j.val, by omega⟩))) *
           R c2 (fun j => b (τ ⟨k0 + k1 + j.val, by omega⟩))) =
          (∏ j : Fin k0, (A.awMat 0)ᴴ (a (τ ⟨j.val, by omega⟩)) (c0 j) * A.awMat 0 (c0 j) (b (τ ⟨j.val, by omega⟩))) *
          (∏ j : Fin k1, (A.awMat 1)ᴴ (a (τ ⟨k0 + j.val, by omega⟩)) (c1 j) * A.awMat 1 (c1 j) (b (τ ⟨k0 + j.val, by omega⟩))) *
          (Rᴴ (fun j => a (τ ⟨k0 + k1 + j.val, by omega⟩)) c2 * R c2 (fun j => b (τ ⟨k0 + k1 + j.val, by omega⟩))) := by
        intro c0 c1 c2
        simp only [Matrix.conjTranspose_apply, Finset.prod_mul_distrib]; ring
      have hsimp : ∀ (c0 : Fin k0 → Q4Triple) (c1 : Fin k1 → Q4Triple) (c2 : Fin k2 → Q4Triple),
          (fun j : Fin k0 => eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩)) = c0 ∧
          (fun j : Fin k1 => eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩)) = c1 ∧
          (fun j : Fin k2 => eSplit.symm (c0, c1, c2) (τ ⟨k0 + k1 + j.val, by omega⟩)) = c2 := by
        intro c0 c1 c2
        refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
        · simp [eSplit, j.isLt]
        · have hnot0 : ¬ k0 + j.val < k0 := by omega
          have hlt1 : k0 + j.val < k0 + k1 := by omega
          simp only [eSplit, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, hnot0, hlt1, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have hnot0 : ¬ k0 + k1 + j.val < k0 := by omega
          have hnot1 : ¬ k0 + k1 + j.val < k0 + k1 := by omega
          simp only [eSplit, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, hnot0, hnot1, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
      have hbody : ∑ c0 : Fin k0 → Q4Triple, ∑ c1 : Fin k1 → Q4Triple, ∑ c2 : Fin k2 → Q4Triple,
          star (R (fun j => eSplit.symm (c0, c1, c2) (τ ⟨k0 + k1 + j.val, by omega⟩))
            (fun j => a (τ ⟨k0 + k1 + j.val, by omega⟩))) *
          ((∏ j : Fin k1, star (A.awMat 1 (eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩))
            (a (τ ⟨k0 + j.val, by omega⟩)))) *
           (∏ j : Fin k0, star (A.awMat 0 (eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩))
            (a (τ ⟨j.val, by omega⟩))))) *
          ((∏ j : Fin k0, A.awMat 0 (eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩))
            (b (τ ⟨j.val, by omega⟩))) *
           (∏ j : Fin k1, A.awMat 1 (eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩))
            (b (τ ⟨k0 + j.val, by omega⟩))) *
           R (fun j => eSplit.symm (c0, c1, c2) (τ ⟨k0 + k1 + j.val, by omega⟩))
            (fun j => b (τ ⟨k0 + k1 + j.val, by omega⟩))) =
          (∏ j : Fin k0, ((A.awMat 0)ᴴ * A.awMat 0) (a (τ ⟨j.val, by omega⟩)) (b (τ ⟨j.val, by omega⟩))) *
          (∏ j : Fin k1, ((A.awMat 1)ᴴ * A.awMat 1) (a (τ ⟨k0 + j.val, by omega⟩)) (b (τ ⟨k0 + j.val, by omega⟩))) *
          (Rᴴ * R) (fun j => a (τ ⟨k0 + k1 + j.val, by omega⟩))
            (fun j => b (τ ⟨k0 + k1 + j.val, by omega⟩)) := by
        have hstep : ∀ c0 c1 c2,
            star (R (fun j => eSplit.symm (c0, c1, c2) (τ ⟨k0 + k1 + j.val, by omega⟩))
              (fun j => a (τ ⟨k0 + k1 + j.val, by omega⟩))) *
            ((∏ j : Fin k1, star (A.awMat 1 (eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩))
              (a (τ ⟨k0 + j.val, by omega⟩)))) *
             (∏ j : Fin k0, star (A.awMat 0 (eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩))
              (a (τ ⟨j.val, by omega⟩))))) *
            ((∏ j : Fin k0, A.awMat 0 (eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩))
              (b (τ ⟨j.val, by omega⟩))) *
             (∏ j : Fin k1, A.awMat 1 (eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩))
              (b (τ ⟨k0 + j.val, by omega⟩))) *
             R (fun j => eSplit.symm (c0, c1, c2) (τ ⟨k0 + k1 + j.val, by omega⟩))
              (fun j => b (τ ⟨k0 + k1 + j.val, by omega⟩))) =
            (∏ j : Fin k0, (A.awMat 0)ᴴ (a (τ ⟨j.val, by omega⟩)) (c0 j) * A.awMat 0 (c0 j) (b (τ ⟨j.val, by omega⟩))) *
            (∏ j : Fin k1, (A.awMat 1)ᴴ (a (τ ⟨k0 + j.val, by omega⟩)) (c1 j) * A.awMat 1 (c1 j) (b (τ ⟨k0 + j.val, by omega⟩))) *
            (Rᴴ (fun j => a (τ ⟨k0 + k1 + j.val, by omega⟩)) c2 * R c2 (fun j => b (τ ⟨k0 + k1 + j.val, by omega⟩))) := by
          intro c0 c1 c2
          have hs := hsimp c0 c1 c2
          have hs0 : ∀ j : Fin k0, eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩) = c0 j := congrFun hs.1
          have hs1 : ∀ j : Fin k1, eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩) = c1 j := congrFun hs.2.1
          simp_rw [hs.2.2, hs0, hs1]
          exact hterm c0 c1 c2
        simp_rw [hstep]
        have hfactor3 : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
            (f : α → ℂ) (g : β → ℂ) (h : γ → ℂ),
            ∑ x : α, ∑ y : β, ∑ z : γ, f x * g y * h z =
            (∑ x : α, f x) * (∑ y : β, g y) * (∑ z : γ, h z) := by
          intro α β γ _ _ _ f g h
          symm
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum (f := g), Finset.sum_mul]
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.mul_sum]
        rw [hfactor3
          (fun c0 : Fin k0 → Q4Triple => ∏ j : Fin k0, (A.awMat 0)ᴴ (a (τ ⟨j.val, by omega⟩)) (c0 j) * A.awMat 0 (c0 j) (b (τ ⟨j.val, by omega⟩)))
          (fun c1 : Fin k1 → Q4Triple => ∏ j : Fin k1, (A.awMat 1)ᴴ (a (τ ⟨k0 + j.val, by omega⟩)) (c1 j) * A.awMat 1 (c1 j) (b (τ ⟨k0 + j.val, by omega⟩)))
          (fun c2 : Fin k2 → Q4Triple => Rᴴ (fun j => a (τ ⟨k0 + k1 + j.val, by omega⟩)) c2 * R c2 (fun j => b (τ ⟨k0 + k1 + j.val, by omega⟩)))]
        have hp0 : ∑ c0 : Fin k0 → Q4Triple,
            ∏ j : Fin k0, (A.awMat 0)ᴴ (a (τ ⟨j.val, by omega⟩)) (c0 j) * A.awMat 0 (c0 j) (b (τ ⟨j.val, by omega⟩)) =
            ∏ j : Fin k0, ((A.awMat 0)ᴴ * A.awMat 0) (a (τ ⟨j.val, by omega⟩)) (b (τ ⟨j.val, by omega⟩)) := by
          symm; simp only [Matrix.mul_apply]; exact Fintype.prod_sum _
        have hp1 : ∑ c1 : Fin k1 → Q4Triple,
            ∏ j : Fin k1, (A.awMat 1)ᴴ (a (τ ⟨k0 + j.val, by omega⟩)) (c1 j) * A.awMat 1 (c1 j) (b (τ ⟨k0 + j.val, by omega⟩)) =
            ∏ j : Fin k1, ((A.awMat 1)ᴴ * A.awMat 1) (a (τ ⟨k0 + j.val, by omega⟩)) (b (τ ⟨k0 + j.val, by omega⟩)) := by
          symm; simp only [Matrix.mul_apply]; exact Fintype.prod_sum _
        rw [hp0, hp1]; rfl
      have hcomm_star : ∀ c0 c1 c2,
          ((∏ j : Fin k0, star (A.awMat 0 (eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩)) (a (τ ⟨j.val, by omega⟩)))) *
           (∏ j : Fin k1, star (A.awMat 1 (eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩)) (a (τ ⟨k0 + j.val, by omega⟩))))) *
          star (R (fun j => eSplit.symm (c0, c1, c2) (τ ⟨k0 + k1 + j.val, by omega⟩)) (fun j => a (τ ⟨k0 + k1 + j.val, by omega⟩))) *
          (((∏ j : Fin k0, A.awMat 0 (eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩)) (b (τ ⟨j.val, by omega⟩))) *
            (∏ j : Fin k1, A.awMat 1 (eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩)) (b (τ ⟨k0 + j.val, by omega⟩)))) *
           R (fun j => eSplit.symm (c0, c1, c2) (τ ⟨k0 + k1 + j.val, by omega⟩)) (fun j => b (τ ⟨k0 + k1 + j.val, by omega⟩))) =
          star (R (fun j => eSplit.symm (c0, c1, c2) (τ ⟨k0 + k1 + j.val, by omega⟩)) (fun j => a (τ ⟨k0 + k1 + j.val, by omega⟩))) *
          ((∏ j : Fin k1, star (A.awMat 1 (eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩)) (a (τ ⟨k0 + j.val, by omega⟩)))) *
           (∏ j : Fin k0, star (A.awMat 0 (eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩)) (a (τ ⟨j.val, by omega⟩))))) *
          ((∏ j : Fin k0, A.awMat 0 (eSplit.symm (c0, c1, c2) (τ ⟨j.val, by omega⟩)) (b (τ ⟨j.val, by omega⟩))) *
           (∏ j : Fin k1, A.awMat 1 (eSplit.symm (c0, c1, c2) (τ ⟨k0 + j.val, by omega⟩)) (b (τ ⟨k0 + j.val, by omega⟩))) *
           R (fun j => eSplit.symm (c0, c1, c2) (τ ⟨k0 + k1 + j.val, by omega⟩)) (fun j => b (τ ⟨k0 + k1 + j.val, by omega⟩))) := by
        intro c0 c1 c2; ring
      have hE0' : A.awMat 0 * A.awMat 0 = A.awMat 0 := A.hE0_sq
      have hE1' : A.awMat 1 * A.awMat 1 = A.awMat 1 := A.hE1_sq
      simp_rw [hcomm_star]
      rw [hbody, A.awMat_hermitian 0, A.awMat_hermitian 1, hE0', hE1', ← hR]
    rw [hBB]
    -- Now verify `liftM2Tensor (rieszMatrix L k0 k1 k2)` matches `secOp s` entrywise!
    have hlift_riesz : A.liftM2Tensor (A.rieszMatrix L k0 k1 k2 hsum) =
        (2 : ℂ)⁻¹ ^ k2 • ∑ P : Fin k2 → PauliIdx,
          (∑ π : Fin 8 → S3,
            (∏ j : Fin 8,
              if _ : j.val < k0 then A.awCoeff 0 (π j)
              else if _ : j.val < k0 + k1 then A.awCoeff 1 (π j)
              else
                let idx : PauliIdx := P ⟨j.val - k0 - k1, by omega⟩
                match idx with
                | 0 => A.awCoeff 2 (π j)
                | 1 => A.awCoeff 4 (π j)
                | 2 => A.awCoeff 5 (π j)
                | 3 => A.awCoeff 3 (π j)) * L π) •
          Matrix.of (fun a b => ∏ j : Fin k2, A.pauliMap (P j) (a j) (b j)) := by
      -- Because `liftM2Tensor (tensorPauli P) = ⊗_j pauliMap (P j)` by `tensorPauli` HS-orthogonality!
      have hP_orth : ∀ P Q : Fin k2 → PauliIdx,
          (tensorPauli P * tensorPauli Q).trace = if P = Q then (2 : ℂ) ^ k2 else 0 := by
        intro P Q
        have h1 : (tensorPauli P * tensorPauli Q).trace = ∏ j : Fin k2, (pauliMat (P j) * pauliMat (Q j)).trace := by
          symm
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPauli, Matrix.of_apply]
          rw [Fintype.prod_sum]
          apply Finset.sum_congr rfl; intro u _
          rw [Fintype.prod_sum]
          apply Finset.sum_congr rfl; intro v _
          exact Finset.prod_mul_distrib
        rw [h1]; simp_rw [pauliMat_hs_orth]
        by_cases h : P = Q
        · subst h; simp
        · simp only [h, ↓reduceIte]
          have hex : ∃ j : Fin k2, P j ≠ Q j := by
            by_contra hall; push Not at hall; exact h (funext hall)
          rcases hex with ⟨j, hj⟩
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      unfold liftM2Tensor rieszMatrix
      apply congrArg ((2 : ℂ)⁻¹ ^ k2 • ·)
      apply Finset.sum_congr rfl; intro P _
      apply congrArg (· • Matrix.of (fun a b : Fin k2 → Q4Triple => ∏ j : Fin k2, A.pauliMap (P j) (a j) (b j)))
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_eq_single P]
      · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hP_orth, if_pos rfl]
        have hinv : (2 : ℂ)⁻¹ ^ k2 * (2 : ℂ) ^ k2 = 1 := by rw [← mul_pow]; norm_num
        calc (2 : ℂ)⁻¹ ^ k2 * (_ * (2 : ℂ) ^ k2)
            = _ * ((2 : ℂ)⁻¹ ^ k2 * (2 : ℂ) ^ k2) := by ring
          _ = _ := by rw [hinv, mul_one]
      · intro Q _ hQP
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hP_orth, if_neg (Ne.symm hQP), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ P) hm
    rw [hlift_riesz]
    -- Biject `P : Fin k2 → PauliIdx` with `α ∈ filter (sectorOf ∘ α = s)`!
    let mkAlpha (P : Fin k2 → PauliIdx) : Fin 8 → AWIdx := fun j =>
      let i := τ.symm j
      if h0 : i.val < k0 then 0
      else if h1 : i.val < k0 + k1 then 1
      else match P ⟨i.val - k0 - k1, by omega⟩ with
        | 0 => 2
        | 1 => 4
        | 2 => 5
        | 3 => 3
    have hbij : Finset.univ.filter (fun α : Fin 8 → AWIdx => (fun j => sectorOf (α j)) = s) =
        Finset.univ.image mkAlpha := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hα
        let P : Fin k2 → PauliIdx := fun j =>
          match α (τ ⟨k0 + k1 + j.val, by omega⟩) with
          | 2 => 0
          | 4 => 1
          | 5 => 2
          | _ => 3
        refine ⟨P, ?_⟩
        funext j
        have hsj : sectorOf (α j) = s j := congrFun hα j
        have hτj := hτ_s (τ.symm j)
        rw [Equiv.apply_symm_apply] at hτj
        dsimp only [mkAlpha]
        split_ifs with h0 h1
        · rw [if_pos h0] at hτj
          rw [hτj] at hsj
          have : α j = 0 := by
            generalize α j = x at hsj ⊢; fin_cases x <;> simp [sectorOf] at hsj ⊢
          exact this.symm
        · rw [if_neg h0, if_pos h1] at hτj
          rw [hτj] at hsj
          have : α j = 1 := by
            generalize α j = x at hsj ⊢; fin_cases x <;> simp [sectorOf] at hsj ⊢
          exact this.symm
        · rw [if_neg h0, if_neg h1] at hτj
          rw [hτj] at hsj
          have harg : τ ⟨k0 + k1 + ((τ.symm j).val - k0 - k1), by omega⟩ = j := by
            have : (⟨k0 + k1 + ((τ.symm j).val - k0 - k1), by omega⟩ : Fin 8) = τ.symm j := Fin.ext (by dsimp only; omega)
            rw [this]; simp
          dsimp only [P]; rw [harg]
          have : α j = 2 ∨ α j = 3 ∨ α j = 4 ∨ α j = 5 := by
            generalize α j = x at hsj ⊢; fin_cases x <;> simp [sectorOf] at hsj ⊢
          rcases this with h | h | h | h <;> simp [h]
      · rintro ⟨P, rfl⟩
        funext j
        have hτj := hτ_s (τ.symm j)
        rw [Equiv.apply_symm_apply] at hτj
        rw [hτj]; dsimp only [mkAlpha]
        split_ifs with h0 h1
        · rfl
        · rfl
        · cases P ⟨(τ.symm j).val - k0 - k1, by omega⟩ using Fin.cases with
          | zero => rfl
          | succ m => fin_cases m <;> rfl
    have hinj : Function.Injective mkAlpha := by
      intro P₁ P₂ h
      funext j
      have hj := congrFun h (τ ⟨k0 + k1 + j.val, by omega⟩)
      have hnot0 : ¬ k0 + k1 + j.val < k0 := by omega
      have hnot1 : ¬ k0 + k1 + j.val < k0 + k1 := by omega
      dsimp only [mkAlpha] at hj
      simp only [Equiv.symm_apply_apply, hnot0, hnot1, ↓reduceDIte] at hj
      have hidx : (⟨k0 + k1 + j.val - k0 - k1, by omega⟩ : Fin k2) = j := Fin.ext (by dsimp only; omega)
      rw [hidx] at hj
      have hpauli_inj : Function.Injective (fun p : PauliIdx =>
          match p with | 0 => (2 : AWIdx) | 1 => 4 | 2 => 5 | 3 => 3) := by decide
      exact hpauli_inj hj
    unfold secOp
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro P _
    -- Match norm, L-moment (via `hS8`), and matrix entry!
    have hnorm : ∏ j : Fin 8, A.hsNorm (mkAlpha P j) =
        (A.d0 : ℂ) ^ k0 * (A.d1 : ℂ) ^ k1 * ((2 : ℂ) ^ k2 * (A.d2 : ℂ) ^ k2) := by
      rw [← Equiv.prod_comp τ]
      have hpart : ∀ j : Fin 8, A.hsNorm (mkAlpha P (τ j)) =
          if j.val < k0 then (A.d0 : ℂ)
          else if j.val < k0 + k1 then (A.d1 : ℂ)
          else 2 * (A.d2 : ℂ) := by
        intro j; dsimp only [mkAlpha]
        simp only [Equiv.symm_apply_apply]
        split_ifs with h0 h1
        · rfl
        · rfl
        · generalize P ⟨j.val - k0 - k1, by omega⟩ = hp
          match hp with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | 3 => rfl
      simp_rw [hpart]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 8 => j.val < k0)]
      have hf0 : Finset.univ.filter (fun j : Fin 8 => j.val < k0) = T0 := rfl
      rw [hf0]
      have hp0 : ∏ j ∈ T0, (if j.val < k0 then (A.d0 : ℂ) else if j.val < k0 + k1 then (A.d1 : ℂ) else 2 * (A.d2 : ℂ)) =
          (A.d0 : ℂ) ^ k0 := by
        calc _ = ∏ _j ∈ T0, (A.d0 : ℂ) := Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          _ = (A.d0 : ℂ) ^ T0.card := Finset.prod_const _
          _ = (A.d0 : ℂ) ^ k0 := by rw [hT0_card]
      rw [hp0]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun j : Fin 8 => ¬ j.val < k0))
            (fun j : Fin 8 => j.val < k0 + k1)]
      have hf1 : (Finset.univ.filter (fun j : Fin 8 => ¬ j.val < k0)).filter (fun j : Fin 8 => j.val < k0 + k1) = T1 := by
        ext j; simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hf2 : (Finset.univ.filter (fun j : Fin 8 => ¬ j.val < k0)).filter (fun j : Fin 8 => ¬ j.val < k0 + k1) = T2 := by
        ext j; simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hf1, hf2]
      have hp1 : ∏ j ∈ T1, (if j.val < k0 then (A.d0 : ℂ) else if j.val < k0 + k1 then (A.d1 : ℂ) else 2 * (A.d2 : ℂ)) =
          (A.d1 : ℂ) ^ k1 := by
        calc _ = ∏ _j ∈ T1, (A.d1 : ℂ) := Finset.prod_congr rfl (fun j hj => by
              have h := (Finset.mem_filter.mp hj).2
              simp [show ¬ j.val < k0 by omega, h.2])
          _ = (A.d1 : ℂ) ^ T1.card := Finset.prod_const _
          _ = (A.d1 : ℂ) ^ k1 := by rw [hT1_card]
      have hp2 : ∏ j ∈ T2, (if j.val < k0 then (A.d0 : ℂ) else if j.val < k0 + k1 then (A.d1 : ℂ) else 2 * (A.d2 : ℂ)) =
          (2 : ℂ) ^ k2 * (A.d2 : ℂ) ^ k2 := by
        calc _ = ∏ _j ∈ T2, (2 * (A.d2 : ℂ)) := Finset.prod_congr rfl (fun j hj => by
              have h := (Finset.mem_filter.mp hj).2
              simp [show ¬ j.val < k0 by omega, show ¬ j.val < k0 + k1 by omega])
          _ = (2 * (A.d2 : ℂ)) ^ T2.card := Finset.prod_const _
          _ = (2 : ℂ) ^ k2 * (A.d2 : ℂ) ^ k2 := by rw [hT2_card, mul_pow]
      rw [hp1, hp2]; ring
    have hL_eq : ∑ π : Fin 8 → S3, (∏ j : Fin 8, A.awCoeff (mkAlpha P j) (π j)) * L π =
        ∑ π : Fin 8 → S3,
          (∏ j : Fin 8,
            if _ : j.val < k0 then A.awCoeff 0 (π j)
            else if _ : j.val < k0 + k1 then A.awCoeff 1 (π j)
            else match P ⟨j.val - k0 - k1, by omega⟩ with
              | 0 => A.awCoeff 2 (π j)
              | 1 => A.awCoeff 4 (π j)
              | 2 => A.awCoeff 5 (π j)
              | 3 => A.awCoeff 3 (π j)) * L π := by
      let ePi : (Fin 8 → S3) ≃ (Fin 8 → S3) :=
        { toFun := fun π => π ∘ τ
          invFun := fun π => π ∘ τ.symm
          left_inv := fun π => by ext j; simp
          right_inv := fun π => by ext j; simp }
      rw [← Equiv.sum_comp ePi.symm]
      apply Finset.sum_congr rfl; intro π _
      have hLp : L (π ∘ τ.symm) = L π := hS8 π τ.symm
      rw [show ePi.symm π = π ∘ τ.symm from rfl, hLp]
      apply congrArg (· * L π)
      rw [← Equiv.prod_comp τ]
      apply Finset.prod_congr rfl; intro j _
      simp only [Function.comp_apply, Equiv.symm_apply_apply, mkAlpha]
      split_ifs with h0 h1
      · rfl
      · rfl
      · generalize P ⟨j.val - k0 - k1, by omega⟩ = p
        match p with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    have hmat_eq : tensorQ4 (fun j => A.awMat (mkAlpha P j)) a b =
        (∏ j : Fin k0, A.awMat 0 (a (τ ⟨j.val, by omega⟩)) (b (τ ⟨j.val, by omega⟩))) *
        (∏ j : Fin k1, A.awMat 1 (a (τ ⟨k0 + j.val, by omega⟩)) (b (τ ⟨k0 + j.val, by omega⟩))) *
        ∏ j : Fin k2, A.pauliMap (P j) (a (τ ⟨k0 + k1 + j.val, by omega⟩)) (b (τ ⟨k0 + k1 + j.val, by omega⟩)) := by
      simp only [tensorQ4, Matrix.of_apply]
      rw [← Equiv.prod_comp τ]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 8 => j.val < k0)]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun j : Fin 8 => ¬ j.val < k0))
            (fun j : Fin 8 => j.val < k0 + k1)]
      have h0 : ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => j.val < k0),
            A.awMat (mkAlpha P (τ j)) (a (τ j)) (b (τ j)) =
          ∏ j : Fin k0, A.awMat 0 (a (τ ⟨j.val, by omega⟩)) (b (τ ⟨j.val, by omega⟩)) := by
        refine Finset.prod_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j1 _ j2 _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
        · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
        · intro j hj; simp [mkAlpha, (Finset.mem_filter.mp hj).2]
      have h1 : ∏ j ∈ (Finset.univ.filter (fun j : Fin 8 => ¬ j.val < k0)).filter (fun j : Fin 8 => j.val < k0 + k1),
            A.awMat (mkAlpha P (τ j)) (a (τ j)) (b (τ j)) =
          ∏ j : Fin k1, A.awMat 1 (a (τ ⟨k0 + j.val, by omega⟩)) (b (τ ⟨k0 + j.val, by omega⟩)) := by
        refine Finset.prod_bij (fun j hj => ⟨j.val - k0, by have := (Finset.mem_filter.mp hj); have := (Finset.mem_filter.mp this.1).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j1 h1 j2 h2 h
          have hj1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hj2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨k0 + j.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro j hj
          have h1' := (Finset.mem_filter.mp hj).2
          have h0' := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hfin : (⟨k0 + (j.val - k0), by omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
          simp [mkAlpha, h0', h1', hfin]
      have h2 : ∏ j ∈ (Finset.univ.filter (fun j : Fin 8 => ¬ j.val < k0)).filter (fun j : Fin 8 => ¬ j.val < k0 + k1),
            A.awMat (mkAlpha P (τ j)) (a (τ j)) (b (τ j)) =
          ∏ j : Fin k2, A.pauliMap (P j) (a (τ ⟨k0 + k1 + j.val, by omega⟩)) (b (τ ⟨k0 + k1 + j.val, by omega⟩)) := by
        refine Finset.prod_bij (fun j hj => ⟨j.val - k0 - k1, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j1 h1 j2 h2 h
          have hj1 := (Finset.mem_filter.mp h1).2
          have hj2 := (Finset.mem_filter.mp h2).2
          have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨k0 + k1 + j.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro j hj
          have h1' := (Finset.mem_filter.mp hj).2
          have h0' := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hfin : (⟨k0 + k1 + (j.val - k0 - k1), by omega⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
          simp only [mkAlpha, Equiv.symm_apply_apply, h0', h1', ↓reduceDIte, hfin]
          generalize P ⟨j.val - k0 - k1, by omega⟩ = hp
          match hp with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | 3 => rfl
      rw [h0, h1, h2]; ring
    rw [hnorm, hL_eq, hmat_eq]
    dsimp only [scale]
    push_cast
    rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, inv_pow]
    ring
  rw [hsec_eq]
  have hsc : (0 : ℂ) ≤ (scale : ℂ) := by exact_mod_cast le_of_lt hscale_pos
  exact (Matrix.posSemidef_conjTranspose_mul_self B).smul hsc

end LocalAW4

end

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers