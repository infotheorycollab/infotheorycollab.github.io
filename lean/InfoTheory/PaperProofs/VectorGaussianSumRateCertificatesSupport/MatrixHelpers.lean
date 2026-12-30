import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.StarOrdered

/-!
# Matrix, PSD/PD, Schur-complement, and congruence helpers

Reusable linear-algebraic and spectral lemmas over `ℝ` for `VectorGaussianSumRateCertificates`.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

section BasicPosDef

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

lemma posSemidef_isSymm {A : Matrix n n ℝ} (hA : A.PosSemidef) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian

lemma posDef_isSymm {A : Matrix n n ℝ} (hA : A.PosDef) : Aᵀ = A :=
  posSemidef_isSymm hA.posSemidef

lemma posDef_det_pos {A : Matrix n n ℝ} (hA : A.PosDef) : 0 < A.det :=
  hA.det_pos

lemma posDef_isUnit {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

lemma posDef_mul_inv_cancel {A : Matrix n n ℝ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

lemma posDef_inv_mul_cancel {A : Matrix n n ℝ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

lemma posDef_inv {A : Matrix n n ℝ} (hA : A.PosDef) : A⁻¹.PosDef :=
  Matrix.posDef_inv_iff.mpr hA

lemma posDef_inv_inv {A : Matrix n n ℝ} (hA : A.PosDef) : (A⁻¹)⁻¹ = A := by
  have h1 := posDef_mul_inv_cancel hA
  have h2 := posDef_inv_mul_cancel (posDef_inv hA)
  calc (A⁻¹)⁻¹ = (A⁻¹)⁻¹ * 1 := by simp
    _ = (A⁻¹)⁻¹ * (A⁻¹ * A) := by rw [posDef_inv_mul_cancel hA]
    _ = ((A⁻¹)⁻¹ * A⁻¹) * A := by rw [Matrix.mul_assoc]
    _ = 1 * A := by rw [posDef_inv_mul_cancel (posDef_inv hA)]
    _ = A := by simp

lemma posSemidef_congr {A : Matrix n n ℝ} (hA : A.PosSemidef) (T : Matrix m n ℝ) :
    (T * A * Tᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same T

lemma posSemidef_congr_left {A : Matrix n n ℝ} (hA : A.PosSemidef) (T : Matrix n m ℝ) :
    (Tᵀ * A * T).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same T

lemma posDef_congr_of_isUnit {A : Matrix n n ℝ} (hA : A.PosDef) {T : Matrix n n ℝ}
    (hT : IsUnit T) : (T * A * Tᵀ).PosDef := by
  have hT' : Function.Injective (Tᵀ).mulVec := by
    have hTu : IsUnit Tᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det] at hT ⊢
      simpa [Matrix.det_transpose] using hT
    intro x y hxy
    have := congrArg (Tᵀ⁻¹ *ᵥ ·) hxy
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hTu),
      Matrix.one_mulVec] at this
    exact this
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    have h1 : (T * A * Tᵀ)ᵀ = T * A * Tᵀ := by
      simp [Matrix.transpose_mul, posDef_isSymm hA, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using congrFun (congrFun h1 i) j
  · have hTx : Tᵀ *ᵥ x ≠ 0 := fun h0 => hx (hT' (by simpa using h0))
    have hpos := hA.dotProduct_mulVec_pos hTx
    have heq : x ⬝ᵥ ((T * A * Tᵀ) *ᵥ x) = (Tᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Tᵀ *ᵥ x)) := by
      calc x ⬝ᵥ ((T * A * Tᵀ) *ᵥ x) = x ⬝ᵥ (T *ᵥ (A *ᵥ (Tᵀ *ᵥ x))) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Tᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Tᵀ *ᵥ x)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simpa [star_trivial, heq] using hpos

lemma posDef_smul_one {c : ℝ} (hc : 0 < c) : (c • (1 : Matrix n n ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; simp [Matrix.conjTranspose, Matrix.one_apply, eq_comm]
  · intro x hx
    simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hxx : 0 < x ⬝ᵥ x := by
      have : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      rcases this with ⟨i, hi⟩
      calc 0 < x i * x i := mul_self_pos.mpr hi
        _ ≤ ∑ j, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
        _ = x ⬝ᵥ x := rfl
    exact mul_pos hc hxx

lemma posSemidef_smul_one {c : ℝ} (hc : 0 ≤ c) : (c • (1 : Matrix n n ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; simp [Matrix.conjTranspose, Matrix.one_apply, eq_comm]
  · intro x
    simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

lemma posSemidef_add_posDef {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, ?_⟩
  intro x hx
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have h1 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_nonneg x
  have h2 : 0 < x ⬝ᵥ (B *ᵥ x) := by simpa using hB.dotProduct_mulVec_pos hx
  linarith

lemma posDef_add_posSemidef {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).PosDef := by
  rw [add_comm]; exact posSemidef_add_posDef hB hA

lemma posDef_add_posDef {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A + B).PosDef :=
  posDef_add_posSemidef hA hB.posSemidef

/-- Symmetric PSD square root via the spectral theorem. -/
noncomputable def posSemidefSqrt {A : Matrix n n ℝ} (hA : A.PosSemidef) : Matrix n n ℝ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
    Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
    (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ))

lemma posSemidefSqrt_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (posSemidefSqrt hA).PosSemidef := by
  unfold posSemidefSqrt
  have hd : (Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact Real.sqrt_nonneg _
  simpa [Matrix.star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)

lemma posSemidefSqrt_sq {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    posSemidefSqrt hA * posSemidefSqrt hA = A := by
  unfold posSemidefSqrt
  set U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  set D : Matrix n n ℝ := Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hDD : D * D = Matrix.diagonal (fun i => hA.isHermitian.eigenvalues i) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  calc (U * D * star U) * (U * D * star U)
      = U * D * (star U * U) * D * star U := by simp [Matrix.mul_assoc]
    _ = U * (D * D) * star U := by rw [hUU]; simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => hA.isHermitian.eigenvalues i) * star U := by rw [hDD]
    _ = A := by
      have hspec := hA.isHermitian.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id] using hspec.symm

lemma posDefSqrt_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    (posSemidefSqrt hA.posSemidef).PosDef := by
  unfold posSemidefSqrt
  have hd : (Matrix.diagonal (fun i => Real.sqrt (hA.posSemidef.isHermitian.eigenvalues i))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; exact Real.sqrt_pos.mpr (hA.eigenvalues_pos i)
  have hU : IsUnit (hA.posSemidef.isHermitian.eigenvectorUnitary : Matrix n n ℝ) := by
    refine ⟨⟨(hA.posSemidef.isHermitian.eigenvectorUnitary : Matrix n n ℝ),
      star (hA.posSemidef.isHermitian.eigenvectorUnitary : Matrix n n ℝ),
      Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩, rfl⟩
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using posDef_congr_of_isUnit hd hU

/-- Trace of a product of two PSD matrices is nonnegative. -/
lemma trace_mul_nonneg {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  set S := posSemidefSqrt hA
  have hSS : S * S = A := posSemidefSqrt_sq hA
  have hSt : Sᵀ = S := posSemidef_isSymm (posSemidefSqrt_posSemidef hA)
  have hSBS : (S * B * S).PosSemidef := by
    simpa [hSt] using posSemidef_congr hB S
  have htr : (A * B).trace = (S * B * S).trace := by
    calc (A * B).trace = (S * S * B).trace := by rw [hSS]
      _ = (S * (S * B)).trace := by rw [Matrix.mul_assoc]
      _ = (S * B * S).trace := Matrix.trace_mul_comm S (S * B)
  rw [htr]
  exact hSBS.trace_nonneg

/-- For PSD `A, B`, `tr(A B) = 0` implies `A * B = 0`. -/
lemma mul_eq_zero_of_trace_mul_eq_zero {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) : A * B = 0 := by
  set SA := posSemidefSqrt hA
  set SB := posSemidefSqrt hB
  have hSAt : SAᵀ = SA := posSemidef_isSymm (posSemidefSqrt_posSemidef hA)
  have hSBt : SBᵀ = SB := posSemidef_isSymm (posSemidefSqrt_posSemidef hB)
  have htr2 : ((SA * SB) * (SA * SB)ᴴ).trace = 0 := by
    have : (SA * SB) * (SA * SB)ᴴ = SA * B * SA := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hSAt, hSBt,
        Matrix.mul_assoc, ← Matrix.mul_assoc SB SB SA, posSemidefSqrt_sq hB, Matrix.mul_assoc]
    rw [this]
    calc (SA * B * SA).trace = (SA * (SA * B)).trace := (Matrix.trace_mul_comm SA (SA * B)).symm
      _ = (SA * SA * B).trace := by rw [Matrix.mul_assoc]
      _ = (A * B).trace := by rw [posSemidefSqrt_sq hA]
      _ = 0 := htr
  have hSASB : SA * SB = 0 := (Matrix.trace_mul_conjTranspose_self_eq_zero_iff (A := SA * SB)).mp htr2
  calc A * B = (SA * SA) * (SB * SB) := by rw [posSemidefSqrt_sq hA, posSemidefSqrt_sq hB]
    _ = SA * (SA * SB) * SB := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hSASB]; simp

/-- Loewner antotonicity of matrix inverse: `0 ≺ X ≼ Y → Y⁻¹ ≼ X⁻¹`. -/
lemma posDef_inv_le_inv_of_le {X Y : Matrix n n ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hXY : (Y - X).PosSemidef) :
    (X⁻¹ - Y⁻¹).PosSemidef := by
  have h1 : (X⁻¹ - Y⁻¹) = Y⁻¹ * (Y - X) * Y⁻¹ +
      (X⁻¹ - Y⁻¹) * X * (X⁻¹ - Y⁻¹) := by
    have hXX : X⁻¹ * X = 1 := posDef_inv_mul_cancel hX
    have hXX' : X * X⁻¹ = 1 := posDef_mul_inv_cancel hX
    have hYY : Y⁻¹ * Y = 1 := posDef_inv_mul_cancel hY
    have hYY' : Y * Y⁻¹ = 1 := posDef_mul_inv_cancel hY
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hXX, hXX', hYY, hYY',
      Matrix.mul_one, Matrix.one_mul]
    abel
  rw [h1]
  have hYinvT : (Y⁻¹)ᵀ = Y⁻¹ := posDef_isSymm (posDef_inv hY)
  have hdiffT : (X⁻¹ - Y⁻¹)ᵀ = X⁻¹ - Y⁻¹ := by
    rw [Matrix.transpose_sub, posDef_isSymm (posDef_inv hX), hYinvT]
  have hp1 : (Y⁻¹ * (Y - X) * Y⁻¹).PosSemidef := by
    simpa [hYinvT] using posSemidef_congr hXY Y⁻¹
  have hp2 : ((X⁻¹ - Y⁻¹) * X * (X⁻¹ - Y⁻¹)).PosSemidef := by
    simpa [hdiffT] using posSemidef_congr hX.posSemidef (X⁻¹ - Y⁻¹)
  exact hp1.add hp2

/-- Strict Loewner antotonicity of matrix inverse: `0 ≺ X ≺ Y → Y⁻¹ ≺ X⁻¹`. -/
lemma posDef_inv_lt_inv_of_lt {X Y : Matrix n n ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hXY : (Y - X).PosDef) :
    (X⁻¹ - Y⁻¹).PosDef := by
  have h1 : (X⁻¹ - Y⁻¹) = Y⁻¹ * (Y - X) * Y⁻¹ +
      (X⁻¹ - Y⁻¹) * X * (X⁻¹ - Y⁻¹) := by
    have hXX : X⁻¹ * X = 1 := posDef_inv_mul_cancel hX
    have hXX' : X * X⁻¹ = 1 := posDef_mul_inv_cancel hX
    have hYY : Y⁻¹ * Y = 1 := posDef_inv_mul_cancel hY
    have hYY' : Y * Y⁻¹ = 1 := posDef_mul_inv_cancel hY
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hXX, hXX', hYY, hYY',
      Matrix.mul_one, Matrix.one_mul]
    abel
  rw [h1]
  have hYinvT : (Y⁻¹)ᵀ = Y⁻¹ := posDef_isSymm (posDef_inv hY)
  have hdiffT : (X⁻¹ - Y⁻¹)ᵀ = X⁻¹ - Y⁻¹ := by
    rw [Matrix.transpose_sub, posDef_isSymm (posDef_inv hX), hYinvT]
  have hp1 : (Y⁻¹ * (Y - X) * Y⁻¹).PosDef := by
    simpa [hYinvT] using posDef_congr_of_isUnit hXY (posDef_isUnit (posDef_inv hY))
  have hp2 : ((X⁻¹ - Y⁻¹) * X * (X⁻¹ - Y⁻¹)).PosSemidef := by
    simpa [hdiffT] using posSemidef_congr hX.posSemidef (X⁻¹ - Y⁻¹)
  exact posDef_add_posSemidef hp1 hp2

/-- Matrix convexity of `X ↦ X⁻¹` on PD matrices via exact algebraic identity. -/
lemma posDef_inv_convex {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (((1 - t) • X⁻¹ + t • Y⁻¹) - ((1 - t) • X + t • Y)⁻¹).PosSemidef := by
  set Z := (1 - t) • X + t • Y
  have hZ : Z.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · have hZt : Zᵀ = Z := by
        simp [Z, Matrix.transpose_add, Matrix.transpose_smul, posDef_isSymm hX, posDef_isSymm hY]
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hZt
    · intro v hv
      simp only [Z, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have hx : 0 < v ⬝ᵥ (X *ᵥ v) := by simpa using hX.dotProduct_mulVec_pos hv
      have hy : 0 < v ⬝ᵥ (Y *ᵥ v) := by simpa using hY.dotProduct_mulVec_pos hv
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · linarith
      · have : 0 ≤ (1 - t) * (v ⬝ᵥ (X *ᵥ v)) := mul_nonneg (by linarith) hx.le
        have : 0 < t * (v ⬝ᵥ (Y *ᵥ v)) := mul_pos htpos hy
        linarith
  have hZinv : Z⁻¹.PosDef := posDef_inv hZ
  have hid : ((1 - t) • X⁻¹ + t • Y⁻¹) - Z⁻¹ =
      (1 - t) • ((X⁻¹ - Z⁻¹) * X * (X⁻¹ - Z⁻¹)) +
      t • ((Y⁻¹ - Z⁻¹) * Y * (Y⁻¹ - Z⁻¹)) := by
    have hXX : X⁻¹ * X = 1 := posDef_inv_mul_cancel hX
    have hXX' : X * X⁻¹ = 1 := posDef_mul_inv_cancel hX
    have hYY : Y⁻¹ * Y = 1 := posDef_inv_mul_cancel hY
    have hYY' : Y * Y⁻¹ = 1 := posDef_mul_inv_cancel hY
    have hZZ' : Z⁻¹ * Z * Z⁻¹ = Z⁻¹ := by
      rw [posDef_inv_mul_cancel hZ, Matrix.one_mul]
    have h1 : (X⁻¹ - Z⁻¹) * X * (X⁻¹ - Z⁻¹) = X⁻¹ - 2 • Z⁻¹ + Z⁻¹ * X * Z⁻¹ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hXX, hXX',
        Matrix.mul_one, Matrix.one_mul, two_smul]
      abel
    have h2 : (Y⁻¹ - Z⁻¹) * Y * (Y⁻¹ - Z⁻¹) = Y⁻¹ - 2 • Z⁻¹ + Z⁻¹ * Y * Z⁻¹ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hYY, hYY',
        Matrix.mul_one, Matrix.one_mul, two_smul]
      abel
    rw [h1, h2]
    have hlin : (1 - t) • (Z⁻¹ * X * Z⁻¹) + t • (Z⁻¹ * Y * Z⁻¹) = Z⁻¹ := by
      calc (1 - t) • (Z⁻¹ * X * Z⁻¹) + t • (Z⁻¹ * Y * Z⁻¹)
          = Z⁻¹ * ((1 - t) • X + t • Y) * Z⁻¹ := by
            simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = Z⁻¹ * Z * Z⁻¹ := rfl
        _ = Z⁻¹ := hZZ'
    calc ((1 - t) • X⁻¹ + t • Y⁻¹) - Z⁻¹
        = ((1 - t) • X⁻¹ + t • Y⁻¹) - (2 • Z⁻¹) + Z⁻¹ := by
          rw [two_smul]; abel
      _ = ((1 - t) • X⁻¹ + t • Y⁻¹) - ((1 - t) • (2 • Z⁻¹) + t • (2 • Z⁻¹)) +
          ((1 - t) • (Z⁻¹ * X * Z⁻¹) + t • (Z⁻¹ * Y * Z⁻¹)) := by
          rw [← add_smul, sub_add_cancel, one_smul, hlin]
      _ = (1 - t) • (X⁻¹ - 2 • Z⁻¹ + Z⁻¹ * X * Z⁻¹) +
          t • (Y⁻¹ - 2 • Z⁻¹ + Z⁻¹ * Y * Z⁻¹) := by
          simp only [smul_add, smul_sub]
          abel
  rw [hid]
  have hp1 : ((X⁻¹ - Z⁻¹) * X * (X⁻¹ - Z⁻¹)).PosSemidef := by
    have hT : (X⁻¹ - Z⁻¹)ᵀ = X⁻¹ - Z⁻¹ := by
      rw [Matrix.transpose_sub, posDef_isSymm (posDef_inv hX), posDef_isSymm hZinv]
    simpa [hT] using posSemidef_congr hX.posSemidef (X⁻¹ - Z⁻¹)
  have hp2 : ((Y⁻¹ - Z⁻¹) * Y * (Y⁻¹ - Z⁻¹)).PosSemidef := by
    have hT : (Y⁻¹ - Z⁻¹)ᵀ = Y⁻¹ - Z⁻¹ := by
      rw [Matrix.transpose_sub, posDef_isSymm (posDef_inv hY), posDef_isSymm hZinv]
    simpa [hT] using posSemidef_congr hY.posSemidef (Y⁻¹ - Z⁻¹)
  exact (hp1.smul (by linarith : 0 ≤ 1 - t)).add (hp2.smul ht0)

/-- Fundamental log-det inequality: for `M ≻ 0`, `log |M| ≤ tr(M - I)`. -/
lemma log_det_le_trace_sub_one {M : Matrix n n ℝ} (hM : M.PosDef) :
    Real.log M.det ≤ (M - 1).trace := by
  have hdet : M.det = ∏ i, hM.isHermitian.eigenvalues i := hM.isHermitian.det_eq_prod_eigenvalues
  have htr : M.trace = ∑ i, hM.isHermitian.eigenvalues i := hM.isHermitian.trace_eq_sum_eigenvalues
  rw [hdet, Real.log_prod (fun i _ => (hM.eigenvalues_pos i).ne')]
  rw [Matrix.trace_sub, htr, Matrix.trace_one, Fintype.card_eq_sum_ones, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa using Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)

/-- Concavity of `log det`: for `X, Y ≻ 0`, `log |X| - log |Y| ≤ tr(Y⁻¹ (X - Y))`. -/
lemma log_det_sub_le_trace {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    Real.log X.det - Real.log Y.det ≤ (Y⁻¹ * (X - Y)).trace := by
  set S := posSemidefSqrt (posDef_inv hY).posSemidef
  have hS : S.PosDef := posDefSqrt_posDef (posDef_inv hY)
  have hSt : Sᵀ = S := posDef_isSymm hS
  have hSS : S * S = Y⁻¹ := posSemidefSqrt_sq (posDef_inv hY).posSemidef
  set M := S * X * S
  have hM : M.PosDef := by
    simpa [M, hSt] using posDef_congr_of_isUnit hX (posDef_isUnit hS)
  have hdetM : M.det = X.det / Y.det := by
    calc M.det = S.det * X.det * S.det := by simp [M, Matrix.det_mul]
      _ = (S.det * S.det) * X.det := by ring
      _ = (S * S).det * X.det := by rw [Matrix.det_mul]
      _ = Y⁻¹.det * X.det := by rw [hSS]
      _ = X.det / Y.det := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_inv_mul]
  have hlogM : Real.log M.det = Real.log X.det - Real.log Y.det := by
    rw [hdetM, Real.log_div hX.det_pos.ne' hY.det_pos.ne']
  have htrM : (M - 1).trace = (Y⁻¹ * (X - Y)).trace := by
    have htr1 : M.trace = (Y⁻¹ * X).trace := by
      calc M.trace = (S * (X * S)).trace := by simp only [M, Matrix.mul_assoc]
        _ = (X * S * S).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (X * Y⁻¹).trace := by rw [Matrix.mul_assoc, hSS]
        _ = (Y⁻¹ * X).trace := Matrix.trace_mul_comm X Y⁻¹
    rw [Matrix.trace_sub, htr1, Matrix.mul_sub, Matrix.trace_sub, posDef_inv_mul_cancel hY]
  rw [← hlogM, ← htrM]
  exact log_det_le_trace_sub_one hM

end BasicPosDef

section BlockHelpers

variable {d₁ d₂ : ℕ}

lemma blockDiag_isHermitian_iff {A : Matrix (Fin d₁) (Fin d₁) ℝ} {B : Matrix (Fin d₂) (Fin d₂) ℝ} :
    (blockDiag A B).IsHermitian ↔ A.IsHermitian ∧ B.IsHermitian := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      have := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
      simpa [blockDiag, Matrix.conjTranspose] using this
    · ext i j
      have := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
      simpa [blockDiag, Matrix.conjTranspose] using this
  · rintro ⟨hA, hB⟩
    have hAt : Aᵀ = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
    have hBt : Bᵀ = B := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
    have hT : (blockDiag A B)ᵀ = blockDiag A B := by
      simp [blockDiag, Matrix.fromBlocks_transpose, hAt, hBt]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hT

lemma blockDiag_posSemidef_iff {A : Matrix (Fin d₁) (Fin d₁) ℝ} {B : Matrix (Fin d₂) (Fin d₂) ℝ} :
    (blockDiag A B).PosSemidef ↔ A.PosSemidef ∧ B.PosSemidef := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 : (blockDiag A B).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
      rw [← h1]; exact h.submatrix Sum.inl
    · have h2 : (blockDiag A B).submatrix Sum.inr Sum.inr = B := by ext i j; rfl
      rw [← h2]; exact h.submatrix Sum.inr
  · rintro ⟨hA, hB⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨blockDiag_isHermitian_iff.mpr ⟨hA.isHermitian, hB.isHermitian⟩, ?_⟩
    intro x
    have h1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
      simpa using hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
      simpa using hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    have heq : x ⬝ᵥ (blockDiag A B *ᵥ x) =
        (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
      simp [blockDiag, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
    simpa [star_trivial, heq] using add_nonneg h1 h2

lemma blockDiag_posDef_iff {A : Matrix (Fin d₁) (Fin d₁) ℝ} {B : Matrix (Fin d₂) (Fin d₂) ℝ} :
    (blockDiag A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 : (blockDiag A B).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
      rw [← h1]; exact h.submatrix Sum.inl_injective
    · have h2 : (blockDiag A B).submatrix Sum.inr Sum.inr = B := by ext i j; rfl
      rw [← h2]; exact h.submatrix Sum.inr_injective
  · rintro ⟨hA, hB⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨blockDiag_isHermitian_iff.mpr ⟨hA.isHermitian, hB.isHermitian⟩, ?_⟩
    intro x hx
    have heq : x ⬝ᵥ (blockDiag A B *ᵥ x) =
        (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
      simp [blockDiag, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
    simp only [star_trivial, heq]
    by_cases h1 : x ∘ Sum.inl = 0
    · have h2 : x ∘ Sum.inr ≠ 0 := by
        intro h2; apply hx; ext i; cases i with
        | inl j => exact congrFun h1 j
        | inr j => exact congrFun h2 j
      have ha : (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) = 0 := by simp [h1]
      have hb : 0 < (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
        simpa using hB.dotProduct_mulVec_pos h2
      linarith
    · have ha : 0 < (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
        simpa using hA.dotProduct_mulVec_pos h1
      have hb : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
        simpa using hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
      linarith

lemma blockDiag_det (A : Matrix (Fin d₁) (Fin d₁) ℝ) (B : Matrix (Fin d₂) (Fin d₂) ℝ) :
    (blockDiag A B).det = A.det * B.det :=
  Matrix.det_fromBlocks_zero₁₂ A 0 B

lemma blockDiag_inv_of_posDef {A : Matrix (Fin d₁) (Fin d₁) ℝ} {B : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (blockDiag A B)⁻¹ = blockDiag A⁻¹ B⁻¹ := by
  have hAB : (blockDiag A B).PosDef := blockDiag_posDef_iff.mpr ⟨hA, hB⟩
  have hmul : blockDiag A B * blockDiag A⁻¹ B⁻¹ = 1 := by
    simp [blockDiag, Matrix.fromBlocks_multiply, posDef_mul_inv_cancel hA,
      posDef_mul_inv_cancel hB, Matrix.fromBlocks_one]
  calc (blockDiag A B)⁻¹ = (blockDiag A B)⁻¹ * 1 := by simp
    _ = (blockDiag A B)⁻¹ * (blockDiag A B * blockDiag A⁻¹ B⁻¹) := by rw [hmul]
    _ = ((blockDiag A B)⁻¹ * blockDiag A B) * blockDiag A⁻¹ B⁻¹ := by rw [Matrix.mul_assoc]
    _ = blockDiag A⁻¹ B⁻¹ := by rw [posDef_inv_mul_cancel hAB, Matrix.one_mul]

lemma IsBlockDiag.inv_of_posDef {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : IsBlockDiag X) (hXpd : X.PosDef) : IsBlockDiag X⁻¹ := by
  rw [hX.eq_blockDiag] at hXpd ⊢
  obtain ⟨h1, h2⟩ := blockDiag_posDef_iff.mp hXpd
  rw [blockDiag_inv_of_posDef h1 h2]
  exact isBlockDiag_blockDiag _ _

lemma posDef_toBlocks₁₁ {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ} (hX : X.PosDef) :
    X.toBlocks₁₁.PosDef := by
  have h1 : X.toBlocks₁₁ = X.submatrix Sum.inl Sum.inl := by ext i j; rfl
  rw [h1]; exact hX.submatrix Sum.inl_injective

lemma posDef_toBlocks₂₂ {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ} (hX : X.PosDef) :
    X.toBlocks₂₂.PosDef := by
  have h1 : X.toBlocks₂₂ = X.submatrix Sum.inr Sum.inr := by ext i j; rfl
  rw [h1]; exact hX.submatrix Sum.inr_injective

lemma posSemidef_toBlocks₁₁ {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ} (hX : X.PosSemidef) :
    X.toBlocks₁₁.PosSemidef := by
  have h1 : X.toBlocks₁₁ = X.submatrix Sum.inl Sum.inl := by ext i j; rfl
  rw [h1]; exact hX.submatrix Sum.inl

lemma posSemidef_toBlocks₂₂ {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ} (hX : X.PosSemidef) :
    X.toBlocks₂₂.PosSemidef := by
  have h1 : X.toBlocks₂₂ = X.submatrix Sum.inr Sum.inr := by ext i j; rfl
  rw [h1]; exact hX.submatrix Sum.inr

lemma bd_mul_left_of_blockDiag {G X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hG : IsBlockDiag G) : bd (G * X) = G * bd X := by
  conv_lhs => rw [hG.eq_blockDiag, ← Matrix.fromBlocks_toBlocks X]
  conv_rhs => rw [hG.eq_blockDiag]
  simp [bd, blockDiag, Matrix.fromBlocks_multiply]

lemma bd_mul_right_of_blockDiag {X G : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hG : IsBlockDiag G) : bd (X * G) = bd X * G := by
  conv_lhs => rw [hG.eq_blockDiag, ← Matrix.fromBlocks_toBlocks X]
  conv_rhs => rw [hG.eq_blockDiag]
  simp [bd, blockDiag, Matrix.fromBlocks_multiply]

lemma trace_mul_bd_eq {A H : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hH : IsBlockDiag H) : (bd A * H).trace = (A * H).trace := by
  conv_lhs => rw [hH.eq_blockDiag]
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks A, hH.eq_blockDiag]
  simp [bd, blockDiag, Matrix.fromBlocks_multiply, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- Strict Schur complement (1,1) for real symmetric block matrices. -/
lemma posDef_fromBlocks₁₁_iff {A : Matrix (Fin d₁) (Fin d₁) ℝ} {B : Matrix (Fin d₁) (Fin d₂) ℝ}
    {D : Matrix (Fin d₂) (Fin d₂) ℝ} (hA : A.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  have hAt : Aᵀ = A := posDef_isSymm hA
  have hAinvt : A⁻¹ᵀ = A⁻¹ := posDef_isSymm (posDef_inv hA)
  set U : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
    Matrix.fromBlocks 1 0 (-(Bᵀ * A⁻¹)) 1
  have hU : IsUnit U := by
    refine ⟨⟨U, Matrix.fromBlocks 1 0 (Bᵀ * A⁻¹) 1, ?_, ?_⟩, rfl⟩ <;>
      simp [U, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hfac : U * Matrix.fromBlocks A B Bᵀ D * Uᵀ =
      blockDiag A (D - Bᵀ * A⁻¹ * B) := by
    simp only [U, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, hAinvt,
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, add_zero, blockDiag]
    congr 1
    · rw [← Matrix.mul_assoc, posDef_mul_inv_cancel hA, Matrix.one_mul, neg_add_cancel]
    · simp [Matrix.mul_assoc, posDef_inv_mul_cancel hA]
    · simp only [Matrix.mul_assoc, posDef_inv_mul_cancel hA, Matrix.mul_one, neg_add_cancel,
        Matrix.zero_mul, neg_zero, zero_add]
      rw [← Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  constructor
  · intro hM
    have hD := posDef_congr_of_isUnit hM hU
    rw [hfac, blockDiag_posDef_iff] at hD
    exact hD.2
  · intro hS
    have hBD : (blockDiag A (D - Bᵀ * A⁻¹ * B)).PosDef := blockDiag_posDef_iff.mpr ⟨hA, hS⟩
    have hUinv : IsUnit (Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) := by
      refine ⟨⟨Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ), U, ?_, ?_⟩, rfl⟩ <;>
        simp [U, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hM := posDef_congr_of_isUnit hBD hUinv
    have hback : Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) *
        (U * Matrix.fromBlocks A B Bᵀ D * Uᵀ) *
        (Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ))ᵀ = Matrix.fromBlocks A B Bᵀ D := by
      have hL : Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) * U = 1 := by
        simp [U, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
      have hR : Uᵀ * (Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ))ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
      calc Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) * (U * Matrix.fromBlocks A B Bᵀ D * Uᵀ) *
            (Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ))ᵀ
          = (Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) * U) * Matrix.fromBlocks A B Bᵀ D *
            (Uᵀ * (Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 (Bᵀ * A⁻¹) (1 : Matrix (Fin d₂) (Fin d₂) ℝ))ᵀ) := by simp [Matrix.mul_assoc]
        _ = Matrix.fromBlocks A B Bᵀ D := by rw [hL, hR]; simp
    rwa [← hfac, hback] at hM

/-- Strict Schur complement (2,2) for real symmetric block matrices. -/
lemma posDef_fromBlocks₂₂_iff {A : Matrix (Fin d₁) (Fin d₁) ℝ} {B : Matrix (Fin d₁) (Fin d₂) ℝ}
    {D : Matrix (Fin d₂) (Fin d₂) ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have h1 : (Matrix.fromBlocks A B Bᵀ D).PosDef ↔
      (Matrix.fromBlocks D Bᵀ B A).PosDef := by
    have heq : Matrix.fromBlocks D Bᵀ B A =
        (Matrix.fromBlocks A B Bᵀ D).submatrix (Equiv.sumComm (Fin d₂) (Fin d₁)) (Equiv.sumComm (Fin d₂) (Fin d₁)) := by
      ext i j; cases i <;> cases j <;> simp
    rw [heq]
    constructor
    · intro h; exact h.submatrix (Equiv.sumComm (Fin d₂) (Fin d₁)).injective
    · intro h
      have := h.submatrix (Equiv.sumComm (Fin d₁) (Fin d₂)).injective
      simpa [Matrix.submatrix_submatrix] using this
  rw [h1]
  simpa using posDef_fromBlocks₁₁_iff (B := Bᵀ) (D := A) hD

/-- Key complementarity consequence in Prop. 1: if `M' ≽ 0`, `bd M' = M`, `B` is block-diagonal
PSD, and `M_k B_k = 0`, then `M' * B = 0`. -/
lemma posSemidef_mul_eq_zero_of_bd_mul {M' B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hM' : M'.PosSemidef) (hBbd : IsBlockDiag B)
    (h1 : M'.toBlocks₁₁ * B.toBlocks₁₁ = 0) (h2 : M'.toBlocks₂₂ * B.toBlocks₂₂ = 0) :
    M' * B = 0 := by
  ext i j
  have hcol : M' *ᵥ (fun k => B k j) = 0 := by
    rw [← hM'.dotProduct_mulVec_zero_iff]
    cases j with
    | inl j₁ =>
      have hBj : ∀ k₂ : Fin d₂, B (Sum.inr k₂) (Sum.inl j₁) = 0 := fun k₂ => by
        have := congrFun (congrFun hBbd.2 k₂) j₁; simpa [Matrix.toBlocks₂₁] using this
      have hdot : (fun k => B k (Sum.inl j₁)) ⬝ᵥ (M' *ᵥ fun k => B k (Sum.inl j₁)) =
          (fun k₁ => B.toBlocks₁₁ k₁ j₁) ⬝ᵥ (M'.toBlocks₁₁ *ᵥ fun k₁ => B.toBlocks₁₁ k₁ j₁) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, hBj, Matrix.toBlocks₁₁]
      simpa [star_trivial, hdot] using
        (by
          have hmv : M'.toBlocks₁₁ *ᵥ (fun k₁ => B.toBlocks₁₁ k₁ j₁) = 0 := by
            ext k₁
            have := congrFun (congrFun h1 k₁) j₁
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
          rw [hmv, dotProduct_zero])
    | inr j₂ =>
      have hBj : ∀ k₁ : Fin d₁, B (Sum.inl k₁) (Sum.inr j₂) = 0 := fun k₁ => by
        have := congrFun (congrFun hBbd.1 k₁) j₂; simpa [Matrix.toBlocks₁₂] using this
      have hdot : (fun k => B k (Sum.inr j₂)) ⬝ᵥ (M' *ᵥ fun k => B k (Sum.inr j₂)) =
          (fun k₂ => B.toBlocks₂₂ k₂ j₂) ⬝ᵥ (M'.toBlocks₂₂ *ᵥ fun k₂ => B.toBlocks₂₂ k₂ j₂) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, hBj, Matrix.toBlocks₂₂]
      simpa [star_trivial, hdot] using
        (by
          have hmv : M'.toBlocks₂₂ *ᵥ (fun k₂ => B.toBlocks₂₂ k₂ j₂) = 0 := by
            ext k₂
            have := congrFun (congrFun h2 k₂) j₂
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
          rw [hmv, dotProduct_zero])
  have hi := congrFun hcol i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi

/-- Block-diagonal congruence reduction of any KKT point `(B, L, M)` to normalized coordinates
`E_norm = normE C`, together with pullback of any dual certificate `(M'_norm, G_norm)` back to
a dual certificate `(M', G)` in original coordinates. -/
lemma exists_normalized_kkt_and_cert_pullback
    {S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    {D₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {D₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {B L M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hS : S.PosDef) (hkkt : IsKKTWith S D₁ D₂ B L M) :
    ∃ (T₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (T₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
      (nk : NormalizedKKT d₁ d₂),
      IsUnit T₁ ∧ IsUnit T₂ ∧
      let T := blockDiag T₁ T₂
      let E := (S⁻¹ + B)⁻¹
      T * E * Tᵀ = nk.E ∧
      T⁻¹ᵀ * L * T⁻¹ = nk.L ∧
      T * M * Tᵀ = nk.M ∧
      (∀ M'_n G_n, IsDualCert nk.E nk.L nk.M M'_n G_n →
        IsDualCert E L M (T⁻¹ * M'_n * T⁻¹ᵀ) (T⁻¹ * G_n * T⁻¹ᵀ)) := by
  obtain ⟨⟨hBbd, hBpsd, _, _⟩, hLbd, hLpsd, hMbd, hMpsd, hstat, _, _, _, _⟩ := hkkt
  set P := S⁻¹ + B
  have hP : P.PosDef := posDef_add_posSemidef (posDef_inv hS) hBpsd
  set E := P⁻¹
  have hE : E.PosDef := posDef_inv hP
  have hE11 : E.toBlocks₁₁.PosDef := posDef_toBlocks₁₁ hE
  have hE22 : E.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hE
  set T₁ := posSemidefSqrt (posDef_inv hE11).posSemidef
  set T₂ := posSemidefSqrt (posDef_inv hE22).posSemidef
  have hT₁pd : T₁.PosDef := posDefSqrt_posDef (posDef_inv hE11)
  have hT₂pd : T₂.PosDef := posDefSqrt_posDef (posDef_inv hE22)
  have hT₁u : IsUnit T₁ := posDef_isUnit hT₁pd
  have hT₂u : IsUnit T₂ := posDef_isUnit hT₂pd
  have hT₁t : T₁ᵀ = T₁ := posDef_isSymm hT₁pd
  have hT₂t : T₂ᵀ = T₂ := posDef_isSymm hT₂pd
  have hT₁sq : T₁ * T₁ = E.toBlocks₁₁⁻¹ := posSemidefSqrt_sq (posDef_inv hE11).posSemidef
  have hT₂sq : T₂ * T₂ = E.toBlocks₂₂⁻¹ := posSemidefSqrt_sq (posDef_inv hE22).posSemidef
  set T := blockDiag T₁ T₂
  have hTpd : T.PosDef := blockDiag_posDef_iff.mpr ⟨hT₁pd, hT₂pd⟩
  have hTu : IsUnit T := posDef_isUnit hTpd
  have hTt : Tᵀ = T := posDef_isSymm hTpd
  have hTinv : T⁻¹ = blockDiag T₁⁻¹ T₂⁻¹ := blockDiag_inv_of_posDef hT₁pd hT₂pd
  have hTinvT : T⁻¹ᵀ = T⁻¹ := posDef_isSymm (posDef_inv hTpd)
  -- Normalized blocks
  set C := T₁ * E.toBlocks₁₂ * T₂ᵀ
  set L₁_n := T₁⁻¹ᵀ * L.toBlocks₁₁ * T₁⁻¹
  set L₂_n := T₂⁻¹ᵀ * L.toBlocks₂₂ * T₂⁻¹
  have hEt : Eᵀ = E := posDef_isSymm hE
  have hE21 : E.toBlocks₂₁ = E.toBlocks₁₂ᵀ := by
    ext i j
    have := congrFun (congrFun hEt (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using this.symm
  have hT1E11T1 : T₁ * E.toBlocks₁₁ * T₁ᵀ = 1 := by
    rw [hT₁t]
    have h1 : T₁ * (T₁ * E.toBlocks₁₁ * T₁) = T₁ := by
      calc T₁ * (T₁ * E.toBlocks₁₁ * T₁) = (T₁ * T₁) * E.toBlocks₁₁ * T₁ := by simp [Matrix.mul_assoc]
        _ = E.toBlocks₁₁⁻¹ * E.toBlocks₁₁ * T₁ := by rw [hT₁sq]
        _ = T₁ := by rw [posDef_inv_mul_cancel hE11, Matrix.one_mul]
    calc T₁ * E.toBlocks₁₁ * T₁ = T₁⁻¹ * (T₁ * (T₁ * E.toBlocks₁₁ * T₁)) := by
          rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hT₁pd, Matrix.one_mul]
      _ = T₁⁻¹ * T₁ := by rw [h1]
      _ = 1 := posDef_inv_mul_cancel hT₁pd
  have hT2E22T2 : T₂ * E.toBlocks₂₂ * T₂ᵀ = 1 := by
    rw [hT₂t]
    have h2 : T₂ * (T₂ * E.toBlocks₂₂ * T₂) = T₂ := by
      calc T₂ * (T₂ * E.toBlocks₂₂ * T₂) = (T₂ * T₂) * E.toBlocks₂₂ * T₂ := by simp [Matrix.mul_assoc]
        _ = E.toBlocks₂₂⁻¹ * E.toBlocks₂₂ * T₂ := by rw [hT₂sq]
        _ = T₂ := by rw [posDef_inv_mul_cancel hE22, Matrix.one_mul]
    calc T₂ * E.toBlocks₂₂ * T₂ = T₂⁻¹ * (T₂ * (T₂ * E.toBlocks₂₂ * T₂)) := by
          rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hT₂pd, Matrix.one_mul]
      _ = T₂⁻¹ * T₂ := by rw [h2]
      _ = 1 := posDef_inv_mul_cancel hT₂pd
  have hTET : T * E * Tᵀ = normE C := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks E]
    simp only [T, blockDiag, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hT1E11T1, hT2E22T2, hE21, normE, C]
    congr 1
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hEnpd : (normE C).PosDef := by
    rw [← hTET]; exact posDef_congr_of_isUnit hE hTu
  have hL_eq : T⁻¹ᵀ * L * T⁻¹ = blockDiag L₁_n L₂_n := by
    rw [hLbd.eq_blockDiag, hTinv]
    simp [blockDiag, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, L₁_n, L₂_n]
  have hL1psd : L₁_n.PosSemidef := posSemidef_congr (posSemidef_toBlocks₁₁ hLpsd) T₁⁻¹ᵀ
  have hL2psd : L₂_n.PosSemidef := posSemidef_congr (posSemidef_toBlocks₂₂ hLpsd) T₂⁻¹ᵀ
  -- Check normalized KKT equation: T * (bd(E L E) + M) * Tᵀ = T * bd(E) * Tᵀ
  have hstat_n : bd (normE C * blockDiag L₁_n L₂_n * normE C) + T * M * Tᵀ =
      bd (normE C) := by
    have hELE : T * (E * L * E) * Tᵀ = normE C * blockDiag L₁_n L₂_n * normE C := by
      rw [← hTET, ← hL_eq, hTt, hTinvT]
      have hTT : T * T⁻¹ = 1 := posDef_mul_inv_cancel hTpd
      have hTT' : T⁻¹ * T = 1 := posDef_inv_mul_cancel hTpd
      calc T * (E * L * E) * T
          = (T * E * T) * (T⁻¹ * L * T⁻¹) * (T * E * T) := by
            simp only [Matrix.mul_assoc, hTT, Matrix.mul_one,
              show T * (T⁻¹ * (L * (T⁻¹ * (T * (E * T))))) = L * (E * T) by
                simp only [← Matrix.mul_assoc, hTT, hTT', Matrix.one_mul]]
        _ = (T * E * T) * (T⁻¹ * L * T⁻¹) * (T * E * T) := rfl
    have hTbd : IsBlockDiag T := isBlockDiag_blockDiag _ _
    have hTbdT : IsBlockDiag Tᵀ := hTbd.transpose
    have h1 : bd (T * (E * L * E) * Tᵀ) = T * bd (E * L * E) * Tᵀ := by
      rw [bd_mul_right_of_blockDiag hTbdT, bd_mul_left_of_blockDiag hTbd]
    have h2 : bd (T * E * Tᵀ) = T * bd E * Tᵀ := by
      rw [bd_mul_right_of_blockDiag hTbdT, bd_mul_left_of_blockDiag hTbd]
    rw [← hELE, h1, ← hTET, h2, ← Matrix.add_mul, ← Matrix.mul_add, hstat]
  have hM_n_eq : T * M * Tᵀ = blockDiag (1 - L₁_n - C * L₂_n * Cᵀ) (1 - L₂_n - Cᵀ * L₁_n * C) := by
    have hcalc : bd (normE C * blockDiag L₁_n L₂_n * normE C) =
        blockDiag (L₁_n + C * L₂_n * Cᵀ) (L₂_n + Cᵀ * L₁_n * C) := by
      simp only [bd, normE, blockDiag, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]
      congr 1
      change Cᵀ * (L₁_n * C) + L₂_n = L₂_n + Cᵀ * (L₁_n * C); exact add_comm _ _
    have hbdE : bd (normE C) = blockDiag 1 1 := by simp [bd, normE, blockDiag]
    rw [hcalc, hbdE] at hstat_n
    have hsub : T * M * Tᵀ = blockDiag 1 1 - blockDiag (L₁_n + C * L₂_n * Cᵀ) (L₂_n + Cᵀ * L₁_n * C) :=
      eq_sub_of_add_eq' hstat_n
    rw [hsub]
    ext i j; cases i <;> cases j <;> simp [blockDiag, sub_sub, Matrix.one_apply]
  have hTMpsd : (T * M * Tᵀ).PosSemidef := posSemidef_congr hMpsd T
  rw [hM_n_eq, blockDiag_posSemidef_iff] at hTMpsd
  let nk : NormalizedKKT d₁ d₂ :=
    { C := C
      L₁ := L₁_n
      L₂ := L₂_n
      hE := hEnpd
      hL₁ := hL1psd
      hL₂ := hL2psd
      hM₁ := hTMpsd.1
      hM₂ := hTMpsd.2 }
  refine ⟨T₁, T₂, nk, hT₁u, hT₂u, hTET, hL_eq, hM_n_eq, ?_⟩
  intro M'_n G_n ⟨hM'psd, hbdM', hGbd, hGpd, hEGpd, hCertPsd⟩
  have hTinv_u : IsUnit T⁻¹ := posDef_isUnit (posDef_inv hTpd)
  have hTinv_bd : IsBlockDiag T⁻¹ := isBlockDiag_blockDiag _ _ |> fun h => by rwa [hTinv]
  have hTinvT_bd : IsBlockDiag T⁻¹ᵀ := hTinv_bd.transpose
  have hbackE : T⁻¹ * nk.E * T⁻¹ᵀ = E := by
    change T⁻¹ * normE C * T⁻¹ᵀ = E
    rw [← hTET, hTt, hTinvT]
    simp only [Matrix.mul_assoc, posDef_mul_inv_cancel hTpd, Matrix.mul_one]
    rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hTpd, Matrix.one_mul]
  have hbackM : T⁻¹ * nk.M * T⁻¹ᵀ = M := by
    change T⁻¹ * blockDiag (1 - L₁_n - C * L₂_n * Cᵀ) (1 - L₂_n - Cᵀ * L₁_n * C) * T⁻¹ᵀ = M
    rw [← hM_n_eq, hTt, hTinvT]
    simp only [Matrix.mul_assoc, posDef_mul_inv_cancel hTpd, Matrix.mul_one]
    rw [← Matrix.mul_assoc, posDef_inv_mul_cancel hTpd, Matrix.one_mul]
  have hbackELE : T⁻¹ * (nk.E * nk.L * nk.E) * T⁻¹ᵀ = E * L * E := by
    rw [show nk.E = T * E * Tᵀ from hTET.symm, show nk.L = T⁻¹ᵀ * L * T⁻¹ from hL_eq.symm,
      hTt, hTinvT]
    have h1 : T⁻¹ * T = 1 := posDef_inv_mul_cancel hTpd
    have h2 : T * T⁻¹ = 1 := posDef_mul_inv_cancel hTpd
    calc T⁻¹ * (T * E * T * (T⁻¹ * L * T⁻¹) * (T * E * T)) * T⁻¹
        = (T⁻¹ * T) * E * (T * T⁻¹) * L * (T⁻¹ * T) * E * (T * T⁻¹) := by simp [Matrix.mul_assoc]
      _ = E * L * E := by rw [h1, h2]; simp
  refine ⟨posSemidef_congr hM'psd T⁻¹, ?_, ?_, posDef_congr_of_isUnit hGpd hTinv_u, ?_, ?_⟩
  · rw [bd_mul_right_of_blockDiag hTinvT_bd, bd_mul_left_of_blockDiag hTinv_bd, hbdM', hbackM]
  · exact (hTinv_bd.mul hGbd).mul hTinvT_bd
  · have : E - T⁻¹ * G_n * T⁻¹ᵀ = T⁻¹ * (nk.E - G_n) * T⁻¹ᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hbackE]
    rw [this]
    exact posDef_congr_of_isUnit hEGpd hTinv_u
  · have : E * L * E + T⁻¹ * M'_n * T⁻¹ᵀ - E + T⁻¹ * G_n * T⁻¹ᵀ =
        T⁻¹ * (nk.E * nk.L * nk.E + M'_n - nk.E + G_n) * T⁻¹ᵀ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        hbackELE, hbackE]
    rw [this]
    exact posSemidef_congr hCertPsd T⁻¹

end BlockHelpers

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
