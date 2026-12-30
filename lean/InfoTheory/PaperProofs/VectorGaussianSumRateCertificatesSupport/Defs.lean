import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core definitions for vector–scalar Gaussian two-terminal sum-rate certificates

Matches Sections II–V of `paper/vector-gaussian-sum-rate-certificates/main.tex`.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

section BlockMatrices

variable {d₁ d₂ : ℕ}

/-- Block-diagonal matrix `diag(B₁, B₂)` partitioned conformally with `Fin d₁ ⊕ Fin d₂`. -/
def blockDiag (B₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (B₂ : Matrix (Fin d₂) (Fin d₂) ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  Matrix.fromBlocks B₁ 0 0 B₂

/-- Predicate that a partitioned matrix is block diagonal (off-diagonal blocks vanish). -/
def IsBlockDiag (X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : Prop :=
  X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0

/-- The block-diagonal part `bd(X) = diag(X₁₁, X₂₂)`. -/
def bd (X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  blockDiag X.toBlocks₁₁ X.toBlocks₂₂

@[simp] lemma blockDiag_toBlocks₁₁ (B₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (B₂ : Matrix (Fin d₂) (Fin d₂) ℝ) :
    (blockDiag B₁ B₂).toBlocks₁₁ = B₁ := rfl

@[simp] lemma blockDiag_toBlocks₁₂ (B₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (B₂ : Matrix (Fin d₂) (Fin d₂) ℝ) :
    (blockDiag B₁ B₂).toBlocks₁₂ = 0 := rfl

@[simp] lemma blockDiag_toBlocks₂₁ (B₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (B₂ : Matrix (Fin d₂) (Fin d₂) ℝ) :
    (blockDiag B₁ B₂).toBlocks₂₁ = 0 := rfl

@[simp] lemma blockDiag_toBlocks₂₂ (B₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (B₂ : Matrix (Fin d₂) (Fin d₂) ℝ) :
    (blockDiag B₁ B₂).toBlocks₂₂ = B₂ := rfl

lemma isBlockDiag_blockDiag (B₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (B₂ : Matrix (Fin d₂) (Fin d₂) ℝ) :
    IsBlockDiag (blockDiag B₁ B₂) := ⟨rfl, rfl⟩

lemma isBlockDiag_bd (X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    IsBlockDiag (bd X) := isBlockDiag_blockDiag _ _

lemma IsBlockDiag.eq_blockDiag {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : IsBlockDiag X) : X = blockDiag X.toBlocks₁₁ X.toBlocks₂₂ := by
  have h := Matrix.fromBlocks_toBlocks X
  rw [hX.1, hX.2] at h
  exact h.symm

lemma IsBlockDiag.bd_eq {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : IsBlockDiag X) : bd X = X := hX.eq_blockDiag.symm

lemma isBlockDiag_one : IsBlockDiag (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) := by
  constructor <;> ext i j <;> simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]

lemma isBlockDiag_zero : IsBlockDiag (0 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :=
  ⟨rfl, rfl⟩

lemma IsBlockDiag.add {X Y : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : IsBlockDiag X) (hY : IsBlockDiag Y) : IsBlockDiag (X + Y) := by
  rw [hX.eq_blockDiag, hY.eq_blockDiag]
  simp only [blockDiag, Matrix.fromBlocks_add, add_zero]
  exact ⟨rfl, rfl⟩

lemma IsBlockDiag.sub {X Y : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : IsBlockDiag X) (hY : IsBlockDiag Y) : IsBlockDiag (X - Y) := by
  constructor <;> ext i j
  · have hx := congrFun (congrFun hX.1 i) j
    have hy := congrFun (congrFun hY.1 i) j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.sub_apply, Matrix.zero_apply] at hx hy ⊢
    rw [hx, hy, sub_zero]
  · have hx := congrFun (congrFun hX.2 i) j
    have hy := congrFun (congrFun hY.2 i) j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.sub_apply, Matrix.zero_apply] at hx hy ⊢
    rw [hx, hy, sub_zero]

lemma IsBlockDiag.smul {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (c : ℝ) (hX : IsBlockDiag X) : IsBlockDiag (c • X) := by
  rw [hX.eq_blockDiag]
  simp only [blockDiag, Matrix.fromBlocks_smul, smul_zero]
  exact ⟨rfl, rfl⟩

lemma IsBlockDiag.mul {X Y : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : IsBlockDiag X) (hY : IsBlockDiag Y) : IsBlockDiag (X * Y) := by
  rw [hX.eq_blockDiag, hY.eq_blockDiag]
  simp only [blockDiag, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

lemma IsBlockDiag.transpose {X : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ}
    (hX : IsBlockDiag X) : IsBlockDiag Xᵀ := by
  rw [hX.eq_blockDiag]
  simp only [blockDiag, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  exact ⟨rfl, rfl⟩

lemma bd_add (X Y : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    bd (X + Y) = bd X + bd Y := by
  ext i j; cases i <;> cases j <;> simp [bd, blockDiag, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

lemma bd_sub (X Y : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    bd (X - Y) = bd X - bd Y := by
  ext i j; cases i <;> cases j <;> simp [bd, blockDiag, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

/-- Matrix inner product `⟨X, Y⟩ = tr(Xᵀ Y)`. -/
def matInner {n : Type*} [Fintype n] (X Y : Matrix n n ℝ) : ℝ :=
  (Xᵀ * Y).trace

end BlockMatrices

section GaussianProgram

variable {d₁ d₂ : ℕ}

/-- Gaussian sum-rate objective `f(B) = log |Σ| + log |Σ⁻¹ + B|`. -/
noncomputable def gaussianObj (S B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : ℝ :=
  Real.log S.det + Real.log (S⁻¹ + B).det

/-- Feasibility for the Gaussian program (1): `B ∈ 𝔓` and `((Σ⁻¹ + B)⁻¹)_{kk} ≼ D_k`. -/
def IsGaussianFeasible (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : Prop :=
  IsBlockDiag B ∧ B.PosSemidef ∧
    (D₁ - (S⁻¹ + B)⁻¹.toBlocks₁₁).PosSemidef ∧
    (D₂ - (S⁻¹ + B)⁻¹.toBlocks₂₂).PosSemidef

/-- Gaussian Berger–Tung minimum sum rate `R_BT(D₁, D₂) = (1/2) inf_{B feasible} f(B)`. -/
noncomputable def RBT (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ) : ℝ :=
  (1 / 2 : ℝ) * sInf (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B})

/-- Minimum sum rate over strictly positive-definite (nonsingular) Gaussian test channels. -/
noncomputable def RBT_strict (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ) : ℝ :=
  (1 / 2 : ℝ) * sInf (gaussianObj S '' {B | IsGaussianFeasible S D₁ D₂ B ∧ B.PosDef})

/-- Definition 1 (`def:kkt`): `B` is a KKT point of (1) with multipliers `(L, M)`. -/
def IsKKTWith (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (B L M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : Prop :=
  IsGaussianFeasible S D₁ D₂ B ∧
    IsBlockDiag L ∧ L.PosSemidef ∧
    IsBlockDiag M ∧ M.PosSemidef ∧
    let E := (S⁻¹ + B)⁻¹
    bd (E * L * E) + M = bd E ∧
      L.toBlocks₁₁ * (D₁ - E.toBlocks₁₁) = 0 ∧
      L.toBlocks₂₂ * (D₂ - E.toBlocks₂₂) = 0 ∧
      M.toBlocks₁₁ * B.toBlocks₁₁ = 0 ∧
      M.toBlocks₂₂ * B.toBlocks₂₂ = 0

/-- `B` is a KKT point of (1). -/
def IsKKT (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : Prop :=
  ∃ L M, IsKKTWith S D₁ D₂ B L M

/-- Local minimizer of `f(B)` over the feasible set of (1). -/
def IsLocalMinimizer (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : Prop :=
  IsGaussianFeasible S D₁ D₂ B ∧
    ∃ U ∈ nhds B, ∀ B' ∈ U, IsGaussianFeasible S D₁ D₂ B' →
      gaussianObj S B ≤ gaussianObj S B'

/-- Global minimizer of `f(B)` over the feasible set of (1). -/
def IsGlobalMinimizer (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : Prop :=
  IsGaussianFeasible S D₁ D₂ B ∧
    ∀ B', IsGaussianFeasible S D₁ D₂ B' → gaussianObj S B ≤ gaussianObj S B'

end GaussianProgram

section WangChen

variable {d₁ d₂ : ℕ}

/-- Admissible matrix set `𝓩(Σ)`: `Z ≻ 0` and `Σ⁻¹ + Z⁻¹` is block diagonal. -/
def InWCZ (S Z : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : Prop :=
  Z.PosDef ∧ IsBlockDiag (S⁻¹ + Z⁻¹)

/-- Matrix map `h_Z(Y) = Z - Z (Y + Z)⁻¹ Z`. -/
noncomputable def hZ (Z Y : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  Z - Z * (Y + Z)⁻¹ * Z

/-- Wang–Chen objective `F_Z(Y, H)` with `K = (Σ⁻¹ + Z⁻¹)⁻¹`. -/
noncomputable def FZ (S Z Y H : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : ℝ :=
  Real.log ((S + Z).det / (Y + Z).det) +
    Real.log ((S⁻¹ + Z⁻¹)⁻¹.toBlocks₁₁.det / H.toBlocks₁₁.det) +
    Real.log ((S⁻¹ + Z⁻¹)⁻¹.toBlocks₂₂.det / H.toBlocks₂₂.det)

/-- Feasibility for the Wang–Chen convex program (2). -/
def IsWCFeasible (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (Z Y H : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : Prop :=
  Y.PosSemidef ∧ (S - Y).PosSemidef ∧
    (D₁ - Y.toBlocks₁₁).PosSemidef ∧ (D₂ - Y.toBlocks₂₂).PosSemidef ∧
    IsBlockDiag H ∧ H.PosDef ∧ (hZ Z Y - H).PosSemidef

/-- Wang–Chen outer bound value `Ψ_Z(D₁, D₂)`. -/
noncomputable def PsiZ (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (Z : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : ℝ :=
  sInf {v : ℝ | ∃ Y H, IsWCFeasible S D₁ D₂ Z Y H ∧ v = FZ S Z Y H}

/-- Dual certificate condition (3) in Proposition 1 (`prop:cert`). -/
def IsDualCert (E L M M' G : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) : Prop :=
  M'.PosSemidef ∧ bd M' = M ∧ IsBlockDiag G ∧ G.PosDef ∧
    (E - G).PosDef ∧ (E * L * E + M' - E + G).PosSemidef

end WangChen

section NormalizedCoords

variable {d₁ d₂ : ℕ}

/-- Normalized error covariance `E = [[I, C], [Cᵀ, I]]`. -/
def normE (C : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  Matrix.fromBlocks 1 C Cᵀ 1

/-- Normalized matrix `Q(Y) = [[I, Y], [Yᵀ, I]]`. -/
def normQ (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  Matrix.fromBlocks 1 Y Yᵀ 1

/-- Off-diagonal block `J = [[0, C], [Cᵀ, 0]]`. -/
def normJ (C : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  Matrix.fromBlocks 0 C Cᵀ 0

/-- Normalized KKT data `(C, L, M)` as in Section III-A (`sec:norm`). -/
structure NormalizedKKT (d₁ d₂ : ℕ) where
  C : Matrix (Fin d₁) (Fin d₂) ℝ
  L₁ : Matrix (Fin d₁) (Fin d₁) ℝ
  L₂ : Matrix (Fin d₂) (Fin d₂) ℝ
  hE : (normE C).PosDef
  hL₁ : L₁.PosSemidef
  hL₂ : L₂.PosSemidef
  hM₁ : (1 - L₁ - C * L₂ * Cᵀ).PosSemidef
  hM₂ : (1 - L₂ - Cᵀ * L₁ * C).PosSemidef

namespace NormalizedKKT

def E (nk : NormalizedKKT d₁ d₂) : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  normE nk.C

def L (nk : NormalizedKKT d₁ d₂) : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  blockDiag nk.L₁ nk.L₂

def M₁ (nk : NormalizedKKT d₁ d₂) : Matrix (Fin d₁) (Fin d₁) ℝ :=
  1 - nk.L₁ - nk.C * nk.L₂ * nk.Cᵀ

def M₂ (nk : NormalizedKKT d₁ d₂) : Matrix (Fin d₂) (Fin d₂) ℝ :=
  1 - nk.L₂ - nk.Cᵀ * nk.L₁ * nk.C

def M (nk : NormalizedKKT d₁ d₂) : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  blockDiag nk.M₁ nk.M₂

def c1 (nk : NormalizedKKT d₁ d₂) : Matrix (Fin d₁) (Fin d₂) ℝ :=
  nk.L₁ * nk.C + nk.C * nk.L₂

/-- The convex set `𝒱` of admissible off-diagonal blocks `Y` for `M' = Q(Y) - E L E`. -/
def VSet (nk : NormalizedKKT d₁ d₂) : Set (Matrix (Fin d₁) (Fin d₂) ℝ) :=
  {Y | (Matrix.fromBlocks nk.M₁ (Y - nk.c1) (Y - nk.c1)ᵀ nk.M₂).PosSemidef}

end NormalizedKKT

/-- Euclidean squared norm of a vector `x : Fin d → ℝ`. -/
def vecNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := x ⬝ᵥ x

/-- Euclidean norm of a vector `x : Fin d → ℝ`. -/
noncomputable def vecNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

/-- Spectral (operator) norm of a rectangular real matrix `A : Matrix (Fin d₁) (Fin d₂) ℝ`. -/
noncomputable def specNorm (A : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (x : Fin d₁ → ℝ) (y : Fin d₂ → ℝ),
    vecNorm x ≤ 1 ∧ vecNorm y ≤ 1 ∧ r = x ⬝ᵥ (A *ᵥ y)}

end NormalizedCoords

section ScalarFunctions

/-- Rational function `ψ_s(ℓ)` in Lemma 5 (`lem:cube`). -/
noncomputable def psiS (s l : ℝ) : ℝ :=
  s * (1 - s) * l * (1 - (1 + s) * l) / (1 - s + s ^ 2 * l)

/-- Upper-bound function `g_s(ℓ)` in Lemma 5 (`lem:cube`). -/
noncomputable def gS (s l : ℝ) : ℝ :=
  s * (1 + (1 - s) * l) ^ 2 + psiS s l

/-- Distance-bound function `f_s(ℓ)` in Lemma 5 (`lem:cube`). -/
noncomputable def fS (s l : ℝ) : ℝ :=
  s * (1 - (1 - s) * l) ^ 2 + psiS s l

/-- Uniform distance bound `δ(σ) = max(σ, max_{0 ≤ ℓ ≤ 1/(1+σ²)} √(f_{σ²}(ℓ)))`. -/
noncomputable def deltaSigma (σ : ℝ) : ℝ :=
  max σ (sSup ((fun l => Real.sqrt (fS (σ ^ 2) l)) '' Set.Icc 0 (1 / (1 + σ ^ 2))))

end ScalarFunctions

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
