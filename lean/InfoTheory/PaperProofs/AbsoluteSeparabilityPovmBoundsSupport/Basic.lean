import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions and Matrix-Spectral Utilities for Absolute Separability POVM Bounds

Defines bipartite operators on `Fin m × Fin n`, partial transposition, separable cone `SEP_{m,n}`,
block-positive cone `W_{m,n}`, density matrices, absolute separability `AS_{m,n}`, absolute PPT
`APPT_{m,n}`, ordered eigenvalues (`eigAsc`, `eigDesc`, `eigNegPart`), trace norm, operator norm,
Frobenius norm, and positive semidefinite square root.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds

section VectorAndMatrixOps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Outer product `|u⟩⟨v|`. -/
def vecOuter (u v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => u i * star (v j)

/-- Rank-one projector / unnormalized pure state `|v⟩⟨v|`. -/
def ketbra (v : ι → ℂ) : Matrix ι ι ℂ :=
  vecOuter v v

lemma ketbra_isHermitian (v : ι → ℂ) : (ketbra v).IsHermitian := by
  ext i j
  simp [ketbra, vecOuter, Matrix.conjTranspose_apply, mul_comm]

lemma ketbra_posSemidef (v : ι → ℂ) : (ketbra v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ketbra_isHermitian v, fun x => ?_⟩
  have hcalc : star x ⬝ᵥ (ketbra v).mulVec x =
      (∑ i, star (x i) * v i) * star (∑ j, star (x j) * v j) := by
    simp only [dotProduct, Matrix.mulVec, ketbra, vecOuter, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, star_star, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcalc]
  exact mul_star_self_nonneg _

lemma trace_mul_ketbra (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A * ketbra v).trace = star v ⬝ᵥ A.mulVec v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketbra, vecOuter, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma complex_mul_star_self (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']

lemma complex_star_mul_self (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
  rw [mul_comm, complex_mul_star_self]

lemma trace_ketbra (v : ι → ℂ) : (ketbra v).trace = ∑ i, (‖v i‖ ^ 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, ketbra, vecOuter, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => complex_mul_star_self (v i)

lemma trace_ketbra_re (v : ι → ℂ) : (ketbra v).trace.re = ∑ i, ‖v i‖ ^ 2 := by
  rw [trace_ketbra, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_cast

lemma dotProduct_ketbra_mulVec (u v : ι → ℂ) :
    star u ⬝ᵥ (ketbra v).mulVec u = (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, ketbra, vecOuter, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, star_star, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma ketbra_conj_unitary (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    U * ketbra v * Uᴴ = ketbra (U.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, ketbra, vecOuter, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Standard basis vector `|i⟩`. -/
def stdBasis (i : ι) : ι → ℂ := fun j => if j = i then 1 else 0

lemma ketbra_smul_real (c : ℝ) (hc : 0 ≤ c) (v : ι → ℂ) :
    (c : ℂ) • ketbra v = ketbra (fun i => (Real.sqrt c : ℂ) * v i) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, ketbra, vecOuter, Matrix.of_apply,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  calc (c : ℂ) * (v i * (starRingEnd ℂ) (v j))
      = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) * (v i * (starRingEnd ℂ) (v j)) := by rw [hsq]
    _ = (Real.sqrt c : ℂ) * v i * ((starRingEnd ℂ) (v j) * (Real.sqrt c : ℂ)) := by ring

lemma isHermitian_quad_im_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ A.mulVec v).im = 0 := by
  have hconj : star (star v ⬝ᵥ A.mulVec v) = star v ⬝ᵥ A.mulVec v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h := congr_fun (congr_fun hA i) j
    simp only [Matrix.conjTranspose_apply] at h
    rw [h]
    ring
  rw [Complex.star_def] at hconj
  exact Complex.conj_eq_iff_im.mp hconj

end VectorAndMatrixOps

section BipartiteDefs

variable {m n : ℕ}

/-- Tensor product of two vectors `|x⟩ ⊗ |y⟩` on `Fin m × Fin n`. -/
def tensorVec (x : Fin m → ℂ) (y : Fin n → ℂ) : Fin m × Fin n → ℂ :=
  fun p => x p.1 * y p.2

/-- Partial transpose on the second tensor factor: `(A^Γ)_{(i,a),(j,b)} = A_{(i,b),(j,a)}`. -/
def partialTranspose (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of fun p q => A (p.1, q.2) (q.1, p.2)

/-- The `(i, j)` block `A_{ij} ∈ M_n(ℂ)` of a bipartite matrix `A`. -/
def block (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (i j : Fin m) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => A (i, a) (j, b)

/-- Kronecker product `A ⊗ B` on `Fin m × Fin n`. -/
def kronProd (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Local operator `U_A ⊗ I_n`. -/
def localOpL (U : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  kronProd U (1 : Matrix (Fin n) (Fin n) ℂ)

lemma partialTranspose_involutive (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    partialTranspose (partialTranspose A) = A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

lemma partialTranspose_add (A B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    partialTranspose (A + B) = partialTranspose A + partialTranspose B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

lemma partialTranspose_sub (A B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    partialTranspose (A - B) = partialTranspose A - partialTranspose B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

lemma partialTranspose_smul (c : ℂ) (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    partialTranspose (c • A) = c • partialTranspose A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

lemma partialTranspose_one :
    partialTranspose (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [partialTranspose, Matrix.one_apply, eq_comm]

lemma partialTranspose_sum {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    partialTranspose (∑ k ∈ s, f k) = ∑ k ∈ s, partialTranspose (f k) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [partialTranspose]

lemma partialTranspose_isHermitian {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : A.IsHermitian) : (partialTranspose A).IsHermitian := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.conjTranspose_apply, partialTranspose, Matrix.of_apply]
  have h := congr_fun (congr_fun hA (i, b)) (j, a)
  simpa [Matrix.conjTranspose_apply] using h

lemma trace_mul_partialTranspose (A B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    (A * partialTranspose B).trace = (partialTranspose A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTranspose, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ a : Fin n, ∑ j : Fin m, ∑ b : Fin n, A (i, a) (j, b) * B (j, a) (i, b)
      = ∑ j : Fin m, ∑ a : Fin n, ∑ b : Fin n, A (i, a) (j, b) * B (j, a) (i, b) := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin m, ∑ b : Fin n, ∑ a : Fin n, A (i, a) (j, b) * B (j, a) (i, b) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ b : Fin n, ∑ j : Fin m, ∑ a : Fin n, A (i, a) (j, b) * B (j, a) (i, b) := by
          rw [Finset.sum_comm]

lemma partialTranspose_ketbra_tensorVec (x : Fin m → ℂ) (y : Fin n → ℂ) :
    partialTranspose (ketbra (tensorVec x y)) = ketbra (tensorVec x (star y)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [partialTranspose, ketbra, vecOuter, tensorVec, Matrix.of_apply, Pi.star_apply,
    star_mul, star_star]
  ring

lemma kronProd_mul (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    kronProd A₁ B₁ * kronProd A₂ B₂ = kronProd (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, kronProd, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

lemma kronProd_conjTranspose (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (kronProd A B)ᴴ = kronProd Aᴴ Bᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kronProd, Matrix.conjTranspose_apply, star_mul, mul_comm]

lemma kronProd_one :
    kronProd (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [kronProd, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = j <;> by_cases ha : a = b <;> simp [hi, ha]

lemma kronProd_mem_unitaryGroup {U : Matrix (Fin m) (Fin m) ℂ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    kronProd U V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  change kronProd U V * (kronProd U V)ᴴ = 1
  rw [kronProd_conjTranspose, kronProd_mul]
  change kronProd (U * star U) (V * star V) = 1
  rw [hU, hV, kronProd_one]

lemma kronProd_mulVec_tensorVec (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin m → ℂ) (y : Fin n → ℂ) :
    (kronProd A B).mulVec (tensorVec x y) = tensorVec (A.mulVec x) (B.mulVec y) := by
  ext ⟨i, a⟩
  simp only [Matrix.mulVec, dotProduct, kronProd, tensorVec, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma partialTranspose_conj_kronProd (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    partialTranspose (kronProd U Vᵀ * X * (kronProd U Vᵀ)ᴴ) =
      kronProd U Vᴴ * partialTranspose X * kronProd Uᴴ V := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [partialTranspose, Matrix.mul_apply, kronProd, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  have expand : ∀ (f : Fin m → Fin n → Fin m → Fin n → ℂ),
      (∑ l : Fin m, ∑ d : Fin n, (∑ k : Fin m, ∑ c : Fin n, f l d k c)) =
      (∑ l : Fin m, ∑ c : Fin n, (∑ k : Fin m, ∑ d : Fin n, f l d k c)) := by
    intro f
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    calc ∑ k : Fin m, ∑ d : Fin n, ∑ c : Fin n, f l d k c
        = ∑ k : Fin m, ∑ c : Fin n, ∑ d : Fin n, f l d k c :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ c : Fin n, ∑ k : Fin m, ∑ d : Fin n, f l d k c := Finset.sum_comm
  simp_rw [Finset.sum_mul, star_mul]
  rw [expand]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Unnormalized separable cone `SEP_{m,n}`: finite sums of product projectors `|x_r⟩⟨x_r| ⊗ |y_r⟩⟨y_r|`. -/
def IsSeparable (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  ∃ (k : ℕ) (x : Fin k → Fin m → ℂ) (y : Fin k → Fin n → ℂ),
    A = ∑ r : Fin k, ketbra (tensorVec (x r) (y r))

lemma isSeparable_zero : IsSeparable (0 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, by simp⟩

lemma isSeparable_ketbra_tensorVec (x : Fin m → ℂ) (y : Fin n → ℂ) :
    IsSeparable (ketbra (tensorVec x y)) :=
  ⟨1, fun _ => x, fun _ => y, by simp⟩

lemma isSeparable_add {A B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : IsSeparable A) (hB : IsSeparable B) : IsSeparable (A + B) := by
  rcases hA with ⟨k₁, x₁, y₁, rfl⟩
  rcases hB with ⟨k₂, x₂, y₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_⟩
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [Fin.append_right]

lemma isSeparable_sum {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hf : ∀ a ∈ s, IsSeparable (f a)) : IsSeparable (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSeparable_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSeparable_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isSeparable_smul_real {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hA : IsSeparable A) : IsSeparable ((c : ℂ) • A) := by
  rcases hA with ⟨k, x, y, rfl⟩
  refine ⟨k, fun r i => (Real.sqrt c : ℂ) * x r i, y, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ketbra_smul_real c hc]
  congr 1
  ext ⟨i, a⟩
  simp [tensorVec, mul_assoc]

lemma isSeparable_one : IsSeparable (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := by
  have h1 : (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) =
      ∑ p : Fin m × Fin n, ketbra (tensorVec (stdBasis p.1) (stdBasis p.2)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.one_apply, Matrix.sum_apply, ketbra, vecOuter, tensorVec, stdBasis,
      Matrix.of_apply, star_mul, Fintype.sum_prod_type]
    by_cases hi : i = j <;> by_cases ha : a = b
    · subst hi; subst ha
      symm
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [Prod.mk.injEq, hi, ha, and_false, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hca : a = c <;> by_cases hcb : b = c
      · exact absurd (hca.trans hcb.symm) ha
      · simp [hcb]
      · simp [hca]
      · simp [hca]
    · simp only [Prod.mk.injEq, hi, ha, false_and, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hki : i = k <;> by_cases hkj : j = k
      · exact absurd (hki.trans hkj.symm) hi
      · simp [hkj]
      · simp [hki]
      · simp [hki]
    · simp only [Prod.mk.injEq, hi, ha, and_false, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hki : i = k <;> by_cases hkj : j = k
      · exact absurd (hki.trans hkj.symm) hi
      · simp [hkj]
      · simp [hki]
      · simp [hki]
  rw [h1]
  exact isSeparable_sum Finset.univ _ fun p _ => isSeparable_ketbra_tensorVec _ _

lemma isSeparable_partialTranspose {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : IsSeparable A) : IsSeparable (partialTranspose A) := by
  rcases hA with ⟨k, x, y, rfl⟩
  rw [partialTranspose_sum]
  refine isSeparable_sum Finset.univ _ fun r _ => ?_
  rw [partialTranspose_ketbra_tensorVec]
  exact isSeparable_ketbra_tensorVec _ _

lemma isSeparable_posSemidef {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hA : IsSeparable A) : A.PosSemidef := by
  rcases hA with ⟨k, x, y, rfl⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h := congr_fun (congr_fun (ketbra_isHermitian (tensorVec (x r) (y r))) p) q
    simpa [Matrix.conjTranspose_apply] using h
  · have hsum : star v ⬝ᵥ (∑ r : Fin k, ketbra (tensorVec (x r) (y r))).mulVec v =
        ∑ r : Fin k, star v ⬝ᵥ (ketbra (tensorVec (x r) (y r))).mulVec v := by
      simp [Matrix.sum_mulVec, dotProduct_sum]
    rw [hsum]
    exact Finset.sum_nonneg fun r _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (ketbra_posSemidef _)).2 v

lemma isSeparable_conj_kronProd {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsSeparable A) :
    IsSeparable (kronProd U V * A * (kronProd U V)ᴴ) := by
  rcases hA with ⟨k, x, y, rfl⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine isSeparable_sum Finset.univ _ fun r _ => ?_
  rw [ketbra_conj_unitary, kronProd_mulVec_tensorVec]
  exact isSeparable_ketbra_tensorVec _ _

/-- Block-positive cone `W_{m,n}`: Hermitian operators nonnegative on all product vectors. -/
def IsBlockPositive (W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  W.IsHermitian ∧ ∀ (x : Fin m → ℂ) (y : Fin n → ℂ),
    0 ≤ (star (tensorVec x y) ⬝ᵥ W.mulVec (tensorVec x y)).re

lemma isBlockPositive_conj_kronProd {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hW : IsBlockPositive W) :
    IsBlockPositive (kronProd U V * W * (kronProd U V)ᴴ) := by
  refine ⟨?_, fun x y => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hW.1.eq, Matrix.mul_assoc]
  · have hvec : star (tensorVec x y) ᵥ* kronProd U V =
        star ((kronProd U V)ᴴ.mulVec (tensorVec x y)) := by
      ext p
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        star_sum, star_mul, mul_comm]
    have hcalc : star (tensorVec x y) ⬝ᵥ (kronProd U V * W * (kronProd U V)ᴴ).mulVec (tensorVec x y) =
        star (tensorVec (Uᴴ.mulVec x) (Vᴴ.mulVec y)) ⬝ᵥ
          W.mulVec (tensorVec (Uᴴ.mulVec x) (Vᴴ.mulVec y)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
        ← Matrix.mulVec_mulVec, kronProd_conjTranspose, kronProd_mulVec_tensorVec]
    rw [hcalc]
    exact hW.2 (Uᴴ.mulVec x) (Vᴴ.mulVec y)

lemma isBlockPositive_trace_mul_separable {W A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hW : IsBlockPositive W) (hA : IsSeparable A) :
    0 ≤ (W * A).trace.re := by
  rcases hA with ⟨k, x, y, rfl⟩
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [trace_mul_ketbra]
  exact hW.2 (x r) (y r)

lemma isBlockPositive_trace_nonneg {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hW : IsBlockPositive W) : 0 ≤ W.trace.re := by
  have h := isBlockPositive_trace_mul_separable hW isSeparable_one
  simpa using h

lemma posSemidef_isBlockPositive {P : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hP : P.PosSemidef) : IsBlockPositive P := by
  refine ⟨hP.isHermitian, fun x y => ?_⟩
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 (tensorVec x y)
  exact (Complex.le_def.mp h).1

lemma partialTranspose_posSemidef_isBlockPositive {Q : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hQ : Q.PosSemidef) : IsBlockPositive (partialTranspose Q) := by
  refine ⟨partialTranspose_isHermitian hQ.isHermitian, fun x y => ?_⟩
  rw [← trace_mul_ketbra, ← trace_mul_partialTranspose, partialTranspose_ketbra_tensorVec,
    trace_mul_ketbra]
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 (tensorVec x (star y))
  exact (Complex.le_def.mp h).1

/-- Density matrix `ρ ∈ D_{m,n}`: positive semidefinite with trace 1. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Absolutely separable operator `ρ ∈ AS_{m,n}`. -/
def IsAbsSeparable (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ, IsSeparable (U * ρ * Uᴴ)

/-- Absolutely PPT operator `ρ ∈ APPT_{m,n}`. -/
def IsAbsPPT (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ, (partialTranspose (U * ρ * Uᴴ)).PosSemidef

lemma isAbsSeparable_imp_isAbsPPT {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (h : IsAbsSeparable ρ) : IsAbsPPT ρ :=
  fun U hU => isSeparable_posSemidef (isSeparable_partialTranspose (h U hU))

end BipartiteDefs

section SpectralUtilities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ascending sorted eigenvalues `μ^↑(A)` of a Hermitian matrix `A`. -/
noncomputable def eigAsc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Fin (Fintype.card ι) → ℝ :=
  let f : Fin (Fintype.card ι) → ℝ := hA.eigenvalues ∘ (Fintype.equivFin ι).symm
  f ∘ Tuple.sort f

/-- Descending sorted eigenvalues `λ^↓(A)` of a Hermitian matrix `A`. -/
noncomputable def eigDesc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Fin (Fintype.card ι) → ℝ :=
  fun r => eigAsc hA r.rev

/-- Negative part `μ_r^-(A) = max(0, -μ_r^↑(A))`. -/
noncomputable def eigNegPart {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (r : Fin (Fintype.card ι)) : ℝ :=
  max 0 (-eigAsc hA r)

lemma eigAsc_monotone {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Monotone (eigAsc hA) :=
  Tuple.monotone_sort _

lemma eigDesc_antitone {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Antitone (eigDesc hA) := by
  intro i j hij
  exact eigAsc_monotone hA (Fin.rev_le_rev.mpr hij)

lemma eigNegPart_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (r : Fin (Fintype.card ι)) : 0 ≤ eigNegPart hA r :=
  le_max_left _ _

lemma eigNegPart_antitone {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Antitone (eigNegPart hA) := by
  intro i j hij
  exact max_le_max_left 0 (neg_le_neg (eigAsc_monotone hA hij))

lemma sum_eigAsc_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ r : Fin (Fintype.card ι), eigAsc hA r = ∑ i : ι, hA.eigenvalues i := by
  let e := Fintype.equivFin ι
  let f : Fin (Fintype.card ι) → ℝ := hA.eigenvalues ∘ e.symm
  change ∑ r, f (Tuple.sort f r) = ∑ i, hA.eigenvalues i
  rw [Equiv.sum_comp (Tuple.sort f) f]
  exact Equiv.sum_comp e.symm hA.eigenvalues

lemma sum_eigDesc_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ r : Fin (Fintype.card ι), eigDesc hA r = ∑ i : ι, hA.eigenvalues i := by
  change ∑ r, eigAsc hA (Fin.revPerm r) = ∑ i, hA.eigenvalues i
  rw [Equiv.sum_comp Fin.revPerm (eigAsc hA)]
  exact sum_eigAsc_eq_sum_eigenvalues hA

lemma trace_re_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i : ι, hA.eigenvalues i := by
  have htr : A.trace = ∑ i : ι, (hA.eigenvalues i : ℂ) := hA.trace_eq_sum_eigenvalues
  rw [htr, Complex.re_sum]
  simp

lemma trace_im_eq_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.trace.im = 0 := by
  have htr : A.trace = ∑ i : ι, (hA.eigenvalues i : ℂ) := hA.trace_eq_sum_eigenvalues
  rw [htr, Complex.im_sum]
  simp

/-- Maximum eigenvalue of a Hermitian matrix on a nonempty index type. -/
noncomputable def lambdaMax [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

/-- Minimum eigenvalue of a Hermitian matrix on a nonempty index type. -/
noncomputable def lambdaMin [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

/-- Maximum eigenvalue of a real symmetric matrix on a nonempty index type. -/
noncomputable def realLambdaMax [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hB.eigenvalues

/-- Negative-part trace `Tr(W_-) = ∑ max(0, -μ_i)`. -/
noncomputable def negPartTrace {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i : ι, max 0 (-hA.eigenvalues i)

/-- Schatten 1-norm (trace norm) `‖A‖₁ = Tr((A† A)^{1/2})`. -/
noncomputable def traceNorm (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)

/-- Operator norm `‖A‖_op = √(λ_max(A† A))`. -/
noncomputable def opNorm [Nonempty ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (lambdaMax (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian)

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i,j} |A_{ij}|^2`. -/
noncomputable def frobNormSq (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2

/-- Squared Frobenius norm of a real matrix `‖B‖_F^2 = ∑_{i,j} B_{ij}^2`. -/
noncomputable def realFrobNormSq (B : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (B i j) ^ 2

/-- Positive semidefinite square root `A^{1/2}` of `A ⪰ 0`. -/
noncomputable def posSqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : Matrix ι ι ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) *
    (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

lemma posSqrt_isHermitian {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (posSqrt hA).IsHermitian := by
  unfold posSqrt
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hD : Matrix.diagonal (star fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) := by
    ext i j
    simp [Matrix.diagonal]
  rw [hD]

lemma posSqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSqrt hA * posSqrt hA = A := by
  unfold posSqrt
  set U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  set D := Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ))
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hDD : D * D = Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    · rfl
  calc U * D * Uᴴ * (U * D * Uᴴ)
      = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by rw [hDD]
    _ = A := by
        have hspec := hA.isHermitian.spectral_theorem
        simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec.symm

lemma posSqrt_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (posSqrt hA).PosSemidef := by
  unfold posSqrt
  have hD : (Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast Real.sqrt_nonneg _
  simpa [Matrix.mul_assoc] using
    hD.mul_mul_conjTranspose_same (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)

lemma posSqrt_trace_re {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (posSqrt hA).trace.re = ∑ i : ι, Real.sqrt (hA.isHermitian.eigenvalues i) := by
  unfold posSqrt
  set U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  set D := Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ))
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp [D]

lemma lambdaMax_ge_eigenvalues [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ lambdaMax hA :=
  Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)

lemma lambdaMin_le_eigenvalues [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    lambdaMin hA ≤ hA.eigenvalues i :=
  Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)

lemma realLambdaMax_ge_eigenvalues [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (i : ι) :
    hB.eigenvalues i ≤ realLambdaMax hB :=
  Finset.le_sup' hB.eigenvalues (Finset.mem_univ i)

/-- Rayleigh quotient bound for real symmetric matrices: `vᵀ B v ≤ λ_max(B) ‖v‖₂²`. -/
lemma real_rayleigh_le_lambdaMax [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (v : ι → ℝ) :
    v ⬝ᵥ B.mulVec v ≤ realLambdaMax hB * (v ⬝ᵥ v) := by
  set U : Matrix ι ι ℝ := (hB.eigenvectorUnitary : Matrix ι ι ℝ)
  have hspec : B = U * Matrix.diagonal hB.eigenvalues * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hB.spectral_theorem
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
  set w : ι → ℝ := Uᴴ.mulVec v
  have hvec : v ᵥ* U = w := by
    ext i
    simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hquad : v ⬝ᵥ B.mulVec v = ∑ i : ι, hB.eigenvalues i * (w i) ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
      ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnorm : v ⬝ᵥ v = ∑ i : ι, (w i) ^ 2 := by
    have h1 : v ⬝ᵥ (U * Uᴴ).mulVec v = w ⬝ᵥ w := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    rw [hUU, Matrix.one_mulVec] at h1
    rw [h1]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (realLambdaMax_ge_eigenvalues hB i) (sq_nonneg _)

/-- Rayleigh quotient bound for complex Hermitian matrices: `Re⟨v|A|v⟩ ≤ λ_max(A) ∑ |v_i|²`. -/
lemma rayleigh_le_lambdaMax [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (v : ι → ℂ) :
    (star v ⬝ᵥ A.mulVec v).re ≤ lambdaMax hA * ∑ i : ι, ‖v i‖ ^ 2 := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  set w : ι → ℂ := Uᴴ.mulVec v
  have hvec : star v ᵥ* U = star w := by
    ext i
    simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      star_sum, star_mul, mul_comm]
  have hquad : (star v ⬝ᵥ A.mulVec v).re = ∑ i : ι, hA.eigenvalues i * ‖w i‖ ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
      ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : star (w i) * ((hA.eigenvalues i : ℂ) * w i) =
        (hA.eigenvalues i : ℂ) * (w i * star (w i)) := by ring
    rw [hmul, complex_mul_star_self]
    norm_cast
  have hnorm : ∑ i : ι, ‖v i‖ ^ 2 = ∑ i : ι, ‖w i‖ ^ 2 := by
    have h1 : (star v ⬝ᵥ (U * Uᴴ).mulVec v).re = (star w ⬝ᵥ w).re := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    rw [hUU, Matrix.one_mulVec] at h1
    have hre : ∀ u : ι → ℂ, (star u ⬝ᵥ u).re = ∑ i : ι, ‖u i‖ ^ 2 := by
      intro u
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [complex_star_mul_self]
      norm_cast
    rw [← hre v, ← hre w, h1]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (lambdaMax_ge_eigenvalues hA i) (sq_nonneg _)

/-- Rayleigh quotient lower bound for complex Hermitian matrices: `λ_min(A) ∑ |v_i|² ≤ Re⟨v|A|v⟩`. -/
lemma lambdaMin_le_rayleigh [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (v : ι → ℂ) :
    lambdaMin hA * ∑ i : ι, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ A.mulVec v).re := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  set w : ι → ℂ := Uᴴ.mulVec v
  have hvec : star v ᵥ* U = star w := by
    ext i
    simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      star_sum, star_mul, mul_comm]
  have hquad : (star v ⬝ᵥ A.mulVec v).re = ∑ i : ι, hA.eigenvalues i * ‖w i‖ ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
      ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : star (w i) * ((hA.eigenvalues i : ℂ) * w i) =
        (hA.eigenvalues i : ℂ) * (w i * star (w i)) := by ring
    rw [hmul, complex_mul_star_self]
    norm_cast
  have hnorm : ∑ i : ι, ‖v i‖ ^ 2 = ∑ i : ι, ‖w i‖ ^ 2 := by
    have h1 : (star v ⬝ᵥ (U * Uᴴ).mulVec v).re = (star w ⬝ᵥ w).re := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    rw [hUU, Matrix.one_mulVec] at h1
    have hre : ∀ u : ι → ℂ, (star u ⬝ᵥ u).re = ∑ i : ι, ‖u i‖ ^ 2 := by
      intro u
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [complex_star_mul_self]
      norm_cast
    rw [← hre v, ← hre w, h1]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (lambdaMin_le_eigenvalues hA i) (sq_nonneg _)

/-- Hermitian matrix `A` is PSD iff `0 ≤ λ_min(A)`. -/
lemma posSemidef_iff_lambdaMin_nonneg [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.PosSemidef ↔ 0 ≤ lambdaMin hA := by
  constructor
  · intro hP
    exact Finset.le_inf' Finset.univ_nonempty _ fun i _ => hP.eigenvalues_nonneg i
  · intro hmin
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, by simp [isHermitian_quad_im_zero hA v]⟩
    calc (0 : ℝ) ≤ lambdaMin hA * ∑ i, ‖v i‖ ^ 2 :=
            mul_nonneg hmin (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ ≤ (star v ⬝ᵥ A.mulVec v).re := lambdaMin_le_rayleigh hA v

end SpectralUtilities

end InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds
