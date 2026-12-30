import InfoTheory.Core.Entropy
import InfoTheory.Bridge.Quantum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for Regularized Relative Entropy of Entanglement Additivity Bounds

Finite-dimensional bipartite quantum states, Kronecker products, partial traces,
partial transpose, separable cone `ConeSEP`, separable states `SEP`, separable support
function `hSEP`, spectral Umegaki relative entropy `qRelEnt`, relative entropy of
entanglement `relEntEntang` (`E_R`), regularized relative entropy of entanglement
`regRelEntEntang` (`E_R^∞`), and multiplicity-free LU-twirl eligibility (`IsEligible`).
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

/-! ### Section 1: Basic Matrix & Bipartite Operations -/

section BasicMatrix

variable {I J A B A₁ B₁ A₂ B₂ : Type*}

/-- A finite-dimensional density matrix: positive semidefinite with trace `1`. -/
def IsDensityMatrix [Fintype I] [DecidableEq I] (ρ : Matrix I I ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Entrywise complex conjugation of a matrix in the standard computational basis. -/
def conjMat (X : Matrix I J ℂ) : Matrix I J ℂ :=
  X.map star

/-- Rank-1 outer product `|u⟩⟨u|`. -/
def outerProd (u : I → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => u i * star (u j)

/-- Kronecker tensor product `A ⊗ B` on product index types. -/
def kron (X : Matrix I J ℂ) (Y : Matrix A B ℂ) : Matrix (I × A) (J × B) ℂ :=
  Matrix.kroneckerMap (· * ·) X Y

/-- Tensor product of two vectors `|u⟩ ⊗ |v⟩`. -/
def prodVec (u : A → ℂ) (v : B → ℂ) : A × B → ℂ :=
  fun p => u p.1 * v p.2

/-- Partial trace over the first subsystem `A` of `A × B`. -/
def partialTraceLeft [Fintype A] (M : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : A, M (a, b₁) (a, b₂)

/-- Partial trace over the second subsystem `B` of `A × B`. -/
def partialTraceRight [Fintype B] (M : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun a₁ a₂ => ∑ b : B, M (a₁, b) (a₂, b)

/-- Partial transpose on the second subsystem `B` of `A × B`. -/
def partialTransposeRight (M : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => M (p.1, q.2) (q.1, p.2)

/-- Regrouping equivalence `(A₁ × B₁) × (A₂ × B₂) ≃ (A₁ × A₂) × (B₁ × B₂)`. -/
def regroupEquiv (A₁ B₁ A₂ B₂ : Type*) : (A₁ × B₁) × (A₂ × B₂) ≃ (A₁ × A₂) × (B₁ × B₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor product of two bipartite operators across the grouped cut `(A₁ × A₂) : (B₁ × B₂)`. -/
def tensorBipartite (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ :=
  Matrix.of fun p q =>
    X (p.1.1, p.2.1) (q.1.1, q.2.1) * Y (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- `n`-fold tensor power of a bipartite operator across `(Fin n → A) : (Fin n → B)`. -/
def bipartitePower (n : ℕ) (X : Matrix (A × B) (A × B) ℂ) :
    Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ :=
  Matrix.of fun p q => ∏ t : Fin n, X (p.1 t, p.2 t) (q.1 t, q.2 t)

/-- `n`-fold tensor power of a matrix on `Fin n → I`. -/
def matPower (n : ℕ) (X : Matrix I I ℂ) : Matrix (Fin n → I) (Fin n → I) ℂ :=
  Matrix.of fun p q => ∏ t : Fin n, X (p t) (q t)

/-- Support inclusion `ker σ ⊆ ker ρ` (equivalent to `supp ρ ⊆ supp σ` for Hermitian matrices). -/
def suppIncluded [Fintype I] (ρ σ : Matrix I I ℂ) : Prop :=
  ∀ v : I → ℂ, σ.mulVec v = 0 → ρ.mulVec v = 0

/-- Squared Euclidean norm `∑ i, ‖u i‖²`. -/
noncomputable def vecNormSq [Fintype I] (u : I → ℂ) : ℝ :=
  ∑ i : I, ‖u i‖ ^ 2

@[simp]
lemma conjMat_apply (X : Matrix I J ℂ) (i : I) (j : J) :
    conjMat X i j = star (X i j) := rfl

lemma conjMat_conjMat (X : Matrix I J ℂ) : conjMat (conjMat X) = X := by
  ext i j; simp [conjMat]

lemma conjMat_eq_transpose_of_isHermitian {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    conjMat X = X.transpose := by
  ext i j
  have h := congrFun (congrFun hX.eq j) i
  simpa [conjMat, Matrix.conjTranspose_apply, Matrix.transpose_apply] using h

lemma conjMat_mul [Fintype J] (X : Matrix I J ℂ) (Y : Matrix J A ℂ) :
    conjMat (X * Y) = conjMat X * conjMat Y := by
  ext i a
  simp [conjMat, Matrix.mul_apply]

lemma conjMat_conjTranspose (X : Matrix I J ℂ) :
    conjMat Xᴴ = (conjMat X)ᴴ := by
  ext j i; simp [conjMat, Matrix.conjTranspose_apply]

lemma conjMat_posSemidef [Fintype I] [DecidableEq I] {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    (conjMat X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hX ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, ← conjMat_conjTranspose, hX.1.eq]
  · have hx := hX.2 (fun i => star (x i))
    have hstar : star (star (fun i => star (x i)) ⬝ᵥ X.mulVec (fun i => star (x i))) =
        star x ⬝ᵥ (conjMat X).mulVec x := by
      simp only [dotProduct, Matrix.mulVec, conjMat, Matrix.map_apply, star_sum, star_mul',
        Pi.star_apply, star_star]
    rw [← hstar]
    rw [Complex.le_def] at hx ⊢
    exact ⟨by simpa using hx.1, by simpa using hx.2.symm⟩

lemma posSemidef_sum {ι : Type*} [Fintype I] [DecidableEq I] (s : Finset ι)
    (f : ι → Matrix I I ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma outerProd_posSemidef [Fintype I] [DecidableEq I] (u : I → ℂ) :
    (outerProd u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [outerProd, Matrix.conjTranspose_apply, mul_comm]
  · have hq : star x ⬝ᵥ (outerProd u).mulVec x =
        star (∑ j, star (u j) * x j) * (∑ j, star (u j) * x j) := by
      simp only [dotProduct, Matrix.mulVec, outerProd, Matrix.of_apply, star_sum, star_mul',
        star_star]
      calc ∑ i, star (x i) * ∑ j, u i * star (u j) * x j
          = ∑ i, (u i * star (x i)) * ∑ j, star (u j) * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i, u i * star (x i)) * ∑ j, star (u j) * x j := by rw [← Finset.sum_mul]
    rw [hq]
    exact star_mul_self_nonneg _

lemma outerProd_trace [Fintype I] (u : I → ℂ) :
    (outerProd u).trace = ((vecNormSq u : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, outerProd, Matrix.of_apply, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma outerProd_prodVec (u : A → ℂ) (v : B → ℂ) :
    outerProd (prodVec u v) = kron (outerProd u) (outerProd v) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [outerProd, prodVec, kron, Matrix.kroneckerMap_apply, Matrix.of_apply, star_mul']
  ring

lemma kron_posSemidef [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X : Matrix A A ℂ} {Y : Matrix B B ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (kron X Y).PosSemidef := by
  have hspecX : X = ∑ i : A, ((hX.isHermitian.eigenvalues i : ℝ) : ℂ) •
      outerProd (fun a => (hX.isHermitian.eigenvectorUnitary : Matrix A A ℂ) a i) := by
    conv_lhs =>
      rw [show X = (hX.isHermitian.eigenvectorUnitary : Matrix A A ℂ) *
        Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) *
        (hX.isHermitian.eigenvectorUnitary : Matrix A A ℂ)ᴴ by
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def,
            Matrix.star_eq_conjTranspose] using hX.isHermitian.spectral_theorem]
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hspecY : Y = ∑ j : B, ((hY.isHermitian.eigenvalues j : ℝ) : ℂ) •
      outerProd (fun b => (hY.isHermitian.eigenvectorUnitary : Matrix B B ℂ) b j) := by
    conv_lhs =>
      rw [show Y = (hY.isHermitian.eigenvectorUnitary : Matrix B B ℂ) *
        Matrix.diagonal (fun j => (hY.isHermitian.eigenvalues j : ℂ)) *
        (hY.isHermitian.eigenvectorUnitary : Matrix B B ℂ)ᴴ by
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def,
            Matrix.star_eq_conjTranspose] using hY.isHermitian.spectral_theorem]
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsum : kron X Y = ∑ i : A, ∑ j : B,
      (((hX.isHermitian.eigenvalues i * hY.isHermitian.eigenvalues j : ℝ) : ℂ)) •
        outerProd (prodVec
          (fun a => (hX.isHermitian.eigenvectorUnitary : Matrix A A ℂ) a i)
          (fun b => (hY.isHermitian.eigenvectorUnitary : Matrix B B ℂ) b j)) := by
    conv_lhs => rw [hspecX, hspecY]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [kron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      outerProd, prodVec, Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  refine posSemidef_sum Finset.univ _ fun i _ => posSemidef_sum Finset.univ _ fun j _ => ?_
  have hnn : (0 : ℂ) ≤ ((hX.isHermitian.eigenvalues i * hY.isHermitian.eigenvalues j : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (mul_nonneg (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j))
  exact (outerProd_posSemidef _).smul hnn

lemma kron_trace [Fintype A] [Fintype B] (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (kron X Y).trace = X.trace * Y.trace := by
  simp only [Matrix.trace, Matrix.diag, kron, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

lemma tensorBipartite_eq_submatrix (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    tensorBipartite X Y =
      (kron X Y).submatrix (regroupEquiv A₁ B₁ A₂ B₂).symm (regroupEquiv A₁ B₁ A₂ B₂).symm := by
  ext p q; rfl

lemma tensorBipartite_posSemidef [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    {X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (tensorBipartite X Y).PosSemidef := by
  rw [tensorBipartite_eq_submatrix]
  exact (kron_posSemidef hX hY).submatrix _

lemma tensorBipartite_trace [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    (tensorBipartite X Y).trace = X.trace * Y.trace := by
  rw [tensorBipartite_eq_submatrix, ← kron_trace]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact (regroupEquiv A₁ B₁ A₂ B₂).symm.sum_comp (fun p => kron X Y p p)

lemma bipartitePower_trace [Fintype A] [Fintype B] (n : ℕ) (X : Matrix (A × B) (A × B) ℂ) :
    (bipartitePower n X).trace = X.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag, bipartitePower, Matrix.of_apply]
  have heq : (∑ p : (Fin n → A) × (Fin n → B), ∏ t : Fin n, X (p.1 t, p.2 t) (p.1 t, p.2 t)) =
      ∑ f : Fin n → A × B, ∏ t : Fin n, X (f t) (f t) := by
    let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
      { toFun := fun p t => (p.1 t, p.2 t)
        invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.sum_comp (fun f => ∏ t : Fin n, X (f t) (f t))
  rw [heq, ← Fintype.prod_sum (fun (_ : Fin n) (k : A × B) => X k k)]
  simp [Finset.prod_const]

lemma bipartitePower_mul [Fintype A] [Fintype B] (n : ℕ)
    (X Y : Matrix (A × B) (A × B) ℂ) :
    bipartitePower n X * bipartitePower n Y = bipartitePower n (X * Y) := by
  ext p q
  simp only [Matrix.mul_apply, bipartitePower, Matrix.of_apply]
  let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    { toFun := fun r t => (r.1 t, r.2 t)
      invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc ∑ r : (Fin n → A) × (Fin n → B),
        (∏ t, X (p.1 t, p.2 t) (r.1 t, r.2 t)) * (∏ t, Y (r.1 t, r.2 t) (q.1 t, q.2 t))
      = ∑ r : (Fin n → A) × (Fin n → B),
        ∏ t, X (p.1 t, p.2 t) (r.1 t, r.2 t) * Y (r.1 t, r.2 t) (q.1 t, q.2 t) := by
          refine Finset.sum_congr rfl fun r _ => (Finset.prod_mul_distrib).symm
    _ = ∑ f : Fin n → A × B,
        ∏ t, X (p.1 t, p.2 t) (f t) * Y (f t) (q.1 t, q.2 t) :=
          e.sum_comp (fun f => ∏ t, X (p.1 t, p.2 t) (f t) * Y (f t) (q.1 t, q.2 t))
    _ = ∏ t : Fin n, ∑ k : A × B, X (p.1 t, p.2 t) k * Y k (q.1 t, q.2 t) :=
          (Fintype.prod_sum (fun (t : Fin n) (k : A × B) =>
            X (p.1 t, p.2 t) k * Y k (q.1 t, q.2 t))).symm

lemma trace_mul_outerProd [Fintype I] (X : Matrix I I ℂ) (u : I → ℂ) :
    (X * outerProd u).trace = star u ⬝ᵥ X.mulVec u := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerProd, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

end BasicMatrix

/-! ### Section 2: Separable Cone, Separable States, and `hSEP` -/

section Separable

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The separable cone `cone SEP(A:B)`: finite nonnegative combinations of rank-1 product
operators `|u_k⟩⟨u_k| ⊗ |v_k⟩⟨v_k|`. -/
def ConeSEP (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    Set (Matrix (A × B) (A × B) ℂ) :=
  { σ | ∃ (m : ℕ) (c : Fin m → ℝ) (u : Fin m → A → ℂ) (v : Fin m → B → ℂ),
    (∀ k, 0 ≤ c k) ∧ σ = ∑ k : Fin m, (c k : ℂ) • kron (outerProd (u k)) (outerProd (v k)) }

/-- The set of separable states `SEP(A:B)`. -/
def SEP (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    Set (Matrix (A × B) (A × B) ℂ) :=
  { σ | σ ∈ ConeSEP A B ∧ σ.trace = 1 }

/-- The separable support function `h_SEP(X) = sup_{‖u‖=‖v‖=1} ⟨uv|X|uv⟩`. -/
noncomputable def hSEP (X : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ (u : A → ℂ) (v : B → ℂ),
    vecNormSq u = 1 ∧ vecNormSq v = 1 ∧
    r = (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re }

lemma posSemidef_of_mem_coneSEP {σ : Matrix (A × B) (A × B) ℂ} (hσ : σ ∈ ConeSEP A B) :
    σ.PosSemidef := by
  rcases hσ with ⟨m, c, u, v, hc, rfl⟩
  refine posSemidef_sum Finset.univ _ fun k _ => ?_
  have h1 : (kron (outerProd (u k)) (outerProd (v k))).PosSemidef :=
    kron_posSemidef (outerProd_posSemidef (u k)) (outerProd_posSemidef (v k))
  exact h1.smul (Complex.zero_le_real.mpr (hc k))

lemma isDensityMatrix_of_mem_SEP {σ : Matrix (A × B) (A × B) ℂ} (hσ : σ ∈ SEP A B) :
    IsDensityMatrix σ :=
  ⟨posSemidef_of_mem_coneSEP hσ.1, hσ.2⟩

lemma outerProd_prodVec_mem_coneSEP (u : A → ℂ) (v : B → ℂ) :
    kron (outerProd u) (outerProd v) ∈ ConeSEP A B := by
  refine ⟨1, fun _ => 1, fun _ => u, fun _ => v, fun _ => zero_le_one, ?_⟩
  simp

lemma smul_mem_coneSEP {σ : Matrix (A × B) (A × B) ℂ} (hσ : σ ∈ ConeSEP A B)
    {t : ℝ} (ht : 0 ≤ t) : ((t : ℂ) • σ) ∈ ConeSEP A B := by
  rcases hσ with ⟨m, c, u, v, hc, rfl⟩
  refine ⟨m, fun k => t * c k, u, v, fun k => mul_nonneg ht (hc k), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, Complex.ofReal_mul]

lemma add_mem_coneSEP {σ₁ σ₂ : Matrix (A × B) (A × B) ℂ}
    (h₁ : σ₁ ∈ ConeSEP A B) (h₂ : σ₂ ∈ ConeSEP A B) :
    σ₁ + σ₂ ∈ ConeSEP A B := by
  rcases h₁ with ⟨m₁, c₁, u₁, v₁, hc₁, rfl⟩
  rcases h₂ with ⟨m₂, c₂, u₂, v₂, hc₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i => by simpa [Fin.append_left] using hc₁ i)
      (fun j => by simpa [Fin.append_right] using hc₂ j) k
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

lemma sum_mem_coneSEP {ι : Type*} (s : Finset ι) (f : ι → Matrix (A × B) (A × B) ℂ)
    (hf : ∀ i ∈ s, f i ∈ ConeSEP A B) : (∑ i ∈ s, f i) ∈ ConeSEP A B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_coneSEP (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma kron_mem_coneSEP {X : Matrix A A ℂ} {Y : Matrix B B ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : kron X Y ∈ ConeSEP A B := by
  have hspecX : X = ∑ i : A, ((hX.isHermitian.eigenvalues i : ℝ) : ℂ) •
      outerProd (fun a => (hX.isHermitian.eigenvectorUnitary : Matrix A A ℂ) a i) := by
    conv_lhs =>
      rw [show X = (hX.isHermitian.eigenvectorUnitary : Matrix A A ℂ) *
        Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) *
        (hX.isHermitian.eigenvectorUnitary : Matrix A A ℂ)ᴴ by
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def,
            Matrix.star_eq_conjTranspose] using hX.isHermitian.spectral_theorem]
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hspecY : Y = ∑ j : B, ((hY.isHermitian.eigenvalues j : ℝ) : ℂ) •
      outerProd (fun b => (hY.isHermitian.eigenvectorUnitary : Matrix B B ℂ) b j) := by
    conv_lhs =>
      rw [show Y = (hY.isHermitian.eigenvectorUnitary : Matrix B B ℂ) *
        Matrix.diagonal (fun j => (hY.isHermitian.eigenvalues j : ℂ)) *
        (hY.isHermitian.eigenvectorUnitary : Matrix B B ℂ)ᴴ by
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def,
            Matrix.star_eq_conjTranspose] using hY.isHermitian.spectral_theorem]
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsum : kron X Y = ∑ i : A, ∑ j : B,
      (((hX.isHermitian.eigenvalues i * hY.isHermitian.eigenvalues j : ℝ) : ℂ)) •
        kron (outerProd (fun a => (hX.isHermitian.eigenvectorUnitary : Matrix A A ℂ) a i))
          (outerProd (fun b => (hY.isHermitian.eigenvectorUnitary : Matrix B B ℂ) b j)) := by
    conv_lhs => rw [hspecX, hspecY]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [kron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      outerProd, Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  refine sum_mem_coneSEP Finset.univ _ fun i _ => sum_mem_coneSEP Finset.univ _ fun j _ => ?_
  exact smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _)
    (mul_nonneg (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j))

lemma maxMixed_mem_SEP [Nonempty A] [Nonempty B] :
    (((1 / ((Fintype.card A * Fintype.card B : ℕ) : ℝ) : ℝ) : ℂ) •
      (1 : Matrix (A × B) (A × B) ℂ)) ∈ SEP A B := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (1 : Matrix (A × B) (A × B) ℂ) = kron (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [kron, Matrix.one_apply, ha, hb]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact smul_mem_coneSEP (kron_mem_coneSEP Matrix.PosSemidef.one Matrix.PosSemidef.one)
      (by positivity)
  · have hA_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hB_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, smul_eq_mul,
      Nat.cast_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    field_simp [hA_ne, hB_ne]

lemma quad_form_bddAbove (X : Matrix (A × B) (A × B) ℂ) :
    BddAbove { r : ℝ | ∃ (u : A → ℂ) (v : B → ℂ),
      vecNormSq u = 1 ∧ vecNormSq v = 1 ∧
      r = (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re } := by
  refine ⟨∑ p : A × B, ∑ q : A × B, ‖X p q‖, ?_⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  have hu1 : ∀ a, ‖u a‖ ≤ 1 := fun a => by
    have hsq : ‖u a‖ ^ 2 ≤ 1 := by
      rw [← hu]
      exact Finset.single_le_sum (f := fun x => ‖u x‖ ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ a)
    nlinarith [norm_nonneg (u a)]
  have hv1 : ∀ b, ‖v b‖ ≤ 1 := fun b => by
    have hsq : ‖v b‖ ^ 2 ≤ 1 := by
      rw [← hv]
      exact Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ b)
    nlinarith [norm_nonneg (v b)]
  have hpv : ∀ p : A × B, ‖prodVec u v p‖ ≤ 1 := fun p => by
    simp only [prodVec, norm_mul]
    exact mul_le_one₀ (hu1 p.1) (norm_nonneg _) (hv1 p.2)
  calc (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re
      ≤ ‖star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)‖ := Complex.re_le_norm _
    _ = ‖∑ p : A × B, ∑ q : A × B, star (prodVec u v p) * X p q * prodVec u v q‖ := by
        congr 1
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    _ ≤ ∑ p : A × B, ‖∑ q : A × B, star (prodVec u v p) * X p q * prodVec u v q‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p : A × B, ∑ q : A × B, ‖star (prodVec u v p) * X p q * prodVec u v q‖ :=
        Finset.sum_le_sum fun p _ => norm_sum_le _ _
    _ ≤ ∑ p : A × B, ∑ q : A × B, ‖X p q‖ := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [norm_mul, norm_mul, norm_star]
        calc ‖prodVec u v p‖ * ‖X p q‖ * ‖prodVec u v q‖
            ≤ 1 * ‖X p q‖ * 1 := by
              gcongr
              · exact hpv p
              · exact hpv q
          _ = ‖X p q‖ := by ring

lemma quad_form_le_hSEP (X : Matrix (A × B) (A × B) ℂ) (u : A → ℂ) (v : B → ℂ)
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re ≤ hSEP X :=
  le_csSup (quad_form_bddAbove X) ⟨u, v, hu, hv, rfl⟩

lemma quad_form_le_hSEP_unnorm (X : Matrix (A × B) (A × B) ℂ) (u : A → ℂ) (v : B → ℂ) :
    (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re ≤ vecNormSq u * vecNormSq v * hSEP X := by
  by_cases hu : vecNormSq u = 0
  · have hu0 : ∀ a, u a = 0 := fun a => by
      have h1 : ‖u a‖ ^ 2 ≤ 0 := by
        rw [← hu]
        exact Finset.single_le_sum (f := fun x => ‖u x‖ ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ a)
      have h2 : ‖u a‖ = 0 := by nlinarith [norm_nonneg (u a)]
      exact norm_eq_zero.mp h2
    have hp0 : prodVec u v = 0 := by ext p; simp [prodVec, hu0]
    simp [hp0, hu]
  · by_cases hv : vecNormSq v = 0
    · have hv0 : ∀ b, v b = 0 := fun b => by
        have h1 : ‖v b‖ ^ 2 ≤ 0 := by
          rw [← hv]
          exact Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ b)
        have h2 : ‖v b‖ = 0 := by nlinarith [norm_nonneg (v b)]
        exact norm_eq_zero.mp h2
      have hp0 : prodVec u v = 0 := by ext p; simp [prodVec, hv0]
      simp [hp0, hv]
    · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hu)
      have hv_pos : 0 < vecNormSq v := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv)
      let cu : ℝ := (Real.sqrt (vecNormSq u))⁻¹
      let cv : ℝ := (Real.sqrt (vecNormSq v))⁻¹
      let u' : A → ℂ := fun a => (cu : ℂ) * u a
      let v' : B → ℂ := fun b => (cv : ℂ) * v b
      have hu' : vecNormSq u' = 1 := by
        change ∑ a : A, ‖(cu : ℂ) * u a‖ ^ 2 = 1
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          ← Finset.mul_sum]
        change cu ^ 2 * vecNormSq u = 1
        dsimp [cu]
        rw [inv_pow, Real.sq_sqrt hu_pos.le, inv_mul_cancel₀ hu_pos.ne']
      have hv' : vecNormSq v' = 1 := by
        change ∑ b : B, ‖(cv : ℂ) * v b‖ ^ 2 = 1
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          ← Finset.mul_sum]
        change cv ^ 2 * vecNormSq v = 1
        dsimp [cv]
        rw [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
      have hscale : (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re =
          vecNormSq u * vecNormSq v * (star (prodVec u' v') ⬝ᵥ X.mulVec (prodVec u' v')).re := by
        have hp : prodVec u' v' = ((cu * cv : ℝ) : ℂ) • prodVec u v := by
          ext p; simp only [prodVec, u', v', Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
        rw [hp, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        have hc : (vecNormSq u * vecNormSq v) * ((cu * cv) * (cu * cv)) = 1 := by
          have h1 : cu * cu = (vecNormSq u)⁻¹ := by
            dsimp [cu]; rw [← sq, inv_pow, Real.sq_sqrt hu_pos.le]
          have h2 : cv * cv = (vecNormSq v)⁻¹ := by
            dsimp [cv]; rw [← sq, inv_pow, Real.sq_sqrt hv_pos.le]
          calc vecNormSq u * vecNormSq v * (cu * cv * (cu * cv))
              = (vecNormSq u * (cu * cu)) * (vecNormSq v * (cv * cv)) := by ring
            _ = 1 * 1 := by rw [h1, h2, mul_inv_cancel₀ hu_pos.ne', mul_inv_cancel₀ hv_pos.ne']
            _ = 1 := one_mul 1
        calc (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re
            = 1 * (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re := (one_mul _).symm
          _ = (vecNormSq u * vecNormSq v * (cu * cv * (cu * cv))) *
                (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re := by rw [hc]
          _ = vecNormSq u * vecNormSq v *
                (cu * cv * (cu * cv) * (star (prodVec u v) ⬝ᵥ X.mulVec (prodVec u v)).re) := by ring
      rw [hscale]
      exact mul_le_mul_of_nonneg_left (quad_form_le_hSEP X u' v' hu' hv') (mul_nonneg hu_pos.le hv_pos.le)

lemma trace_mul_le_hSEP (X : Matrix (A × B) (A × B) ℂ) {σ : Matrix (A × B) (A × B) ℂ}
    (hσ : σ ∈ SEP A B) :
    (X * σ).trace.re ≤ hSEP X := by
  rcases hσ with ⟨⟨m, c, u, v, hc, rfl⟩, htr⟩
  have htr_eq : ∑ k : Fin m, c k * (vecNormSq (u k) * vecNormSq (v k)) = 1 := by
    have h1 : (∑ k : Fin m, (c k : ℂ) • kron (outerProd (u k)) (outerProd (v k))).trace =
        ((∑ k : Fin m, c k * (vecNormSq (u k) * vecNormSq (v k)) : ℝ) : ℂ) := by
      simp only [Matrix.trace_sum, Matrix.trace_smul, kron_trace, outerProd_trace, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul]
    rw [h1] at htr
    exact_mod_cast htr
  calc (X * ∑ k : Fin m, (c k : ℂ) • kron (outerProd (u k)) (outerProd (v k))).trace.re
      = ∑ k : Fin m, c k * (star (prodVec (u k) (v k)) ⬝ᵥ X.mulVec (prodVec (u k) (v k))).re := by
        simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
          ← outerProd_prodVec, trace_mul_outerProd, smul_eq_mul, Complex.re_sum,
          Complex.re_ofReal_mul]
    _ ≤ ∑ k : Fin m, c k * (vecNormSq (u k) * vecNormSq (v k) * hSEP X) := by
        refine Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (quad_form_le_hSEP_unnorm X (u k) (v k)) (hc k)
    _ = (∑ k : Fin m, c k * (vecNormSq (u k) * vecNormSq (v k))) * hSEP X := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = hSEP X := by rw [htr_eq, one_mul]

lemma hSEP_nonneg [Nonempty A] [Nonempty B] {X : Matrix (A × B) (A × B) ℂ} (hX : X.PosSemidef) :
    0 ≤ hSEP X := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let u : A → ℂ := Pi.single a₀ 1
  let v : B → ℂ := Pi.single b₀ 1
  have hu : vecNormSq u = 1 := by
    simp only [vecNormSq, u]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv : vecNormSq v = 1 := by
    simp only [vecNormSq, v]
    rw [Finset.sum_eq_single b₀]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact le_trans (hX.re_dotProduct_nonneg (prodVec u v)) (quad_form_le_hSEP X u v hu hv)

end Separable

/-! ### Section 3: Spectral Functional Calculus, Umegaki Relative Entropy, `E_R`, and `E_R^∞` -/

section RelativeEntropy

variable {I A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Spectral functional calculus `f(M)` for Hermitian `M` (and `0` otherwise). -/
noncomputable def matFunc (f : ℝ → ℝ) (M : Matrix I I ℂ) : Matrix I I ℂ := by
  classical
  exact if h : M.IsHermitian then
    (h.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => (f (h.eigenvalues i) : ℂ)) *
      (h.eigenvectorUnitary : Matrix I I ℂ)ᴴ
  else 0

/-- Base-2 matrix logarithm `log₂ M` via spectral functional calculus (0 on kernel). -/
noncomputable def matLog (M : Matrix I I ℂ) : Matrix I I ℂ :=
  matFunc (fun x => if 0 < x then log2 x else 0) M

/-- Spectral Umegaki relative entropy `D(ρ ‖ σ)` (in bits, base-2 log) when `supp ρ ⊆ supp σ`.
Defined via the spectral decompositions of `ρ` and `σ`:
`D(ρ ‖ σ) = ∑ i, ∑ j, |⟨u_i | v_j⟩|² * (λ_i * log₂(λ_i / μ_j))` (with `0 * log₂(0 / ·) = 0`). -/
noncomputable def qRelEnt (ρ σ : Matrix I I ℂ) : ℝ := by
  classical
  exact if h : ρ.IsHermitian ∧ σ.IsHermitian then
    let U : Matrix I I ℂ := h.1.eigenvectorUnitary
    let V : Matrix I I ℂ := h.2.eigenvectorUnitary
    let W : Matrix I I ℂ := Uᴴ * V
    ∑ i : I, ∑ j : I,
      ‖W i j‖ ^ 2 *
        (if 0 < h.1.eigenvalues i ∧ 0 < h.2.eigenvalues j then
          h.1.eigenvalues i * log2 (h.1.eigenvalues i / h.2.eigenvalues j)
        else 0)
  else 0

/-- Relative entropy of entanglement `E_R(ρ) = inf_{σ ∈ SEP, supp ρ ⊆ supp σ} D(ρ ‖ σ)`. -/
noncomputable def relEntEntang (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ σ ∈ SEP A B, suppIncluded ρ σ ∧ r = qRelEnt ρ σ }

/-- Regularized relative entropy of entanglement `E_R^∞(ρ) = inf_{n ≥ 1} E_R(ρ^{⊗n}) / n`. -/
noncomputable def regRelEntEntang (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = relEntEntang (bipartitePower n ρ) / (n : ℝ) }

/-- Conjugate-pair rate `c(r) = (1/2) E_R^∞(r ⊗ r̄)`. -/
noncomputable def conjPairRate (r : Matrix (A × B) (A × B) ℂ) : ℝ :=
  (1 / 2 : ℝ) * regRelEntEntang (tensorBipartite r (conjMat r))

/-- Multiplicity-free LU-twirl eligibility (Definition 1 in `main.tex`).
A state `r` is eligible if there exist finitely many (`m`) nonzero mutually orthogonal
projections `P_1, ..., P_m` summing to `I` such that the channel
`T(X) = ∑_i (Tr(P_i X) / Tr(P_i)) P_i` preserves `SEP` (being a convex combination / Haar
integral of local-unitary conjugations) and fixes `r`. -/
structure EligibleTwirl (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] where
  m : ℕ
  proj : Fin m → Matrix (A × B) (A × B) ℂ
  herm : ∀ i, (proj i).IsHermitian
  idem : ∀ i, proj i * proj i = proj i
  orth : ∀ i j, i ≠ j → proj i * proj j = 0
  sum_one : ∑ i : Fin m, proj i = 1
  trace_pos : ∀ i, 0 < (proj i).trace.re
  preserves_SEP : ∀ σ ∈ SEP A B,
    (∑ i : Fin m, (((proj i * σ).trace / (proj i).trace) : ℂ) • proj i) ∈ SEP A B

/-- Channel action `T(X) = ∑_i (Tr(P_i X) / Tr(P_i)) P_i` of an `EligibleTwirl`. -/
noncomputable def EligibleTwirl.apply (T : EligibleTwirl A B)
    (X : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  ∑ i : Fin T.m, (((T.proj i * X).trace / (T.proj i).trace) : ℂ) • T.proj i

/-- A bipartite state `r` is eligible if it is fixed by some `EligibleTwirl`. -/
def IsEligible (r : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ T : EligibleTwirl A B, T.apply r = r

end RelativeEntropy

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
