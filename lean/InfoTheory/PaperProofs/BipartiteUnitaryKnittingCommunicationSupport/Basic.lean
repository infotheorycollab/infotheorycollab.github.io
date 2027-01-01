import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for Bipartite Unitary Circuit Knitting

Defines the finite-dimensional quantum-information objects used throughout the paper:
- Outer products (`vecOuter`, `ketbra`), Kronecker products (`kron`), entrywise conjugation
  (`entrywiseConj`), partial traces (`partialTraceOut`, `partialTraceOutBip`), partial
  transpositions (`partialTransposeA`, `partialTransposeB`), and sequential Choi composition
  (`choiComp`).
- Bipartite unitaries, Choi vectors/matrices (`choiVec`, `choiMat`), realignment (`realign`),
  and operator Schmidt rank (`opSchmidtRank`).
- Normalized Hilbert–Schmidt inner product and norm (`hsInner`, `hsNorm`), Frobenius norm
  (`frobNorm`), trace norm (`traceNorm`), and spectral norm (`spectralNorm`).
- Operational instrument classes (`IsSignedLO`, `IsSignedLOCC_AB`, `IsSignedLOCC_BA`,
  `IsSignedLOCC`, `IsSignedSEP`, `IsSignedPPT`), quasiprobability overheads (`gammaOp`, `gammaLO`,
  `gammaLOCC_AB`, `gammaLOCC_BA`, `gammaLOCC`, `gammaSEP`, `gammaPPT`), the variational parameter
  `S_param` and `L_e`, and the five-level hierarchy `L_e ≤ γ_PPT ≤ γ_SEP ≤ γ_LOCC ≤ γ_LO`.
- Product-unitary `ℓ₁` norm (`nu1`), Harrow–Lowe product extent (`xiHL`), controlled unitaries,
  diagonal unitaries, `CZ_d`, and `B₃` sets.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

section MatrixBasics

/-- Outer product `|u⟩⟨v|`. -/
def vecOuter {ι κ : Type*} (u : ι → ℂ) (v : κ → ℂ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => u i * star (v j)

/-- Rank-one operator `|v⟩⟨v|`. -/
def ketbra {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  vecOuter v v

lemma ketbra_isHermitian {ι : Type*} (v : ι → ℂ) : (ketbra v).IsHermitian := by
  ext i j
  simp [ketbra, vecOuter, Matrix.conjTranspose_apply, mul_comm]

lemma ketbra_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (ketbra v).PosSemidef := by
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

lemma posSemidef_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma posSemidef_eq_sum_ketbra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A = ∑ r : ι, ((hA.isHermitian.eigenvalues r : ℝ) : ℂ) •
      ketbra (fun i => (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i r) := by
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  conv_lhs => rw [hspec]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    ketbra, vecOuter, Matrix.of_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    smul_eq_mul, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]; ring
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma trace_mul_ketbra {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A * ketbra v).trace = star v ⬝ᵥ A.mulVec v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketbra, vecOuter, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma complex_mul_star_self (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']

lemma complex_star_mul_self (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
  rw [mul_comm, complex_mul_star_self]

lemma trace_ketbra {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (ketbra v).trace = ∑ i, (‖v i‖ ^ 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, ketbra, vecOuter, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => complex_mul_star_self (v i)

lemma trace_ketbra_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (ketbra v).trace.re = ∑ i, ‖v i‖ ^ 2 := by
  rw [trace_ketbra, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_cast

/-- Entrywise complex conjugation `A^*`. -/
def entrywiseConj {ι κ : Type*} (A : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => star (A i j)

lemma entrywiseConj_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℂ) :
    entrywiseConj Aᴴ = Aᵀ := by
  ext i j
  simp [entrywiseConj, Matrix.conjTranspose_apply, Matrix.transpose_apply]

lemma entrywiseConj_transpose {ι κ : Type*} (A : Matrix ι κ ℂ) :
    entrywiseConj Aᵀ = Aᴴ := by
  ext i j
  simp [entrywiseConj, Matrix.conjTranspose_apply, Matrix.transpose_apply]

lemma entrywiseConj_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    entrywiseConj (A * B) = entrywiseConj A * entrywiseConj B := by
  ext i j
  simp only [entrywiseConj, Matrix.of_apply, Matrix.mul_apply, star_sum, star_mul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma complex_star_nonneg {z : ℂ} (hz : (0 : ℂ) ≤ z) : (0 : ℂ) ≤ star z := by
  rw [Complex.le_def] at hz ⊢
  simp only [Complex.zero_re, Complex.zero_im] at hz
  simp only [Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  exact ⟨hz.1, by linarith [hz.2]⟩

lemma entrywiseConj_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (entrywiseConj A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have h := congr_fun (congr_fun hA.1 i) j
    simp only [Matrix.conjTranspose_apply, entrywiseConj, Matrix.of_apply] at h ⊢
    rw [star_star, ← h, star_star]
  · have h := hA.2 (fun i => star (x i))
    have heq : star x ⬝ᵥ (entrywiseConj A).mulVec x =
        star (star (fun i => star (x i)) ⬝ᵥ A.mulVec (fun i => star (x i))) := by
      simp only [dotProduct, Matrix.mulVec, entrywiseConj, Matrix.of_apply,
        Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [heq]
    exact complex_star_nonneg h

lemma transpose_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  have h : Aᵀ = entrywiseConj A := by
    ext i j
    have hH := congr_fun (congr_fun hA.isHermitian j) i
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, entrywiseConj,
      Matrix.of_apply] at hH ⊢
    exact hH.symm
  rw [h]
  exact entrywiseConj_posSemidef hA

/-- Tensor product of vectors `u ⊗ v`. -/
def tensorVec {ι κ : Type*} (u : ι → ℂ) (v : κ → ℂ) : ι × κ → ℂ :=
  fun p => u p.1 * v p.2

/-- Kronecker product `A ⊗ B` indexed by `(ι₁ × κ₁) × (ι₂ × κ₂)`. -/
def kron {ι₁ ι₂ κ₁ κ₂ : Type*} (A : Matrix ι₁ ι₂ ℂ) (B : Matrix κ₁ κ₂ ℂ) :
    Matrix (ι₁ × κ₁) (ι₂ × κ₂) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

lemma kron_mul {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₂] [Fintype κ₂]
    (A₁ : Matrix ι₁ ι₂ ℂ) (A₂ : Matrix ι₂ ι₃ ℂ)
    (B₁ : Matrix κ₁ κ₂ ℂ) (B₂ : Matrix κ₂ κ₃ ℂ) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, k₁⟩ ⟨i₃, k₃⟩
  simp only [Matrix.mul_apply, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  ring

lemma kron_conjTranspose {ι₁ ι₂ κ₁ κ₂ : Type*}
    (A : Matrix ι₁ ι₂ ℂ) (B : Matrix κ₁ κ₂ ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [kron, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul]
  ring

lemma kron_one {ι₁ κ₁ : Type*} [DecidableEq ι₁] [DecidableEq κ₁] :
    kron (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix κ₁ κ₁ ℂ) = 1 := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  by_cases hi : i = i' <;> by_cases hk : k = k' <;>
    simp [kron, Matrix.one_apply, hi, hk]

lemma kron_ketbra {ι κ : Type*} (u : ι → ℂ) (v : κ → ℂ) :
    kron (ketbra u) (ketbra v) = ketbra (tensorVec u v) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [kron, ketbra, vecOuter, tensorVec, Matrix.of_apply, star_mul]
  ring

lemma kron_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (kron A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

lemma kron_posSemidef {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (kron A B).PosSemidef := by
  have hkron_sum : kron A B =
      ∑ r : ι, ∑ s : κ, ((hA.isHermitian.eigenvalues r * hB.isHermitian.eigenvalues s : ℝ) : ℂ) •
        ketbra (tensorVec
          (fun i => (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i r)
          (fun j => (hB.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) j s)) := by
    conv_lhs => rw [posSemidef_eq_sum_ketbra hA, posSemidef_eq_sum_ketbra hB]
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp only [kron, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ketbra, vecOuter, tensorVec, star_mul, Complex.ofReal_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hkron_sum]
  refine posSemidef_sum Finset.univ _ fun r _ => posSemidef_sum Finset.univ _ fun s _ => ?_
  have hnn : (0 : ℂ) ≤ ((hA.isHermitian.eigenvalues r * hB.isHermitian.eigenvalues s : ℝ) : ℂ) := by
    exact_mod_cast mul_nonneg (hA.eigenvalues_nonneg r) (hB.eigenvalues_nonneg s)
  exact (ketbra_posSemidef _).smul hnn

lemma trace_mul_posSemidef_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  conv_rhs => rw [posSemidef_eq_sum_ketbra hB]
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, trace_mul_ketbra]
  have hq : 0 ≤ (star (fun i => (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i r) ⬝ᵥ
      A.mulVec (fun i => (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i r)).re := by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
      (fun i => (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i r)
    exact (Complex.le_def.mp h0).1
  exact mul_nonneg (hB.eigenvalues_nonneg r) hq

/-- Partial trace over the output (second) factor `Tr_out : L(ι × ι) → L(ι)`. -/
def partialTraceOut {ι : Type*} [Fintype ι] (J : Matrix (ι × ι) (ι × ι) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ o : ι, J (i, o) (j, o)

/-- Partial trace over both output factors `Tr_{A_out B_out}` on `(α × α) × (β × β)`. -/
def partialTraceOutBip {α β : Type*} [Fintype α] [Fintype β]
    (J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun ⟨a, b⟩ ⟨a', b'⟩ => ∑ ao : α, ∑ bo : β, J ((a, ao), (b, bo)) ((a', ao), (b', bo))

lemma partialTraceOutBip_kron {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix (α × α) (α × α) ℂ) (B : Matrix (β × β) (β × β) ℂ) :
    partialTraceOutBip (kron A B) = kron (partialTraceOut A) (partialTraceOut B) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceOutBip, partialTraceOut, kron, Matrix.of_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ao _ => ?_
  rw [Finset.mul_sum]

lemma partialTraceOut_sum {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (f : κ → Matrix (ι × ι) (ι × ι) ℂ) :
    partialTraceOut (∑ k ∈ s, f k) = ∑ k ∈ s, partialTraceOut (f k) := by
  ext i j
  simp only [partialTraceOut, Matrix.of_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

lemma partialTraceOutBip_sum {α β κ : Type*} [Fintype α] [Fintype β] (s : Finset κ)
    (f : κ → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    partialTraceOutBip (∑ k ∈ s, f k) = ∑ k ∈ s, partialTraceOutBip (f k) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceOutBip, Matrix.of_apply, Matrix.sum_apply]
  calc ∑ ao : α, ∑ bo : β, ∑ k ∈ s, f k ((a, ao), (b, bo)) ((a', ao), (b', bo))
      = ∑ ao : α, ∑ k ∈ s, ∑ bo : β, f k ((a, ao), (b, bo)) ((a', ao), (b', bo)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ s, ∑ ao : α, ∑ bo : β, f k ((a, ao), (b, bo)) ((a', ao), (b', bo)) :=
        Finset.sum_comm

/-- Sequential composition of local CP maps in Choi representation:
    `choiComp J₂ J₁` is the Choi matrix of `E₂ ∘ E₁`. -/
def choiComp {ι : Type*} [Fintype ι]
    (J₂ J₁ : Matrix (ι × ι) (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun ⟨i, o⟩ ⟨i', o'⟩ => ∑ m : ι, ∑ m' : ι, J₁ (i, m) (i', m') * J₂ (m, o) (m', o')

lemma choiComp_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J₂ J₁ : Matrix (ι × ι) (ι × ι) ℂ} (h₂ : J₂.PosSemidef) (h₁ : J₁.PosSemidef) :
    (choiComp J₂ J₁).PosSemidef := by
  have hsum : choiComp J₂ J₁ =
      ∑ r₁ : ι × ι, ∑ r₂ : ι × ι,
        ((h₁.isHermitian.eigenvalues r₁ * h₂.isHermitian.eigenvalues r₂ : ℝ) : ℂ) •
        ketbra (fun p : ι × ι => ∑ m : ι,
          (h₁.isHermitian.eigenvectorUnitary : Matrix (ι × ι) (ι × ι) ℂ) (p.1, m) r₁ *
          (h₂.isHermitian.eigenvectorUnitary : Matrix (ι × ι) (ι × ι) ℂ) (m, p.2) r₂) := by
    conv_lhs => rw [posSemidef_eq_sum_ketbra h₂, posSemidef_eq_sum_ketbra h₁]
    ext ⟨i, o⟩ ⟨i', o'⟩
    simp only [choiComp, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ketbra, vecOuter, star_sum, star_mul, Complex.ofReal_mul]
    have hL : ∀ m m' : ι,
        (∑ r₁ : ι × ι, (h₁.isHermitian.eigenvalues r₁ : ℂ) *
          ((h₁.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (i, m) r₁ *
           star ((h₁.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (i', m') r₁))) *
        (∑ r₂ : ι × ι, (h₂.isHermitian.eigenvalues r₂ : ℂ) *
          ((h₂.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (m, o) r₂ *
           star ((h₂.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (m', o') r₂))) =
        ∑ r₁ : ι × ι, ∑ r₂ : ι × ι,
          (h₁.isHermitian.eigenvalues r₁ : ℂ) * (h₂.isHermitian.eigenvalues r₂ : ℂ) *
          ((h₁.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (i, m) r₁ *
           (h₂.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (m, o) r₂ *
           (star ((h₁.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (i', m') r₁) *
            star ((h₂.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (m', o') r₂))) := by
      intro m m'
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      ring
    simp_rw [hL]
    -- Swap (m, m') with (r₁, r₂)
    rw [Finset.sum_comm]
    trans (∑ m' : ι, ∑ r₁ : ι × ι, ∑ m : ι, ∑ r₂ : ι × ι,
      (h₁.isHermitian.eigenvalues r₁ : ℂ) * (h₂.isHermitian.eigenvalues r₂ : ℂ) *
      ((h₁.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (i, m) r₁ *
       (h₂.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (m, o) r₂ *
       (star ((h₁.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (i', m') r₁) *
        star ((h₂.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (m', o') r₂))))
    · refine Finset.sum_congr rfl fun m' _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_comm]
      trans (∑ m : ι, ∑ r₂ : ι × ι, ∑ m' : ι,
        (h₁.isHermitian.eigenvalues r₁ : ℂ) * (h₂.isHermitian.eigenvalues r₂ : ℂ) *
        ((h₁.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (i, m) r₁ *
         (h₂.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (m, o) r₂ *
         (star ((h₁.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (i', m') r₁) *
          star ((h₂.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) (m', o') r₂))))
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        ring
  rw [hsum]
  refine posSemidef_sum Finset.univ _ fun r₁ _ => posSemidef_sum Finset.univ _ fun r₂ _ => ?_
  have hnn : (0 : ℂ) ≤ ((h₁.isHermitian.eigenvalues r₁ * h₂.isHermitian.eigenvalues r₂ : ℝ) : ℂ) := by
    exact_mod_cast mul_nonneg (h₁.eigenvalues_nonneg r₁) (h₂.eigenvalues_nonneg r₂)
  exact (ketbra_posSemidef _).smul hnn

lemma partialTraceOut_choiComp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J₂ J₁ : Matrix (ι × ι) (ι × ι) ℂ} (h₂ : partialTraceOut J₂ = 1) :
    partialTraceOut (choiComp J₂ J₁) = partialTraceOut J₁ := by
  ext i i'
  simp only [partialTraceOut, choiComp, Matrix.of_apply]
  calc ∑ o : ι, ∑ m : ι, ∑ m' : ι, J₁ (i, m) (i', m') * J₂ (m, o) (m', o)
      = ∑ m : ι, ∑ m' : ι, J₁ (i, m) (i', m') * (∑ o : ι, J₂ (m, o) (m', o)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ m : ι, ∑ m' : ι, J₁ (i, m) (i', m') * (1 : Matrix ι ι ℂ) m m' := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
          have hm := congr_fun (congr_fun h₂ m) m'
          simp only [partialTraceOut, Matrix.of_apply] at hm
          rw [hm]
    _ = ∑ m : ι, J₁ (i, m) (i', m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single m]
          · simp
          · intro m' _ hm'; simp [Ne.symm hm']
          · intro h; exact absurd (Finset.mem_univ m) h

/-- Partial transposition on the first factor `T_A`. -/
def partialTransposeA {ι κ : Type*} (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun ⟨a, b⟩ ⟨a', b'⟩ => M (a', b) (a, b')

/-- Partial transposition on the second factor `T_B`. -/
def partialTransposeB {ι κ : Type*} (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun ⟨a, b⟩ ⟨a', b'⟩ => M (a, b') (a', b)

lemma partialTransposeA_involutive {ι κ : Type*} (M : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTransposeA (partialTransposeA M) = M := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

lemma partialTransposeB_involutive {ι κ : Type*} (M : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTransposeB (partialTransposeB M) = M := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

lemma partialTransposeA_kron {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    partialTransposeA (kron A B) = kron Aᵀ B := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

lemma partialTransposeB_kron {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    partialTransposeB (kron A B) = kron A Bᵀ := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

lemma trace_mul_partialTransposeA {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M N : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTransposeA M * N).trace = (M * partialTransposeA N).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeA, Matrix.of_apply,
    Fintype.sum_prod_type]
  trans (∑ a' : ι, ∑ b : κ, ∑ a : ι, ∑ b' : κ, M (a', b) (a, b') * N (a', b') (a, b))
  · rw [Finset.sum_comm]
    trans (∑ b : κ, ∑ a' : ι, ∑ a : ι, ∑ b' : κ, M (a', b) (a, b') * N (a', b') (a, b))
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    · rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => rfl

lemma trace_mul_partialTransposeB {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M N : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTransposeB M * N).trace = (M * partialTransposeB N).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeB, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  trans (∑ a' : ι, ∑ b' : κ, ∑ b : κ, M (a, b') (a', b) * N (a', b') (a, b))
  · refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
  · rw [Finset.sum_comm]

/-- Frobenius norm squared `‖A‖₂² = ∑_{i,j} |A_{ij}|²`. -/
noncomputable def frobNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2

/-- Frobenius norm `‖A‖₂ = √(∑_{i,j} |A_{ij}|²)`. -/
noncomputable def frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Normalized Hilbert–Schmidt inner product `⟨X, Y⟩_HS = (1/|ι|) Tr(Xᴴ Y)`. -/
noncomputable def hsInner {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) : ℂ :=
  ((Fintype.card ι : ℝ)⁻¹ : ℂ) * (Xᴴ * Y).trace

/-- Normalized Hilbert–Schmidt norm `‖X‖_HS = √(Re ⟨X, X⟩_HS)`. -/
noncomputable def hsNorm {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (hsInner X X).re

/-- Trace norm `‖M‖₁` (sum of singular values of `M`). -/
noncomputable def traceNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) : ℝ :=
  ∑ j : κ, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues j)

/-- Unconditional spectral norm `‖M‖_∞ := sSup { σ_j(M) }`. -/
noncomputable def spectralNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) : ℝ :=
  sSup (Set.range fun j : κ =>
    Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues j))

/-- Positive semidefinite square root `A^{1/2}` via spectral theorem. -/
noncomputable def posSemidefSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : Matrix ι ι ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    (star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ))

lemma posSemidefSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSemidefSqrt hA * posSemidefSqrt hA = A := by
  unfold posSemidefSqrt
  have hU : (star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.prop
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  calc ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
        ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ))
      = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
          (star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
            (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
          Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) := by
          simp only [Matrix.mul_assoc]
    _ = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          (Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
           Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))) *
          star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
          star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i
          simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    _ = A := hspec.symm

end MatrixBasics

section BipartiteUnitaryAndChoi

/-- A matrix `U` is unitary iff `Uᴴ * U = 1`. -/
def IsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  Uᴴ * U = 1

/-- Choi vector `|K⟩⟩` of a local operator `K : Matrix ι ι ℂ`. -/
def krausVec {ι : Type*} (K : Matrix ι ι ℂ) : ι × ι → ℂ :=
  fun ⟨i_in, i_out⟩ => K i_out i_in

/-- Choi matrix `|K⟩⟩⟨⟨K|` of a single-Kraus CP map `ρ ↦ K ρ Kᴴ`. -/
def krausChoi {ι : Type*} (K : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  ketbra (krausVec K)

lemma krausChoi_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) :
    (krausChoi K).PosSemidef :=
  ketbra_posSemidef (krausVec K)

lemma partialTraceOut_krausChoi {ι : Type*} [Fintype ι] (K : Matrix ι ι ℂ) :
    partialTraceOut (krausChoi K) = (Kᴴ * K)ᵀ := by
  ext i j
  simp only [partialTraceOut, krausChoi, ketbra, vecOuter, krausVec, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun o _ => mul_comm _ _

/-- Unnormalized Choi vector `|U⟩⟩` grouped as `(A_in, A_out) × (B_in, B_out)`. -/
def choiVec {α β : Type*} (U : Matrix (α × β) (α × β) ℂ) : (α × α) × (β × β) → ℂ :=
  fun ⟨⟨a_i, a_o⟩, ⟨b_i, b_o⟩⟩ => U (a_o, b_o) (a_i, b_i)

/-- Unnormalized Choi matrix `J_U = |U⟩⟩⟨⟨U|`. -/
def choiMat {α β : Type*} (U : Matrix (α × β) (α × β) ℂ) :
    Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
  ketbra (choiVec U)

/-- Realigned matrix `U^Γ ∈ L(H_{B_in B_out}, H_{A_in A_out})`. -/
def realign {α β : Type*} (U : Matrix (α × β) (α × β) ℂ) : Matrix (α × α) (β × β) ℂ :=
  Matrix.of fun ⟨a_i, a_o⟩ ⟨b_i, b_o⟩ => U (a_o, b_o) (a_i, b_i)

/-- Operator Schmidt rank `r_op(U) := rank(U^Γ)`. -/
noncomputable def opSchmidtRank {α β : Type*} [Fintype α] [Fintype β]
    (U : Matrix (α × β) (α × β) ℂ) : ℕ :=
  (realign U).rank

lemma partialTraceOutBip_choiMat {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) :
    partialTraceOutBip (choiMat U) = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceOutBip, choiMat, ketbra, vecOuter, choiVec, Matrix.of_apply]
  have hentry : ∑ ao : α, ∑ bo : β, U (ao, bo) (a, b) * star (U (ao, bo) (a', b')) =
      (Uᴴ * U) (a', b') (a, b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ao _ => Finset.sum_congr rfl fun bo _ => ?_
    ring
  rw [hentry, hU]
  by_cases h : (a, b) = (a', b')
  · rw [h]
  · rw [Matrix.one_apply_ne (Ne.symm h), Matrix.one_apply_ne h]

/-- Density operator `ρ ∈ D(H)`: positive semidefinite with trace 1. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Variational parameter `S(U) = max_{ρ_A, ρ_B ∈ D} ‖(√ρ_A ⊗ I) U^Γ (√ρ_B ⊗ I)‖₁` (eq. (4)). -/
noncomputable def S_param {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup { v : ℝ | ∃ (ρA : Matrix α α ℂ) (ρB : Matrix β β ℂ)
    (hA : IsDensityMatrix ρA) (hB : IsDensityMatrix ρB),
    v = traceNorm (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U *
      kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)) }

/-- Input-optimized entanglement-robustness lower bound `L_e(U) = 2 S(U)² - 1`. -/
noncomputable def L_e {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  2 * (S_param U) ^ 2 - 1

end BipartiteUnitaryAndChoi

section OperationalClasses

/-- A matrix `J` is the Choi matrix of a bipartite CPTP map. -/
def IsBipCPTP {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop :=
  J.PosSemidef ∧ partialTraceOutBip J = 1

/-- Signed effective map in `D(LO)`. -/
def IsSignedLO {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop :=
  ∃ (m n : ℕ) (A : Fin m → Matrix (α × α) (α × α) ℂ)
    (B : Fin n → Matrix (β × β) (β × β) ℂ) (c : Fin m → Fin n → ℝ),
    (∀ x, (A x).PosSemidef) ∧ partialTraceOut (∑ x, A x) = 1 ∧
    (∀ y, (B y).PosSemidef) ∧ partialTraceOut (∑ y, B y) = 1 ∧
    (∀ x y, |c x y| ≤ 1) ∧
    M = ∑ x, ∑ y, (c x y : ℂ) • kron (A x) (B y)

/-- Signed effective map in `D(LOCC_{A→B})`. -/
def IsSignedLOCC_AB {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop :=
  ∃ (m n : ℕ) (A : Fin m → Matrix (α × α) (α × α) ℂ)
    (B : Fin m → Fin n → Matrix (β × β) (β × β) ℂ) (c : Fin m → Fin n → ℝ),
    (∀ x, (A x).PosSemidef) ∧ partialTraceOut (∑ x, A x) = 1 ∧
    (∀ x y, (B x y).PosSemidef) ∧ (∀ x, partialTraceOut (∑ y, B x y) = 1) ∧
    (∀ x y, |c x y| ≤ 1) ∧
    M = ∑ x, ∑ y, (c x y : ℂ) • kron (A x) (B x y)

/-- Signed effective map in `D(LOCC_{B→A})`. -/
def IsSignedLOCC_BA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop :=
  ∃ (m n : ℕ) (B : Fin n → Matrix (β × β) (β × β) ℂ)
    (A : Fin n → Fin m → Matrix (α × α) (α × α) ℂ) (c : Fin n → Fin m → ℝ),
    (∀ y, (B y).PosSemidef) ∧ partialTraceOut (∑ y, B y) = 1 ∧
    (∀ y x, (A y x).PosSemidef) ∧ (∀ y, partialTraceOut (∑ x, A y x) = 1) ∧
    (∀ y x, |c y x| ≤ 1) ∧
    M = ∑ y, ∑ x, (c y x : ℂ) • kron (A y x) (B y)

/-- Unnormalized separable cone `SEP` on `(α × α) × (β × β)`. -/
def IsSepCone {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Matrix (α × α) (α × α) ℂ)
    (B : Fin m → Matrix (β × β) (β × β) ℂ),
    (∀ z, (A z).PosSemidef ∧ (B z).PosSemidef) ∧
    J = ∑ z, kron (A z) (B z)

/-- Signed effective map in `D(SEP)`. -/
def IsSignedSEP {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Matrix (α × α) (α × α) ℂ)
    (B : Fin m → Matrix (β × β) (β × β) ℂ) (c : Fin m → ℝ),
    (∀ z, (A z).PosSemidef ∧ (B z).PosSemidef) ∧
    partialTraceOutBip (∑ z, kron (A z) (B z)) = 1 ∧
    (∀ z, |c z| ≤ 1) ∧
    M = ∑ z, (c z : ℂ) • kron (A z) (B z)

/-- Signed effective map in `D(PPT)`. -/
def IsSignedPPT {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop :=
  ∃ (m : ℕ) (E : Fin m → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) (c : Fin m → ℝ),
    (∀ z, (E z).PosSemidef ∧ (partialTransposeB (E z)).PosSemidef) ∧
    partialTraceOutBip (∑ z, E z) = 1 ∧
    (∀ z, |c z| ≤ 1) ∧
    M = ∑ z, (c z : ℂ) • E z

/-- Finite-round LOCC protocol tree generating signed effective maps in `D(LOCC)`. -/
inductive LOCCSignTree.{u, v} (α : Type u) (β : Type v)
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] : Type (max u v)
  | leaf (c : ℝ) (hc : |c| ≤ 1) : LOCCSignTree α β
  | roundA (m : ℕ) (A : Fin m → Matrix (α × α) (α × α) ℂ)
      (hA : ∀ x, (A x).PosSemidef) (hAtp : partialTraceOut (∑ x, A x) = 1)
      (next : Fin m → LOCCSignTree α β) : LOCCSignTree α β
  | roundB (n : ℕ) (B : Fin n → Matrix (β × β) (β × β) ℂ)
      (hB : ∀ y, (B y).PosSemidef) (hBtp : partialTraceOut (∑ y, B y) = 1)
      (next : Fin n → LOCCSignTree α β) : LOCCSignTree α β

/-- Signed Choi map generated by a finite-round LOCC tree composed after local prefix `(J_A, J_B)`. -/
noncomputable def LOCCSignTree.evalAux {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] :
    LOCCSignTree α β → Matrix (α × α) (α × α) ℂ → Matrix (β × β) (β × β) ℂ →
    Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ
  | .leaf c _, JA, JB => (c : ℂ) • kron JA JB
  | .roundA _ A _ _ next, JA, JB => ∑ x, (next x).evalAux (choiComp (A x) JA) JB
  | .roundB _ B _ _ next, JA, JB => ∑ y, (next y).evalAux JA (choiComp (B y) JB)

/-- Signed Choi map of a finite-round LOCC tree starting from the identity channels. -/
noncomputable def LOCCSignTree.eval {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (t : LOCCSignTree α β) :
    Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
  t.evalAux (krausChoi (1 : Matrix α α ℂ)) (krausChoi (1 : Matrix β β ℂ))

/-- Signed effective map in `D(LOCC)`. -/
def IsSignedLOCC {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop :=
  ∃ t : LOCCSignTree α β, t.eval = M

/-- Optimal quasiprobability simulation overhead `γ_F(J)` over an operational class `F`. -/
noncomputable def gammaOp {α β : Type*}
    (F : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ → Prop)
    (J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : ℝ :=
  sInf { g : ℝ | ∃ (k : ℕ) (a : Fin k → ℝ)
    (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
    (∀ i, F (M i)) ∧ J = ∑ i, (a i : ℂ) • M i ∧ g = ∑ i, |a i| }

noncomputable def gammaLO {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  gammaOp IsSignedLO (choiMat U)

noncomputable def gammaLOCC_AB {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  gammaOp IsSignedLOCC_AB (choiMat U)

noncomputable def gammaLOCC_BA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  gammaOp IsSignedLOCC_BA (choiMat U)

noncomputable def gammaLOCC {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  gammaOp IsSignedLOCC (choiMat U)

noncomputable def gammaSEP {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  gammaOp IsSignedSEP (choiMat U)

noncomputable def gammaPPT {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  gammaOp IsSignedPPT (choiMat U)

lemma isSignedLO_imp_isSignedLOCC_AB {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (h : IsSignedLO M) : IsSignedLOCC_AB M := by
  rcases h with ⟨m, n, A, B, c, hA, hAtp, hB, hBtp, hc, hM⟩
  exact ⟨m, n, A, fun _ => B, c, hA, hAtp, fun _ => hB, fun _ => hBtp, hc, hM⟩

lemma isSignedLO_imp_isSignedLOCC_BA {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (h : IsSignedLO M) : IsSignedLOCC_BA M := by
  rcases h with ⟨m, n, A, B, c, hA, hAtp, hB, hBtp, hc, hM⟩
  refine ⟨m, n, B, fun _ => A, fun y x => c x y, hB, hBtp, fun _ => hA, fun _ => hAtp,
    fun y x => hc x y, ?_⟩
  rw [hM, Finset.sum_comm]

lemma choiComp_krausChoi_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    choiComp J (krausChoi (1 : Matrix ι ι ℂ)) = J := by
  ext ⟨i, o⟩ ⟨i', o'⟩
  simp only [choiComp, krausChoi, ketbra, vecOuter, krausVec, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i']
    · simp
    · intro m' _ hm'; simp [hm']
    · intro h; exact absurd (Finset.mem_univ i') h
  · intro m _ hm
    refine Finset.sum_eq_zero fun m' _ => ?_
    simp [hm]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma isSignedLOCC_AB_imp_isSignedLOCC {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (h : IsSignedLOCC_AB M) : IsSignedLOCC M := by
  rcases h with ⟨m, n, A, B, c, hA, hAtp, hB, hBtp, hc, hM⟩
  refine ⟨.roundA m A hA hAtp (fun x => .roundB n (B x) (hB x) (hBtp x)
    (fun y => .leaf (c x y) (hc x y))), ?_⟩
  simp only [LOCCSignTree.eval, LOCCSignTree.evalAux, choiComp_krausChoi_one, hM]

lemma isSignedLOCC_BA_imp_isSignedLOCC {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (h : IsSignedLOCC_BA M) : IsSignedLOCC M := by
  rcases h with ⟨m, n, B, A, c, hB, hBtp, hA, hAtp, hc, hM⟩
  refine ⟨.roundB n B hB hBtp (fun y => .roundA m (A y) (hA y) (hAtp y)
    (fun x => .leaf (c y x) (hc y x))), ?_⟩
  simp only [LOCCSignTree.eval, LOCCSignTree.evalAux, choiComp_krausChoi_one, hM]

lemma isSignedLO_imp_isSignedLOCC {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (h : IsSignedLO M) : IsSignedLOCC M :=
  isSignedLOCC_AB_imp_isSignedLOCC (isSignedLO_imp_isSignedLOCC_AB h)

private lemma loccSignTree_evalAux_sep {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (t : LOCCSignTree α β)
    (JA : Matrix (α × α) (α × α) ℂ) (JB : Matrix (β × β) (β × β) ℂ)
    (hJA : JA.PosSemidef) (hJB : JB.PosSemidef) :
    ∃ (k : ℕ) (A : Fin k → Matrix (α × α) (α × α) ℂ)
      (B : Fin k → Matrix (β × β) (β × β) ℂ) (c : Fin k → ℝ),
      (∀ z, (A z).PosSemidef ∧ (B z).PosSemidef) ∧
      partialTraceOutBip (∑ z, kron (A z) (B z)) =
        kron (partialTraceOut JA) (partialTraceOut JB) ∧
      (∀ z, |c z| ≤ 1) ∧
      t.evalAux JA JB = ∑ z, (c z : ℂ) • kron (A z) (B z) := by
  induction t generalizing JA JB with
  | leaf c hc =>
    refine ⟨1, fun _ => JA, fun _ => JB, fun _ => c, fun _ => ⟨hJA, hJB⟩, ?_, fun _ => hc, ?_⟩
    · simp [partialTraceOutBip_kron]
    · simp [LOCCSignTree.evalAux]
  | roundA m A hA hAtp next ih =>
    have hch : ∀ x : Fin m,
        ∃ (k : ℕ) (Ax : Fin k → Matrix (α × α) (α × α) ℂ)
          (Bx : Fin k → Matrix (β × β) (β × β) ℂ) (cx : Fin k → ℝ),
          (∀ z, (Ax z).PosSemidef ∧ (Bx z).PosSemidef) ∧
          partialTraceOutBip (∑ z, kron (Ax z) (Bx z)) =
            kron (partialTraceOut (choiComp (A x) JA)) (partialTraceOut JB) ∧
          (∀ z, |cx z| ≤ 1) ∧
          (next x).evalAux (choiComp (A x) JA) JB = ∑ z, (cx z : ℂ) • kron (Ax z) (Bx z) :=
      fun x => ih x (choiComp (A x) JA) JB (choiComp_posSemidef (hA x) hJA) hJB
    choose k Ax Bx cx hAB htp hc heval using hch
    let σ := (x : Fin m) × Fin (k x)
    let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
    refine ⟨Fintype.card σ, fun z => Ax (e z).1 (e z).2, fun z => Bx (e z).1 (e z).2,
      fun z => cx (e z).1 (e z).2, fun z => hAB (e z).1 (e z).2, ?_, fun z => hc (e z).1 (e z).2, ?_⟩
    · have hsum1 : ∑ z : Fin (Fintype.card σ), kron (Ax (e z).1 (e z).2) (Bx (e z).1 (e z).2) =
          ∑ x : Fin m, ∑ y : Fin (k x), kron (Ax x y) (Bx x y) := by
        rw [Equiv.sum_comp e (fun p : σ => kron (Ax p.1 p.2) (Bx p.1 p.2)), Fintype.sum_sigma]
      rw [hsum1, partialTraceOutBip_sum]
      simp_rw [htp]
      have hAcomp : ∑ x : Fin m, choiComp (A x) JA = choiComp (∑ x, A x) JA := by
        ext ⟨i, o⟩ ⟨i', o'⟩
        simp only [Matrix.sum_apply, choiComp, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.sum_apply, kron, Matrix.of_apply]
      rw [← Finset.sum_mul]
      congr 1
      have hpt : (∑ x : Fin m, partialTraceOut (choiComp (A x) JA)) a a' =
          partialTraceOut JA a a' := by
        rw [← partialTraceOut_sum, hAcomp, partialTraceOut_choiComp hAtp]
      simpa [Matrix.sum_apply] using hpt
    · simp only [LOCCSignTree.evalAux, heval]
      rw [Equiv.sum_comp e (fun p : σ => (cx p.1 p.2 : ℂ) • kron (Ax p.1 p.2) (Bx p.1 p.2)),
        Fintype.sum_sigma]
  | roundB n B hB hBtp next ih =>
    have hch : ∀ y : Fin n,
        ∃ (k : ℕ) (Ay : Fin k → Matrix (α × α) (α × α) ℂ)
          (By : Fin k → Matrix (β × β) (β × β) ℂ) (cy : Fin k → ℝ),
          (∀ z, (Ay z).PosSemidef ∧ (By z).PosSemidef) ∧
          partialTraceOutBip (∑ z, kron (Ay z) (By z)) =
            kron (partialTraceOut JA) (partialTraceOut (choiComp (B y) JB)) ∧
          (∀ z, |cy z| ≤ 1) ∧
          (next y).evalAux JA (choiComp (B y) JB) = ∑ z, (cy z : ℂ) • kron (Ay z) (By z) :=
      fun y => ih y JA (choiComp (B y) JB) hJA (choiComp_posSemidef (hB y) hJB)
    choose k Ay By cy hAB htp hc heval using hch
    let σ := (y : Fin n) × Fin (k y)
    let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
    refine ⟨Fintype.card σ, fun z => Ay (e z).1 (e z).2, fun z => By (e z).1 (e z).2,
      fun z => cy (e z).1 (e z).2, fun z => hAB (e z).1 (e z).2, ?_, fun z => hc (e z).1 (e z).2, ?_⟩
    · have hsum1 : ∑ z : Fin (Fintype.card σ), kron (Ay (e z).1 (e z).2) (By (e z).1 (e z).2) =
          ∑ y : Fin n, ∑ x : Fin (k y), kron (Ay y x) (By y x) := by
        rw [Equiv.sum_comp e (fun p : σ => kron (Ay p.1 p.2) (By p.1 p.2)), Fintype.sum_sigma]
      rw [hsum1, partialTraceOutBip_sum]
      simp_rw [htp]
      have hBcomp : ∑ y : Fin n, choiComp (B y) JB = choiComp (∑ y, B y) JB := by
        ext ⟨i, o⟩ ⟨i', o'⟩
        simp only [Matrix.sum_apply, choiComp, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.sum_apply, kron, Matrix.of_apply]
      rw [← Finset.mul_sum]
      congr 1
      have hpt : (∑ y : Fin n, partialTraceOut (choiComp (B y) JB)) b b' =
          partialTraceOut JB b b' := by
        rw [← partialTraceOut_sum, hBcomp, partialTraceOut_choiComp hBtp]
      simpa [Matrix.sum_apply] using hpt
    · simp only [LOCCSignTree.evalAux, heval]
      rw [Equiv.sum_comp e (fun p : σ => (cy p.1 p.2 : ℂ) • kron (Ay p.1 p.2) (By p.1 p.2)),
        Fintype.sum_sigma]

lemma isSignedLOCC_imp_isSignedSEP {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (h : IsSignedLOCC M) : IsSignedSEP M := by
  rcases h with ⟨t, rfl⟩
  have h1 := loccSignTree_evalAux_sep t (krausChoi (1 : Matrix α α ℂ))
    (krausChoi (1 : Matrix β β ℂ)) (krausChoi_posSemidef _) (krausChoi_posSemidef _)
  rcases h1 with ⟨k, A, B, c, hAB, htp, hc, heval⟩
  refine ⟨k, A, B, c, hAB, ?_, hc, heval⟩
  rw [htp, partialTraceOut_krausChoi, partialTraceOut_krausChoi]
  simp [kron_one]

lemma isSignedSEP_imp_isSignedPPT {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (h : IsSignedSEP M) : IsSignedPPT M := by
  rcases h with ⟨m, A, B, c, hAB, htp, hc, hM⟩
  refine ⟨m, fun z => kron (A z) (B z), c, fun z => ?_, htp, hc, hM⟩
  refine ⟨kron_posSemidef (hAB z).1 (hAB z).2, ?_⟩
  rw [partialTransposeB_kron]
  exact kron_posSemidef (hAB z).1 (transpose_posSemidef (hAB z).2)

lemma gammaOp_le_of_decomp {α β : Type*}
    {F : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ → Prop}
    {J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    {k : ℕ} (a : Fin k → ℝ) (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (hM : ∀ i, F (M i)) (hJ : J = ∑ i, (a i : ℂ) • M i) :
    gammaOp F J ≤ ∑ i, |a i| := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro g ⟨_, a', _, _, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => abs_nonneg (a' i)
  · exact ⟨k, a, M, hM, hJ, rfl⟩

lemma gammaOp_mono {α β : Type*}
    {F₁ F₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ → Prop}
    {J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (himp : ∀ M, F₁ M → F₂ M)
    (hne : ∃ (k : ℕ) (a : Fin k → ℝ)
      (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      (∀ i, F₁ (M i)) ∧ J = ∑ i, (a i : ℂ) • M i) :
    gammaOp F₂ J ≤ gammaOp F₁ J := by
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro g ⟨_, a', _, _, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => abs_nonneg (a' i)
  · rcases hne with ⟨k, a, M, hM, hJ⟩
    exact ⟨∑ i, |a i|, k, a, M, hM, hJ, rfl⟩
  · rintro g ⟨k, a, M, hM, hJ, rfl⟩
    exact ⟨k, a, M, fun i => himp _ (hM i), hJ, rfl⟩

lemma gammaOp_ge_of_witness {α β : Type*} [Fintype α] [Fintype β]
    {F : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ → Prop}
    {J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (W : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (hW : ∀ M, F M → |(W * M).trace.re| ≤ 1)
    (hne : ∃ (k : ℕ) (a : Fin k → ℝ)
      (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      (∀ i, F (M i)) ∧ J = ∑ i, (a i : ℂ) • M i) :
    (W * J).trace.re ≤ gammaOp F J := by
  apply le_csInf
  · rcases hne with ⟨k, a, M, hM, hJ⟩
    exact ⟨∑ i, |a i|, k, a, M, hM, hJ, rfl⟩
  · rintro g ⟨k, a, M, hM, hJ, rfl⟩
    rw [hJ, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    calc ∑ i : Fin k, (W * ((a i : ℂ) • M i)).trace.re
        = ∑ i : Fin k, a i * (W * M i).trace.re := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ ≤ ∑ i : Fin k, |a i| * |(W * M i).trace.re| :=
            Finset.sum_le_sum fun i _ => by
              rw [← abs_mul]; exact le_abs_self _
      _ ≤ ∑ i : Fin k, |a i| :=
            Finset.sum_le_sum fun i _ =>
              mul_le_of_le_one_right (abs_nonneg _) (hW _ (hM i))

end OperationalClasses

section StandardGatesAndNorms

/-- Product-unitary `ℓ₁` norm `ν₁(U)`. -/
noncomputable def nu1 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf { t : ℝ | ∃ (k : ℕ) (c : Fin k → ℂ)
    (V : Fin k → Matrix α α ℂ) (W : Fin k → Matrix β β ℂ),
    (∀ j, IsUnitary (V j) ∧ IsUnitary (W j)) ∧
    U = ∑ j, c j • kron (V j) (W j) ∧ t = ∑ j, ‖c j‖ }

/-- Harrow–Lowe product extent `ξ_HL(U) := inf { 2‖c‖₁² - ‖c‖₂² }`. -/
noncomputable def xiHL {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf { val : ℝ | ∃ (k : ℕ) (c : Fin k → ℂ)
    (V : Fin k → Matrix α α ℂ) (W : Fin k → Matrix β β ℂ),
    (∀ j, IsUnitary (V j) ∧ IsUnitary (W j)) ∧
    U = ∑ j, c j • kron (V j) (W j) ∧
    val = 2 * (∑ j, ‖c j‖) ^ 2 - ∑ j, ‖c j‖ ^ 2 }

/-- Controlled unitary `∑_j P_j ⊗ V_j`. -/
def controlledUnitary {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Matrix α α ℂ) (V : ι → Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  ∑ j : ι, kron (P j) (V j)

/-- Orthogonal projector decomposition `∑_j P_j = I_A` with `P_jᴴ = P_j` and `P_j P_k = δ_{jk} P_j`. -/
def IsOrthogonalProjectors {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (P : ι → Matrix α α ℂ) : Prop :=
  (∀ j, (P j).IsHermitian) ∧
  (∀ j k, P j * P k = if j = k then P j else 0) ∧
  ∑ j, P j = 1

/-- Diagonal bipartite unitary `diag(M_{ab})`. -/
def diagUnitary {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : α → β → ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.diagonal fun p => M p.1 p.2

/-- Qubit–qudit controlled-phase gate `CZ_d = |0⟩⟨0| ⊗ I_d + |1⟩⟨1| ⊗ Z_d`. -/
noncomputable def czGate (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
  diagUnitary fun a b =>
    if a = 0 then 1 else Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / (d : ℂ))

/-- A subset `H : Fin r → G` of an additive abelian group is a `B₃` set iff
    `h a + h b + h c = h a' + h b' + h c'` implies `{a, b, c} = {a', b', c'}` as multisets. -/
def IsB3Set {G : Type*} [AddCommGroup G] {r : ℕ} (h : Fin r → G) : Prop :=
  ∀ a b c a' b' c' : Fin r,
    h a + h b + h c = h a' + h b' + h c' →
    ({a, b, c} : Multiset (Fin r)) = {a', b', c'}

end StandardGatesAndNorms

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
