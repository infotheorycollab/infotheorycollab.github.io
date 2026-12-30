import InfoTheory.Bridge.Quantum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Matrix Norms, SVD, Root Fidelity, Uhlmann's Theorem, and Helstrom Error

Foundational finite-dimensional matrix analysis for quantum channel discrimination:
- Standard complex vector inner product, outer product, and bipartite reshaping.
- Operator norm (`opNorm`), trace norm (`traceNorm`), SVD, trace-norm duality, triangle inequality,
  and semidefinite-programming characterization of the trace norm.
- Root fidelity (`rootFidelity`), Uhlmann's theorem, and data processing under partial trace and
  CPTP channels.
- Helstrom minimum error probability (`helstromError`), POVM variational characterization,
  Fuchs–van de Graaf inequalities, pure-mixed error sandwich, and state Chernoff divergence.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

/-! ### 1. Vectors, Inner Products, Outer Products, and Reshaping -/

/-- Physics-convention complex inner product `⟨u | v⟩ = ∑ i, star (u i) * v i`. -/
def vecInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, star (u i) * v i

/-- Squared Euclidean norm `‖u‖₂² = ∑ i, ‖u i‖²`. -/
noncomputable def vecNormSq {d : ℕ} (u : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ‖u i‖ ^ 2

/-- Outer product `|v⟩⟨u|` as a matrix `(i, j) ↦ v i * star (u j)`. -/
def vecOuter {m n : ℕ} (v : Fin m → ℂ) (u : Fin n → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => v i * star (u j)

lemma vecNormSq_nonneg {d : ℕ} (u : Fin d → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecInner_self {d : ℕ} (u : Fin d → ℂ) :
    vecInner u u = (vecNormSq u : ℂ) := by
  simp only [vecInner, vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma vecInner_conj_symm {d : ℕ} (u v : Fin d → ℂ) :
    star (vecInner u v) = vecInner v u := by
  simp only [vecInner, star_sum, star_mul, star_star, mul_comm]

lemma vecInner_smul_left {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    vecInner (c • u) v = star c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecInner_smul_right {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    vecInner u (c • v) = c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecInner_add_left {d : ℕ} (u₁ u₂ v : Fin d → ℂ) :
    vecInner (u₁ + u₂) v = vecInner u₁ v + vecInner u₂ v := by
  simp only [vecInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

lemma vecInner_add_right {d : ℕ} (u v₁ v₂ : Fin d → ℂ) :
    vecInner u (v₁ + v₂) = vecInner u v₁ + vecInner u v₂ := by
  simp only [vecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma vecNormSq_smul {d : ℕ} (c : ℂ) (u : Fin d → ℂ) :
    vecNormSq (c • u) = ‖c‖ ^ 2 * vecNormSq u := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma vecNormSq_eq_zero_iff {d : ℕ} {u : Fin d → ℂ} :
    vecNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hle : ‖u i‖ ^ 2 ≤ 0 := by
      rw [← h]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
    have h0 : ‖u i‖ = 0 := by nlinarith [sq_nonneg ‖u i‖, norm_nonneg (u i)]
    exact norm_eq_zero.mp h0
  · rintro rfl
    simp [vecNormSq]

lemma vecInner_mulVec {m n : ℕ} (u : Fin m → ℂ) (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    vecInner u (A.mulVec v) = vecInner (Aᴴ.mulVec u) v := by
  simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma vecInner_cauchy_schwarz {d : ℕ} (u v : Fin d → ℂ) :
    ‖vecInner u v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  have h1 : ‖vecInner u v‖ ≤ ∑ i : Fin d, ‖u i‖ * ‖v i‖ := by
    calc ‖vecInner u v‖
        ≤ ∑ i : Fin d, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖u i‖ * ‖v i‖ :=
          Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
  have h2 : (∑ i : Fin d, ‖u i‖ * ‖v i‖) ^ 2 ≤
      (∑ i : Fin d, ‖u i‖ ^ 2) * (∑ i : Fin d, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  calc ‖vecInner u v‖ ^ 2
      ≤ (∑ i : Fin d, ‖u i‖ * ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ vecNormSq u * vecNormSq v := h2

lemma vecOuter_trace {d : ℕ} (v u : Fin d → ℂ) :
    (vecOuter v u).trace = vecInner u v := by
  simp only [Matrix.trace, Matrix.diag, vecOuter, Matrix.of_apply, vecInner]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma vecOuter_mul_trace {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (v : Fin m → ℂ) (u : Fin n → ℂ) :
    (A * vecOuter v u).trace = vecInner u (A.mulVec v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter, Matrix.of_apply,
    vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma vecOuter_posSemidef {d : ℕ} (u : Fin d → ℂ) : (vecOuter u u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, vecOuter, mul_comm]
  · intro x
    have hsum : star x ⬝ᵥ (vecOuter u u).mulVec x =
        star (∑ i, star (u i) * x i) * (∑ i, star (u i) * x i) := by
      simp only [dotProduct, Matrix.mulVec, vecOuter, Matrix.of_apply,
        star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, Complex.star_def, mul_comm, Complex.mul_conj]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

/-- Reshape a bipartite vector `u : Fin (dR * dA) → ℂ` into a `dA × dR` matrix `(a, r) ↦ u (r, a)`.
    With this convention, `partialTraceA (vecOuter v u) = vecToMat v * (vecToMat u)ᴴ`. -/
def vecToMat {dR dA : ℕ} (u : Fin (dR * dA) → ℂ) : Matrix (Fin dA) (Fin dR) ℂ :=
  Matrix.of fun a r => u ⟨r.1 * dA + a.1, by
    calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
      _ = (r.1 + 1) * dA := by ring
      _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩

/-- Reshape a `dA × dR` matrix `A` into a bipartite vector `Fin (dR * dA) → ℂ`. -/
def matToVec {dR dA : ℕ} (A : Matrix (Fin dA) (Fin dR) ℂ) : Fin (dR * dA) → ℂ :=
  fun i =>
    have hA : 0 < dA := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ i.2)
    A ⟨i.1 % dA, Nat.mod_lt _ hA⟩
      ⟨i.1 / dA, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩

lemma vecToMat_matToVec {dR dA : ℕ} (A : Matrix (Fin dA) (Fin dR) ℂ) :
    vecToMat (matToVec A) = A := by
  ext a r
  have ha : a.1 < dA := a.2
  have hA : 0 < dA := lt_of_le_of_lt (Nat.zero_le _) ha
  simp only [vecToMat, matToVec, Matrix.of_apply]
  congr 1
  · ext; simp [Nat.mod_eq_of_lt ha, mul_comm]
  · ext; simp [Nat.mul_add_div hA, Nat.div_eq_of_lt ha, mul_comm]

lemma matToVec_vecToMat {dR dA : ℕ} (u : Fin (dR * dA) → ℂ) :
    matToVec (vecToMat u) = u := by
  funext i
  have hA : 0 < dA := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ i.2)
  simp only [matToVec, vecToMat, Matrix.of_apply]
  congr 1
  ext
  dsimp only
  rw [mul_comm, Nat.div_add_mod]

lemma sum_fin_mul_pair {β : Type*} [AddCommMonoid β] {dR dA : ℕ} (f : Fin (dR * dA) → β) :
    ∑ i : Fin (dR * dA), f i =
    ∑ r : Fin dR, ∑ a : Fin dA, f ⟨r.1 * dA + a.1, by
      calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
        _ = (r.1 + 1) * dA := by ring
        _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩ := by
  let e : Fin dR × Fin dA ≃ Fin (dR * dA) :=
    { toFun := fun p => ⟨p.1.1 * dA + p.2.1, by
        calc p.1.1 * dA + p.2.1 < p.1.1 * dA + dA := Nat.add_lt_add_left p.2.2 _
          _ = (p.1.1 + 1) * dA := by ring
          _ ≤ dR * dA := Nat.mul_le_mul_right dA p.1.2⟩
      invFun := fun i =>
        have hA : 0 < dA := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ i.2)
        (⟨i.1 / dA, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩,
         ⟨i.1 % dA, Nat.mod_lt _ hA⟩)
      left_inv := fun ⟨r, a⟩ => by
        have hA : 0 < dA := lt_of_le_of_lt (Nat.zero_le _) a.2
        ext <;> simp [Nat.mul_add_div hA, Nat.div_eq_of_lt a.2, Nat.mod_eq_of_lt a.2, mul_comm]
      right_inv := fun i => by ext; dsimp; rw [mul_comm, Nat.div_add_mod] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

lemma vecInner_matToVec {dR dA : ℕ} (A B : Matrix (Fin dA) (Fin dR) ℂ) :
    vecInner (matToVec A) (matToVec B) = (B * Aᴴ).trace := by
  simp only [vecInner]
  rw [sum_fin_mul_pair, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
  have hlt : r.1 * dA + a.1 < dR * dA := by
    calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
      _ = (r.1 + 1) * dA := by ring
      _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2
  have h1 : matToVec A ⟨r.1 * dA + a.1, hlt⟩ = A a r := by
    have := congr_fun (congr_fun (vecToMat_matToVec A) a) r
    simpa [vecToMat] using this
  have h2 : matToVec B ⟨r.1 * dA + a.1, hlt⟩ = B a r := by
    have := congr_fun (congr_fun (vecToMat_matToVec B) a) r
    simpa [vecToMat] using this
  rw [h1, h2, mul_comm]

lemma partialTraceA_vecOuter {dR dA : ℕ} (v u : Fin (dR * dA) → ℂ) :
    partialTraceA (vecOuter v u) = vecToMat v * (vecToMat u)ᴴ := by
  ext a₁ a₂
  simp only [partialTraceA, vecOuter, vecToMat, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

lemma partialTraceA_vecOuter_matToVec {dR dA : ℕ} (A B : Matrix (Fin dA) (Fin dR) ℂ) :
    partialTraceA (vecOuter (matToVec B) (matToVec A)) = B * Aᴴ := by
  rw [partialTraceA_vecOuter, vecToMat_matToVec, vecToMat_matToVec]

lemma vecNormSq_matToVec {dR dA : ℕ} (A : Matrix (Fin dA) (Fin dR) ℂ) :
    (vecNormSq (matToVec A) : ℂ) = (A * Aᴴ).trace := by
  rw [← vecInner_self, vecInner_matToVec]

/-! ### 2. PosSemidef Trace & Spectral Helpers -/

lemma posSemidef_trace_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re ∧ A.trace.im = 0 := by
  have htr : A.trace = ∑ i : Fin d, (hA.isHermitian.eigenvalues i : ℂ) :=
    hA.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]
  constructor
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      simpa using hA.eigenvalues_nonneg i
  · rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => by simp

lemma posSemidef_mul_trace_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re ∧ (A * B).trace.im = 0 := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsqrt_herm : (CFC.sqrt A).IsHermitian := hsqrt_psd.isHermitian
  have hconj : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
    have h1 : (CFC.sqrt A * B * (CFC.sqrt A)ᴴ).PosSemidef :=
      hB.mul_mul_conjTranspose_same (CFC.sqrt A)
    simpa [hsqrt_herm.eq] using h1
  have htr : (A * B).trace = (CFC.sqrt A * B * CFC.sqrt A).trace := by
    calc (A * B).trace = (CFC.sqrt A * CFC.sqrt A * B).trace := by rw [hsq]
      _ = (CFC.sqrt A * (CFC.sqrt A * B)).trace := by rw [Matrix.mul_assoc]
      _ = (CFC.sqrt A * B * CFC.sqrt A).trace := Matrix.trace_mul_comm _ _
  rw [htr]
  exact posSemidef_trace_nonneg hconj

lemma posSemidef_trace_eq_zero_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    A.trace = 0 ↔ A = 0 := by
  constructor
  · intro htr
    have hsum : ∑ i : Fin d, hA.isHermitian.eigenvalues i = 0 := by
      have h1 := hA.isHermitian.trace_eq_sum_eigenvalues
      rw [htr] at h1
      have h2 := congr_arg Complex.re h1
      simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at h2
      exact h2.symm
    have heig : ∀ i : Fin d, hA.isHermitian.eigenvalues i = 0 := by
      intro i
      have hge : ∀ j ∈ Finset.univ, 0 ≤ hA.isHermitian.eigenvalues j :=
        fun j _ => hA.eigenvalues_nonneg j
      exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum i (Finset.mem_univ i)
    rw [hA.isHermitian.spectral_theorem]
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) :
        Matrix (Fin d) (Fin d) ℂ) = 0 := by
      ext i j; simp [Matrix.diagonal_apply, heig]
    rw [hdiag]; simp
  · rintro rfl; simp

/-! ### 3. Operator Norm and Trace Norm via SVD -/

/-- Operator norm `‖M‖_op = sup { ‖M v‖₂ : ‖v‖₂ ≤ 1 }`. -/
noncomputable def opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin n → ℂ, vecNormSq v ≤ 1 ∧ r = Real.sqrt (vecNormSq (M.mulVec v)) }

/-- Trace norm `‖M‖₁ = Tr √(Mᴴ M) = ∑_i √(λ_i(Mᴴ M))`. -/
noncomputable def traceNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  (CFC.sqrt (Mᴴ * M)).trace.re

lemma traceNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ traceNorm M :=
  (posSemidef_trace_nonneg (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᴴ * M)))).1

lemma traceNorm_eq_sum_sqrt_eigenvalues {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    traceNorm M =
      ∑ i : Fin n, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i) := by
  unfold traceNorm
  have hP : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hcfc : CFC.sqrt (Mᴴ * M) =
      hP.isHermitian.cfc (fun x : ℝ => Real.sqrt x) := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ (Mᴴ * M), hP.isHermitian.cfc_eq]
    congr 1
    funext x
    rcases le_total x 0 with hx | hx
    · simp [Real.coe_toNNReal', max_eq_right hx, Real.sqrt_eq_zero_of_nonpos hx]
    · simp [Real.coe_toNNReal', max_eq_left hx]
  rw [hcfc]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hU : (star (hP.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) *
      (hP.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff'] using hP.isHermitian.eigenvectorUnitary.2
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => by simp

lemma traceNorm_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  unfold traceNorm
  have h1 : Aᴴ * A = A * A := by rw [hA.isHermitian.eq]
  rw [h1]
  have h2 : CFC.sqrt (A * A) = A := by
    have hAA : 0 ≤ A * A := by
      rw [← h1]
      exact (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
    exact (CFC.sqrt_eq_iff (A * A) A hAA hA.nonneg).mpr rfl
  rw [h2]

lemma traceNorm_eq_zero_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ} :
    traceNorm M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hP : (CFC.sqrt (Mᴴ * M)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᴴ * M))
    have htr0 : (CFC.sqrt (Mᴴ * M)).trace = 0 := by
      apply Complex.ext
      · exact h
      · exact (posSemidef_trace_nonneg hP).2
    have hsqrt0 : CFC.sqrt (Mᴴ * M) = 0 := (posSemidef_trace_eq_zero_iff hP).mp htr0
    have hMM : Mᴴ * M = 0 := by
      have hsq := CFC.sqrt_mul_sqrt_self (Mᴴ * M) (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
      rw [hsqrt0, Matrix.zero_mul] at hsq
      exact hsq.symm
    ext i j
    have hdiag : (Mᴴ * M) j j = 0 := by rw [hMM]; rfl
    have hsum : ∑ k : Fin m, ‖M k j‖ ^ 2 = 0 := by
      have hre := congr_arg Complex.re hdiag
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.zero_re,
        Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hle : ‖M i j‖ ^ 2 ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖M k j‖) (Finset.mem_univ i)
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖M i j‖, norm_nonneg (M i j)])
  · rintro rfl
    simp [traceNorm]

lemma opNorm_bddAbove {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    BddAbove { r : ℝ | ∃ v : Fin n → ℂ, vecNormSq v ≤ 1 ∧ r = Real.sqrt (vecNormSq (M.mulVec v)) } := by
  refine ⟨Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  apply Real.sqrt_le_sqrt
  calc vecNormSq (M.mulVec v)
      = ∑ i : Fin m, ‖∑ j : Fin n, M i j * v j‖ ^ 2 := by
        simp [vecNormSq, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin m, (∑ j : Fin n, ‖M i j‖ ^ 2) * vecNormSq v := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖∑ j : Fin n, M i j * v j‖ ≤ ∑ j : Fin n, ‖M i j‖ * ‖v j‖ := by
          calc ‖∑ j : Fin n, M i j * v j‖
              ≤ ∑ j : Fin n, ‖M i j * v j‖ := norm_sum_le _ _
            _ = ∑ j : Fin n, ‖M i j‖ * ‖v j‖ :=
                Finset.sum_congr rfl fun j _ => norm_mul _ _
        calc ‖∑ j : Fin n, M i j * v j‖ ^ 2
            ≤ (∑ j : Fin n, ‖M i j‖ * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ (∑ j : Fin n, ‖M i j‖ ^ 2) * vecNormSq v :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖v j‖)
    _ ≤ ∑ i : Fin m, (∑ j : Fin n, ‖M i j‖ ^ 2) * 1 := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by simp

lemma opNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ opNorm M := by
  apply le_csSup (opNorm_bddAbove M)
  refine ⟨0, by simp [vecNormSq], by simp [vecNormSq]⟩

lemma vecNormSq_mulVec_le_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    vecNormSq (M.mulVec v) ≤ opNorm M ^ 2 * vecNormSq v := by
  by_cases hv : vecNormSq v = 0
  · have hv0 : v = 0 := vecNormSq_eq_zero_iff.mp hv
    subst hv0
    simp [vecNormSq]
  · have hvpos : 0 < vecNormSq v := lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm hv)
    set c : ℝ := Real.sqrt (vecNormSq v)
    have hcpos : 0 < c := Real.sqrt_pos.mpr hvpos
    let w : Fin n → ℂ := ((c⁻¹ : ℝ) : ℂ) • v
    have hw : vecNormSq w ≤ 1 := by
      rw [vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
      rw [inv_pow, Real.sq_sqrt hvpos.le, inv_mul_cancel₀ hvpos.ne']
    have hle : Real.sqrt (vecNormSq (M.mulVec w)) ≤ opNorm M :=
      le_csSup (opNorm_bddAbove M) ⟨w, hw, rfl⟩
    have hsq : vecNormSq (M.mulVec w) ≤ opNorm M ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt (vecNormSq_nonneg _)] at this
    have hmw : M.mulVec w = ((c⁻¹ : ℝ) : ℂ) • M.mulVec v := Matrix.mulVec_smul M _ v
    rw [hmw, vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hcpos), inv_pow, Real.sq_sqrt hvpos.le] at hsq
    calc vecNormSq (M.mulVec v)
        = vecNormSq v * ((vecNormSq v)⁻¹ * vecNormSq (M.mulVec v)) := by
          field_simp [hvpos.ne']
      _ ≤ vecNormSq v * opNorm M ^ 2 := mul_le_mul_of_nonneg_left hsq hvpos.le
      _ = opNorm M ^ 2 * vecNormSq v := mul_comm _ _

lemma opNorm_le_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ} {c : ℝ} (hc : 0 ≤ c) :
    opNorm M ≤ c ↔ ∀ v : Fin n → ℂ, vecNormSq (M.mulVec v) ≤ c ^ 2 * vecNormSq v := by
  constructor
  · intro h v
    calc vecNormSq (M.mulVec v)
        ≤ opNorm M ^ 2 * vecNormSq v := vecNormSq_mulVec_le_opNorm M v
      _ ≤ c ^ 2 * vecNormSq v :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg M) h 2) (vecNormSq_nonneg v)
  · intro h
    apply csSup_le
    · exact ⟨0, 0, by simp [vecNormSq], by simp [vecNormSq]⟩
    · rintro r ⟨v, hv, rfl⟩
      rw [Real.sqrt_le_iff]
      refine ⟨hc, ?_⟩
      calc vecNormSq (M.mulVec v) ≤ c ^ 2 * vecNormSq v := h v
        _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hv (sq_nonneg c)
        _ = c ^ 2 := mul_one _

lemma opNorm_one_le {d : ℕ} : opNorm (1 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 := by
  rw [opNorm_le_iff zero_le_one]
  intro v; simp

lemma opNorm_mul_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin k) ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  rw [opNorm_le_iff (mul_nonneg (opNorm_nonneg A) (opNorm_nonneg B))]
  intro v
  rw [← Matrix.mulVec_mulVec]
  calc vecNormSq (A.mulVec (B.mulVec v))
      ≤ opNorm A ^ 2 * vecNormSq (B.mulVec v) := vecNormSq_mulVec_le_opNorm A _
    _ ≤ opNorm A ^ 2 * (opNorm B ^ 2 * vecNormSq v) :=
        mul_le_mul_of_nonneg_left (vecNormSq_mulVec_le_opNorm B v) (sq_nonneg _)
    _ = (opNorm A * opNorm B) ^ 2 * vecNormSq v := by ring

lemma opNorm_isometry_le_one {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℂ} (hV : Vᴴ * V = 1) :
    opNorm V ≤ 1 := by
  rw [opNorm_le_iff zero_le_one]
  intro v
  have h1 : (vecNormSq (V.mulVec v) : ℂ) = (vecNormSq v : ℂ) := by
    rw [← vecInner_self, vecInner_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, vecInner_self]
  have h2 := congr_arg Complex.re h1
  simp only [Complex.ofReal_re] at h2
  rw [h2]; linarith

lemma opNorm_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    opNorm Mᴴ = opNorm M := by
  have hle : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ), opNorm Aᴴ ≤ opNorm A := by
    intro a b A
    rw [opNorm_le_iff (opNorm_nonneg A)]
    intro u
    by_cases hu : vecNormSq (Aᴴ.mulVec u) = 0
    · rw [hu]
      exact mul_nonneg (sq_nonneg _) (vecNormSq_nonneg u)
    · have hpos : 0 < vecNormSq (Aᴴ.mulVec u) :=
        lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm hu)
      have hcs : vecNormSq (Aᴴ.mulVec u) ^ 2 ≤
          vecNormSq u * vecNormSq (A.mulVec (Aᴴ.mulVec u)) := by
        have hEq : vecInner u (A.mulVec (Aᴴ.mulVec u)) = (vecNormSq (Aᴴ.mulVec u) : ℂ) := by
          rw [vecInner_mulVec, vecInner_self]
        have := vecInner_cauchy_schwarz u (A.mulVec (Aᴴ.mulVec u))
        rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vecNormSq_nonneg _)] at this
        exact this
      have hmul : vecNormSq (A.mulVec (Aᴴ.mulVec u)) ≤
          opNorm A ^ 2 * vecNormSq (Aᴴ.mulVec u) := vecNormSq_mulVec_le_opNorm A _
      have h3 : vecNormSq (Aᴴ.mulVec u) ^ 2 ≤
          opNorm A ^ 2 * vecNormSq u * vecNormSq (Aᴴ.mulVec u) := by
        calc vecNormSq (Aᴴ.mulVec u) ^ 2
            ≤ vecNormSq u * (opNorm A ^ 2 * vecNormSq (Aᴴ.mulVec u)) :=
              le_trans hcs (mul_le_mul_of_nonneg_left hmul (vecNormSq_nonneg u))
          _ = opNorm A ^ 2 * vecNormSq u * vecNormSq (Aᴴ.mulVec u) := by ring
      nlinarith
  exact le_antisymm (hle M) (by simpa using hle Mᴴ)

/-- Finite-dimensional SVD of any `m × n` complex matrix `M`. -/
theorem matrix_svd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (σ : Fin n → ℝ) (u : Fin n → Fin m → ℂ) (v : Fin n → Fin n → ℂ),
      (∀ i, 0 ≤ σ i) ∧
      (∀ i j, vecInner (v i) (v j) = if i = j then 1 else 0) ∧
      (∑ i : Fin n, vecOuter (v i) (v i) = 1) ∧
      (∀ i j, 0 < σ i → 0 < σ j → vecInner (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ i, vecNormSq (u i) ≤ 1) ∧
      M = ∑ i : Fin n, (σ i : ℂ) • vecOuter (u i) (v i) ∧
      traceNorm M = ∑ i : Fin n, σ i := by
  classical
  have hP : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH := hP.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  have hU_left : Uᴴ * U = 1 := by
    have := hH.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hU_right : U * Uᴴ = 1 := by
    have := hH.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  let σ : Fin n → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  let v : Fin n → Fin n → ℂ := fun i k => U k i
  let u : Fin n → Fin m → ℂ := fun i =>
    if h : 0 < σ i then (((σ i)⁻¹ : ℝ) : ℂ) • (M.mulVec (v i)) else 0
  have hv_ortho : ∀ i j, vecInner (v i) (v j) = if i = j then 1 else 0 := by
    intro i j
    have hij := congr_fun (congr_fun hU_left i) j
    simpa [vecInner, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
  have hsum_v : ∑ i : Fin n, vecOuter (v i) (v i) = 1 := by
    ext a b
    have hab := congr_fun (congr_fun hU_right a) b
    simpa [vecOuter, v, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hab
  have hMv : ∀ i, (Mᴴ * M).mulVec (v i) = (hH.eigenvalues i : ℂ) • v i := by
    intro i
    have hspec := hH.spectral_theorem
    have hmul : (Mᴴ * M) * U = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      conv_lhs => rw [hspec]
      change U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ * U = _
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hU_left, Matrix.mul_one]
    funext k
    have hkj := congr_fun (congr_fun hmul k) i
    simpa [Matrix.mulVec, dotProduct, v, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_comm] using hkj
  have hMv_inner : ∀ i j, vecInner (M.mulVec (v i)) (M.mulVec (v j)) =
      if i = j then ((σ i ^ 2 : ℝ) : ℂ) else 0 := by
    intro i j
    rw [vecInner_mulVec, Matrix.mulVec_mulVec, hMv i, vecInner_smul_left, hv_ortho i j]
    split_ifs with hij
    · subst hij
      rw [mul_one, Complex.star_def, Complex.conj_ofReal]
      have hsq : σ i ^ 2 = hH.eigenvalues i := Real.sq_sqrt (hP.eigenvalues_nonneg i)
      rw [hsq]
    · simp
  have hu_ortho : ∀ i j, 0 < σ i → 0 < σ j → vecInner (u i) (u j) = if i = j then 1 else 0 := by
    intro i j hi hj
    simp only [u, hi, hj, ↓reduceDIte]
    rw [vecInner_smul_left, vecInner_smul_right, hMv_inner i j]
    split_ifs with hij
    · subst hij
      rw [Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.ofReal_inv, Complex.ofReal_pow]
      have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
      field_simp [hne]
    · simp
  have hu_norm : ∀ i, vecNormSq (u i) ≤ 1 := by
    intro i
    by_cases hi : 0 < σ i
    · have h1 := hu_ortho i i hi hi
      rw [if_pos rfl, vecInner_self] at h1
      have h2 := congr_arg Complex.re h1
      simp only [Complex.ofReal_re, Complex.one_re] at h2
      linarith
    · simp [u, hi, vecNormSq]
  have hM_eq : M = ∑ i : Fin n, (σ i : ℂ) • vecOuter (u i) (v i) := by
    calc M = M * 1 := (Matrix.mul_one M).symm
      _ = M * ∑ i : Fin n, vecOuter (v i) (v i) := by rw [hsum_v]
      _ = ∑ i : Fin n, M * vecOuter (v i) (v i) := Matrix.mul_sum _ _ _
      _ = ∑ i : Fin n, (σ i : ℂ) • vecOuter (u i) (v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ext a b
          simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          have hlhs : ∑ k : Fin n, M a k * (v i k * star (v i b)) =
              (M.mulVec (v i) a) * star (v i b) := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
          rw [hlhs]
          by_cases hi : 0 < σ i
          · simp only [u, hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
            have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
            field_simp [hne]
          · have hσ0 : σ i = 0 := le_antisymm (not_lt.mp hi) (Real.sqrt_nonneg _)
            have hMv0 : M.mulVec (v i) = 0 := by
              rw [← vecNormSq_eq_zero_iff]
              have h1 := hMv_inner i i
              rw [if_pos rfl, hσ0, vecInner_self] at h1
              have h2 := congr_arg Complex.re h1
              simpa using h2
            simp [hσ0, hMv0]
  refine ⟨σ, u, v, fun i => Real.sqrt_nonneg _, hv_ortho, hsum_v, hu_ortho, hu_norm, hM_eq, ?_⟩
  exact traceNorm_eq_sum_sqrt_eigenvalues M

lemma norm_trace_mul_le_opNorm_mul_traceNorm {m n : ℕ}
    (U : Matrix (Fin n) (Fin m) ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖(U * M).trace‖ ≤ opNorm U * traceNorm M := by
  obtain ⟨σ, u, v, hσ, hv, _, _, hu_norm, hM, htr⟩ := matrix_svd M
  rw [htr, hM, Matrix.mul_sum, Matrix.trace_sum]
  calc ‖∑ i : Fin n, (U * ((σ i : ℂ) • vecOuter (u i) (v i))).trace‖
      ≤ ∑ i : Fin n, ‖(U * ((σ i : ℂ) • vecOuter (u i) (v i))).trace‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, σ i * ‖vecInner (v i) (U.mulVec (u i))‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ i), vecOuter_mul_trace]
    _ ≤ ∑ i : Fin n, σ i * opNorm U := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply mul_le_mul_of_nonneg_left _ (hσ i)
        have hcs := vecInner_cauchy_schwarz (v i) (U.mulVec (u i))
        have hv1 : vecNormSq (v i) = 1 := by
          have := hv i i
          rw [if_pos rfl, vecInner_self] at this
          simpa using congr_arg Complex.re this
        have hUu : vecNormSq (U.mulVec (u i)) ≤ opNorm U ^ 2 := by
          calc vecNormSq (U.mulVec (u i))
              ≤ opNorm U ^ 2 * vecNormSq (u i) := vecNormSq_mulVec_le_opNorm U (u i)
            _ ≤ opNorm U ^ 2 * 1 := mul_le_mul_of_nonneg_left (hu_norm i) (sq_nonneg _)
            _ = opNorm U ^ 2 := mul_one _
        rw [hv1, one_mul] at hcs
        have hsq : ‖vecInner (v i) (U.mulVec (u i))‖ ^ 2 ≤ opNorm U ^ 2 := le_trans hcs hUu
        exact le_of_sq_le_sq hsq (opNorm_nonneg U)
    _ = opNorm U * ∑ i : Fin n, σ i := by
        rw [← Finset.sum_mul, mul_comm]

/-- Helper: Bessel's inequality for a partially-orthonormal family `{u i | 0 < σ i}`. -/
private lemma bessel_sub_nonneg {m n : ℕ} {σ : Fin n → ℝ} {u : Fin n → Fin m → ℂ}
    (hu : ∀ i j, 0 < σ i → 0 < σ j → vecInner (u i) (u j) = if i = j then 1 else 0)
    (x : Fin m → ℂ) :
    0 ≤ (vecNormSq x : ℂ) -
      ∑ i : Fin n, if 0 < σ i then ((‖vecInner (u i) x‖ ^ 2 : ℝ) : ℂ) else 0 := by
  classical
  let p : Fin m → ℂ := ∑ i : Fin n, (if 0 < σ i then vecInner (u i) x else 0) • u i
  have hpx : vecInner p x =
      ∑ i : Fin n, if 0 < σ i then ((‖vecInner (u i) x‖ ^ 2 : ℝ) : ℂ) else 0 := by
    simp only [p, vecInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      star_sum, star_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · have h1 : ∑ k : Fin m, star (u i k) * star (vecInner (u i) x) * x k =
          star (vecInner (u i) x) * vecInner (u i) x := by
        simp only [vecInner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      change ∑ k : Fin m, star (u i k) * star (vecInner (u i) x) * x k = _
      rw [h1, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, ← Complex.ofReal_pow]
      rfl
    · simp
  have hpp : vecInner p p =
      ∑ i : Fin n, if 0 < σ i then ((‖vecInner (u i) x‖ ^ 2 : ℝ) : ℂ) else 0 := by
    trans ∑ i : Fin n, ∑ j : Fin n,
        star (if 0 < σ i then vecInner (u i) x else 0) *
        (if 0 < σ j then vecInner (u j) x else 0) * vecInner (u i) (u j)
    · simp only [p, vecInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < σ i
      · rw [Finset.sum_eq_single i]
        · rw [hu i i hi hi, if_pos rfl, if_pos hi, if_pos hi, mul_one]
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        · intro j _ hji
          by_cases hj : 0 < σ j
          · rw [hu i j hi hj, if_neg hji.symm, mul_zero]
          · simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · simp [hi]
  have hxp : vecInner x p = vecInner p x := by
    rw [← vecInner_conj_symm, hpx, star_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hsub : (vecNormSq (x - p) : ℂ) = vecInner x x - vecInner x p - vecInner p x + vecInner p p := by
    rw [← vecInner_self]
    simp only [vecInner, Pi.sub_apply, star_sub]
    calc ∑ k : Fin m, (star (x k) - star (p k)) * (x k - p k)
        = ∑ k : Fin m, (star (x k) * x k - star (x k) * p k - star (p k) * x k + star (p k) * p k) :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have heq : (vecNormSq (x - p) : ℂ) = (vecNormSq x : ℂ) -
      ∑ i : Fin n, if 0 < σ i then ((‖vecInner (u i) x‖ ^ 2 : ℝ) : ℂ) else 0 := by
    rw [hsub, vecInner_self, hxp, hpx, hpp]; ring
  rw [← heq]
  exact Complex.zero_le_real.mpr (vecNormSq_nonneg (x - p))

lemma exists_opNorm_le_one_trace_eq_traceNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin m) ℂ, opNorm U ≤ 1 ∧ (U * M).trace = (traceNorm M : ℂ) := by
  classical
  obtain ⟨σ, u, v, hσ, hv, _, hu, _, hM, htr⟩ := matrix_svd M
  let U : Matrix (Fin n) (Fin m) ℂ :=
    ∑ i : Fin n, if 0 < σ i then vecOuter (v i) (u i) else 0
  refine ⟨U, ?_, ?_⟩
  · rw [opNorm_le_iff zero_le_one]
    intro x
    have hUx : U.mulVec x = ∑ i : Fin n, (if 0 < σ i then vecInner (u i) x else 0) • v i := by
      funext k
      simp only [U, Matrix.sum_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · simp [Matrix.mulVec, dotProduct, vecOuter, vecInner, Finset.mul_sum, mul_comm, mul_left_comm]
      · simp
    have hnorm : (vecNormSq (U.mulVec x) : ℂ) =
        ∑ i : Fin n, if 0 < σ i then ((‖vecInner (u i) x‖ ^ 2 : ℝ) : ℂ) else 0 := by
      rw [← vecInner_self, hUx]
      trans ∑ i : Fin n, ∑ j : Fin n,
          star (if 0 < σ i then vecInner (u i) x else 0) *
          (if 0 < σ j then vecInner (u j) x else 0) * vecInner (v i) (v j)
      · simp only [vecInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [hv i i, if_pos rfl, mul_one]
          split_ifs with hi
          · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow]
          · simp
        · intro j _ hji
          rw [hv i j, if_neg hji.symm, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    have hbessel := bessel_sub_nonneg hu x
    rw [← hnorm, ← Complex.ofReal_sub, Complex.zero_le_real] at hbessel
    simpa [one_pow, one_mul] using sub_nonneg.mp hbessel
  · rw [htr, hM, Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, vecOuter_mul_trace]
    by_cases hi : 0 < σ i
    · have hUu : U.mulVec (u i) = v i := by
        funext k
        simp only [U, Matrix.sum_mulVec, Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · simp only [hi, ↓reduceIte, Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply]
          have : ∑ l : Fin m, v i k * star (u i l) * u i l = v i k * vecInner (u i) (u i) := by
            simp only [vecInner, Finset.mul_sum, mul_assoc]
          rw [this, hu i i hi hi, if_pos rfl, mul_one]
        · intro j _ hji
          by_cases hj : 0 < σ j
          · simp only [hj, ↓reduceIte, Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply]
            have : ∑ l : Fin m, v j k * star (u j l) * u i l = v j k * vecInner (u j) (u i) := by
              simp only [vecInner, Finset.mul_sum, mul_assoc]
            rw [this, hu j i hj hi, if_neg hji, mul_zero]
          · simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hUu, hv i i, if_pos rfl, mul_one]
    · have hσ0 : σ i = 0 := le_antisymm (not_lt.mp hi) (hσ i)
      simp [hσ0]

lemma traceNorm_eq_sSup_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    traceNorm M = sSup { r : ℝ | ∃ U : Matrix (Fin n) (Fin m) ℂ,
      opNorm U ≤ 1 ∧ r = (U * M).trace.re } := by
  apply le_antisymm
  · obtain ⟨U, hU, htr⟩ := exists_opNorm_le_one_trace_eq_traceNorm M
    apply le_csSup
    · refine ⟨traceNorm M, ?_⟩
      rintro r ⟨V, hV, rfl⟩
      calc (V * M).trace.re ≤ ‖(V * M).trace‖ := Complex.re_le_norm _
        _ ≤ opNorm V * traceNorm M := norm_trace_mul_le_opNorm_mul_traceNorm V M
        _ ≤ 1 * traceNorm M := mul_le_mul_of_nonneg_right hV (traceNorm_nonneg M)
        _ = traceNorm M := one_mul _
    · exact ⟨U, hU, by rw [htr, Complex.ofReal_re]⟩
  · apply csSup_le
    · exact ⟨0, 0, by
        rw [opNorm_le_iff zero_le_one]
        intro v
        simp only [Matrix.zero_mulVec, one_pow, one_mul]
        have : vecNormSq (0 : Fin n → ℂ) = 0 := by simp [vecNormSq]
        rw [this]; exact vecNormSq_nonneg v, by simp⟩
    · rintro r ⟨V, hV, rfl⟩
      calc (V * M).trace.re ≤ ‖(V * M).trace‖ := Complex.re_le_norm _
        _ ≤ opNorm V * traceNorm M := norm_trace_mul_le_opNorm_mul_traceNorm V M
        _ ≤ 1 * traceNorm M := mul_le_mul_of_nonneg_right hV (traceNorm_nonneg M)
        _ = traceNorm M := one_mul _

lemma traceNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨U, hU, htr⟩ := exists_opNorm_le_one_trace_eq_traceNorm (A + B)
  have hre : traceNorm (A + B) = (U * A).trace.re + (U * B).trace.re := by
    have := congr_arg Complex.re htr
    simpa [Matrix.mul_add, Matrix.trace_add] using this.symm
  rw [hre]
  have hA : (U * A).trace.re ≤ traceNorm A := by
    calc (U * A).trace.re ≤ ‖(U * A).trace‖ := Complex.re_le_norm _
      _ ≤ opNorm U * traceNorm A := norm_trace_mul_le_opNorm_mul_traceNorm U A
      _ ≤ 1 * traceNorm A := mul_le_mul_of_nonneg_right hU (traceNorm_nonneg A)
      _ = traceNorm A := one_mul _
  have hB : (U * B).trace.re ≤ traceNorm B := by
    calc (U * B).trace.re ≤ ‖(U * B).trace‖ := Complex.re_le_norm _
      _ ≤ opNorm U * traceNorm B := norm_trace_mul_le_opNorm_mul_traceNorm U B
      _ ≤ 1 * traceNorm B := mul_le_mul_of_nonneg_right hU (traceNorm_nonneg B)
      _ = traceNorm B := one_mul _
  linarith

lemma traceNorm_smul {m n : ℕ} (c : ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    traceNorm (c • M) = ‖c‖ * traceNorm M := by
  by_cases hc : c = 0
  · subst hc; simp [traceNorm]
  · apply le_antisymm
    · obtain ⟨U, hU, htr⟩ := exists_opNorm_le_one_trace_eq_traceNorm (c • M)
      have h1 : traceNorm (c • M) = ‖(U * (c • M)).trace‖ := by
        rw [htr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (traceNorm_nonneg _)]
      rw [h1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
      calc ‖c‖ * ‖(U * M).trace‖
          ≤ ‖c‖ * (opNorm U * traceNorm M) :=
            mul_le_mul_of_nonneg_left (norm_trace_mul_le_opNorm_mul_traceNorm U M) (norm_nonneg c)
        _ ≤ ‖c‖ * (1 * traceNorm M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU (traceNorm_nonneg M)) (norm_nonneg c)
        _ = ‖c‖ * traceNorm M := by rw [one_mul]
    · obtain ⟨U, hU, htr⟩ := exists_opNorm_le_one_trace_eq_traceNorm M
      let V : Matrix (Fin n) (Fin m) ℂ := ((‖c‖ : ℂ) / c) • U
      have hV : opNorm V ≤ 1 := by
        rw [opNorm_le_iff zero_le_one]
        intro v
        have hVv : V.mulVec v = ((‖c‖ : ℂ) / c) • U.mulVec v := by
          funext k
          simp only [V, Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [hVv, vecNormSq_smul, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c), div_self (norm_ne_zero_iff.mpr hc),
          one_pow, one_mul, one_mul]
        calc vecNormSq (U.mulVec v) ≤ opNorm U ^ 2 * vecNormSq v := vecNormSq_mulVec_le_opNorm U v
          _ ≤ 1 ^ 2 * vecNormSq v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg U) hU 2) (vecNormSq_nonneg v)
          _ = vecNormSq v := by ring
      have htrV : (V * (c • M)).trace = ((‖c‖ * traceNorm M : ℝ) : ℂ) := by
        simp only [V, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          htr, Complex.ofReal_mul]
        field_simp [hc]
      calc ‖c‖ * traceNorm M
          = ((V * (c • M)).trace).re := by rw [htrV, Complex.ofReal_re]
        _ ≤ ‖(V * (c • M)).trace‖ := Complex.re_le_norm _
        _ ≤ opNorm V * traceNorm (c • M) := norm_trace_mul_le_opNorm_mul_traceNorm V (c • M)
        _ ≤ 1 * traceNorm (c • M) := mul_le_mul_of_nonneg_right hV (traceNorm_nonneg _)
        _ = traceNorm (c • M) := one_mul _

lemma traceNorm_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    traceNorm Mᴴ = traceNorm M := by
  have hle : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ), traceNorm Aᴴ ≤ traceNorm A := by
    intro a b A
    obtain ⟨U, hU, htr⟩ := exists_opNorm_le_one_trace_eq_traceNorm Aᴴ
    have hre : traceNorm Aᴴ = (Uᴴ * A).trace.re := by
      have h1 : (U * Aᴴ)ᴴ = A * Uᴴ := by simp
      have h2 : (A * Uᴴ).trace = star ((U * Aᴴ).trace) := by
        rw [← h1, Matrix.trace_conjTranspose]
      rw [Matrix.trace_mul_comm, h2, htr]
      simp
    rw [hre]
    calc (Uᴴ * A).trace.re ≤ ‖(Uᴴ * A).trace‖ := Complex.re_le_norm _
      _ ≤ opNorm Uᴴ * traceNorm A := norm_trace_mul_le_opNorm_mul_traceNorm Uᴴ A
      _ = opNorm U * traceNorm A := by rw [opNorm_conjTranspose]
      _ ≤ 1 * traceNorm A := mul_le_mul_of_nonneg_right hU (traceNorm_nonneg A)
      _ = traceNorm A := one_mul _
  exact le_antisymm (hle M) (by simpa using hle Mᴴ)

lemma abs_trace_le_traceNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M.trace‖ ≤ traceNorm M := by
  calc ‖M.trace‖ = ‖((1 : Matrix (Fin d) (Fin d) ℂ) * M).trace‖ := by rw [Matrix.one_mul]
    _ ≤ opNorm (1 : Matrix (Fin d) (Fin d) ℂ) * traceNorm M :=
        norm_trace_mul_le_opNorm_mul_traceNorm 1 M
    _ ≤ 1 * traceNorm M := mul_le_mul_of_nonneg_right opNorm_one_le (traceNorm_nonneg M)
    _ = traceNorm M := one_mul _

lemma traceNorm_mul_le_opNorm_mul_traceNorm {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin k) ℂ) :
    traceNorm (A * B) ≤ opNorm A * traceNorm B := by
  obtain ⟨U, hU, htr⟩ := exists_opNorm_le_one_trace_eq_traceNorm (A * B)
  have hre : traceNorm (A * B) = ((U * A) * B).trace.re := by
    rw [Matrix.mul_assoc, htr, Complex.ofReal_re]
  rw [hre]
  calc ((U * A) * B).trace.re ≤ ‖((U * A) * B).trace‖ := Complex.re_le_norm _
    _ ≤ opNorm (U * A) * traceNorm B := norm_trace_mul_le_opNorm_mul_traceNorm (U * A) B
    _ ≤ (opNorm U * opNorm A) * traceNorm B :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le U A) (traceNorm_nonneg B)
    _ ≤ (1 * opNorm A) * traceNorm B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (opNorm_nonneg A)) (traceNorm_nonneg B)
    _ = opNorm A * traceNorm B := by rw [one_mul]

lemma kronMat_entry {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (r₁ : Fin m₁) (a₁ : Fin m₂) (r₂ : Fin n₁) (a₂ : Fin n₂)
    (h₁ : r₁.1 * m₂ + a₁.1 < m₁ * m₂) (h₂ : r₂.1 * n₂ + a₂.1 < n₁ * n₂) :
    kronMat A B ⟨r₁.1 * m₂ + a₁.1, h₁⟩ ⟨r₂.1 * n₂ + a₂.1, h₂⟩ = A r₁ r₂ * B a₁ a₂ := by
  have hm₂ : 0 < m₂ := lt_of_le_of_lt (Nat.zero_le _) a₁.2
  have hn₂ : 0 < n₂ := lt_of_le_of_lt (Nat.zero_le _) a₂.2
  simp only [kronMat, Matrix.of_apply]
  congr 1
  · congr 1
    · ext; simp [Nat.mul_add_div hm₂, Nat.div_eq_of_lt a₁.2, mul_comm]
    · ext; simp [Nat.mul_add_div hn₂, Nat.div_eq_of_lt a₂.2, mul_comm]
  · congr 1
    · ext; simp [Nat.mod_eq_of_lt a₁.2, mul_comm]
    · ext; simp [Nat.mod_eq_of_lt a₂.2, mul_comm]

lemma traceNorm_partialTraceA_le {dR dA : ℕ} (M : Matrix (Fin (dR * dA)) (Fin (dR * dA)) ℂ) :
    traceNorm (partialTraceA M) ≤ traceNorm M := by
  obtain ⟨U, hU, htr⟩ := exists_opNorm_le_one_trace_eq_traceNorm (partialTraceA M)
  let IU : Matrix (Fin (dR * dA)) (Fin (dR * dA)) ℂ := kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) U
  have hIU : opNorm IU ≤ 1 := by
    rw [opNorm_le_iff zero_le_one]
    intro v
    rw [vecNormSq, sum_fin_mul_pair, vecNormSq, sum_fin_mul_pair, one_pow, one_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    let vr : Fin dA → ℂ := fun a => v ⟨r.1 * dA + a.1, by
      calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
        _ = (r.1 + 1) * dA := by ring
        _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩
    have hblock : ∀ a : Fin dA,
        IU.mulVec v ⟨r.1 * dA + a.1, by
          calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
            _ = (r.1 + 1) * dA := by ring
            _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩ = U.mulVec vr a := by
      intro a
      simp only [Matrix.mulVec, dotProduct, IU]
      rw [sum_fin_mul_pair, Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [kronMat_entry]
        simp [vr]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [kronMat_entry, Matrix.one_apply_ne hr'.symm, zero_mul, zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    calc ∑ a : Fin dA, ‖IU.mulVec v ⟨r.1 * dA + a.1, _⟩‖ ^ 2
        = vecNormSq (U.mulVec vr) := Finset.sum_congr rfl fun a _ => by rw [hblock a]
      _ ≤ opNorm U ^ 2 * vecNormSq vr := vecNormSq_mulVec_le_opNorm U vr
      _ ≤ 1 ^ 2 * vecNormSq vr :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg U) hU 2) (vecNormSq_nonneg vr)
      _ = ∑ a : Fin dA, ‖v ⟨r.1 * dA + a.1, _⟩‖ ^ 2 := by simp [vr, vecNormSq]
  have htr_eq : (IU * M).trace = (U * partialTraceA M).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, IU, partialTraceA,
      Matrix.of_apply, Finset.mul_sum]
    rw [sum_fin_mul_pair, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans ∑ r : Fin dR, ∑ r' : Fin dR, ∑ b : Fin dA,
        kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) U
          ⟨r.1 * dA + a.1, by
            calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
              _ = (r.1 + 1) * dA := by ring
              _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩
          ⟨r'.1 * dA + b.1, by
            calc r'.1 * dA + b.1 < r'.1 * dA + dA := Nat.add_lt_add_left b.2 _
              _ = (r'.1 + 1) * dA := by ring
              _ ≤ dR * dA := Nat.mul_le_mul_right dA r'.2⟩ *
        M ⟨r'.1 * dA + b.1, by
            calc r'.1 * dA + b.1 < r'.1 * dA + dA := Nat.add_lt_add_left b.2 _
              _ = (r'.1 + 1) * dA := by ring
              _ ≤ dR * dA := Nat.mul_le_mul_right dA r'.2⟩
          ⟨r.1 * dA + a.1, by
            calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
              _ = (r.1 + 1) * dA := by ring
              _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩
    · refine Finset.sum_congr rfl fun r _ => ?_
      exact sum_fin_mul_pair (fun j : Fin (dR * dA) =>
        kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) U
          ⟨r.1 * dA + a.1, by
            calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
              _ = (r.1 + 1) * dA := by ring
              _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩ j *
        M j ⟨r.1 * dA + a.1, by
            calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
              _ = (r.1 + 1) * dA := by ring
              _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩)
    · trans ∑ b : Fin dA, ∑ r : Fin dR, U a b *
          M ⟨r.1 * dA + b.1, by
            calc r.1 * dA + b.1 < r.1 * dA + dA := Nat.add_lt_add_left b.2 _
              _ = (r.1 + 1) * dA := by ring
              _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩
            ⟨r.1 * dA + a.1, by
            calc r.1 * dA + a.1 < r.1 * dA + dA := Nat.add_lt_add_left a.2 _
              _ = (r.1 + 1) * dA := by ring
              _ ≤ dR * dA := Nat.mul_le_mul_right dA r.2⟩
      · conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [kronMat_entry]
          simp [Matrix.one_apply]
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [kronMat_entry, Matrix.one_apply_ne hr'.symm, zero_mul, zero_mul]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · rfl
  calc traceNorm (partialTraceA M)
      = ((U * partialTraceA M).trace).re := by rw [htr, Complex.ofReal_re]
    _ = ((IU * M).trace).re := by rw [htr_eq]
    _ ≤ ‖(IU * M).trace‖ := Complex.re_le_norm _
    _ ≤ opNorm IU * traceNorm M := norm_trace_mul_le_opNorm_mul_traceNorm IU M
    _ ≤ 1 * traceNorm M := mul_le_mul_of_nonneg_right hIU (traceNorm_nonneg M)
    _ = traceNorm M := one_mul _

lemma traceNorm_sdp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    traceNorm M = sInf { r : ℝ | ∃ (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
      (Matrix.fromBlocks P M Mᴴ Q).PosSemidef ∧ r = (1 / 2 : ℝ) * (P.trace.re + Q.trace.re) } := by
  obtain ⟨σ, u, v, hσ, hv, hsum_v, hu, _, hM, htr⟩ := matrix_svd M
  let P0 : Matrix (Fin m) (Fin m) ℂ := ∑ i : Fin n, (σ i : ℂ) • vecOuter (u i) (u i)
  let Q0 : Matrix (Fin n) (Fin n) ℂ := ∑ i : Fin n, (σ i : ℂ) • vecOuter (v i) (v i)
  have hPQ0 : (Matrix.fromBlocks P0 M Mᴴ Q0).PosSemidef := by
    have hsum : Matrix.fromBlocks P0 M Mᴴ Q0 =
        ∑ i : Fin n, (σ i : ℂ) •
          Matrix.fromBlocks (vecOuter (u i) (u i)) (vecOuter (u i) (v i))
            (vecOuter (v i) (u i)) (vecOuter (v i) (v i)) := by
      rw [hM]
      ext (a | a) (b | b) <;>
        simp [P0, Q0, Matrix.fromBlocks, Matrix.sum_apply, Matrix.smul_apply,
          vecOuter, Matrix.conjTranspose_apply, mul_comm, Complex.star_def,
          Complex.conj_ofReal]
    rw [hsum]
    have hterm : ∀ i : Fin n,
        ((σ i : ℂ) • Matrix.fromBlocks (vecOuter (u i) (u i)) (vecOuter (u i) (v i))
          (vecOuter (v i) (u i)) (vecOuter (v i) (v i))).PosSemidef := by
      intro i
      apply Matrix.PosSemidef.smul _ (Complex.zero_le_real.mpr (hσ i))
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext (a | a) (b | b) <;> simp [Matrix.fromBlocks, vecOuter, Matrix.conjTranspose_apply, mul_comm]
      · intro x
        let c : ℂ := (∑ a : Fin m, star (u i a) * x (Sum.inl a)) +
          (∑ b : Fin n, star (v i b) * x (Sum.inr b))
        have hdot : star x ⬝ᵥ (Matrix.fromBlocks (vecOuter (u i) (u i)) (vecOuter (u i) (v i))
            (vecOuter (v i) (u i)) (vecOuter (v i) (v i))).mulVec x = star c * c := by
          simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            vecOuter, Matrix.of_apply, c, star_add, star_sum, star_mul, star_star,
            add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, Pi.star_apply]
          have h1 : (∑ a : Fin m, ∑ b : Fin m, star (x (Sum.inl a)) * (u i a * star (u i b) * x (Sum.inl b))) =
              ∑ b : Fin m, ∑ a : Fin m, star (x (Sum.inl a)) * u i a * (star (u i b) * x (Sum.inl b)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
          have h2 : (∑ a : Fin m, ∑ b : Fin n, star (x (Sum.inl a)) * (u i a * star (v i b) * x (Sum.inr b))) =
              ∑ b : Fin n, ∑ a : Fin m, star (x (Sum.inl a)) * u i a * (star (v i b) * x (Sum.inr b)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
          have h3 : (∑ a : Fin n, ∑ b : Fin m, star (x (Sum.inr a)) * (v i a * star (u i b) * x (Sum.inl b))) =
              ∑ b : Fin m, ∑ a : Fin n, star (x (Sum.inr a)) * v i a * (star (u i b) * x (Sum.inl b)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
          have h4 : (∑ a : Fin n, ∑ b : Fin n, star (x (Sum.inr a)) * (v i a * star (v i b) * x (Sum.inr b))) =
              ∑ b : Fin n, ∑ a : Fin n, star (x (Sum.inr a)) * v i a * (star (v i b) * x (Sum.inr b)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
          rw [h1, h2, h3, h4]
        rw [hdot, Complex.star_def, mul_comm, Complex.mul_conj]
        exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  have htr0 : (1 / 2 : ℝ) * (P0.trace.re + Q0.trace.re) = traceNorm M := by
    have hP0_tr : P0.trace.re = ∑ i : Fin n, σ i := by
      simp only [P0, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, vecOuter_trace,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < σ i
      · rw [hu i i hi hi, if_pos rfl, mul_one, Complex.ofReal_re]
      · have h0 : σ i = 0 := le_antisymm (not_lt.mp hi) (hσ i)
        simp [h0]
    have hQ0_tr : Q0.trace.re = ∑ i : Fin n, σ i := by
      simp only [Q0, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, vecOuter_trace,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv i i, if_pos rfl, mul_one, Complex.ofReal_re]
    rw [hP0_tr, hQ0_tr, htr]
    ring
  have hblock_P : ∀ {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ},
      (Matrix.fromBlocks P M Mᴴ Q).PosSemidef → P.PosSemidef := by
    intro P Q hPQ
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext a b
      have := congr_fun (congr_fun hPQ.isHermitian.eq (Sum.inl a)) (Sum.inl b)
      simpa [Matrix.fromBlocks, Matrix.conjTranspose_apply] using this
    · have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPQ).2 (Sum.elim w 0)
      simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks] using this
  have hblock_Q : ∀ {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ},
      (Matrix.fromBlocks P M Mᴴ Q).PosSemidef → Q.PosSemidef := by
    intro P Q hPQ
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext a b
      have := congr_fun (congr_fun hPQ.isHermitian.eq (Sum.inr a)) (Sum.inr b)
      simpa [Matrix.fromBlocks, Matrix.conjTranspose_apply] using this
    · have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPQ).2 (Sum.elim 0 w)
      simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks] using this
  apply le_antisymm
  · apply le_csInf
    · exact ⟨traceNorm M, P0, Q0, hPQ0, htr0.symm⟩
    · rintro r ⟨P, Q, hPQ, rfl⟩
      have hP_psd := hblock_P hPQ
      have hQ_psd := hblock_Q hPQ
      have hle_i : ∀ i : Fin n, 2 * σ i ≤
          (if 0 < σ i then (vecInner (u i) (P.mulVec (u i))).re else 0) +
          (vecInner (v i) (Q.mulVec (v i))).re := by
        intro i
        by_cases hi : 0 < σ i
        · rw [if_pos hi]
          let x : Fin m ⊕ Fin n → ℂ := Sum.elim (u i) (-(v i))
          have h0 : (0 : ℂ) ≤ star x ⬝ᵥ (Matrix.fromBlocks P M Mᴴ Q).mulVec x :=
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPQ).2 x
          have h0re : 0 ≤ (star x ⬝ᵥ (Matrix.fromBlocks P M Mᴴ Q).mulVec x).re :=
            Complex.le_def.mp h0 |>.1
          have hexp : star x ⬝ᵥ (Matrix.fromBlocks P M Mᴴ Q).mulVec x =
              vecInner (u i) (P.mulVec (u i)) + vecInner (v i) (Q.mulVec (v i)) -
              vecInner (u i) (M.mulVec (v i)) - vecInner (v i) (Mᴴ.mulVec (u i)) := by
            simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, x, Sum.elim_inl,
              Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.star_apply, Pi.neg_apply,
              star_neg, neg_mul, mul_neg, vecInner, mul_add, add_mul,
              Finset.sum_add_distrib, Finset.sum_neg_distrib]
            ring
          have hMu : vecInner (u i) (M.mulVec (v i)) = (σ i : ℂ) := by
            rw [hM]
            simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
            trans ∑ j : Fin n, (σ j : ℂ) * vecInner (u i) ((vecOuter (u j) (v j)).mulVec (v i))
            · simp only [vecInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
            · rw [Finset.sum_eq_single i]
              · have h1 : (vecOuter (u i) (v i)).mulVec (v i) = u i := by
                  funext k
                  simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply]
                  have : ∑ l : Fin n, u i k * star (v i l) * v i l = u i k * vecInner (v i) (v i) := by
                    simp only [vecInner, Finset.mul_sum, mul_assoc]
                  rw [this, hv i i, if_pos rfl, mul_one]
                rw [h1, hu i i hi hi, if_pos rfl, mul_one]
              · intro j _ hji
                have h1 : (vecOuter (u j) (v j)).mulVec (v i) = 0 := by
                  funext k
                  simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply, Pi.zero_apply]
                  have : ∑ l : Fin n, u j k * star (v j l) * v i l = u j k * vecInner (v j) (v i) := by
                    simp only [vecInner, Finset.mul_sum, mul_assoc]
                  rw [this, hv j i, if_neg hji, mul_zero]
                rw [h1]; simp [vecInner]
              · intro hmem; exact absurd (Finset.mem_univ i) hmem
          have hMhu : vecInner (v i) (Mᴴ.mulVec (u i)) = (σ i : ℂ) := by
            rw [← vecInner_conj_symm]
            have h1 : vecInner (Mᴴ.mulVec (u i)) (v i) = vecInner (u i) (M.mulVec (v i)) :=
              (vecInner_mulVec (u i) M (v i)).symm
            rw [h1, hMu]
            simp
          rw [hexp, hMu, hMhu] at h0re
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h0re
          linarith
        · rw [if_neg hi]
          have h0 : σ i = 0 := le_antisymm (not_lt.mp hi) (hσ i)
          have hvQ : 0 ≤ (vecInner (v i) (Q.mulVec (v i))).re := by
            have h1 : (0 : ℂ) ≤ star (v i) ⬝ᵥ Q.mulVec (v i) :=
              (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ_psd).2 (v i)
            exact (Complex.le_def.mp h1).1
          rw [h0]; linarith
      have hsum_le : 2 * traceNorm M ≤
          (∑ i : Fin n, if 0 < σ i then (vecInner (u i) (P.mulVec (u i))).re else 0) +
          (∑ i : Fin n, (vecInner (v i) (Q.mulVec (v i))).re) := by
        rw [htr, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => hle_i i
      have hQ_sum : ∑ i : Fin n, (vecInner (v i) (Q.mulVec (v i))).re = Q.trace.re := by
        have htrQ : ∑ i : Fin n, vecInner (v i) (Q.mulVec (v i)) = Q.trace := by
          calc ∑ i : Fin n, vecInner (v i) (Q.mulVec (v i))
              = ∑ i : Fin n, (Q * vecOuter (v i) (v i)).trace :=
                Finset.sum_congr rfl fun i _ => (vecOuter_mul_trace Q (v i) (v i)).symm
            _ = (Q * ∑ i : Fin n, vecOuter (v i) (v i)).trace := by
                rw [Matrix.mul_sum, Matrix.trace_sum]
            _ = Q.trace := by rw [hsum_v, Matrix.mul_one]
        rw [← Complex.re_sum, htrQ]
      have hP_sum : (∑ i : Fin n, if 0 < σ i then (vecInner (u i) (P.mulVec (u i))).re else 0) ≤ P.trace.re := by
        let Pproj : Matrix (Fin m) (Fin m) ℂ := ∑ i : Fin n, if 0 < σ i then vecOuter (u i) (u i) else 0
        have hIP : (1 - Pproj).PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun w => ?_⟩
          · ext a b
            simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Pproj,
              Matrix.conjTranspose_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by
              split_ifs <;> simp [vecOuter, Matrix.conjTranspose_apply, mul_comm]
          · have h1 : star w ⬝ᵥ (1 - Pproj).mulVec w =
                (vecNormSq w : ℂ) - ∑ i : Fin n, if 0 < σ i then ((‖vecInner (u i) w‖ ^ 2 : ℝ) : ℂ) else 0 := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
              have hww : star w ⬝ᵥ w = (vecNormSq w : ℂ) := by
                simpa [dotProduct, vecInner] using vecInner_self w
              rw [hww]
              congr 1
              simp only [Pproj, Matrix.sum_mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs with hi
              · have : ∑ a : Fin m, star w a * (vecOuter (u i) (u i)).mulVec w a =
                    star (vecInner (u i) w) * vecInner (u i) w := by
                  simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply, vecInner,
                    star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
                rw [this, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  Complex.ofReal_pow]
              · simp
            rw [h1]
            exact bessel_sub_nonneg hu w
        have hnonneg : 0 ≤ (P * (1 - Pproj)).trace.re := (posSemidef_mul_trace_nonneg hP_psd hIP).1
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hnonneg
        have hPP : (P * Pproj).trace.re = ∑ i : Fin n, if 0 < σ i then (vecInner (u i) (P.mulVec (u i))).re else 0 := by
          simp only [Pproj, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : 0 < σ i
          · rw [if_pos hi, if_pos hi, vecOuter_mul_trace]
          · rw [if_neg hi, if_neg hi, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
        linarith
      linarith
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨P, Q, hPQ, rfl⟩
      have h1 := (posSemidef_trace_nonneg (hblock_P hPQ)).1
      have h2 := (posSemidef_trace_nonneg (hblock_Q hPQ)).1
      linarith
    · exact ⟨P0, Q0, hPQ0, htr0.symm⟩

end InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
