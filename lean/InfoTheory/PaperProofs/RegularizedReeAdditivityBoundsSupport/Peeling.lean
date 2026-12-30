import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReeRegularized

/-!
# Separable Peeling Certificate (Theorem 2(a)–(b))

Formalizes Theorem 2(a) (`thm:peeling`, Eqs. (13)–(14)) and Theorem 2(b) of
`regularized-ree-additivity-bounds`:
- `peelMap K σ := Tr_{A₁B₁}[(K ⊗ I_{A₂B₂}) σ]`
- `IsAdmissiblePeeling K`: `K > 0` and for every `A₂, B₂` and `σ ∈ SEP(A₁A₂ : B₁B₂)`,
  there exists `τ ∈ ConeSEP A₂ B₂` with `peelMap K σ ≤ τ` and `Tr τ ≤ 1`.
- `peeling_single`: `E_R(z) ≥ E_R(z_{A₂B₂}) + Re Tr(z_{A₁B₁} log₂ K)`
- `peeling_reg`: `k`-copy regularized peeling `E_R^∞(z) ≥ E_R^∞(z_{A₂B₂}) + (1/k) Re Tr(z_{A₁B₁}^{⊗k} log₂ K_k)`
- `admissible_of_mem_coneSEP`: `K > 0, K ∈ ConeSEP A₁ B₁, hSEP K ≤ 1 → IsAdmissiblePeeling K`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section BlockDiag

/-- Intertwining preservation under spectral functional calculus:
if `diag(d₁) * M = M * diag(d₂)`, then `diag(f ∘ d₁) * M = M * diag(f ∘ d₂)`. -/
lemma diagonal_intertwine_map {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] [DecidableEq K₂] (f : ℝ → ℝ) (d₁ : K₁ → ℝ) (d₂ : K₂ → ℝ) (M : Matrix K₁ K₂ ℂ)
    (h : Matrix.diagonal (fun i => (d₁ i : ℂ)) * M = M * Matrix.diagonal (fun j => (d₂ j : ℂ))) :
    Matrix.diagonal (fun i => (f (d₁ i) : ℂ)) * M = M * Matrix.diagonal (fun j => (f (d₂ j) : ℂ)) := by
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
  by_cases hM : M i j = 0
  · simp [hM]
  · have hdeq : d₁ i = d₂ j := by
      have h1 : (d₁ i : ℂ) = (d₂ j : ℂ) := mul_right_cancel₀ hM (by linear_combination hij)
      exact_mod_cast h1
    rw [hdeq, mul_comm]

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- Block-diagonal matrix `⨁_{j : J} A j` on `J × I`. -/
def blockDiag (A : J → Matrix I I ℂ) : Matrix (J × I) (J × I) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.1 p.2 q.2 else 0

lemma blockDiag_posSemidef {A : J → Matrix I I ℂ} (hA : ∀ j, (A j).PosSemidef) :
    (blockDiag A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.conjTranspose_apply, blockDiag, Matrix.of_apply]
    by_cases h : j₁ = j₂
    · subst h; simp only [↓reduceIte]
      have hh := congrFun (congrFun (hA j₁).isHermitian.eq i₁) i₂
      simpa [Matrix.conjTranspose_apply] using hh
    · have h' : j₂ ≠ j₁ := Ne.symm h
      simp [h, h']
  · have hq : star v ⬝ᵥ (blockDiag A).mulVec v =
        ∑ j : J, star (fun i => v (j, i)) ⬝ᵥ (A j).mulVec (fun i => v (j, i)) := by
      simp only [dotProduct, Matrix.mulVec, blockDiag, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hq]
    exact Finset.sum_nonneg fun j _ => (hA j).dotProduct_mulVec_nonneg _

lemma blockDiag_matFunc (f : ℝ → ℝ) {A : J → Matrix I I ℂ} (hA : ∀ j, (A j).IsHermitian) :
    matFunc f (blockDiag A) = blockDiag (fun j => matFunc f (A j)) := by
  have hB : (blockDiag A).IsHermitian := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.conjTranspose_apply, blockDiag, Matrix.of_apply]
    by_cases h : j₁ = j₂
    · subst h; simp only [↓reduceIte]
      have hh := congrFun (congrFun (hA j₁).eq i₁) i₂
      simpa [Matrix.conjTranspose_apply] using hh
    · simp [h, Ne.symm h]
  let W : Matrix (J × I) (J × I) ℂ :=
    blockDiag (fun j => ((hA j).eigenvectorUnitary : Matrix I I ℂ))
  have hW'W : Wᴴ * W = 1 := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, blockDiag, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : j₁ = j₂
    · subst h; simp only [true_and]
      rw [Finset.sum_eq_single j₁]
      · simp only [↓reduceIte]
        have hu := congrFun (congrFun (eigenvectorUnitary_mul_left (hA j₁)) i₁) i₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      · intro j' _ hj'; simp [hj', Ne.symm hj']
      · intro h'; exact absurd (Finset.mem_univ j₁) h'
    · rw [if_neg (by simp [h])]
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i' _ => ?_
      by_cases h1 : j' = j₁
      · subst h1; simp [h]
      · simp [h1]
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW'W
  let d : J × I → ℝ := fun p => (hA p.1).eigenvalues p.2
  have hB_eq : blockDiag A = W * Matrix.diagonal (fun p => (d p : ℂ)) * Wᴴ := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      W, blockDiag, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Fintype.sum_prod_type]
    by_cases h : j₁ = j₂
    · subst h; simp only [↓reduceIte]
      rw [Finset.sum_eq_single j₁]
      · simp only [↓reduceIte]
        have hsp := congrFun (congrFun (spectral_decomp_mat (hA j₁)) i₁) i₂
        simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, d] using hsp
      · intro j' _ hj'; simp [hj', Ne.symm hj']
      · intro h'; exact absurd (Finset.mem_univ j₁) h'
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i' _ => ?_
      by_cases h1 : j₁ = j'
      · subst h1; simp [h, Ne.symm h]
      · simp [h1]
  have hmat_eq : matFunc f (blockDiag A) = W * Matrix.diagonal (fun p => (f (d p) : ℂ)) * Wᴴ := by
    rw [matFunc_eq_of_isHermitian f hB]
    let U : Matrix (J × I) (J × I) ℂ := hB.eigenvectorUnitary
    have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hB
    have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
    have hinter : Matrix.diagonal (fun p => (hB.eigenvalues p : ℂ)) * (Uᴴ * W) =
        (Uᴴ * W) * Matrix.diagonal (fun p => (d p : ℂ)) := by
      have h1 : U * Matrix.diagonal (fun p => (hB.eigenvalues p : ℂ)) * Uᴴ =
          W * Matrix.diagonal (fun p => (d p : ℂ)) * Wᴴ :=
        (spectral_decomp_mat hB).symm.trans hB_eq
      calc Matrix.diagonal (fun p => (hB.eigenvalues p : ℂ)) * (Uᴴ * W)
          = Uᴴ * (U * Matrix.diagonal (fun p => (hB.eigenvalues p : ℂ)) * Uᴴ) * W := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
        _ = Uᴴ * (W * Matrix.diagonal (fun p => (d p : ℂ)) * Wᴴ) * W := by rw [h1]
        _ = (Uᴴ * W) * Matrix.diagonal (fun p => (d p : ℂ)) := by
            simp only [Matrix.mul_assoc, hW'W, Matrix.mul_one]
    have hinter_f := diagonal_intertwine_map f hB.eigenvalues d (Uᴴ * W) hinter
    calc U * Matrix.diagonal (fun p => (f (hB.eigenvalues p) : ℂ)) * Uᴴ
        = U * (Matrix.diagonal (fun p => (f (hB.eigenvalues p) : ℂ)) * (Uᴴ * W)) * Wᴴ := by
          simp only [Matrix.mul_assoc, hWW', Matrix.mul_one]
      _ = U * ((Uᴴ * W) * Matrix.diagonal (fun p => (f (d p) : ℂ))) * Wᴴ := by rw [hinter_f]
      _ = W * Matrix.diagonal (fun p => (f (d p) : ℂ)) * Wᴴ := by
          simp only [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  rw [hmat_eq]
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    W, blockDiag, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fintype.sum_prod_type]
  by_cases h : j₁ = j₂
  · subst h; simp only [↓reduceIte]
    rw [Finset.sum_eq_single j₁]
    · simp only [↓reduceIte]
      have hsp := congrFun (congrFun (matFunc_eq_of_isHermitian f (hA j₁)) i₁) i₂
      simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, d] using hsp.symm
    · intro j' _ hj'; simp [hj', Ne.symm hj']
    · intro h'; exact absurd (Finset.mem_univ j₁) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i' _ => ?_
    by_cases h1 : j₁ = j'
    · subst h1; simp [h, Ne.symm h]
    · simp [h1]

/-- Quantum relative entropy is additive on block-diagonal matrices. -/
theorem qRelEnt_blockDiag {A B : J → Matrix I I ℂ}
    (hA : ∀ j, (A j).PosSemidef) (hB : ∀ j, (B j).PosSemidef)
    (hsupp : ∀ j, suppIncluded (A j) (B j)) :
    qRelEnt (blockDiag A) (blockDiag B) = ∑ j : J, qRelEnt (A j) (B j) := by
  have hsupp_bd : suppIncluded (blockDiag A) (blockDiag B) := by
    intro v hv
    ext ⟨j, i⟩
    have hvj : (B j).mulVec (fun i' => v (j, i')) = 0 := by
      ext i'
      have h1 := congrFun hv (j, i')
      simp only [Matrix.mulVec, dotProduct, blockDiag, Matrix.of_apply, Fintype.sum_prod_type,
        Pi.zero_apply] at h1 ⊢
      rw [Finset.sum_eq_single j] at h1
      · simpa using h1
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro h'; exact absurd (Finset.mem_univ j) h'
    have h2 := congrFun (hsupp j _ hvj) i
    simp only [Matrix.mulVec, dotProduct, blockDiag, Matrix.of_apply, Fintype.sum_prod_type,
      Pi.zero_apply] at h2 ⊢
    rw [Finset.sum_eq_single j]
    · simpa using h2
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro h'; exact absurd (Finset.mem_univ j) h'
  rw [qRelEnt_eq_trace_log (blockDiag_posSemidef hA) (blockDiag_posSemidef hB) hsupp_bd]
  have hlogA : matLog (blockDiag A) = blockDiag (fun j => matLog (A j)) :=
    blockDiag_matFunc _ (fun j => (hA j).isHermitian)
  have hlogB : matLog (blockDiag B) = blockDiag (fun j => matLog (B j)) :=
    blockDiag_matFunc _ (fun j => (hB j).isHermitian)
  rw [hlogA, hlogB]
  have htr : ∀ (X Y : J → Matrix I I ℂ),
      (blockDiag X * blockDiag Y).trace = ∑ j : J, (X j * Y j).trace := by
    intro X Y
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockDiag, Matrix.of_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro h'; exact absurd (Finset.mem_univ j) h'
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, htr, htr, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [qRelEnt_eq_trace_log (hA j) (hB j) (hsupp j), Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

/-- Joint subadditivity of `qRelEnt` over a finite sum. -/
theorem qRelEnt_sum_le {K : Type*} (s : Finset K)
    {A B : K → Matrix I I ℂ}
    (hA : ∀ k ∈ s, (A k).PosSemidef) (hB : ∀ k ∈ s, (B k).PosSemidef)
    (hsupp : ∀ k ∈ s, suppIncluded (A k) (B k)) :
    qRelEnt (∑ k ∈ s, A k) (∑ k ∈ s, B k) ≤ ∑ k ∈ s, qRelEnt (A k) (B k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : qRelEnt (0 : Matrix I I ℂ) 0 = 0 := by
      rw [qRelEnt_eq_trace_log Matrix.PosSemidef.zero Matrix.PosSemidef.zero (fun _ _ => by simp)]
      simp
    linarith
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk]
    have hAs : (∑ j ∈ s, A j).PosSemidef :=
      posSemidef_sum s A fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hBs : (∑ j ∈ s, B j).PosSemidef :=
      posSemidef_sum s B fun j hj => hB j (Finset.mem_insert_of_mem hj)
    have hsupp_s : suppIncluded (∑ j ∈ s, A j) (∑ j ∈ s, B j) := by
      intro v hv
      have hquad0 : ∑ j ∈ s, (star v ⬝ᵥ (B j).mulVec v).re = 0 := by
        have h1 : star v ⬝ᵥ (∑ j ∈ s, B j).mulVec v = ∑ j ∈ s, star v ⬝ᵥ (B j).mulVec v := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
        rw [← Complex.re_sum, ← h1, hv, dotProduct_zero, Complex.zero_re]
      rw [Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hBj0 : (star v ⬝ᵥ (B j).mulVec v).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' =>
          (hB j' (Finset.mem_insert_of_mem hj')).re_dotProduct_nonneg v).mp hquad0 j hj
      exact hsupp j (Finset.mem_insert_of_mem hj) v
        (posSemidef_mulVec_eq_zero_of_quad_eq_zero (hB j (Finset.mem_insert_of_mem hj)) hBj0)
    have h1 := qRelEnt_add_le (hA k (Finset.mem_insert_self k s)) hAs
      (hB k (Finset.mem_insert_self k s)) hBs (hsupp k (Finset.mem_insert_self k s)) hsupp_s
    have h2 := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (fun j hj => hB j (Finset.mem_insert_of_mem hj))
      (fun j hj => hsupp j (Finset.mem_insert_of_mem hj))
    linarith

end BlockDiag

section Peeling

variable {A₁ B₁ A₂ B₂ : Type}
  [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
  [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]

/-- The peeling map `Φ_K(σ) := Tr_{A₁B₁}[(K ⊗ I_{A₂B₂}) σ]`. -/
def peelMap (K : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (σ : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ) :
    Matrix (A₂ × B₂) (A₂ × B₂) ℂ :=
  marginal2 (tensorBipartite K (1 : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) * σ)

/-- Admissibility of a peeling certificate `K > 0` (Theorem 2(a) of `main.tex`). -/
def IsAdmissiblePeeling (K : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) : Prop :=
  IsStrictlyPos K ∧
    ∀ (A₂ B₂ : Type) [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
      [Nonempty A₂] [Nonempty B₂]
      (σ : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ),
      σ ∈ SEP (A₁ × A₂) (B₁ × B₂) →
      ∃ τ ∈ ConeSEP A₂ B₂, (τ - peelMap K σ).PosSemidef ∧ τ.trace.re ≤ 1

/-- **Theorem 2(a) (single-copy peeling bound, Eq. (13))**:
If `K > 0` is admissible on `A₁B₁`, then for every density matrix `z` on `A₁A₂ : B₁B₂`,
`E_R(z) ≥ E_R(z_{A₂B₂}) + Re Tr(z_{A₁B₁} log₂ K)`. -/
theorem peeling_single [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {K : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} (hK : IsAdmissiblePeeling K)
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) :
    relEntEntang (marginal2 z) + (marginal1 z * matLog K).trace.re ≤ relEntEntang z := by
  have hKpos : IsStrictlyPos K := hK.1
  have hKH : K.IsHermitian := hKpos.isHermitian
  let U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ := hKH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hKH
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
  let lam : A₁ × B₁ → ℝ := hKH.eigenvalues
  have hlam_pos : ∀ j, 0 < lam j := hKpos.eigenvalues_pos
  let W : Matrix ((A₁ × B₁) × (A₂ × B₂)) ((A₁ × B₁) × (A₂ × B₂)) ℂ := kron Uᴴ 1
  have hW'W : Wᴴ * W = 1 := by
    have h1 : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hUU'
    exact kron_unitary h1 (by simp)
  -- Rotate `z` into the eigenbasis of `K`
  let z0 : Matrix ((A₁ × B₁) × (A₂ × B₂)) ((A₁ × B₁) × (A₂ × B₂)) ℂ :=
    z.submatrix (regroupEquiv A₁ B₁ A₂ B₂) (regroupEquiv A₁ B₁ A₂ B₂)
  let z' : Matrix ((A₁ × B₁) × (A₂ × B₂)) ((A₁ × B₁) × (A₂ × B₂)) ℂ := W * z0 * Wᴴ
  let zBlk : (A₁ × B₁) → Matrix (A₂ × B₂) (A₂ × B₂) ℂ := fun j =>
    Matrix.of fun p q => z' (j, p) (j, q)
  -- Helper: `blockDiag` is pinching of `M` by `kron (outerProd (Pi.single j 1)) 1`
  let eJ : Fin (Fintype.card (A₁ × B₁)) ≃ A₁ × B₁ := (Fintype.equivFin (A₁ × B₁)).symm
  let P : Fin (Fintype.card (A₁ × B₁)) → Matrix ((A₁ × B₁) × (A₂ × B₂)) ((A₁ × B₁) × (A₂ × B₂)) ℂ :=
    fun k => kron (outerProd (Pi.single (eJ k) 1)) 1
  have hP_herm : ∀ k, (P k).IsHermitian := fun k => by
    ext ⟨j₁, p₁⟩ ⟨j₂, p₂⟩
    simp only [Matrix.conjTranspose_apply, P, kron, Matrix.kroneckerMap_apply, outerProd,
      Matrix.of_apply, Matrix.one_apply, star_mul']
    by_cases h1 : j₁ = eJ k <;> by_cases h2 : j₂ = eJ k <;> by_cases hp : p₁ = p₂ <;>
      simp [h1, h2, hp, Ne.symm]
  have hP_idem : ∀ k, P k * P k = P k := fun k => by
    rw [show P k * P k = kron (outerProd (Pi.single (eJ k) 1) * outerProd (Pi.single (eJ k) 1)) (1 * 1) from
      kron_mul _ _ _ _]
    congr 1
    · ext j₁ j₂
      simp only [Matrix.mul_apply, outerProd, Matrix.of_apply]
      rw [Finset.sum_eq_single (eJ k)]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  have hP_sum : ∑ k : Fin (Fintype.card (A₁ × B₁)), P k = 1 := by
    ext ⟨j₁, p₁⟩ ⟨j₂, p₂⟩
    simp only [Matrix.sum_apply, P, kron, Matrix.kroneckerMap_apply, outerProd, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single (eJ.symm j₁)]
    · simp only [Equiv.apply_symm_apply, Pi.single_eq_same, one_mul]
      by_cases h1 : j₁ = j₂
      · subst h1; simp
      · simp [h1, Pi.single_eq_of_ne (Ne.symm h1)]
    · intro k _ hk
      have hne : j₁ ≠ eJ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpinch_eq : ∀ M : Matrix ((A₁ × B₁) × (A₂ × B₂)) ((A₁ × B₁) × (A₂ × B₂)) ℂ,
      (∑ k : Fin (Fintype.card (A₁ × B₁)), P k * M * P k) =
        blockDiag (fun j => Matrix.of fun p q => M (j, p) (j, q)) := by
    intro M
    ext ⟨j₁, p₁⟩ ⟨j₂, p₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, P, kron, Matrix.kroneckerMap_apply, outerProd,
      Matrix.of_apply, Matrix.one_apply, blockDiag]
    rw [Finset.sum_eq_single (eJ.symm j₁)]
    · simp only [Equiv.apply_symm_apply]
      rw [Fintype.sum_prod_type]
      by_cases hj : j₁ = j₂
      · subst hj; simp only [↓reduceIte]
        rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single p₂]
          · simp only [Pi.single_eq_same, star_one, mul_one, ↓reduceIte]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single j₁]
            · rw [Finset.sum_eq_single p₁]
              · simp
              · intro p' _ hp'; simp [Ne.symm hp']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro p' _ hp'; simp [hp']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun p' _ => ?_
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro k _ hk
      have hne : j₁ ≠ eJ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun p' _ => ?_
      rw [Finset.sum_eq_zero fun x _ => by simp [Pi.single_eq_of_ne hne], zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Sum of `zBlk j` equals `marginal2 z`
  have hzBlk_sum : ∑ j : A₁ × B₁, zBlk j = marginal2 z := by
    ext p q
    have hsimp : ∀ j : A₁ × B₁,
        zBlk j p q = ∑ j₁ : A₁ × B₁, ∑ j₂ : A₁ × B₁, star (U j₁ j) * z0 (j₁, p) (j₂, q) * U j₂ j := by
      intro j
      simp only [zBlk, Matrix.of_apply, z', W, Matrix.mul_apply, Matrix.conjTranspose_apply,
        kron, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      trans (∑ j₂ : A₁ × B₁, ∑ j₁ : A₁ × B₁, star (U j₁ j) * z0 (j₁, p) (j₂, q) * U j₂ j)
      · refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, mul_one]
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_eq_single p]
          · simp
          · intro p₁ _ hp₁; simp [Ne.symm hp₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p₂ _ hp₂; simp [Ne.symm hp₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_comm
    rw [Matrix.sum_apply]
    simp_rw [hsimp]
    change (∑ j, ∑ j₁, ∑ j₂, star (U j₁ j) * z0 (j₁, p) (j₂, q) * U j₂ j) = ∑ j₁, z0 (j₁, p) (j₁, q)
    calc ∑ j, ∑ j₁, ∑ j₂, star (U j₁ j) * z0 (j₁, p) (j₂, q) * U j₂ j
        = ∑ j₁, ∑ j₂, z0 (j₁, p) (j₂, q) * ∑ j, U j₂ j * star (U j₁ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j₁, ∑ j₂, z0 (j₁, p) (j₂, q) * (if j₂ = j₁ then 1 else 0) := by
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          have hu := congrFun (congrFun hUU' j₂) j₁
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
          rw [hu]
      _ = ∑ j₁, z0 (j₁, p) (j₁, q) := by
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_eq_single j₁]
          · simp
          · intro j₂ _ hj₂; simp [hj₂]
          · intro h; exact absurd (Finset.mem_univ _) h
  -- `∑ j, (zBlk j).trace.re * log2 (lam j) = (marginal1 z * matLog K).trace.re`
  have hlogK_sum : ∑ j : A₁ × B₁, (zBlk j).trace.re * log2 (lam j) =
      (marginal1 z * matLog K).trace.re := by
    have htr_j : ∀ j, (zBlk j).trace =
        (Uᴴ * marginal1 z * U) j j := by
      intro j
      have hterm : ∀ p : A₂ × B₂,
          zBlk j p p = ∑ j₂ : A₁ × B₁, ∑ j₁ : A₁ × B₁, star (U j₁ j) * z0 (j₁, p) (j₂, p) * U j₂ j := by
        intro p
        simp only [zBlk, Matrix.of_apply, z', W, Matrix.mul_apply, Matrix.conjTranspose_apply,
          kron, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, mul_one]
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_eq_single p]
          · simp
          · intro p₁ _ hp₁; simp [Ne.symm hp₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p₂ _ hp₂; simp [Ne.symm hp₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Matrix.trace, Matrix.diag]
      simp_rw [hterm]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, marginal1, partialTraceRight,
        Matrix.of_apply, z0]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hlogK_eq : (marginal1 z * matLog K).trace =
        ∑ j : A₁ × B₁, (Uᴴ * marginal1 z * U) j j * ((log2 (lam j) : ℝ) : ℂ) := by
      rw [matLog_eq_of_isHermitian hKH]
      have hdiag : (fun j => ((if 0 < hKH.eigenvalues j then log2 (hKH.eigenvalues j) else 0 : ℝ) : ℂ)) =
          (fun j => ((log2 (lam j) : ℝ) : ℂ)) := by
        ext j; simp [lam, hlam_pos j]
      rw [hdiag]
      calc (marginal1 z * (U * Matrix.diagonal (fun j => ((log2 (lam j) : ℝ) : ℂ)) * Uᴴ)).trace
          = (Uᴴ * (marginal1 z * (U * Matrix.diagonal (fun j => ((log2 (lam j) : ℝ) : ℂ))))).trace := by
            rw [← Matrix.mul_assoc (marginal1 z), Matrix.trace_mul_comm]
        _ = ((Uᴴ * marginal1 z * U) * Matrix.diagonal (fun j => ((log2 (lam j) : ℝ) : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ∑ j, (Uᴴ * marginal1 z * U) j j * ((log2 (lam j) : ℝ) : ℂ) := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hlogK_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htr_j j, mul_comm ((Uᴴ * marginal1 z * U) j j), Complex.re_ofReal_mul, mul_comm]
  -- Now prove the lower bound for every feasible `σ ∈ SEP (A₁ × A₂) (B₁ × B₂)`
  refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
  have hσ_psd := posSemidef_of_mem_coneSEP hσ.1
  let σ0 : Matrix ((A₁ × B₁) × (A₂ × B₂)) ((A₁ × B₁) × (A₂ × B₂)) ℂ :=
    σ.submatrix (regroupEquiv A₁ B₁ A₂ B₂) (regroupEquiv A₁ B₁ A₂ B₂)
  let σ' : Matrix ((A₁ × B₁) × (A₂ × B₂)) ((A₁ × B₁) × (A₂ × B₂)) ℂ := W * σ0 * Wᴴ
  let σBlk : (A₁ × B₁) → Matrix (A₂ × B₂) (A₂ × B₂) ℂ := fun j =>
    Matrix.of fun p q => σ' (j, p) (j, q)
  have hz'_psd : z'.PosSemidef := (hz.1.submatrix _).mul_mul_conjTranspose_same W
  have hσ'_psd : σ'.PosSemidef := (hσ_psd.submatrix _).mul_mul_conjTranspose_same W
  have hsupp0 : suppIncluded z0 σ0 := suppIncluded_submatrix_equiv (regroupEquiv A₁ B₁ A₂ B₂) hsupp
  have hsupp' : suppIncluded z' σ' := by
    intro v hv
    have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW'W
    have h1 : σ0.mulVec (Wᴴ.mulVec v) = 0 := by
      have h2 : (Wᴴ * (W * σ0 * Wᴴ)).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have h3 : Wᴴ * (W * σ0 * Wᴴ) = σ0 * Wᴴ := by
        calc Wᴴ * (W * σ0 * Wᴴ) = (Wᴴ * W) * σ0 * Wᴴ := by simp only [Matrix.mul_assoc]
          _ = σ0 * Wᴴ := by rw [hW'W, Matrix.one_mul]
      rwa [h3, ← Matrix.mulVec_mulVec] at h2
    change (W * z0 * Wᴴ).mulVec v = 0
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsupp0 _ h1, Matrix.mulVec_zero]
  -- PosSemidef and support inclusion for each block `zBlk j, σBlk j`
  have hzBlk_psd : ∀ j, (zBlk j).PosSemidef := fun j => by
    have h : zBlk j = z'.submatrix (fun p => (j, p)) (fun p => (j, p)) := by ext p q; rfl
    rw [h]; exact hz'_psd.submatrix _
  have hσBlk_psd : ∀ j, (σBlk j).PosSemidef := fun j => by
    have h : σBlk j = σ'.submatrix (fun p => (j, p)) (fun p => (j, p)) := by ext p q; rfl
    rw [h]; exact hσ'_psd.submatrix _
  have hsuppBlk : ∀ j, suppIncluded (zBlk j) (σBlk j) := fun j v hv => by
    let w : (A₁ × B₁) × (A₂ × B₂) → ℂ := fun p => if p.1 = j then v p.2 else 0
    have hq0 : (star w ⬝ᵥ σ'.mulVec w).re = 0 := by
      have h1 : star w ⬝ᵥ σ'.mulVec w = star v ⬝ᵥ (σBlk j).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, w, σBlk, Matrix.of_apply, Pi.star_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun p _ => ?_
          simp only [↓reduceIte]; congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, hv, dotProduct_zero, Complex.zero_re]
    have hz_w0 : z'.mulVec w = 0 := hsupp' w (posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ'_psd hq0)
    ext p
    have hp := congrFun hz_w0 (j, p)
    simp only [Matrix.mulVec, dotProduct, w, zBlk, Matrix.of_apply, Pi.zero_apply] at hp ⊢
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j] at hp
    · simpa using hp
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `∑ j, (lam j : ℂ) • σBlk j = peelMap K σ`
  have hpeel_eq : ∑ j : A₁ × B₁, ((lam j : ℝ) : ℂ) • σBlk j = peelMap K σ := by
    ext p q
    have hsimp : ∀ j : A₁ × B₁,
        σBlk j p q = ∑ j₁ : A₁ × B₁, ∑ j₂ : A₁ × B₁, star (U j₁ j) * σ0 (j₁, p) (j₂, q) * U j₂ j := by
      intro j
      simp only [σBlk, Matrix.of_apply, σ', W, Matrix.mul_apply, Matrix.conjTranspose_apply,
        kron, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      trans (∑ j₂ : A₁ × B₁, ∑ j₁ : A₁ × B₁, star (U j₁ j) * σ0 (j₁, p) (j₂, q) * U j₂ j)
      · refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, mul_one]
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_eq_single p]
          · simp
          · intro p₁ _ hp₁; simp [Ne.symm hp₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p₂ _ hp₂; simp [Ne.symm hp₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_comm
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hsimp]
    simp only [peelMap, marginal2, partialTraceLeft, Matrix.of_apply, Matrix.submatrix_apply,
      regroupEquiv, Equiv.coe_fn_mk, Matrix.mul_apply, tensorBipartite, Matrix.one_apply, σ0]
    have hK_entry : ∀ j₂ j₁ : A₁ × B₁,
        ∑ j : A₁ × B₁, (lam j : ℂ) * (star (U j₁ j) * U j₂ j) = K j₂ j₁ := by
      intro j₂ j₁
      have hsp := congrFun (congrFun (spectral_decomp_mat hKH) j₂) j₁
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsp
      rw [hsp]
      refine Finset.sum_congr rfl fun j _ => by dsimp [U, lam]; ring
    calc ∑ j, (lam j : ℂ) * ∑ j₁, ∑ j₂, star (U j₁ j) * σ0 (j₁, p) (j₂, q) * U j₂ j
        = ∑ j₂, ∑ j₁, (∑ j, (lam j : ℂ) * (star (U j₁ j) * U j₂ j)) * σ0 (j₁, p) (j₂, q) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext j₁
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j₂, ∑ j₁, K j₂ j₁ * σ0 (j₁, p) (j₂, q) := by
          refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => by rw [hK_entry]
      _ = ∑ j₂ : A₁ × B₁, ∑ x : A₁ × A₂, ∑ y : B₁ × B₂,
            (K j₂ (x.1, y.1) * if p = (x.2, y.2) then 1 else 0) * σ (x, y) ((j₂.1, q.1), (j₂.2, q.2)) := by
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [show (∑ j₁ : A₁ × B₁, K j₂ j₁ * σ0 (j₁, p) (j₂, q)) =
              ∑ a₁ : A₁, ∑ b₁ : B₁, K j₂ (a₁, b₁) * σ ((a₁, p.1), (b₁, p.2)) ((j₂.1, q.1), (j₂.2, q.2)) from
                Fintype.sum_prod_type _]
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single p.1]
          · refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_eq_single p.2]
            · simp
            · intro b₂ _ hb₂; simp [show p ≠ (p.1, b₂) from fun h => hb₂ (congrArg Prod.snd h).symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a₂ _ ha₂
            refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
            simp [show p ≠ (a₂, b₂) from fun h => ha₂ (congrArg Prod.fst h).symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ j₂ : A₁ × B₁, ∑ j : (A₁ × A₂) × (B₁ × B₂),
            (K (j₂.1, j₂.2) (j.1.1, j.2.1) * if (p.1, p.2) = (j.1.2, j.2.2) then 1 else 0) *
              σ j ((j₂.1, q.1), (j₂.2, q.2)) :=
          Finset.sum_congr rfl fun j₂ _ =>
            (Fintype.sum_prod_type (fun j : (A₁ × A₂) × (B₁ × B₂) =>
              (K (j₂.1, j₂.2) (j.1.1, j.2.1) * if (p.1, p.2) = (j.1.2, j.2.2) then 1 else 0) *
                σ j ((j₂.1, q.1), (j₂.2, q.2)))).symm
  -- Step 1-6: pinching + blockDiag + scaling + joint subadditivity
  have hstep1 : qRelEnt (marginal2 z) (peelMap K σ) + (marginal1 z * matLog K).trace.re ≤ qRelEnt z σ := by
    have hcard_pos : 0 < Fintype.card (A₁ × B₁) := Fintype.card_pos
    have h1 : qRelEnt (blockDiag zBlk) (blockDiag σBlk) ≤ qRelEnt z' σ' := by
      have hpinch := qRelEnt_pinching_le hcard_pos P hP_herm hP_idem hP_sum hz'_psd hσ'_psd hsupp'
      rwa [hpinch_eq z', hpinch_eq σ'] at hpinch
    have h2 : qRelEnt z' σ' = qRelEnt z σ := by
      rw [qRelEnt_unitary_conj hW'W (hz.1.submatrix _) (hσ_psd.submatrix _) hsupp0,
        qRelEnt_submatrix_equiv (regroupEquiv A₁ B₁ A₂ B₂) hz.1 hσ_psd hsupp]
    have h3 : qRelEnt (blockDiag zBlk) (blockDiag σBlk) = ∑ j, qRelEnt (zBlk j) (σBlk j) :=
      qRelEnt_blockDiag hzBlk_psd hσBlk_psd hsuppBlk
    have h4 : ∑ j, qRelEnt (zBlk j) (σBlk j) =
        ∑ j, qRelEnt (zBlk j) (((lam j : ℝ) : ℂ) • σBlk j) +
          ∑ j, (zBlk j).trace.re * log2 (lam j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs := qRelEnt_smul_right (hzBlk_psd j) (hσBlk_psd j) (hsuppBlk j) (hlam_pos j)
      linarith
    have h5 : qRelEnt (∑ j, zBlk j) (∑ j, ((lam j : ℝ) : ℂ) • σBlk j) ≤
        ∑ j, qRelEnt (zBlk j) (((lam j : ℝ) : ℂ) • σBlk j) := by
      refine qRelEnt_sum_le Finset.univ (fun j _ => hzBlk_psd j)
        (fun j _ => (hσBlk_psd j).smul (Complex.zero_le_real.mpr (hlam_pos j).le))
        (fun j _ v hv => hsuppBlk j v ?_)
      have hne : ((lam j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam_pos j).ne'
      rw [Matrix.smul_mulVec] at hv
      exact (smul_eq_zero.mp hv).resolve_left hne
    rw [hzBlk_sum, hpeel_eq] at h5
    linarith [hlogK_sum]
  -- Step 7: admissibility `peelMap K σ ≤ τ` with `τ ∈ ConeSEP`, `Tr τ ≤ 1`
  obtain ⟨τ, hτ_cone, hτ_ge, hτ_tr⟩ := hK.2 A₂ B₂ σ hσ
  have hpeel_psd : (peelMap K σ).PosSemidef := by
    rw [← hpeel_eq]
    exact posSemidef_sum Finset.univ _ fun j _ =>
      (hσBlk_psd j).smul (Complex.zero_le_real.mpr (hlam_pos j).le)
  have hsupp_peel : suppIncluded (marginal2 z) (peelMap K σ) := by
    rw [← hzBlk_sum, ← hpeel_eq]
    intro v hv
    have hq0 : ∑ j : A₁ × B₁, lam j * (star v ⬝ᵥ (σBlk j).mulVec v).re = 0 := by
      have h1 : star v ⬝ᵥ (∑ j : A₁ × B₁, ((lam j : ℝ) : ℂ) • σBlk j).mulVec v =
          ∑ j : A₁ × B₁, ((lam j : ℝ) : ℂ) * (star v ⬝ᵥ (σBlk j).mulVec v) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h2 : (star v ⬝ᵥ (∑ j : A₁ × B₁, ((lam j : ℝ) : ℂ) • σBlk j).mulVec v).re = 0 := by
        rw [hv, dotProduct_zero, Complex.zero_re]
      rw [h1, Complex.re_sum] at h2
      simpa [Complex.re_ofReal_mul] using h2
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj0 : lam j * (star v ⬝ᵥ (σBlk j).mulVec v).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
        mul_nonneg (hlam_pos j').le ((hσBlk_psd j').re_dotProduct_nonneg v)).mp hq0 j (Finset.mem_univ j)
    have hqj0 : (star v ⬝ᵥ (σBlk j).mulVec v).re = 0 :=
      (mul_eq_zero.mp hj0).resolve_left (hlam_pos j).ne'
    exact hsuppBlk j v (posSemidef_mulVec_eq_zero_of_quad_eq_zero (hσBlk_psd j) hqj0)
  have hτ_psd : τ.PosSemidef := posSemidef_of_mem_coneSEP hτ_cone
  -- `0 < τ.trace.re` because `peelMap K σ ≤ τ` and `Tr(peelMap K σ) > 0`
  have hτ_tr_pos : 0 < τ.trace.re := by
    have hpeel_tr : (peelMap K σ).trace.re = ∑ j, lam j * (σBlk j).trace.re := by
      rw [← hpeel_eq, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [Matrix.trace_smul, Complex.re_ofReal_mul]
    have hσ_tr_sum : ∑ j, (σBlk j).trace.re = 1 := by
      have h1 : ∑ j, (σBlk j).trace = σ'.trace := by
        simp only [Matrix.trace, Matrix.diag, σBlk, Matrix.of_apply, Fintype.sum_prod_type]
      have h2 : σ'.trace = 1 := by
        calc σ'.trace = (Wᴴ * (W * σ0)).trace := Matrix.trace_mul_comm _ _
          _ = ((Wᴴ * W) * σ0).trace := by rw [Matrix.mul_assoc]
          _ = σ0.trace := by rw [hW'W, Matrix.one_mul]
          _ = σ.trace := (regroupEquiv A₁ B₁ A₂ B₂).sum_comp (fun p => σ p p)
          _ = 1 := hσ.2
      rw [← Complex.re_sum, h1, h2, Complex.one_re]
    have hpsd_tr_nn : ∀ {X : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}, X.PosSemidef → 0 ≤ X.trace.re := by
      intro X hX
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hq : (star (Pi.single i 1) ⬝ᵥ X.mulVec (Pi.single i 1)).re = (X i i).re := by
        congr 1
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, star_one, one_mul]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hq]; exact hX.re_dotProduct_nonneg _
    have hσBlk_tr_nn : ∀ j, 0 ≤ (σBlk j).trace.re := fun j => hpsd_tr_nn (hσBlk_psd j)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, 0 < (σBlk j₀).trace.re := by
      by_contra hall; push_neg at hall
      have h0 : ∑ j, (σBlk j).trace.re ≤ 0 := Finset.sum_nonpos fun j _ => hall j
      linarith
    have hpeel_tr_pos : 0 < (peelMap K σ).trace.re := by
      rw [hpeel_tr]
      exact lt_of_lt_of_le (mul_pos (hlam_pos j₀) hj₀)
        (Finset.single_le_sum (fun j _ => mul_nonneg (hlam_pos j).le (hσBlk_tr_nn j))
          (Finset.mem_univ j₀))
    have hdiff_nn : 0 ≤ (τ - peelMap K σ).trace.re := hpsd_tr_nn hτ_ge
    rw [Matrix.trace_sub, Complex.sub_re] at hdiff_nn
    linarith
  have hmono : qRelEnt (marginal2 z) τ ≤ qRelEnt (marginal2 z) (peelMap K σ) :=
    qRelEnt_mono_right (marginal2_isDensityMatrix hz).1 hpeel_psd hτ_psd hsupp_peel hτ_ge
  -- Normalize `τ̂ = (1 / Tr τ) • τ ∈ SEP A₂ B₂`
  let t : ℝ := τ.trace.re
  have ht_pos : 0 < t := hτ_tr_pos
  let τhat : Matrix (A₂ × B₂) (A₂ × B₂) ℂ := ((t⁻¹ : ℝ) : ℂ) • τ
  have hτ_tr_real : τ.trace = (t : ℂ) := by
    apply Complex.ext
    · simp [t]
    · simp only [Complex.ofReal_im]; exact hermitian_trace_im hτ_psd.isHermitian
  have hτhat_SEP : τhat ∈ SEP A₂ B₂ := by
    refine ⟨smul_mem_coneSEP hτ_cone (inv_nonneg.mpr ht_pos.le), ?_⟩
    simp only [τhat, Matrix.trace_smul, smul_eq_mul, hτ_tr_real, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one]
  have hτ_eq_smul : τ = (t : ℂ) • τhat := by
    simp only [τhat, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht_pos.ne',
      Complex.ofReal_one, one_smul]
  have hsupp_τ : suppIncluded (marginal2 z) τ := by
    intro v hv
    have hq0 : (star v ⬝ᵥ τ.mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
    have hdiff_nn : 0 ≤ (star v ⬝ᵥ (τ - peelMap K σ).mulVec v).re := hτ_ge.re_dotProduct_nonneg v
    have hpeel_nn : 0 ≤ (star v ⬝ᵥ (peelMap K σ).mulVec v).re := hpeel_psd.re_dotProduct_nonneg v
    have hsub : (star v ⬝ᵥ (τ - peelMap K σ).mulVec v).re =
        (star v ⬝ᵥ τ.mulVec v).re - (star v ⬝ᵥ (peelMap K σ).mulVec v).re := by
      simp [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub] at hdiff_nn
    exact hsupp_peel v (posSemidef_mulVec_eq_zero_of_quad_eq_zero hpeel_psd (by linarith))
  have hsupp_τhat : suppIncluded (marginal2 z) τhat := by
    intro v hv
    have hne : ((t⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero ht_pos.ne')
    rw [Matrix.smul_mulVec] at hv
    exact hsupp_τ v ((smul_eq_zero.mp hv).resolve_left hne)
  have hscale : qRelEnt (marginal2 z) τ = qRelEnt (marginal2 z) τhat - log2 t := by
    conv_lhs => rw [hτ_eq_smul]
    rw [qRelEnt_smul_right (marginal2_isDensityMatrix hz).1 (posSemidef_of_mem_coneSEP hτhat_SEP.1)
      hsupp_τhat ht_pos, (marginal2_isDensityMatrix hz).2, Complex.one_re, one_mul]
  have hlogt_le : log2 t ≤ 0 := by
    unfold log2
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ht_pos.le hτ_tr) (Real.log_pos (by norm_num)).le
  have hER_le : relEntEntang (marginal2 z) ≤ qRelEnt (marginal2 z) τhat :=
    relEntEntang_le_qRelEnt (marginal2_isDensityMatrix hz) hτhat_SEP hsupp_τhat
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 2(a) (regularized `k`-copy peeling bound, Eq. (14))**:
If `K_k > 0` is admissible on `(A₁B₁)^{⊗k}` (`k ≥ 1`), then
`E_R^∞(z) ≥ E_R^∞(z_{A₂B₂}) + (1/k) Re Tr(z_{A₁B₁}^{⊗k} log₂ K_k)`. -/
theorem peeling_reg [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {k : ℕ} (hk : 0 < k)
    {Kk : Matrix ((Fin k → A₁) × (Fin k → B₁)) ((Fin k → A₁) × (Fin k → B₁)) ℂ}
    (hKk : IsAdmissiblePeeling Kk)
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) :
    regRelEntEntang (marginal2 z) +
        (1 / (k : ℝ)) * (bipartitePower k (marginal1 z) * matLog Kk).trace.re ≤
      regRelEntEntang z := by
  classical
  let c : ℝ := (bipartitePower k (marginal1 z) * matLog Kk).trace.re
  -- First prove for every `q : ℕ`, `E_R(z^{⊗(q*k)}) ≥ E_R((marginal2 z)^{⊗(q*k)}) + q * c`
  -- More directly, prove by induction on `q`: for any `n` with `q * k ≤ n`,
  -- `E_R(z^{⊗n}) ≥ E_R((marginal2 z)^{⊗n}) + q * c`? Even simpler: just `n = q * k`!
  -- Because `E_R(z^{⊗(q*k)}) / (q*k) → E_R^∞(z)` as `q → ∞`!
  have hqk : ∀ q : ℕ, 0 < q →
      relEntEntang (bipartitePower (q * k) (marginal2 z)) + (q : ℝ) * c ≤
        relEntEntang (bipartitePower (q * k) z) := by
    intro q hq
    -- Prove by induction on `q`: for any `M` density matrix on `(A' × B')` with `z^{⊗(q*k)} ⊗ M`...
    -- Actually, we can peel one `k`-block at a time from `tensorBipartite (bipartitePower (q*k) z) M`!
    suffices hgen : ∀ (q : ℕ) (A' B' : Type) [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
        [Nonempty A'] [Nonempty B'] (M : Matrix (A' × B') (A' × B') ℂ),
        IsDensityMatrix M →
        relEntEntang (tensorBipartite (bipartitePower (q * k) (marginal2 z)) M) + (q : ℝ) * c ≤
          relEntEntang (tensorBipartite (bipartitePower (q * k) z) M) by
      -- Instantiate `M = 1` on `Unit × Unit`
      have h1 := hgen q Unit Unit (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)
        ⟨Matrix.PosSemidef.one, by simp⟩
      have heq : ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          [Nonempty X] [Nonempty Y] (ρ : Matrix (X × Y) (X × Y) ℂ), IsDensityMatrix ρ →
          relEntEntang (tensorBipartite ρ (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)) = relEntEntang ρ := by
        intro X Y _ _ _ _ _ _ ρ hρ
        have hsub : tensorBipartite ρ (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) =
            ρ.submatrix (Prod.map (Equiv.prodPUnit X) (Equiv.prodPUnit Y))
                        (Prod.map (Equiv.prodPUnit X) (Equiv.prodPUnit Y)) := by
          ext ⟨⟨x₁, ⟨⟩⟩, ⟨y₁, ⟨⟩⟩⟩ ⟨⟨x₂, ⟨⟩⟩, ⟨y₂, ⟨⟩⟩⟩
          simp [tensorBipartite]
        rw [hsub]
        exact relEntEntang_submatrix_bipartite (Equiv.prodPUnit X) (Equiv.prodPUnit Y) hρ
      rw [heq _ (bipartitePower_isDensityMatrix (q * k) (marginal2_isDensityMatrix hz)),
          heq _ (bipartitePower_isDensityMatrix (q * k) hz)] at h1
      exact h1
    intro q
    induction q with
    | zero =>
      intro A' B' _ _ _ _ _ _ M hM
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have h0 : bipartitePower (0 * k) (marginal2 z) = 1 := by rw [Nat.zero_mul]; exact bipartitePower_zero_eq_one _
      have h1 : bipartitePower (0 * k) z = 1 := by rw [Nat.zero_mul]; exact bipartitePower_zero_eq_one _
      rw [h0, h1]
      have eA0 : (Fin (0 * k) → A₂) ≃ (Fin (0 * k) → A₁ × A₂) :=
        { toFun := fun _ t => (Fin.elim0 (Nat.zero_mul k ▸ t))
          invFun := fun _ t => (Fin.elim0 (Nat.zero_mul k ▸ t))
          left_inv := fun f => funext fun t => (Fin.elim0 (Nat.zero_mul k ▸ t))
          right_inv := fun f => funext fun t => (Fin.elim0 (Nat.zero_mul k ▸ t)) }
      have eB0 : (Fin (0 * k) → B₂) ≃ (Fin (0 * k) → B₁ × B₂) :=
        { toFun := fun _ t => (Fin.elim0 (Nat.zero_mul k ▸ t))
          invFun := fun _ t => (Fin.elim0 (Nat.zero_mul k ▸ t))
          left_inv := fun f => funext fun t => (Fin.elim0 (Nat.zero_mul k ▸ t))
          right_inv := fun f => funext fun t => (Fin.elim0 (Nat.zero_mul k ▸ t)) }
      exact le_of_eq (by
        have heq : tensorBipartite (1 : Matrix ((Fin (0 * k) → A₂) × (Fin (0 * k) → B₂)) _ ℂ) M =
            (tensorBipartite (1 : Matrix ((Fin (0 * k) → A₁ × A₂) × (Fin (0 * k) → B₁ × B₂)) _ ℂ) M).submatrix
              (Prod.map (Equiv.prodCongr eA0 (Equiv.refl A'))
                        (Equiv.prodCongr eB0 (Equiv.refl B')))
              (Prod.map (Equiv.prodCongr eA0 (Equiv.refl A'))
                        (Equiv.prodCongr eB0 (Equiv.refl B'))) := by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
          have ha : a₁ = a₁' := funext fun t => Fin.elim0 (Nat.zero_mul k ▸ t)
          have hb : b₁ = b₁' := funext fun t => Fin.elim0 (Nat.zero_mul k ▸ t)
          subst ha; subst hb
          simp [tensorBipartite]
        rw [heq]
        exact relEntEntang_submatrix_bipartite _ _
          ⟨tensorBipartite_posSemidef Matrix.PosSemidef.one hM.1, by simp [tensorBipartite_trace, hM.2]⟩)
    | succ q ih =>
      intro A' B' _ _ _ _ _ _ M hM
      -- Split `(q + 1) * k = k + q * k`
      have hmul : (q + 1) * k = k + q * k := by ring
      rw [hmul]
      -- Regroup `tensorBipartite (bipartitePower (k + q * k) z) M` directly (no triple `.trans`)!
      let eA₁ : ((Fin (k + q * k) → A₁ × A₂) × A') ≃
          (Fin k → A₁) × ((Fin k → A₂) × ((Fin (q * k) → A₁ × A₂) × A')) :=
        { toFun := fun p =>
            (fun i => (p.1 (Fin.castAdd (q * k) i)).1,
             (fun i => (p.1 (Fin.castAdd (q * k) i)).2,
              (fun j => p.1 (Fin.natAdd k j), p.2)))
          invFun := fun p => (Fin.addCases (fun i => (p.1 i, p.2.1 i)) p.2.2.1, p.2.2.2)
          left_inv := fun p => Prod.ext (funext fun t =>
            Fin.addCases (fun i => by simp) (fun j => by simp) t) rfl
          right_inv := fun p =>
            Prod.ext (funext fun i => by simp) (Prod.ext (funext fun i => by simp)
              (Prod.ext (funext fun j => by simp) rfl)) }
      let eB₁ : ((Fin (k + q * k) → B₁ × B₂) × B') ≃
          (Fin k → B₁) × ((Fin k → B₂) × ((Fin (q * k) → B₁ × B₂) × B')) :=
        { toFun := fun p =>
            (fun i => (p.1 (Fin.castAdd (q * k) i)).1,
             (fun i => (p.1 (Fin.castAdd (q * k) i)).2,
              (fun j => p.1 (Fin.natAdd k j), p.2)))
          invFun := fun p => (Fin.addCases (fun i => (p.1 i, p.2.1 i)) p.2.2.1, p.2.2.2)
          left_inv := fun p => Prod.ext (funext fun t =>
            Fin.addCases (fun i => by simp) (fun j => by simp) t) rfl
          right_inv := fun p =>
            Prod.ext (funext fun i => by simp) (Prod.ext (funext fun i => by simp)
              (Prod.ext (funext fun j => by simp) rfl)) }
      let Z := (tensorBipartite (bipartitePower (k + q * k) z) M).submatrix
        (Prod.map eA₁.symm eB₁.symm) (Prod.map eA₁.symm eB₁.symm)
      have hZ_dm : IsDensityMatrix Z := by
        have htb_dm : IsDensityMatrix (tensorBipartite (bipartitePower (k + q * k) z) M) :=
          ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef _ hz.1) hM.1,
            by rw [tensorBipartite_trace, bipartitePower_trace, hz.2, hM.2, one_pow, one_mul]⟩
        refine ⟨htb_dm.1.submatrix _, ?_⟩
        simp only [Matrix.trace, Matrix.diag, Z, Matrix.submatrix_apply]
        exact ((Equiv.prodCongr eA₁.symm eB₁.symm).sum_comp
          (fun p => tensorBipartite (bipartitePower (k + q * k) z) M p p)).trans htb_dm.2
      have hZ_E : relEntEntang Z = relEntEntang (tensorBipartite (bipartitePower (k + q * k) z) M) :=
        relEntEntang_submatrix_bipartite eA₁.symm eB₁.symm
          ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef _ hz.1) hM.1,
            by rw [tensorBipartite_trace, bipartitePower_trace, hz.2, hM.2, one_pow, one_mul]⟩
      -- Compute `marginal1 Z = bipartitePower k (marginal1 z)`
      have hZ_m1 : marginal1 Z = bipartitePower k (marginal1 z) := by
        ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
        simp only [marginal1, partialTraceRight, Z, Matrix.of_apply, Matrix.submatrix_apply,
          regroupEquiv, Equiv.coe_fn_mk, Prod.map_apply, tensorBipartite, bipartitePower]
        -- Simplify `eA₁.symm` and `eB₁.symm`
        have heA : ∀ (a₂ : Fin k → A₂) (rest : (Fin (q * k) → A₁ × A₂) × A'),
            eA₁.symm (a₁, (a₂, rest)) = (Fin.addCases (fun t => (a₁ t, a₂ t)) rest.1, rest.2) := fun _ _ => rfl
        have heA' : ∀ (a₂ : Fin k → A₂) (rest : (Fin (q * k) → A₁ × A₂) × A'),
            eA₁.symm (a₁', (a₂, rest)) = (Fin.addCases (fun t => (a₁' t, a₂ t)) rest.1, rest.2) := fun _ _ => rfl
        have heB : ∀ (b₂ : Fin k → B₂) (rest : (Fin (q * k) → B₁ × B₂) × B'),
            eB₁.symm (b₁, (b₂, rest)) = (Fin.addCases (fun t => (b₁ t, b₂ t)) rest.1, rest.2) := fun _ _ => rfl
        have heB' : ∀ (b₂ : Fin k → B₂) (rest : (Fin (q * k) → B₁ × B₂) × B'),
            eB₁.symm (b₁', (b₂, rest)) = (Fin.addCases (fun t => (b₁' t, b₂ t)) rest.1, rest.2) := fun _ _ => rfl
        simp only [heA, heA', heB, heB', Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right]
        -- Factor out the `rest` sum (trace of `z^{⊗(q*k)} ⊗ M` = 1)
        have htr_rest : (∑ rA : (Fin (q * k) → A₁ × A₂) × A', ∑ rB : (Fin (q * k) → B₁ × B₂) × B',
            (∏ t : Fin (q * k), z (rA.1 t, rB.1 t) (rA.1 t, rB.1 t)) * M (rA.2, rB.2) (rA.2, rB.2)) = 1 := by
          have h1 : (∑ rA : (Fin (q * k) → A₁ × A₂) × A', ∑ rB : (Fin (q * k) → B₁ × B₂) × B',
              (∏ t : Fin (q * k), z (rA.1 t, rB.1 t) (rA.1 t, rB.1 t)) * M (rA.2, rB.2) (rA.2, rB.2)) =
              (tensorBipartite (bipartitePower (q * k) z) M).trace := by
            simp only [Matrix.trace, Matrix.diag, tensorBipartite, bipartitePower, Matrix.of_apply]
            exact (Fintype.sum_prod_type (fun p : ((Fin (q * k) → A₁ × A₂) × A') × ((Fin (q * k) → B₁ × B₂) × B') =>
              (∏ t : Fin (q * k), z (p.1.1 t, p.2.1 t) (p.1.1 t, p.2.1 t)) * M (p.1.2, p.2.2) (p.1.2, p.2.2))).symm
          rw [h1, tensorBipartite_trace, bipartitePower_trace, hz.2, hM.2, one_pow, one_mul]
        have hsplit_sum :
            (∑ p : ((Fin k → A₂) × ((Fin (q * k) → A₁ × A₂) × A')) ×
                   ((Fin k → B₂) × ((Fin (q * k) → B₁ × B₂) × B')),
              ((∏ t : Fin k, z ((a₁ t, p.1.1 t), (b₁ t, p.2.1 t)) ((a₁' t, p.1.1 t), (b₁' t, p.2.1 t))) *
               ∏ t : Fin (q * k), z (p.1.2.1 t, p.2.2.1 t) (p.1.2.1 t, p.2.2.1 t)) *
               M (p.1.2.2, p.2.2.2) (p.1.2.2, p.2.2.2)) =
            (∑ a₂ : Fin k → A₂, ∑ b₂ : Fin k → B₂,
              ∏ t : Fin k, z ((a₁ t, a₂ t), (b₁ t, b₂ t)) ((a₁' t, a₂ t), (b₁' t, b₂ t))) *
            (∑ rA : (Fin (q * k) → A₁ × A₂) × A', ∑ rB : (Fin (q * k) → B₁ × B₂) × B',
              (∏ t : Fin (q * k), z (rA.1 t, rB.1 t) (rA.1 t, rB.1 t)) * M (rA.2, rB.2) (rA.2, rB.2)) := by
          let f : (Fin k → A₂) → (Fin k → B₂) → ℂ :=
            fun a₂ b₂ => ∏ t : Fin k, z ((a₁ t, a₂ t), (b₁ t, b₂ t)) ((a₁' t, a₂ t), (b₁' t, b₂ t))
          let g : ((Fin (q * k) → A₁ × A₂) × A') → ((Fin (q * k) → B₁ × B₂) × B') → ℂ :=
            fun rA rB => (∏ t : Fin (q * k), z (rA.1 t, rB.1 t) (rA.1 t, rB.1 t)) * M (rA.2, rB.2) (rA.2, rB.2)
          have hfg : ∀ (a₂ : Fin k → A₂) (rA : (Fin (q * k) → A₁ × A₂) × A')
              (b₂ : Fin k → B₂) (rB : (Fin (q * k) → B₁ × B₂) × B'),
              ((∏ t : Fin k, z ((a₁ t, a₂ t), (b₁ t, b₂ t)) ((a₁' t, a₂ t), (b₁' t, b₂ t))) *
                ∏ t : Fin (q * k), z (rA.1 t, rB.1 t) (rA.1 t, rB.1 t)) * M (rA.2, rB.2) (rA.2, rB.2) =
                f a₂ b₂ * g rA rB := fun _ _ _ _ => mul_assoc _ _ _
          rw [Fintype.sum_prod_type]
          calc ∑ p₁ : (Fin k → A₂) × ((Fin (q * k) → A₁ × A₂) × A'),
                ∑ p₂ : (Fin k → B₂) × ((Fin (q * k) → B₁ × B₂) × B'),
                  ((∏ t : Fin k, z ((a₁ t, p₁.1 t), (b₁ t, p₂.1 t)) ((a₁' t, p₁.1 t), (b₁' t, p₂.1 t))) *
                    ∏ t : Fin (q * k), z (p₁.2.1 t, p₂.2.1 t) (p₁.2.1 t, p₂.2.1 t)) *
                    M (p₁.2.2, p₂.2.2) (p₁.2.2, p₂.2.2)
              = ∑ a₂ : Fin k → A₂, ∑ rA : (Fin (q * k) → A₁ × A₂) × A',
                ∑ b₂ : Fin k → B₂, ∑ rB : (Fin (q * k) → B₁ × B₂) × B', f a₂ b₂ * g rA rB := by
                  rw [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun rA _ => ?_
                  rw [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun rB _ => hfg a₂ rA b₂ rB
            _ = ∑ a₂ : Fin k → A₂, ∑ b₂ : Fin k → B₂,
                f a₂ b₂ * ∑ rA : (Fin (q * k) → A₁ × A₂) × A', ∑ rB : (Fin (q * k) → B₁ × B₂) × B', g rA rB := by
                  refine Finset.sum_congr rfl fun a₂ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b₂ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun rA _ => by rw [Finset.mul_sum]
            _ = (∑ a₂ : Fin k → A₂, ∑ b₂ : Fin k → B₂, f a₂ b₂) *
                (∑ rA : (Fin (q * k) → A₁ × A₂) × A', ∑ rB : (Fin (q * k) → B₁ × B₂) × B', g rA rB) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a₂ _ => (Finset.sum_mul _ _ _).symm
        rw [hsplit_sum, htr_rest, mul_one]
        calc ∑ a₂ : Fin k → A₂, ∑ b₂ : Fin k → B₂,
              ∏ t : Fin k, z ((a₁ t, a₂ t), (b₁ t, b₂ t)) ((a₁' t, a₂ t), (b₁' t, b₂ t))
            = ∑ p : (Fin k → A₂) × (Fin k → B₂),
                ∏ t : Fin k, z ((a₁ t, p.1 t), (b₁ t, p.2 t)) ((a₁' t, p.1 t), (b₁' t, p.2 t)) :=
              (Fintype.sum_prod_type (fun p : (Fin k → A₂) × (Fin k → B₂) =>
                ∏ t : Fin k, z ((a₁ t, p.1 t), (b₁ t, p.2 t)) ((a₁' t, p.1 t), (b₁' t, p.2 t)))).symm
          _ = ∑ f : Fin k → A₂ × B₂,
                ∏ t : Fin k, z ((a₁ t, (f t).1), (b₁ t, (f t).2)) ((a₁' t, (f t).1), (b₁' t, (f t).2)) :=
              (funProdEquiv A₂ B₂ k).symm.sum_comp (fun f : Fin k → A₂ × B₂ =>
                ∏ t : Fin k, z ((a₁ t, (f t).1), (b₁ t, (f t).2)) ((a₁' t, (f t).1), (b₁' t, (f t).2)))
          _ = ∏ t : Fin k, ∑ p : A₂ × B₂, z ((a₁ t, p.1), (b₁ t, p.2)) ((a₁' t, p.1), (b₁' t, p.2)) :=
              (Fintype.prod_sum (fun (t : Fin k) (p : A₂ × B₂) =>
                z ((a₁ t, p.1), (b₁ t, p.2)) ((a₁' t, p.1), (b₁' t, p.2)))).symm
      -- Compute `marginal2 Z` = `tensorBipartite (bipartitePower (q*k) z) (tensorBipartite (bipartitePower k (marginal2 z)) M)` up to relabeling!
      let eA₂ : ((Fin k → A₂) × ((Fin (q * k) → A₁ × A₂) × A')) ≃
          (Fin (q * k) → A₁ × A₂) × ((Fin k → A₂) × A') :=
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun p => (p.2.1, (p.1, p.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let eB₂ : ((Fin k → B₂) × ((Fin (q * k) → B₁ × B₂) × B')) ≃
          (Fin (q * k) → B₁ × B₂) × ((Fin k → B₂) × B') :=
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun p => (p.2.1, (p.1, p.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let M' := tensorBipartite (bipartitePower k (marginal2 z)) M
      have hM'_dm : IsDensityMatrix M' :=
        ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef k (marginal2_isDensityMatrix hz).1) hM.1,
          by rw [tensorBipartite_trace, bipartitePower_trace, (marginal2_isDensityMatrix hz).2, hM.2,
                 one_pow, one_mul]⟩
      have hZ_m2 : marginal2 Z =
          (tensorBipartite (bipartitePower (q * k) z) M').submatrix
            (Prod.map eA₂ eB₂) (Prod.map eA₂ eB₂) := by
        ext ⟨⟨a₂, ⟨rA₁, rA₂⟩⟩, ⟨b₂, ⟨rB₁, rB₂⟩⟩⟩ ⟨⟨a₂', ⟨rA₁', rA₂'⟩⟩, ⟨b₂', ⟨rB₁', rB₂'⟩⟩⟩
        simp only [marginal2, partialTraceLeft, Z, Matrix.of_apply, Matrix.submatrix_apply,
          regroupEquiv, Equiv.coe_fn_mk, Prod.map_apply, tensorBipartite, bipartitePower,
          eA₂, eB₂, M']
        have heA : ∀ a₁ : Fin k → A₁,
            eA₁.symm (a₁, (a₂, (rA₁, rA₂))) = (Fin.addCases (fun t => (a₁ t, a₂ t)) rA₁, rA₂) := fun _ => rfl
        have heA' : ∀ a₁ : Fin k → A₁,
            eA₁.symm (a₁, (a₂', (rA₁', rA₂'))) = (Fin.addCases (fun t => (a₁ t, a₂' t)) rA₁', rA₂') := fun _ => rfl
        have heB : ∀ b₁ : Fin k → B₁,
            eB₁.symm (b₁, (b₂, (rB₁, rB₂))) = (Fin.addCases (fun t => (b₁ t, b₂ t)) rB₁, rB₂) := fun _ => rfl
        have heB' : ∀ b₁ : Fin k → B₁,
            eB₁.symm (b₁, (b₂', (rB₁', rB₂'))) = (Fin.addCases (fun t => (b₁ t, b₂' t)) rB₁', rB₂') := fun _ => rfl
        simp only [heA, heA', heB, heB', Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right]
        have hfactor :
            (∑ p : (Fin k → A₁) × (Fin k → B₁),
              ((∏ t : Fin k, z ((p.1 t, a₂ t), (p.2 t, b₂ t)) ((p.1 t, a₂' t), (p.2 t, b₂' t))) *
                ∏ t : Fin (q * k), z (rA₁ t, rB₁ t) (rA₁' t, rB₁' t)) * M (rA₂, rB₂) (rA₂', rB₂')) =
            (∏ t : Fin (q * k), z (rA₁ t, rB₁ t) (rA₁' t, rB₁' t)) *
              ((∑ p : (Fin k → A₁) × (Fin k → B₁),
                ∏ t : Fin k, z ((p.1 t, a₂ t), (p.2 t, b₂ t)) ((p.1 t, a₂' t), (p.2 t, b₂' t))) *
                M (rA₂, rB₂) (rA₂', rB₂')) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hfactor]
        congr 2
        calc ∑ p : (Fin k → A₁) × (Fin k → B₁),
              ∏ t : Fin k, z ((p.1 t, a₂ t), (p.2 t, b₂ t)) ((p.1 t, a₂' t), (p.2 t, b₂' t))
            = ∑ f : Fin k → A₁ × B₁,
                ∏ t : Fin k, z (((f t).1, a₂ t), ((f t).2, b₂ t)) (((f t).1, a₂' t), ((f t).2, b₂' t)) :=
              (funProdEquiv A₁ B₁ k).symm.sum_comp (fun f : Fin k → A₁ × B₁ =>
                ∏ t : Fin k, z (((f t).1, a₂ t), ((f t).2, b₂ t)) (((f t).1, a₂' t), ((f t).2, b₂' t)))
          _ = ∏ t : Fin k, ∑ p : A₁ × B₁, z ((p.1, a₂ t), (p.2, b₂ t)) ((p.1, a₂' t), (p.2, b₂' t)) :=
              (Fintype.prod_sum (fun (t : Fin k) (p : A₁ × B₁) =>
                z ((p.1, a₂ t), (p.2, b₂ t)) ((p.1, a₂' t), (p.2, b₂' t)))).symm
      -- Apply `peeling_single` to `Z`
      have hpeel := peeling_single hKk hZ_dm
      rw [hZ_E, hZ_m1, hZ_m2, relEntEntang_submatrix_bipartite eA₂ eB₂
        ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef _ hz.1) hM'_dm.1,
          by rw [tensorBipartite_trace, bipartitePower_trace, hz.2, hM'_dm.2, one_pow, one_mul]⟩] at hpeel
      -- Apply induction hypothesis to `M'`
      have hih := ih _ _ M' hM'_dm
      -- Regroup `tensorBipartite (bipartitePower (q*k) (marginal2 z)) M'` back to `tensorBipartite (bipartitePower (k + q*k) (marginal2 z)) M`
      let eA₃ : ((Fin (k + q * k) → A₂) × A') ≃ (Fin (q * k) → A₂) × ((Fin k → A₂) × A') :=
        { toFun := fun p => ((finAddFunEquiv A₂ k (q * k) p.1).2, ((finAddFunEquiv A₂ k (q * k) p.1).1, p.2))
          invFun := fun p => ((finAddFunEquiv A₂ k (q * k)).symm (p.2.1, p.1), p.2.2)
          left_inv := fun p => by simp
          right_inv := fun p => by simp }
      let eB₃ : ((Fin (k + q * k) → B₂) × B') ≃ (Fin (q * k) → B₂) × ((Fin k → B₂) × B') :=
        { toFun := fun p => ((finAddFunEquiv B₂ k (q * k) p.1).2, ((finAddFunEquiv B₂ k (q * k) p.1).1, p.2))
          invFun := fun p => ((finAddFunEquiv B₂ k (q * k)).symm (p.2.1, p.1), p.2.2)
          left_inv := fun p => by simp
          right_inv := fun p => by simp }
      have hreg : tensorBipartite (bipartitePower (k + q * k) (marginal2 z)) M =
          (tensorBipartite (bipartitePower (q * k) (marginal2 z)) M').submatrix
            (Prod.map eA₃ eB₃) (Prod.map eA₃ eB₃) := by
        ext ⟨⟨a₂, rA⟩, ⟨b₂, rB⟩⟩ ⟨⟨a₂', rA'⟩, ⟨b₂', rB'⟩⟩
        simp only [tensorBipartite, bipartitePower, Matrix.submatrix_apply, Matrix.of_apply,
          Prod.map_apply, eA₃, eB₃, M', finAddFunEquiv, Equiv.coe_fn_mk]
        rw [Fin.prod_univ_add]
        ring
      have hreg_E : relEntEntang (tensorBipartite (bipartitePower (k + q * k) (marginal2 z)) M) =
          relEntEntang (tensorBipartite (bipartitePower (q * k) (marginal2 z)) M') := by
        rw [hreg]
        exact relEntEntang_submatrix_bipartite eA₃ eB₃
          ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef _ (marginal2_isDensityMatrix hz).1) hM'_dm.1,
            by rw [tensorBipartite_trace, bipartitePower_trace, (marginal2_isDensityMatrix hz).2,
                   hM'_dm.2, one_pow, one_mul]⟩
      push_cast
      linarith
  -- Pass to limit along `q ↦ q * k`
  have htend_z : Tendsto (fun q : ℕ => relEntEntang (bipartitePower (q * k) z) / ((q * k : ℕ) : ℝ))
      atTop (𝓝 (regRelEntEntang z)) :=
    (regRelEntEntang_tendsto hz).comp
      (Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun q hq => le_trans hq (Nat.le_mul_of_pos_right q hk)⟩)
  have htend_s : Tendsto (fun q : ℕ => relEntEntang (bipartitePower (q * k) (marginal2 z)) / ((q * k : ℕ) : ℝ))
      atTop (𝓝 (regRelEntEntang (marginal2 z))) :=
    (regRelEntEntang_tendsto (marginal2_isDensityMatrix hz)).comp
      (Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun q hq => le_trans hq (Nat.le_mul_of_pos_right q hk)⟩)
  have hle_ev : ∀ᶠ q : ℕ in atTop,
      relEntEntang (bipartitePower (q * k) (marginal2 z)) / ((q * k : ℕ) : ℝ) + (1 / (k : ℝ)) * c ≤
        relEntEntang (bipartitePower (q * k) z) / ((q * k : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hqk_pos : (0 : ℝ) < (q * k : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hq hk)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 := div_le_div_of_nonneg_right (hqk q hq) hqk_pos.le
    rw [add_div] at h1
    have h2 : (q : ℝ) * c / ((q * k : ℕ) : ℝ) = (1 / (k : ℝ)) * c := by
      push_cast; field_simp [hq_pos.ne', hk_pos.ne']
    linarith
  exact le_of_tendsto_of_tendsto (htend_s.add tendsto_const_nhds) htend_z hle_ev

/-- **Theorem 2(b) (separable sufficient condition for admissibility)**:
Every strictly positive `K ∈ ConeSEP A₁ B₁` with `hSEP K ≤ 1` is admissible
(with `τ = peelMap K σ`). -/
theorem admissible_of_mem_coneSEP [Nonempty A₁] [Nonempty B₁]
    {K : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    (hKpos : IsStrictlyPos K) (hKsep : K ∈ ConeSEP A₁ B₁) (hKh : hSEP K ≤ 1) :
    IsAdmissiblePeeling K := by
  refine ⟨hKpos, fun A₂ B₂ _ _ _ _ _ _ σ hσ => ?_⟩
  refine ⟨peelMap K σ, ?_, by rw [sub_self]; exact Matrix.PosSemidef.zero, ?_⟩
  · -- Show `peelMap K σ ∈ ConeSEP A₂ B₂`
    rcases hKsep with ⟨mK, cK, x, y, hcK, rfl⟩
    rcases hσ.1 with ⟨mσ, cσ, α, β, hcσ, rfl⟩
    have hEq : peelMap (∑ l : Fin mK, (cK l : ℂ) • kron (outerProd (x l)) (outerProd (y l)))
        (∑ r : Fin mσ, (cσ r : ℂ) • kron (outerProd (α r)) (outerProd (β r))) =
        ∑ l : Fin mK, ∑ r : Fin mσ, ((cK l * cσ r : ℝ) : ℂ) •
          kron (outerProd (fun a₂ => ∑ a₁ : A₁, star (x l a₁) * α r (a₁, a₂)))
               (outerProd (fun b₂ => ∑ b₁ : B₁, star (y l b₁) * β r (b₁, b₂))) := by
      ext ⟨a₂, b₂⟩ ⟨a₂', b₂'⟩
      simp only [peelMap, marginal2, partialTraceLeft, Matrix.of_apply, Matrix.submatrix_apply,
        regroupEquiv, Equiv.coe_fn_mk, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, tensorBipartite, kron, Matrix.kroneckerMap_apply, outerProd, Matrix.one_apply,
        Fintype.sum_prod_type, Complex.ofReal_mul, star_sum, star_mul', star_star]
      -- Simplify the inner `(a₂'', b₂'') = (a₂, b₂)` Kronecker delta
      have hdelta : ∀ a₁ : A₁, ∀ b₁ : B₁,
          (∑ a₁' : A₁, ∑ a₂'' : A₂, ∑ b₁' : B₁, ∑ b₂'' : B₂,
            ((∑ l : Fin mK, (cK l : ℂ) * (x l a₁ * star (x l a₁') * (y l b₁ * star (y l b₁')))) *
              if (a₂, b₂) = (a₂'', b₂'') then (1 : ℂ) else 0) *
            ∑ r : Fin mσ, (cσ r : ℂ) * (α r (a₁', a₂'') * star (α r (a₁, a₂')) *
              (β r (b₁', b₂'') * star (β r (b₁, b₂'))))) =
          ∑ a₁' : A₁, ∑ b₁' : B₁,
            (∑ l : Fin mK, (cK l : ℂ) * (x l a₁ * star (x l a₁') * (y l b₁ * star (y l b₁')))) *
            (∑ r : Fin mσ, (cσ r : ℂ) * (α r (a₁', a₂) * star (α r (a₁, a₂')) *
              (β r (b₁', b₂) * star (β r (b₁, b₂'))))) := by
        intro a₁ b₁
        refine Finset.sum_congr rfl fun a₁' _ => ?_
        rw [Finset.sum_eq_single a₂]
        · refine Finset.sum_congr rfl fun b₁' _ => ?_
          rw [Finset.sum_eq_single b₂]
          · simp
          · intro b₂'' _ hb₂''; simp [show (a₂, b₂) ≠ (a₂, b₂'') from fun h => hb₂'' (congrArg Prod.snd h).symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₂'' _ ha₂''
          refine Finset.sum_eq_zero fun b₁' _ => Finset.sum_eq_zero fun b₂'' _ => ?_
          simp [show (a₂, b₂) ≠ (a₂'', b₂'') from fun h => ha₂'' (congrArg Prod.fst h).symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdelta]
      -- Expand both sides into 6-fold sum over `(l, r, a₁, a₁', b₁, b₁')`
      have hLHS : (∑ a₁ : A₁, ∑ b₁ : B₁, ∑ a₁' : A₁, ∑ b₁' : B₁,
            (∑ l : Fin mK, (cK l : ℂ) * (x l a₁ * star (x l a₁') * (y l b₁ * star (y l b₁')))) *
            (∑ r : Fin mσ, (cσ r : ℂ) * (α r (a₁', a₂) * star (α r (a₁, a₂')) *
              (β r (b₁', b₂) * star (β r (b₁, b₂')))))) =
          ∑ l : Fin mK, ∑ r : Fin mσ, (cK l : ℂ) * (cσ r : ℂ) *
            ((∑ a₁' : A₁, star (x l a₁') * α r (a₁', a₂)) * (∑ a₁ : A₁, x l a₁ * star (α r (a₁, a₂'))) *
             ((∑ b₁' : B₁, star (y l b₁') * β r (b₁', b₂)) * (∑ b₁ : B₁, y l b₁ * star (β r (b₁, b₂'))))) := by
        have hpull : ∀ f : A₁ → B₁ → A₁ → B₁ → Fin mK → Fin mσ → ℂ,
            (∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁', ∑ l, ∑ r, f a₁ b₁ a₁' b₁' l r) =
            ∑ l, ∑ r, ∑ a₁', ∑ a₁, ∑ b₁', ∑ b₁, f a₁ b₁ a₁' b₁' l r := by
          intro f
          calc (∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁', ∑ l, ∑ r, f a₁ b₁ a₁' b₁' l r)
              = ∑ a₁, ∑ b₁, ∑ a₁', ∑ l, ∑ b₁', ∑ r, f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a₁, ∑ b₁, ∑ l, ∑ a₁', ∑ b₁', ∑ r, f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a₁, ∑ l, ∑ b₁, ∑ a₁', ∑ b₁', ∑ r, f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l, ∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁', ∑ r, f a₁ b₁ a₁' b₁' l r := Finset.sum_comm
            _ = ∑ l, ∑ a₁, ∑ b₁, ∑ a₁', ∑ r, ∑ b₁', f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l, ∑ a₁, ∑ b₁, ∑ r, ∑ a₁', ∑ b₁', f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l, ∑ a₁, ∑ r, ∑ b₁, ∑ a₁', ∑ b₁', f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l, ∑ r, ∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁', f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l, ∑ r, ∑ a₁, ∑ a₁', ∑ b₁, ∑ b₁', f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l, ∑ r, ∑ a₁', ∑ a₁, ∑ b₁, ∑ b₁', f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l, ∑ r, ∑ a₁', ∑ a₁, ∑ b₁', ∑ b₁, f a₁ b₁ a₁' b₁' l r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        calc (∑ a₁ : A₁, ∑ b₁ : B₁, ∑ a₁' : A₁, ∑ b₁' : B₁,
              (∑ l : Fin mK, (cK l : ℂ) * (x l a₁ * star (x l a₁') * (y l b₁ * star (y l b₁')))) *
              (∑ r : Fin mσ, (cσ r : ℂ) * (α r (a₁', a₂) * star (α r (a₁, a₂')) *
                (β r (b₁', b₂) * star (β r (b₁, b₂'))))))
            = ∑ a₁ : A₁, ∑ b₁ : B₁, ∑ a₁' : A₁, ∑ b₁' : B₁, ∑ l : Fin mK, ∑ r : Fin mσ,
                (cK l : ℂ) * (x l a₁ * star (x l a₁') * (y l b₁ * star (y l b₁'))) *
                ((cσ r : ℂ) * (α r (a₁', a₂) * star (α r (a₁, a₂')) *
                  (β r (b₁', b₂) * star (β r (b₁, b₂'))))) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = ∑ l : Fin mK, ∑ r : Fin mσ, ∑ a₁' : A₁, ∑ a₁ : A₁, ∑ b₁' : B₁, ∑ b₁ : B₁,
                (cK l : ℂ) * (x l a₁ * star (x l a₁') * (y l b₁ * star (y l b₁'))) *
                ((cσ r : ℂ) * (α r (a₁', a₂) * star (α r (a₁, a₂')) *
                  (β r (b₁', b₂) * star (β r (b₁, b₂'))))) := hpull _
          _ = ∑ l : Fin mK, ∑ r : Fin mσ, (cK l : ℂ) * (cσ r : ℂ) *
                ((∑ a₁' : A₁, star (x l a₁') * α r (a₁', a₂)) * (∑ a₁ : A₁, x l a₁ * star (α r (a₁, a₂'))) *
                 ((∑ b₁' : B₁, star (y l b₁') * β r (b₁', b₂)) * (∑ b₁ : B₁, y l b₁ * star (β r (b₁, b₂'))))) := by
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
              have h4 : (cK l : ℂ) * (cσ r : ℂ) *
                  ((∑ a₁' : A₁, star (x l a₁') * α r (a₁', a₂)) * (∑ a₁ : A₁, x l a₁ * star (α r (a₁, a₂'))) *
                   ((∑ b₁' : B₁, star (y l b₁') * β r (b₁', b₂)) * (∑ b₁ : B₁, y l b₁ * star (β r (b₁, b₂'))))) =
                  ∑ a₁' : A₁, ∑ a₁ : A₁, ∑ b₁' : B₁, ∑ b₁ : B₁,
                    (cK l : ℂ) * (cσ r : ℂ) *
                      ((star (x l a₁') * α r (a₁', a₂)) * (x l a₁ * star (α r (a₁, a₂'))) *
                       ((star (y l b₁') * β r (b₁', b₂)) * (y l b₁ * star (β r (b₁, b₂'))))) := by
                have hA : (∑ a₁' : A₁, star (x l a₁') * α r (a₁', a₂)) * (∑ a₁ : A₁, x l a₁ * star (α r (a₁, a₂'))) =
                    ∑ a₁' : A₁, ∑ a₁ : A₁, (star (x l a₁') * α r (a₁', a₂)) * (x l a₁ * star (α r (a₁, a₂'))) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
                have hB : (∑ b₁' : B₁, star (y l b₁') * β r (b₁', b₂)) * (∑ b₁ : B₁, y l b₁ * star (β r (b₁, b₂'))) =
                    ∑ b₁' : B₁, ∑ b₁ : B₁, (star (y l b₁') * β r (b₁', b₂)) * (y l b₁ * star (β r (b₁, b₂'))) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
                have hAB : (∑ a₁' : A₁, ∑ a₁ : A₁, (star (x l a₁') * α r (a₁', a₂)) * (x l a₁ * star (α r (a₁, a₂')))) *
                    (∑ b₁' : B₁, ∑ b₁ : B₁, (star (y l b₁') * β r (b₁', b₂)) * (y l b₁ * star (β r (b₁, b₂')))) =
                    ∑ a₁' : A₁, ∑ a₁ : A₁, ∑ b₁' : B₁, ∑ b₁ : B₁,
                      ((star (x l a₁') * α r (a₁', a₂)) * (x l a₁ * star (α r (a₁, a₂')))) *
                      ((star (y l b₁') * β r (b₁', b₂)) * (y l b₁ * star (β r (b₁, b₂')))) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a₁' _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a₁ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b₁' _ => Finset.mul_sum _ _ _
                rw [hA, hB, hAB, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a₁' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b₁' _ => Finset.mul_sum _ _ _
              rw [h4]
              refine Finset.sum_congr rfl fun a₁' _ => Finset.sum_congr rfl fun a₁ _ =>
                Finset.sum_congr rfl fun b₁' _ => Finset.sum_congr rfl fun b₁ _ => by ring
      exact hLHS
    rw [hEq]
    exact sum_mem_coneSEP Finset.univ _ fun l _ => sum_mem_coneSEP Finset.univ _ fun r _ =>
      smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _) (mul_nonneg (hcK l) (hcσ r))
  · -- Show `(peelMap K σ).trace.re ≤ 1` via `Tr(peelMap K σ) = Tr(K * marginal1 σ) ≤ hSEP K ≤ 1`
    have htr : (peelMap K σ).trace = (K * marginal1 σ).trace := by
      simp only [Matrix.trace, Matrix.diag, peelMap, marginal2, marginal1, partialTraceLeft,
        partialTraceRight, Matrix.of_apply, Matrix.submatrix_apply, regroupEquiv, Equiv.coe_fn_mk,
        Matrix.mul_apply, tensorBipartite, Matrix.one_apply, Fintype.sum_prod_type]
      -- Simplify the delta
      have hd : ∀ a₂ b₂ a₁ b₁,
          (∑ a₁' : A₁, ∑ a₂' : A₂, ∑ b₁' : B₁, ∑ b₂' : B₂,
            (K (a₁, b₁) (a₁', b₁') * if (a₂, b₂) = (a₂', b₂') then (1 : ℂ) else 0) *
              σ ((a₁', a₂'), (b₁', b₂')) ((a₁, a₂), (b₁, b₂))) =
          ∑ a₁' : A₁, ∑ b₁' : B₁, K (a₁, b₁) (a₁', b₁') * σ ((a₁', a₂), (b₁', b₂)) ((a₁, a₂), (b₁, b₂)) := by
        intro a₂ b₂ a₁ b₁
        refine Finset.sum_congr rfl fun a₁' _ => ?_
        rw [Finset.sum_eq_single a₂]
        · refine Finset.sum_congr rfl fun b₁' _ => ?_
          rw [Finset.sum_eq_single b₂]
          · simp
          · intro b₂' _ hb₂'; simp [show (a₂, b₂) ≠ (a₂, b₂') from fun h => hb₂' (congrArg Prod.snd h).symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₂' _ ha₂'
          refine Finset.sum_eq_zero fun b₁' _ => Finset.sum_eq_zero fun b₂' _ => ?_
          simp [show (a₂, b₂) ≠ (a₂', b₂') from fun h => ha₂' (congrArg Prod.fst h).symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hd]
      calc ∑ a₂, ∑ b₂, ∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁',
            K (a₁, b₁) (a₁', b₁') * σ ((a₁', a₂), (b₁', b₂)) ((a₁, a₂), (b₁, b₂))
          = ∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁', ∑ a₂, ∑ b₂,
            K (a₁, b₁) (a₁', b₁') * σ ((a₁', a₂), (b₁', b₂)) ((a₁, a₂), (b₁, b₂)) := by
            -- swap `(a₂, b₂)` past `(a₁, b₁, a₁', b₁')`
            have h1 : ∀ f : A₂ → B₂ → A₁ → B₁ → A₁ → B₁ → ℂ,
                (∑ a₂, ∑ b₂, ∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁', f a₂ b₂ a₁ b₁ a₁' b₁') =
                ∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁', ∑ a₂, ∑ b₂, f a₂ b₂ a₁ b₁ a₁' b₁' := by
              intro f
              calc (∑ a₂, ∑ b₂, ∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁', f a₂ b₂ a₁ b₁ a₁' b₁')
                  = ∑ a₂, ∑ a₁, ∑ b₂, ∑ b₁, ∑ a₁', ∑ b₁', f a₂ b₂ a₁ b₁ a₁' b₁' :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a₁, ∑ a₂, ∑ b₂, ∑ b₁, ∑ a₁', ∑ b₁', f a₂ b₂ a₁ b₁ a₁' b₁' := Finset.sum_comm
                _ = ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ a₁', ∑ b₁', f a₂ b₂ a₁ b₁ a₁' b₁' :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂, ∑ a₁', ∑ b₁', f a₂ b₂ a₁ b₁ a₁' b₁' :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a₁, ∑ b₁, ∑ a₂, ∑ a₁', ∑ b₂, ∑ b₁', f a₂ b₂ a₁ b₁ a₁' b₁' :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a₁, ∑ b₁, ∑ a₁', ∑ a₂, ∑ b₂, ∑ b₁', f a₂ b₂ a₁ b₁ a₁' b₁' :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a₁, ∑ b₁, ∑ a₁', ∑ a₂, ∑ b₁', ∑ b₂, f a₂ b₂ a₁ b₁ a₁' b₁' :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁', ∑ a₂, ∑ b₂, f a₂ b₂ a₁ b₁ a₁' b₁' :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact h1 _
        _ = ∑ a₁, ∑ b₁, ∑ a₁', ∑ b₁',
              K (a₁, b₁) (a₁', b₁') * ∑ a₂, ∑ b₂, σ ((a₁', a₂), (b₁', b₂)) ((a₁, a₂), (b₁, b₂)) := by
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
              Finset.sum_congr rfl fun a₁' _ => Finset.sum_congr rfl fun b₁' _ => by
                simp_rw [← Finset.mul_sum]
    rw [show (peelMap K σ).trace.re = (K * marginal1 σ).trace.re from congrArg Complex.re htr]
    exact le_trans (trace_mul_le_hSEP K (marginal1_mem_SEP hσ)) hKh

end Peeling

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
