import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Entropy
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.ResolventEntropy

/-!
# Superadditivity over blocks, extremality, tensor products and subadditivity
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

variable {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']

/-- The normalized coefficient matrix. -/
noncomputable def nrm (M : Matrix A B ℂ) : Matrix A B ℂ := ((1 / Real.sqrt (hs M) : ℝ) : ℂ) • M

theorem ent_def (M : Matrix A B ℂ) : ent M = hs M * vN (nrm M * (nrm M)ᴴ) := rfl

theorem nrm_gram (M : Matrix A B ℂ) : nrm M * (nrm M)ᴴ = ((1 / hs M : ℝ) : ℂ) • (M * Mᴴ) := by
  rw [nrm, smul_gram, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt (hs_nonneg _)]

theorem hs_nrm {M : Matrix A B ℂ} (h : hs M ≠ 0) : hs (nrm M) = 1 := by
  rw [nrm, hs_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt (hs_nonneg _)]
  field_simp

theorem ent_of_hs_zero {M : Matrix A B ℂ} (h : hs M = 0) : ent M = 0 := by
  rw [ent_def, h, zero_mul]

theorem gram_psd (M : Matrix A B ℂ) : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M

/-- Entropy is superadditive over a decomposition of the reduced operator. -/
theorem ent_superadd {ι : Type} [Fintype ι] {C : ι → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (M : Matrix A B ℂ) (N : ∀ i, Matrix A (C i) ℂ)
    (h : M * Mᴴ = ∑ i, N i * (N i)ᴴ) : ∑ i, ent (N i) ≤ ent M := by
  have hW : hs M = ∑ i, hs (N i) := by
    have h1 := congrArg Matrix.trace h
    rw [Matrix.trace_sum, trace_mul_conjTranspose] at h1
    simp only [trace_mul_conjTranspose] at h1
    exact_mod_cast h1
  rcases (hs_nonneg M).eq_or_lt with h0 | h0
  · have hz : ∀ i, hs (N i) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hs_nonneg (N i)).1 (hW.symm.trans h0.symm) i
        (Finset.mem_univ i)
    rw [ent_of_hs_zero h0.symm, Finset.sum_eq_zero fun i _ => ent_of_hs_zero (hz i)]
  let e := (Fintype.equivFin ι).symm
  let r := (Fintype.equivFin A).symm
  let P : ProbDist (Fin (Fintype.card ι)) :=
    { pmf := fun k => hs (N (e k)) / hs M
      nonneg := fun k => div_nonneg (hs_nonneg _) h0.le
      sum_one := by
        rw [← Finset.sum_div, e.sum_comp fun i => hs (N i), ← hW, div_self h0.ne'] }
  have hc := Bridge.vonNeumannEntropy_concave P
    (fun k => (nrm (N (e k)) * (nrm (N (e k)))ᴴ).submatrix r r)
    fun k => (gram_psd _).submatrix r
  have hmix : ∑ k, (P.pmf k : ℂ) • (nrm (N (e k)) * (nrm (N (e k)))ᴴ).submatrix r r =
      (nrm M * (nrm M)ᴴ).submatrix r r := by
    rw [nrm_gram, h, ← e.sum_comp fun i => N i * (N i)ᴴ, Finset.smul_sum]
    ext a b
    rw [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [nrm_gram]
    simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, P]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    by_cases hk : hs (N (e k)) = 0
    · rw [hs_eq_zero hk]; simp
    · congr 2; field_simp
  rw [hmix] at hc
  calc ∑ i, ent (N i) = hs M * ∑ k, P.pmf k * vN (nrm (N (e k)) * (nrm (N (e k)))ᴴ) := by
        rw [← e.sum_comp fun i => ent (N i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ent_def]; simp only [P]; field_simp
    _ ≤ hs M * vN (nrm M * (nrm M)ᴴ) := mul_le_mul_of_nonneg_left hc h0.le
    _ = ent M := (ent_def M).symm

/-- The entropy depends only on the reduced operator. -/
theorem ent_gram_eq {C : Type} [Fintype C] [DecidableEq C] {M : Matrix A B ℂ} {N : Matrix A C ℂ}
    (h : M * Mᴴ = N * Nᴴ) : ent M = ent N := by
  refine le_antisymm ?_ ?_
  · have := ent_superadd N (fun _ : Unit => M) (by simpa using h.symm)
    simpa using this
  · have := ent_superadd M (fun _ : Unit => N) (by simpa using h)
    simpa using this

theorem vN_transpose (X : Matrix A A ℂ) : vN Xᵀ = vN X := by
  rw [vN, vN, ← Bridge.matEntropy_transpose]; rfl

theorem ent_transpose (M : Matrix A B ℂ) : ent Mᵀ = ent M := by
  have h1 : nrm Mᵀ = (nrm M)ᵀ := by rw [nrm, nrm, hs_transpose, Matrix.transpose_smul]
  have h2 : (nrm M)ᵀ * (nrm M)ᵀᴴ = ((nrm M)ᴴ * nrm M)ᵀ := by
    rw [Matrix.transpose_mul]; rfl
  rw [ent_def, ent_def, hs_transpose, h1, h2, vN_transpose, ← vN_gram_comm]

theorem ent_submatrix_right (M : Matrix A B ℂ) (e : B' ≃ B) : ent (M.submatrix id e) = ent M := by
  refine ent_gram_eq ?_
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
  exact e.sum_comp fun b => M a b * star (M a' b)

theorem ent_submatrix (M : Matrix A B ℂ) (f : A' ≃ A) (e : B' ≃ B) :
    ent (M.submatrix f e) = ent M := by
  have h1 : M.submatrix f e = ((M.submatrix id e)ᵀ.submatrix id f)ᵀ := rfl
  rw [h1, ent_transpose, ent_submatrix_right, ent_transpose, ent_submatrix_right]

/-- Column blocks. -/
theorem ent_ge_blocks {ι : Type} [Fintype ι] {C : ι → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (M : Matrix A B ℂ) (e : (Σ i, C i) ≃ B) :
    ∑ i, ent (Matrix.of fun a c => M a (e ⟨i, c⟩) : Matrix A (C i) ℂ) ≤ ent M := by
  refine ent_superadd M _ ?_
  ext a a'
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, Matrix.sum_apply]
  rfl

theorem ent_nonneg (M : Matrix A B ℂ) : 0 ≤ ent M := ent_homog.nonneg M

/-! ### Rank-one operators are extremal -/

theorem extremal {ι : Type} [Fintype ι] {ψ : ι → Matrix A B ℂ} {φ : Matrix A B ℂ}
    (h : ∑ i, proj (ψ i) = proj φ) : ∃ c : ι → ℂ, (∀ i, ψ i = c i • φ) ∧
      (φ ≠ 0 → ∑ i, ‖c i‖ ^ 2 = 1) := by
  let ip : Matrix A B ℂ → Matrix A B ℂ → ℂ := fun x y => ∑ p : A × B, star (x p.1 p.2) * y p.1 p.2
  have hself : ∀ x, ip x x = (hs x : ℂ) := fun x => by
    simp only [ip, hs, Fintype.sum_prod_type]; push_cast
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [RCLike.star_def, Complex.conj_mul']
  have hstar : ∀ x y, star (ip x y) = ip y x := fun x y => by
    simp only [ip, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hq : ∀ x : Matrix A B ℂ, ∀ z, ∑ p : A × B, ∑ q : A × B,
      star (z p.1 p.2) * proj x p q * z q.1 q.2 = ((‖ip x z‖ ^ 2 : ℝ) : ℂ) := fun x z => by
    have e1 : ((‖ip x z‖ ^ 2 : ℝ) : ℂ) = ip z x * ip x z := by
      rw [← hstar x z, RCLike.star_def, Complex.conj_mul']; push_cast; rfl
    rw [e1]
    simp only [ip]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      simp only [proj, Matrix.of_apply]; ring
  have key : ∀ z, ∑ i, ‖ip (ψ i) z‖ ^ 2 = ‖ip φ z‖ ^ 2 := fun z => by
    have h1 := hq φ z
    rw [← h] at h1
    have h2 : ∑ p : A × B, ∑ q : A × B, star (z p.1 p.2) * (∑ i, proj (ψ i)) p q * z q.1 q.2 =
        ∑ i, ((‖ip (ψ i) z‖ ^ 2 : ℝ) : ℂ) := by
      simp only [← hq, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    rw [h2] at h1
    exact_mod_cast h1
  let c : ι → ℂ := fun i => ip φ (ψ i) / (hs φ : ℂ)
  have hc : ∀ i, ψ i = c i • φ := fun i => by
    let r : Matrix A B ℂ := ψ i - c i • φ
    have hsub : ∀ x, ip x r = ip x (ψ i) - c i * ip x φ := fun x => by
      simp only [ip, r, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h0 : ip φ r = 0 := by
      rw [hsub, hself]
      by_cases hφ : hs φ = 0
      · have : φ = 0 := hs_eq_zero hφ
        rw [hφ, this]; simp [ip]
      · simp only [c]; rw [div_mul_cancel₀ _ (by exact_mod_cast hφ), sub_self]
    have h1 : ip (ψ i) r = 0 := by
      have := key r
      rw [h0] at this
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖ip (ψ i) r‖).1 this i
        (Finset.mem_univ i)
      simpa using this
    have h2 : (hs r : ℂ) = 0 := by
      rw [← hself]
      have : ip r r = ip (ψ i) r - star (c i) * ip φ r := by
        simp only [ip, r, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub, star_mul',
          sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, h1, h0]; simp
    have h3 : r = 0 := hs_eq_zero (by exact_mod_cast h2)
    exact sub_eq_zero.1 h3
  refine ⟨c, hc, fun hφ => ?_⟩
  have h1 := key φ
  have hp : hs φ ≠ 0 := fun h => hφ (hs_eq_zero h)
  have h2 : ∀ i, ‖ip (ψ i) φ‖ ^ 2 = ‖c i‖ ^ 2 * hs φ ^ 2 := fun i => by
    rw [hc i]
    have : ip (c i • φ) φ = star (c i) * ip φ φ := by
      simp only [ip, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum, mul_assoc]
    rw [this, hself, norm_mul, mul_pow, norm_star, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [h2, hself, ← Finset.sum_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  exact mul_right_cancel₀ (pow_ne_zero 2 hp) (by rw [h1, one_mul])

/-! ### Tensor products -/

theorem vN_kron {X : Matrix A A ℂ} {Y : Matrix A' A' ℂ} (hX : X.PosSemidef) (hX1 : X.trace = 1)
    (hY : Y.PosSemidef) (hY1 : Y.trace = 1) : vN (X ⊗ₖ Y) = vN X + vN Y := by
  let a := Fintype.equivFin A
  let b := Fintype.equivFin A'
  have tr : ∀ {E : Type} [Fintype E] (Z : Matrix E E ℂ) {n : ℕ} (f : Fin n ≃ E),
      (Z.submatrix f f).trace = Z.trace := by
    intro E _ Z n f
    exact f.sum_comp fun i => Z i i
  rw [vN_eq ((a.prodCongr b).trans finProdFinEquiv), vN, vN,
    ← Bridge.matEntropy_kronMat (hX.submatrix _) (by rw [tr, hX1]) (hY.submatrix _)
      (by rw [tr, hY1])]
  congr 1 <;> (ext i j; simp [kronMat, Matrix.kroneckerMap_apply, finProdFinEquiv, Fin.divNat, Fin.modNat, a, b])

theorem hs_kron (M : Matrix A B ℂ) (N : Matrix A' B' ℂ) : hs (M ⊗ₖ N) = hs M * hs N := by
  have h : ∀ a a', ∑ b, ∑ b', ‖M a b‖ ^ 2 * ‖N a' b'‖ ^ 2 =
      (∑ b, ‖M a b‖ ^ 2) * ∑ b', ‖N a' b'‖ ^ 2 := fun a a' => (Finset.sum_mul_sum _ _ _ _).symm
  simp only [hs, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, norm_mul, mul_pow, h]
  exact (Finset.sum_mul_sum _ _ _ _).symm

theorem ent_kron (M : Matrix A B ℂ) (N : Matrix A' B' ℂ) :
    ent (M ⊗ₖ N) = hs N * ent M + hs M * ent N := by
  by_cases hM : hs M = 0
  · rw [hs_eq_zero hM]
    have : ((0 : Matrix A B ℂ) ⊗ₖ N) = 0 := by ext p q; simp
    rw [this, ent_of_hs_zero (M := (0 : Matrix (A × A') (B × B') ℂ)) (by simp [hs]),
      ent_of_hs_zero (M := (0 : Matrix A B ℂ)) (by simp [hs])]
    simp [hs]
  by_cases hN : hs N = 0
  · rw [hs_eq_zero hN]
    have : (M ⊗ₖ (0 : Matrix A' B' ℂ)) = 0 := by ext p q; simp
    rw [this, ent_of_hs_zero (M := (0 : Matrix (A × A') (B × B') ℂ)) (by simp [hs]),
      ent_of_hs_zero (M := (0 : Matrix A' B' ℂ)) (by simp [hs])]
    simp [hs]
  have hg : nrm (M ⊗ₖ N) * (nrm (M ⊗ₖ N))ᴴ = (nrm M * (nrm M)ᴴ) ⊗ₖ (nrm N * (nrm N)ᴴ) := by
    rw [nrm_gram, nrm_gram, nrm_gram, hs_kron, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      ← Complex.ofReal_mul]
    congr 2; field_simp
  have t1 : ∀ {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
      {T : Matrix E F ℂ}, hs T ≠ 0 → (nrm T * (nrm T)ᴴ).trace = 1 := fun h => by
    rw [trace_mul_conjTranspose, hs_nrm h]; simp
  rw [ent_def, hg, vN_kron (gram_psd _) (t1 hM) (gram_psd _) (t1 hN), hs_kron, ent_def, ent_def]
  ring

/-! ### Subadditivity -/

/-- Subadditivity of entropy, for a coefficient matrix with a composite second system. -/
theorem ent_subadd {B₁ B₂ : Type} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (M : Matrix A (B₁ × B₂) ℂ) :
    ent M ≤ ent (Matrix.of fun (x : A × B₂) (b : B₁) => M x.1 (b, x.2)) +
      ent (Matrix.of fun (x : A × B₁) (b : B₂) => M x.1 (x.2, b)) := by
  set M₁ : Matrix (A × B₂) B₁ ℂ := Matrix.of fun x b => M x.1 (b, x.2)
  set M₂ : Matrix (A × B₁) B₂ ℂ := Matrix.of fun x b => M x.1 (x.2, b)
  have h1 : hs M₁ = hs M := by
    simp only [hs, M₁, Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h2 : hs M₂ = hs M := by
    simp only [hs, M₂, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h0 : hs M = 0
  · rw [ent_of_hs_zero h0, ent_of_hs_zero (h1.trans h0), ent_of_hs_zero (h2.trans h0), add_zero]
  let b₁ := Fintype.equivFin B₁
  let b₂ := Fintype.equivFin B₂
  let e : B₁ × B₂ ≃ Fin (Fintype.card B₁ * Fintype.card B₂) :=
    (b₁.prodCongr b₂).trans finProdFinEquiv
  let G : Matrix (B₁ × B₂) (B₁ × B₂) ℂ := ((nrm M)ᴴ * nrm M)
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hG1 : G.trace = 1 := by rw [trace_conjTranspose_mul, hs_nrm h0]; simp
  let ω : DensityMatrix (Fintype.card B₁ * Fintype.card B₂) :=
    ⟨G.submatrix e.symm e.symm, hG.submatrix _, by
      rw [← hG1]; exact e.symm.sum_comp fun i => G i i⟩
  have hsub := QubitHolevoStability.vonNeumannEntropy_subadditive ω
  simp only [← Bridge.matEntropy_eq_vonNeumannEntropy] at hsub
  have hidx : ∀ (i : Fin (Fintype.card B₁)) (k : Fin (Fintype.card B₂)) (hlt), e.symm
      ⟨i.1 * Fintype.card B₂ + k.1, hlt⟩ = (b₁.symm i, b₂.symm k) := fun i k hlt => by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.apply_symm_apply,
      finProdFinEquiv_apply_val]
    ring
  have hn1 : nrm M₁ = Matrix.of fun (x : A × B₂) (b : B₁) => nrm M x.1 (b, x.2) := by
    ext x b; simp [nrm, h1, M₁]
  have hn2 : nrm M₂ = Matrix.of fun (x : A × B₁) (b : B₂) => nrm M x.1 (x.2, b) := by
    ext x b; simp [nrm, h2, M₂]
  have hA : matEntropy (QubitHolevoStability.marginalA ω).mat = vN ((nrm M₁)ᴴ * nrm M₁) := by
    rw [vN]; congr 1
    ext i j
    simp only [QubitHolevoStability.marginalA, partialTraceB, Matrix.of_apply, ω,
      Matrix.submatrix_apply, hidx, hn1, Matrix.mul_apply, Matrix.conjTranspose_apply, G,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact b₂.symm.sum_comp fun k => star (nrm M a (b₁.symm i, k)) * nrm M a (b₁.symm j, k)
  have hB : matEntropy (QubitHolevoStability.marginalB ω).mat = vN ((nrm M₂)ᴴ * nrm M₂) := by
    rw [vN]; congr 1
    ext i j
    simp only [QubitHolevoStability.marginalB, partialTraceA, Matrix.of_apply, ω,
      Matrix.submatrix_apply, hidx, hn2, Matrix.mul_apply, Matrix.conjTranspose_apply, G,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact b₁.symm.sum_comp fun k => star (nrm M a (k, b₂.symm i)) * nrm M a (k, b₂.symm j)
  have hω : matEntropy ω.mat = vN G := (vN_eq e G).symm
  rw [hA, hB, hω, ← vN_gram_comm, ← vN_gram_comm, ← vN_gram_comm] at hsub
  rw [ent_def, ent_def, ent_def, h1, h2, ← mul_add]
  exact mul_le_mul_of_nonneg_left hsub (hs_nonneg _)

/-- Entropy is at most the logarithm of the dimension. -/
theorem ent_le_log [Nonempty A] (M : Matrix A B ℂ) : ent M ≤ hs M * log2 (Fintype.card A) := by
  by_cases h0 : hs M = 0
  · rw [ent_of_hs_zero h0, h0, zero_mul]
  rw [ent_def]
  refine mul_le_mul_of_nonneg_left ?_ (hs_nonneg _)
  rw [vN]
  refine Bridge.matEntropy_le_log2_of_posSemidef_trace_one ((gram_psd _).submatrix _) ?_
    Fintype.card_pos
  have : (nrm M * (nrm M)ᴴ).trace = 1 := by rw [trace_mul_conjTranspose, hs_nrm h0]; simp
  rw [← this]
  exact (Fintype.equivFin A).symm.sum_comp fun i => (nrm M * (nrm M)ᴴ) i i

end InfoTheory.PaperProofs.QubitLocc
