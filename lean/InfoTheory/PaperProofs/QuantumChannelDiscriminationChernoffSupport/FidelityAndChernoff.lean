import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.MatrixOps

/-!
# Root Fidelity, Uhlmann's Theorem, Data Processing, Helstrom Error, and State Chernoff Divergence

Built on top of `MatrixOps`:
- `traceNorm_of_conjTranspose_mul_eq`, `traceNorm_diagonal`, `traceNorm_row`, unitary invariance.
- `rootFidelity` (`F(ρ, σ) = ‖√ρ √σ‖₁`) and the exact purification transfer identity
  `rootFidelity_eq_traceNorm_purification` (`A Aᴴ = ρ, B Bᴴ = σ → F(ρ, σ) = ‖Bᴴ A‖₁`).
- Uhlmann's theorem (`uhlmann_le`, `uhlmann_exists`) and data processing of root fidelity under
  partial trace and arbitrary CPTP channels (`rootFidelity_data_processing_channel`).
- Helstrom minimum error probability (`helstromError`), POVM variational form, Fuchs–van de Graaf
  inequalities (`fuchs_van_de_graaf`), and pure-mixed error sandwich (`pure_mixed_helstrom_sandwich`).
- State quantum Chernoff divergence (`stateChernoffQ`, `stateChernoff`) with `Q_{1/2} ≤ F`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

/-! ### 0. Reusable Spectral / Diagonal Helpers -/

lemma diagonal_real_posSemidef {d : ℕ} (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (Matrix.diagonal (fun i => (f i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  · simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.star_apply]
    have hsum : ∑ i : Fin d, star (x i) * ∑ j : Fin d, (if i = j then (f i : ℂ) else 0) * x j =
        ∑ i : Fin d, ((f i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Complex.ofReal_mul]
        have hx : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        calc star (x i) * ((f i : ℂ) * x i) = (f i : ℂ) * (star (x i) * x i) := by ring
          _ = (f i : ℂ) * ((‖x i‖ ^ 2 : ℝ) : ℂ) := by rw [hx]
      · intro j _ hji; simp [hji.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hsum, ← Complex.ofReal_sum]
    exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (sq_nonneg _))

lemma unitary_conj_mul {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  calc (U * A * Uᴴ) * (U * B * Uᴴ)
      = U * A * (Uᴴ * U) * B * Uᴴ := by simp [Matrix.mul_assoc]
    _ = U * (A * B) * Uᴴ := by rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]

lemma unitary_conj_trace {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (U * A * Uᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma hermitian_eigenvector_unitary_left {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have := hA.eigenvectorUnitary.2
  rw [Matrix.mem_unitaryGroup_iff'] at this
  exact this

lemma hermitian_eigenvector_unitary_right {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
  have := hA.eigenvectorUnitary.2
  rw [Matrix.mem_unitaryGroup_iff] at this
  exact this

lemma hermitian_spectral_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
    hA.spectral_theorem

lemma hermitian_eigenvec_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (i : Fin d) :
    let u : Fin d → ℂ := fun k => (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) k i
    A.mulVec u = (hA.eigenvalues i : ℂ) • u ∧ vecNormSq u = 1 := by
  have hUL := hermitian_eigenvector_unitary_left hA
  constructor
  · have hmul : A * (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) =
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
      conv_lhs => arg 1; rw [hermitian_spectral_eq hA]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hUL, Matrix.mul_one]
    funext k
    have hki := congr_fun (congr_fun hmul k) i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hki
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hki, mul_comm]
  · have hii := congr_fun (congr_fun hUL i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hii
    have h1 : vecInner (fun k => (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) k i)
        (fun k => (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) k i) = 1 := hii
    rw [vecInner_self] at h1
    exact_mod_cast h1

lemma cfc_sqrt_spectral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A =
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ))
  have hD_psd : D.PosSemidef := diagonal_real_posSemidef _ (fun i => Real.sqrt_nonneg _)
  have hS_psd : (U * D * Uᴴ).PosSemidef := hD_psd.mul_mul_conjTranspose_same U
  refine (CFC.sqrt_eq_iff A (U * D * Uᴴ) hA.nonneg hS_psd.nonneg).mpr ?_
  rw [unitary_conj_mul (hermitian_eigenvector_unitary_left hA.isHermitian),
    Matrix.diagonal_mul_diagonal]
  conv_rhs => rw [hermitian_spectral_eq hA.isHermitian]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply, ↓reduceIte, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  · simp [Matrix.diagonal_apply, hij]

/-! ### 1. Additional Trace-Norm Identities -/

lemma traceNorm_of_conjTranspose_mul_eq {m₁ m₂ n : ℕ}
    {A : Matrix (Fin m₁) (Fin n) ℂ} {B : Matrix (Fin m₂) (Fin n) ℂ}
    (h : Aᴴ * A = Bᴴ * B) : traceNorm A = traceNorm B := by
  unfold traceNorm
  rw [h]

lemma traceNorm_isometry_mul {m k n : ℕ} {V : Matrix (Fin m) (Fin k) ℂ}
    (hV : Vᴴ * V = 1) (M : Matrix (Fin k) (Fin n) ℂ) :
    traceNorm (V * M) = traceNorm M := by
  apply traceNorm_of_conjTranspose_mul_eq
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

lemma traceNorm_mul_coisometry {m k n : ℕ} (M : Matrix (Fin m) (Fin k) ℂ)
    {W : Matrix (Fin k) (Fin n) ℂ} (hW : W * Wᴴ = 1) :
    traceNorm (M * W) = traceNorm M := by
  rw [← traceNorm_conjTranspose (M * W), Matrix.conjTranspose_mul,
    traceNorm_isometry_mul (by simpa using hW), traceNorm_conjTranspose]

lemma traceNorm_diagonal {n : ℕ} (d : Fin n → ℂ) :
    traceNorm (Matrix.diagonal d) = ∑ i : Fin n, ‖d i‖ := by
  have h1 : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
      Matrix.diagonal (fun i => ((‖d i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have h2 : Matrix.diagonal (fun i => ((‖d i‖ ^ 2 : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (‖d i‖ : ℂ)) * Matrix.diagonal (fun i => (‖d i‖ : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; push_cast; ring
  have hD_psd : (Matrix.diagonal (fun i : Fin n => (‖d i‖ : ℂ))).PosSemidef :=
    diagonal_real_posSemidef (fun i => ‖d i‖) (fun i => norm_nonneg _)
  unfold traceNorm
  rw [h1]
  have hnn : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ Matrix.diagonal (fun i => ((‖d i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← h1]; exact (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hsqrt : CFC.sqrt (Matrix.diagonal (fun i => ((‖d i‖ ^ 2 : ℝ) : ℂ))) =
      Matrix.diagonal (fun i => (‖d i‖ : ℂ)) :=
    (CFC.sqrt_eq_iff _ _ hnn hD_psd.nonneg).mpr h2.symm
  rw [hsqrt, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => by simp

lemma traceNorm_row {n : ℕ} (M : Matrix (Fin 1) (Fin n) ℂ) :
    traceNorm M = Real.sqrt (∑ j : Fin n, ‖M 0 j‖ ^ 2) := by
  rw [← traceNorm_conjTranspose]
  have hnonneg : 0 ≤ ∑ j : Fin n, ‖M 0 j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set c : ℝ := Real.sqrt (∑ j : Fin n, ‖M 0 j‖ ^ 2)
  have h1 : (Mᴴ)ᴴ * Mᴴ = Matrix.diagonal (fun _ : Fin 1 => ((c ^ 2 : ℝ) : ℂ)) := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, ↓reduceIte, c, Real.sq_sqrt hnonneg, Complex.ofReal_sum,
      Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rfl
  have h2 : (Mᴴ)ᴴ * Mᴴ =
      Matrix.diagonal (fun _ : Fin 1 => (c : ℂ)) * Matrix.diagonal (fun _ : Fin 1 => (c : ℂ)) := by
    rw [h1, Matrix.diagonal_mul_diagonal]
    congr 1; funext _; push_cast; ring
  have hD_psd : (Matrix.diagonal (fun _ : Fin 1 => (c : ℂ))).PosSemidef :=
    diagonal_real_posSemidef _ (fun _ => Real.sqrt_nonneg _)
  unfold traceNorm
  have hsqrt : CFC.sqrt ((Mᴴ)ᴴ * Mᴴ) = Matrix.diagonal (fun _ : Fin 1 => (c : ℂ)) :=
    (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self Mᴴ).nonneg hD_psd.nonneg).mpr h2.symm
  rw [hsqrt, Matrix.trace_diagonal]
  simp [c]

lemma traceNorm_hermitian_eq_sum_abs_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    traceNorm A = ∑ i : Fin d, |hA.eigenvalues i| := by
  have hUL := hermitian_eigenvector_unitary_left hA
  conv_lhs => rw [hermitian_spectral_eq hA]
  rw [traceNorm_mul_coisometry _ (by simpa using hUL),
    traceNorm_isometry_mul hUL, traceNorm_diagonal]
  refine Finset.sum_congr rfl fun i _ => by simp [Complex.norm_real]

lemma traceDistance_eq_half_traceNorm {d : ℕ} (ρ σ : DensityMatrix d) :
    traceDistance ρ σ = (1 / 2 : ℝ) * traceNorm (ρ.mat - σ.mat) := by
  have hH : (ρ.mat - σ.mat).IsHermitian :=
    ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  unfold traceDistance
  rw [dif_pos hH, traceNorm_hermitian_eq_sum_abs_eigenvalues hH]

/-! ### 2. Root Fidelity, Uhlmann's Theorem, and Data Processing -/

/-- Root fidelity `F(ρ, σ) = ‖√ρ √σ‖₁ ∈ [0, 1]`. -/
noncomputable def rootFidelity {d : ℕ} (ρ σ : DensityMatrix d) : ℝ :=
  traceNorm (CFC.sqrt ρ.mat * CFC.sqrt σ.mat)

lemma rootFidelity_nonneg {d : ℕ} (ρ σ : DensityMatrix d) : 0 ≤ rootFidelity ρ σ :=
  traceNorm_nonneg _

lemma rootFidelity_symm {d : ℕ} (ρ σ : DensityMatrix d) :
    rootFidelity ρ σ = rootFidelity σ ρ := by
  unfold rootFidelity
  rw [← traceNorm_conjTranspose, Matrix.conjTranspose_mul]
  have hρ : (CFC.sqrt ρ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian
  have hσ : (CFC.sqrt σ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.mat)).isHermitian
  rw [hρ.eq, hσ.eq]

lemma rootFidelity_self {d : ℕ} (ρ : DensityMatrix d) : rootFidelity ρ ρ = 1 := by
  unfold rootFidelity
  rw [CFC.sqrt_mul_sqrt_self ρ.mat ρ.posSemidef.nonneg, traceNorm_posSemidef ρ.posSemidef,
    ρ.trace_one, Complex.one_re]

/-- **Purification Transfer Identity for Root Fidelity:**
    For any `A, B : Matrix (Fin d) (Fin dE) ℂ` with `A Aᴴ = ρ` and `B Bᴴ = σ`,
    `rootFidelity ρ σ = ‖Bᴴ A‖₁`. -/
theorem rootFidelity_eq_traceNorm_purification {d dE : ℕ} (ρ σ : DensityMatrix d)
    (A B : Matrix (Fin d) (Fin dE) ℂ) (hA : A * Aᴴ = ρ.mat) (hB : B * Bᴴ = σ.mat) :
    rootFidelity ρ σ = traceNorm (Bᴴ * A) := by
  have hρ_sq : CFC.sqrt ρ.mat * CFC.sqrt ρ.mat = ρ.mat :=
    CFC.sqrt_mul_sqrt_self ρ.mat ρ.posSemidef.nonneg
  have hσ_sq : CFC.sqrt σ.mat * CFC.sqrt σ.mat = σ.mat :=
    CFC.sqrt_mul_sqrt_self σ.mat σ.posSemidef.nonneg
  have hρ_herm : (CFC.sqrt ρ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian
  have hσ_herm : (CFC.sqrt σ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.mat)).isHermitian
  have h1 : traceNorm (Bᴴ * A) = traceNorm (CFC.sqrt σ.mat * A) := by
    apply traceNorm_of_conjTranspose_mul_eq
    calc (Bᴴ * A)ᴴ * (Bᴴ * A) = Aᴴ * (B * Bᴴ) * A := by simp [Matrix.mul_assoc]
      _ = Aᴴ * σ.mat * A := by rw [hB]
      _ = Aᴴ * (CFC.sqrt σ.mat * CFC.sqrt σ.mat) * A := by rw [hσ_sq]
      _ = (CFC.sqrt σ.mat * A)ᴴ * (CFC.sqrt σ.mat * A) := by
          simp [Matrix.conjTranspose_mul, hσ_herm.eq, Matrix.mul_assoc]
  have h2 : traceNorm (Aᴴ * CFC.sqrt σ.mat) = traceNorm (CFC.sqrt ρ.mat * CFC.sqrt σ.mat) := by
    apply traceNorm_of_conjTranspose_mul_eq
    calc (Aᴴ * CFC.sqrt σ.mat)ᴴ * (Aᴴ * CFC.sqrt σ.mat)
        = CFC.sqrt σ.mat * (A * Aᴴ) * CFC.sqrt σ.mat := by
          simp [Matrix.conjTranspose_mul, hσ_herm.eq, Matrix.mul_assoc]
      _ = CFC.sqrt σ.mat * ρ.mat * CFC.sqrt σ.mat := by rw [hA]
      _ = CFC.sqrt σ.mat * (CFC.sqrt ρ.mat * CFC.sqrt ρ.mat) * CFC.sqrt σ.mat := by rw [hρ_sq]
      _ = (CFC.sqrt ρ.mat * CFC.sqrt σ.mat)ᴴ * (CFC.sqrt ρ.mat * CFC.sqrt σ.mat) := by
          simp [Matrix.conjTranspose_mul, hρ_herm.eq, hσ_herm.eq, Matrix.mul_assoc]
  rw [h1, ← traceNorm_conjTranspose (CFC.sqrt σ.mat * A), Matrix.conjTranspose_mul, hσ_herm.eq, h2]
  rfl

/-- **Uhlmann's Upper Bound:** Any purifications `|u⟩, |v⟩ ∈ ℂ^{dR} ⊗ ℂ^d` of `ρ, σ` satisfy
    `|⟨u | v⟩| ≤ F(ρ, σ)`. -/
theorem uhlmann_le {d dR : ℕ} (ρ σ : DensityMatrix d) (u v : Fin (dR * d) → ℂ)
    (hu : partialTraceA (vecOuter u u) = ρ.mat)
    (hv : partialTraceA (vecOuter v v) = σ.mat) :
    ‖vecInner u v‖ ≤ rootFidelity ρ σ := by
  have hA : vecToMat u * (vecToMat u)ᴴ = ρ.mat := by rw [← partialTraceA_vecOuter, hu]
  have hB : vecToMat v * (vecToMat v)ᴴ = σ.mat := by rw [← partialTraceA_vecOuter, hv]
  rw [rootFidelity_eq_traceNorm_purification ρ σ (vecToMat u) (vecToMat v) hA hB]
  have hinner : star (vecInner u v) = ((vecToMat v)ᴴ * vecToMat u).trace := by
    rw [vecInner_conj_symm]
    calc vecInner v u = vecInner (matToVec (vecToMat v)) (matToVec (vecToMat u)) := by
            rw [matToVec_vecToMat, matToVec_vecToMat]
      _ = (vecToMat u * (vecToMat v)ᴴ).trace := vecInner_matToVec _ _
      _ = ((vecToMat v)ᴴ * vecToMat u).trace := Matrix.trace_mul_comm _ _
  rw [← norm_star, hinner]
  exact abs_trace_le_traceNorm _

/-- **Uhlmann's Attainment:** There exist unit vectors `|u⟩, |v⟩ ∈ ℂ^{2d} ⊗ ℂ^d` purifying `ρ, σ`
    with `⟨u | v⟩ = F(ρ, σ)`. -/
theorem uhlmann_exists {d : ℕ} (ρ σ : DensityMatrix d) :
    ∃ (u v : Fin ((2 * d) * d) → ℂ),
      partialTraceA (vecOuter u u) = ρ.mat ∧
      partialTraceA (vecOuter v v) = σ.mat ∧
      vecNormSq u = 1 ∧ vecNormSq v = 1 ∧
      vecInner u v = (rootFidelity ρ σ : ℂ) := by
  obtain ⟨U, hU, htr⟩ := exists_opNorm_le_one_trace_eq_traceNorm (CFC.sqrt σ.mat * CFC.sqrt ρ.mat)
  have hρ_sq : CFC.sqrt ρ.mat * CFC.sqrt ρ.mat = ρ.mat :=
    CFC.sqrt_mul_sqrt_self ρ.mat ρ.posSemidef.nonneg
  have hσ_sq : CFC.sqrt σ.mat * CFC.sqrt σ.mat = σ.mat :=
    CFC.sqrt_mul_sqrt_self σ.mat σ.posSemidef.nonneg
  have hρ_herm : (CFC.sqrt ρ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian
  have hσ_herm : (CFC.sqrt σ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.mat)).isHermitian
  let B0 : Matrix (Fin d) (Fin d) ℂ := CFC.sqrt σ.mat * Uᴴ
  have hIUU : (1 - Uᴴ * U).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · simp [Matrix.IsHermitian]
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have h1 : star x ⬝ᵥ x = (vecNormSq x : ℂ) := by simpa [dotProduct, vecInner] using vecInner_self x
      have h2 : star x ⬝ᵥ (Uᴴ * U).mulVec x = (vecNormSq (U.mulVec x) : ℂ) := by
        rw [← Matrix.mulVec_mulVec]
        change vecInner x (Uᴴ.mulVec (U.mulVec x)) = _
        rw [vecInner_mulVec, Matrix.conjTranspose_conjTranspose, vecInner_self]
      rw [h1, h2, ← Complex.ofReal_sub, Complex.zero_le_real]
      have hle := vecNormSq_mulVec_le_opNorm U x
      have hU2 : opNorm U ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (opNorm_nonneg U) hU 2
        simpa using this
      nlinarith [vecNormSq_nonneg x]
  let Δ : Matrix (Fin d) (Fin d) ℂ := σ.mat - B0 * B0ᴴ
  have hΔ_psd : Δ.PosSemidef := by
    have hΔ_eq : Δ = CFC.sqrt σ.mat * (1 - Uᴴ * U) * (CFC.sqrt σ.mat)ᴴ := by
      simp only [Δ, B0, hσ_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hσ_sq]
    rw [hΔ_eq]
    exact hIUU.mul_mul_conjTranspose_same (CFC.sqrt σ.mat)
  have hΔ_sq : CFC.sqrt Δ * CFC.sqrt Δ = Δ := CFC.sqrt_mul_sqrt_self Δ hΔ_psd.nonneg
  have hΔ_herm : (CFC.sqrt Δ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Δ)).isHermitian
  let A : Matrix (Fin d) (Fin (2 * d)) ℂ := Matrix.of fun a r =>
    if h : r.1 < d then CFC.sqrt ρ.mat a ⟨r.1, h⟩ else 0
  let B : Matrix (Fin d) (Fin (2 * d)) ℂ := Matrix.of fun a r =>
    if h : r.1 < d then B0 a ⟨r.1, h⟩ else CFC.sqrt Δ a ⟨r.1 - d, by omega⟩
  have hsum2d : ∀ f : Fin (2 * d) → ℂ,
      ∑ r : Fin (2 * d), f r =
      (∑ j : Fin d, f ⟨j.1, by omega⟩) + (∑ j : Fin d, f ⟨d + j.1, by omega⟩) := by
    intro f
    let e : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
      { toFun := Sum.elim (fun j => ⟨j.1, by omega⟩) (fun j => ⟨d + j.1, by omega⟩)
        invFun := fun r => if h : r.1 < d then Sum.inl ⟨r.1, h⟩ else Sum.inr ⟨r.1 - d, by omega⟩
        left_inv := fun x => by cases x with
          | inl j => simp [j.2]
          | inr j => simp [Nat.not_lt.mpr (Nat.le_add_right d j.1)]
        right_inv := fun r => by
          by_cases h : r.1 < d
          · simp [h]
          · simp [h]; apply Fin.ext; dsimp; omega }
    rw [← e.sum_comp, Fintype.sum_sum_type]
    rfl
  have hAA : A * Aᴴ = ρ.mat := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply]
    rw [hsum2d]
    have hleft : ∑ j : Fin d, (if h : j.1 < d then CFC.sqrt ρ.mat a ⟨j.1, h⟩ else 0) *
        star (if h : j.1 < d then CFC.sqrt ρ.mat b ⟨j.1, h⟩ else 0) =
        (CFC.sqrt ρ.mat * (CFC.sqrt ρ.mat)ᴴ) a b := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    have hright : ∑ j : Fin d, (if h : d + j.1 < d then CFC.sqrt ρ.mat a ⟨d + j.1, h⟩ else 0) *
        star (if h : d + j.1 < d then CFC.sqrt ρ.mat b ⟨d + j.1, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [Nat.not_lt.mpr (Nat.le_add_right d j.1)]
    rw [hleft, hright, add_zero, hρ_herm.eq, hρ_sq]
  have hBB : B * Bᴴ = σ.mat := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply]
    rw [hsum2d]
    have hleft : ∑ j : Fin d,
        (if h : j.1 < d then B0 a ⟨j.1, h⟩ else CFC.sqrt Δ a ⟨j.1 - d, by omega⟩) *
        star (if h : j.1 < d then B0 b ⟨j.1, h⟩ else CFC.sqrt Δ b ⟨j.1 - d, by omega⟩) =
        (B0 * B0ᴴ) a b := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    have hright : ∑ j : Fin d,
        (if h : d + j.1 < d then B0 a ⟨d + j.1, h⟩ else CFC.sqrt Δ a ⟨(d + j.1) - d, by omega⟩) *
        star (if h : d + j.1 < d then B0 b ⟨d + j.1, h⟩ else CFC.sqrt Δ b ⟨(d + j.1) - d, by omega⟩) =
        (CFC.sqrt Δ * (CFC.sqrt Δ)ᴴ) a b := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => by
        simp [Nat.not_lt.mpr (Nat.le_add_right d j.1)]
    rw [hleft, hright, hΔ_herm.eq, hΔ_sq]
    simp [Δ]
  have hBA : B * Aᴴ = B0 * CFC.sqrt ρ.mat := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, B, Matrix.of_apply]
    rw [hsum2d]
    have hleft : ∑ j : Fin d,
        (if h : j.1 < d then B0 a ⟨j.1, h⟩ else CFC.sqrt Δ a ⟨j.1 - d, by omega⟩) *
        star (if h : j.1 < d then CFC.sqrt ρ.mat b ⟨j.1, h⟩ else 0) =
        (B0 * (CFC.sqrt ρ.mat)ᴴ) a b := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    have hright : ∑ j : Fin d,
        (if h : d + j.1 < d then B0 a ⟨d + j.1, h⟩ else CFC.sqrt Δ a ⟨(d + j.1) - d, by omega⟩) *
        star (if h : d + j.1 < d then CFC.sqrt ρ.mat b ⟨d + j.1, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [Nat.not_lt.mpr (Nat.le_add_right d j.1)]
    rw [hleft, hright, add_zero, hρ_herm.eq, Matrix.mul_apply]
  refine ⟨matToVec A, matToVec B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partialTraceA_vecOuter_matToVec, hAA]
  · rw [partialTraceA_vecOuter_matToVec, hBB]
  · have h1 := vecNormSq_matToVec A
    rw [hAA, ρ.trace_one] at h1
    exact_mod_cast h1
  · have h1 := vecNormSq_matToVec B
    rw [hBB, σ.trace_one] at h1
    exact_mod_cast h1
  · rw [vecInner_matToVec, hBA]
    have htr' : (B0 * CFC.sqrt ρ.mat).trace = star ((U * (CFC.sqrt σ.mat * CFC.sqrt ρ.mat)).trace) := by
      have h1 : (U * (CFC.sqrt σ.mat * CFC.sqrt ρ.mat))ᴴ = CFC.sqrt ρ.mat * CFC.sqrt σ.mat * Uᴴ := by
        simp [Matrix.conjTranspose_mul, hρ_herm.eq, hσ_herm.eq, Matrix.mul_assoc]
      rw [← Matrix.trace_conjTranspose, h1, Matrix.trace_mul_comm]
      simp [B0, Matrix.mul_assoc]
    rw [htr', htr, Complex.star_def, Complex.conj_ofReal]
    have hsym : traceNorm (CFC.sqrt σ.mat * CFC.sqrt ρ.mat) = rootFidelity ρ σ := by
      rw [rootFidelity_symm]; rfl
    rw [hsym]

lemma rootFidelity_le_one {d : ℕ} (ρ σ : DensityMatrix d) : rootFidelity ρ σ ≤ 1 := by
  obtain ⟨u, v, _, _, hu, hv, huv⟩ := uhlmann_exists ρ σ
  have hcs := vecInner_cauchy_schwarz u v
  rw [hu, hv, mul_one, huv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rootFidelity_nonneg ρ σ)] at hcs
  nlinarith [rootFidelity_nonneg ρ σ]

lemma rootFidelity_pure_mixed {d : ℕ} (v : Fin d → ℂ) (hv : vecNormSq v = 1) (ρ : DensityMatrix d) :
    rootFidelity (pureState v hv) ρ = Real.sqrt (vecInner v (ρ.mat.mulVec v)).re := by
  have hρ_sq : CFC.sqrt ρ.mat * CFC.sqrt ρ.mat = ρ.mat :=
    CFC.sqrt_mul_sqrt_self ρ.mat ρ.posSemidef.nonneg
  have hρ_herm : (CFC.sqrt ρ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst hd0; simp [vecNormSq] at hv
  let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a j => if j.1 = 0 then v a else 0
  have hA : A * Aᴴ = (pureState v hv).mat := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply, pureState]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hB : CFC.sqrt ρ.mat * (CFC.sqrt ρ.mat)ᴴ = ρ.mat := by rw [hρ_herm.eq, hρ_sq]
  rw [rootFidelity_eq_traceNorm_purification (pureState v hv) ρ A (CFC.sqrt ρ.mat) hA hB]
  have hρv_le : (0 : ℂ) ≤ star v ⬝ᵥ ρ.mat.mulVec v :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 v
  have hρv_nonneg : 0 ≤ (vecInner v (ρ.mat.mulVec v)).re := (Complex.le_def.mp hρv_le).1
  have hρv_im : (vecInner v (ρ.mat.mulVec v)).im = 0 := (Complex.le_def.mp hρv_le).2.symm
  have hρv_eq : vecInner v (ρ.mat.mulVec v) = ((vecInner v (ρ.mat.mulVec v)).re : ℂ) :=
    Complex.ext rfl hρv_im
  let c : ℝ := Real.sqrt (vecInner v (ρ.mat.mulVec v)).re
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun j : Fin d => if j.1 = 0 then (c : ℂ) else 0)
  have hprod : ((CFC.sqrt ρ.mat)ᴴ * A)ᴴ * ((CFC.sqrt ρ.mat)ᴴ * A) = Dᴴ * D := by
    have hL : ((CFC.sqrt ρ.mat)ᴴ * A)ᴴ * ((CFC.sqrt ρ.mat)ᴴ * A) = Aᴴ * ρ.mat * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ_herm.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt ρ.mat), hρ_sq, Matrix.mul_assoc]
    rw [hL, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, D, Matrix.of_apply,
      Matrix.diagonal_apply, Pi.star_apply]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst hij
      simp only [hi, ↓reduceIte]
      have hLHS : ∑ k : Fin d, (∑ l : Fin d, star (v l) * ρ.mat l k) * v k =
          vecInner v (ρ.mat.mulVec v) := by
        simp only [vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hLHS, hρv_eq, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hρv_nonneg]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hne]
    · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp [hi, hj, hne]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hj, hij]
  rw [traceNorm_of_conjTranspose_mul_eq hprod, traceNorm_diagonal]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp [c, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj0]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma rootFidelity_pure_pure {d : ℕ} (u v : Fin d → ℂ)
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    rootFidelity (pureState u hu) (pureState v hv) = ‖vecInner u v‖ := by
  rw [rootFidelity_pure_mixed u hu (pureState v hv)]
  have h1 : vecInner u ((pureState v hv).mat.mulVec u) = ((‖vecInner u v‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : vecInner u ((pureState v hv).mat.mulVec u) = vecInner u v * star (vecInner u v) := by
      simp only [vecInner, pureState, Matrix.mulVec, dotProduct, Matrix.of_apply,
        star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h1, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

/-- **Data Processing of Root Fidelity under Partial Trace (`partialTraceA`):** -/
theorem rootFidelity_data_processing_partialTraceA {dR dA : ℕ}
    (ρ σ : DensityMatrix (dR * dA)) :
    rootFidelity ρ σ ≤
      rootFidelity
        ⟨partialTraceA ρ.mat, partialTraceA_posSemidef ρ.posSemidef,
          by rw [partialTraceA_trace, ρ.trace_one]⟩
        ⟨partialTraceA σ.mat, partialTraceA_posSemidef σ.posSemidef,
          by rw [partialTraceA_trace, σ.trace_one]⟩ := by
  obtain ⟨u, v, hu, hv, _, _, huv⟩ := uhlmann_exists ρ σ
  let e : Fin (((2 * (dR * dA)) * dR) * dA) ≃ Fin ((2 * (dR * dA)) * (dR * dA)) :=
    finCongr (by ring)
  let u' : Fin (((2 * (dR * dA)) * dR) * dA) → ℂ := u ∘ e
  let v' : Fin (((2 * (dR * dA)) * dR) * dA) → ℂ := v ∘ e
  have htr_eq : ∀ (w : Fin ((2 * (dR * dA)) * (dR * dA)) → ℂ),
      partialTraceA (vecOuter (w ∘ e) (w ∘ e)) = partialTraceA (partialTraceA (vecOuter w w)) := by
    intro w; ext a₁ a₂
    simp only [partialTraceA, vecOuter, Matrix.of_apply, Function.comp_apply, e, finCongr_apply]
    rw [sum_fin_mul_pair, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · congr 1; apply Fin.ext; dsimp; ring
    · congr 1; congr 1; apply Fin.ext; dsimp; ring
  have hinner : vecInner u' v' = vecInner u v := by
    simpa [vecInner, u', v', Function.comp_apply] using e.sum_comp (fun i => star (u i) * v i)
  have hle := uhlmann_le
    ⟨partialTraceA ρ.mat, partialTraceA_posSemidef ρ.posSemidef,
      by rw [partialTraceA_trace, ρ.trace_one]⟩
    ⟨partialTraceA σ.mat, partialTraceA_posSemidef σ.posSemidef,
      by rw [partialTraceA_trace, σ.trace_one]⟩
    u' v' (by rw [htr_eq u, hu]) (by rw [htr_eq v, hv])
  rw [hinner, huv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rootFidelity_nonneg ρ σ)] at hle
  exact hle

/-- **Data Processing of Root Fidelity under Arbitrary CPTP Channels:** -/
theorem rootFidelity_data_processing_channel {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (ρ σ : DensityMatrix d₁) :
    rootFidelity ρ σ ≤ rootFidelity (applyDensity N ρ) (applyDensity N σ) := by
  obtain ⟨u, v, hu, hv, _, _, huv⟩ := uhlmann_exists ρ σ
  let dR := 2 * d₁
  let A : Matrix (Fin d₁) (Fin dR) ℂ := vecToMat u
  let B : Matrix (Fin d₁) (Fin dR) ℂ := vecToMat v
  have hAA : A * Aᴴ = ρ.mat := by rw [← partialTraceA_vecOuter, hu]
  have hBB : B * Bᴴ = σ.mat := by rw [← partialTraceA_vecOuter, hv]
  let mkOut (X : Matrix (Fin d₁) (Fin dR) ℂ) : Matrix (Fin d₂) (Fin (dR * N.numKraus)) ℂ :=
    Matrix.of fun b idx =>
      have hK : 0 < N.numKraus :=
        Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at idx; exact Nat.not_lt_zero _ idx.2)
      let r : Fin dR := ⟨idx.1 / N.numKraus, Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩
      let k : Fin N.numKraus := ⟨idx.1 % N.numKraus, Nat.mod_lt _ hK⟩
      (N.kraus k * X) b r
  have hmk_entry : ∀ (X : Matrix (Fin d₁) (Fin dR) ℂ) (b : Fin d₂) (r : Fin dR) (k : Fin N.numKraus)
      (hlt : r.1 * N.numKraus + k.1 < dR * N.numKraus),
      mkOut X b ⟨r.1 * N.numKraus + k.1, hlt⟩ = (N.kraus k * X) b r := by
    intro X b r k hlt
    have hK : 0 < N.numKraus := lt_of_le_of_lt (Nat.zero_le _) k.2
    simp only [mkOut, Matrix.of_apply]
    have hr : (⟨(r.1 * N.numKraus + k.1) / N.numKraus,
        Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin dR) = r := by
      ext; simp [Nat.mul_add_div hK, Nat.div_eq_of_lt k.2, mul_comm]
    have hk : (⟨(r.1 * N.numKraus + k.1) % N.numKraus, Nat.mod_lt _ hK⟩ : Fin N.numKraus) = k := by
      ext; simp [Nat.mod_eq_of_lt k.2, mul_comm]
    rw [hr, hk]
  have hmk_mul : ∀ (X Y : Matrix (Fin d₁) (Fin dR) ℂ),
      mkOut X * (mkOut Y)ᴴ = N.applyMat (X * Yᴴ) := by
    intro X Y; ext b₁ b₂
    simp only [QuantumChannel.applyMat, Matrix.sum_apply]
    rw [Matrix.mul_apply, sum_fin_mul_pair, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∑ r : Fin dR, mkOut X b₁ ⟨r.1 * N.numKraus + k.1, by
        calc r.1 * N.numKraus + k.1 < r.1 * N.numKraus + N.numKraus := Nat.add_lt_add_left k.2 _
          _ = (r.1 + 1) * N.numKraus := by ring
          _ ≤ dR * N.numKraus := Nat.mul_le_mul_right N.numKraus r.2⟩ *
        (mkOut Y)ᴴ ⟨r.1 * N.numKraus + k.1, by
        calc r.1 * N.numKraus + k.1 < r.1 * N.numKraus + N.numKraus := Nat.add_lt_add_left k.2 _
          _ = (r.1 + 1) * N.numKraus := by ring
          _ ≤ dR * N.numKraus := Nat.mul_le_mul_right N.numKraus r.2⟩ b₂ =
        ((N.kraus k * X) * (N.kraus k * Y)ᴴ) b₁ b₂ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => by rw [hmk_entry, hmk_entry, Matrix.mul_apply, Matrix.mul_apply]
    rw [h1, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have htr : (mkOut B * (mkOut A)ᴴ).trace = (B * Aᴴ).trace := by
    rw [hmk_mul, applyMat_trace]
  have hle := uhlmann_le (applyDensity N ρ) (applyDensity N σ)
    (matToVec (mkOut A)) (matToVec (mkOut B))
    (by rw [partialTraceA_vecOuter_matToVec, hmk_mul, hAA]; rfl)
    (by rw [partialTraceA_vecOuter_matToVec, hmk_mul, hBB]; rfl)
  rw [vecInner_matToVec, htr] at hle
  have hBA : (B * Aᴴ).trace = vecInner u v := by
    calc (B * Aᴴ).trace = vecInner (matToVec A) (matToVec B) := (vecInner_matToVec A B).symm
      _ = vecInner u v := by rw [matToVec_vecToMat, matToVec_vecToMat]
  rw [hBA, huv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rootFidelity_nonneg ρ σ)] at hle
  exact hle

/-! ### 3. Helstrom Error, Fuchs–van de Graaf, and Pure-Mixed Sandwich -/

/-- Helstrom minimum equal-prior error probability `P_e(ρ, σ) = ½ (1 - D(ρ, σ))`. -/
noncomputable def helstromError {d : ℕ} (ρ σ : DensityMatrix d) : ℝ :=
  (1 / 2 : ℝ) * (1 - traceDistance ρ σ)

lemma helstromError_nonneg {d : ℕ} (ρ σ : DensityMatrix d) : 0 ≤ helstromError ρ σ := by
  unfold helstromError; linarith [traceDistance_le_one ρ σ]

lemma helstromError_le_half {d : ℕ} (ρ σ : DensityMatrix d) : helstromError ρ σ ≤ 1 / 2 := by
  unfold helstromError; linarith [traceDistance_nonneg ρ σ]

private lemma helstromError_le_povm_aux {d : ℕ} (ρ σ : DensityMatrix d)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) (h1M : (1 - M).PosSemidef) :
    helstromError ρ σ ≤ (1 / 2 : ℝ) * (((1 - M) * ρ.mat).trace.re + (M * σ.mat).trace.re) := by
  let W : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ) • M - 1
  have hW_herm : W.IsHermitian := by
    have h1 : ((2 : ℂ) • M).IsHermitian := by
      ext i j; simp [Matrix.conjTranspose_apply, hM.isHermitian.apply]
    exact h1.sub Matrix.isHermitian_one
  have hW_op : opNorm W ≤ 1 := by
    rw [opNorm_le_iff zero_le_one]
    intro v
    have heig : ∀ i : Fin d, |hW_herm.eigenvalues i| ≤ 1 := by
      intro i
      obtain ⟨hWu, hu_norm⟩ := hermitian_eigenvec_mulVec hW_herm i
      let u : Fin d → ℂ := fun k => (hW_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) k i
      have hinnerW : (vecInner u (W.mulVec u)).re = hW_herm.eigenvalues i := by
        rw [hWu, vecInner_smul_right, vecInner_self, hu_norm]; simp
      have h1 : 0 ≤ (vecInner u ((1 + W).mulVec u)).re := by
        have h1W : (1 + W).PosSemidef := by
          have : (1 + W : Matrix (Fin d) (Fin d) ℂ) = (2 : ℂ) • M := by simp [W]
          rw [this]; exact hM.smul (Complex.zero_le_real.mpr (by norm_num))
        exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h1W).2 u)).1
      have h2 : 0 ≤ (vecInner u ((1 - W).mulVec u)).re := by
        have h1W : (1 - W).PosSemidef := by
          have : (1 - W : Matrix (Fin d) (Fin d) ℂ) = (2 : ℂ) • (1 - M) := by
            ext a b; simp [W]; ring
          rw [this]; exact h1M.smul (Complex.zero_le_real.mpr (by norm_num))
        exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h1W).2 u)).1
      rw [Matrix.add_mulVec, Matrix.one_mulVec, vecInner_add_right, vecInner_self, hu_norm,
        Complex.add_re, Complex.ofReal_re, hinnerW] at h1
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h2
      have hsub : vecInner u (u - W.mulVec u) = vecInner u u - vecInner u (W.mulVec u) := by
        simp [vecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, vecInner_self, hu_norm, Complex.sub_re, Complex.ofReal_re, hinnerW] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let U : Matrix (Fin d) (Fin d) ℂ := hW_herm.eigenvectorUnitary
    have hUL := hermitian_eigenvector_unitary_left hW_herm
    have hUR := hermitian_eigenvector_unitary_right hW_herm
    have hIWW : (1 - Wᴴ * W).PosSemidef := by
      have hdiag : 1 - Wᴴ * W =
          U * Matrix.diagonal (fun i => ((1 - hW_herm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
        rw [hW_herm.eq]
        have hW_eq := hermitian_spectral_eq hW_herm
        conv_lhs => arg 2; rw [hW_eq]
        rw [unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal]
        rw [show (1 : Matrix (Fin d) (Fin d) ℂ) = U * (1 : Matrix (Fin d) (Fin d) ℂ) * Uᴴ by
          rw [Matrix.mul_one, hUR]]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.diagonal_apply, Matrix.one_apply, sq]
        · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
      rw [hdiag]
      have hD := diagonal_real_posSemidef (fun i => 1 - hW_herm.eigenvalues i ^ 2) fun i => by
        nlinarith [abs_le.mp (heig i)]
      exact hD.mul_mul_conjTranspose_same U
    have h0 : (0 : ℂ) ≤ star v ⬝ᵥ (1 - Wᴴ * W).mulVec v :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hIWW).2 v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h0
    have h1 : star v ⬝ᵥ v = (vecNormSq v : ℂ) := by simpa [dotProduct, vecInner] using vecInner_self v
    have h2 : star v ⬝ᵥ (Wᴴ * W).mulVec v = (vecNormSq (W.mulVec v) : ℂ) := by
      rw [← Matrix.mulVec_mulVec]
      change vecInner v (Wᴴ.mulVec (W.mulVec v)) = _
      rw [vecInner_mulVec, Matrix.conjTranspose_conjTranspose, vecInner_self]
    rw [h1, h2, ← Complex.ofReal_sub, Complex.zero_le_real] at h0
    linarith
  have htr_id : ((1 - M) * ρ.mat).trace.re + (M * σ.mat).trace.re =
      1 - (1 / 2 : ℝ) * (W * (ρ.mat - σ.mat)).trace.re := by
    have htrC : ((1 - M) * ρ.mat).trace + (M * σ.mat).trace =
        (1 : ℂ) - (1 / 2 : ℂ) * (W * (ρ.mat - σ.mat)).trace := by
      have halg : (1 - M) * ρ.mat + M * σ.mat =
          (1 / 2 : ℂ) • (ρ.mat + σ.mat) - (1 / 2 : ℂ) • (W * (ρ.mat - σ.mat)) := by
        ext i j
        simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.smul_mul,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [← Matrix.trace_add, halg, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_add, ρ.trace_one, σ.trace_one]
      simp only [smul_eq_mul]; ring
    have := congr_arg Complex.re htrC
    simpa [Complex.add_re, Complex.sub_re, Complex.mul_re] using this
  rw [helstromError, traceDistance_eq_half_traceNorm, htr_id]
  have hW_bound : (W * (ρ.mat - σ.mat)).trace.re ≤ traceNorm (ρ.mat - σ.mat) := by
    calc (W * (ρ.mat - σ.mat)).trace.re ≤ ‖(W * (ρ.mat - σ.mat)).trace‖ := Complex.re_le_norm _
      _ ≤ opNorm W * traceNorm (ρ.mat - σ.mat) := norm_trace_mul_le_opNorm_mul_traceNorm W _
      _ ≤ 1 * traceNorm (ρ.mat - σ.mat) := mul_le_mul_of_nonneg_right hW_op (traceNorm_nonneg _)
      _ = traceNorm (ρ.mat - σ.mat) := one_mul _
  linarith

private lemma helstrom_trace_id {d : ℕ} (ρ σ : DensityMatrix d) (M : Matrix (Fin d) (Fin d) ℂ) :
    ((1 - M) * ρ.mat).trace.re + (M * σ.mat).trace.re =
      1 - (1 / 2 : ℝ) * (((2 : ℂ) • M - 1) * (ρ.mat - σ.mat)).trace.re := by
  have halg : (1 - M) * ρ.mat + M * σ.mat =
      (1 / 2 : ℂ) • (ρ.mat + σ.mat) - (1 / 2 : ℂ) • (((2 : ℂ) • M - 1) * (ρ.mat - σ.mat)) := by
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have htrC : ((1 - M) * ρ.mat).trace + (M * σ.mat).trace =
      (1 : ℂ) - (1 / 2 : ℂ) * (((2 : ℂ) • M - 1) * (ρ.mat - σ.mat)).trace := by
    rw [← Matrix.trace_add, halg, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_add, ρ.trace_one, σ.trace_one]
    simp only [smul_eq_mul]; ring
  have := congr_arg Complex.re htrC
  simpa [Complex.add_re, Complex.sub_re, Complex.mul_re] using this

private lemma exists_helstrom_povm_of_spectral {d : ℕ} (ρ σ : DensityMatrix d)
    (U : Matrix (Fin d) (Fin d) ℂ) (ev : Fin d → ℝ)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hspec : ρ.mat - σ.mat = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
    (htn : traceNorm (ρ.mat - σ.mat) = ∑ i : Fin d, |ev i|) :
    ∃ M0 : Matrix (Fin d) (Fin d) ℂ,
      M0.PosSemidef ∧ (1 - M0).PosSemidef ∧
      (1 / 2 : ℝ) * (((1 - M0) * ρ.mat).trace.re + (M0 * σ.mat).trace.re) = helstromError ρ σ := by
  classical
  let fpos : Fin d → ℝ := fun i => if 0 ≤ ev i then 1 else 0
  let fneg : Fin d → ℝ := fun i => if 0 ≤ ev i then 0 else 1
  let fsgn : Fin d → ℝ := fun i => if 0 ≤ ev i then 1 else -1
  have hM0_psd : (U * Matrix.diagonal (fun i => (fpos i : ℂ)) * Uᴴ).PosSemidef :=
    (diagonal_real_posSemidef fpos fun i => by dsimp [fpos]; split_ifs <;> norm_num).mul_mul_conjTranspose_same U
  have h1M0_psd : (1 - U * Matrix.diagonal (fun i => (fpos i : ℂ)) * Uᴴ).PosSemidef := by
    have hD : (1 : Matrix (Fin d) (Fin d) ℂ) - Matrix.diagonal (fun i => (fpos i : ℂ)) =
        Matrix.diagonal (fun i => (fneg i : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [fpos, fneg, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
          ↓reduceIte]; split_ifs <;> simp
      · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * (1 : Matrix (Fin d) (Fin d) ℂ) * Uᴴ := by
      rw [Matrix.mul_one, hUR]
    have hsub : 1 - U * Matrix.diagonal (fun i => (fpos i : ℂ)) * Uᴴ =
        U * Matrix.diagonal (fun i => (fneg i : ℂ)) * Uᴴ := by
      calc 1 - U * Matrix.diagonal (fun i => (fpos i : ℂ)) * Uᴴ
          = U * (1 : Matrix (Fin d) (Fin d) ℂ) * Uᴴ - U * Matrix.diagonal (fun i => (fpos i : ℂ)) * Uᴴ := by
            conv_lhs => arg 1; rw [h1]
        _ = U * ((1 : Matrix (Fin d) (Fin d) ℂ) - Matrix.diagonal (fun i => (fpos i : ℂ))) * Uᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * Matrix.diagonal (fun i => (fneg i : ℂ)) * Uᴴ := by rw [hD]
    rw [hsub]
    exact (diagonal_real_posSemidef fneg fun i => by dsimp [fneg]; split_ifs <;> norm_num).mul_mul_conjTranspose_same U
  refine ⟨U * Matrix.diagonal (fun i => (fpos i : ℂ)) * Uᴴ, hM0_psd, h1M0_psd, ?_⟩
  have hW0_eq : (2 : ℂ) • (U * Matrix.diagonal (fun i => (fpos i : ℂ)) * Uᴴ) - 1 =
      U * Matrix.diagonal (fun i => (fsgn i : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * (1 : Matrix (Fin d) (Fin d) ℂ) * Uᴴ := by
      rw [Matrix.mul_one, hUR]
    have hD : (2 : ℂ) • Matrix.diagonal (fun i => (fpos i : ℂ)) - 1 =
        Matrix.diagonal (fun i => (fsgn i : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [fpos, fsgn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte]; split_ifs <;> norm_num
      · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    calc (2 : ℂ) • (U * Matrix.diagonal (fun i => (fpos i : ℂ)) * Uᴴ) - 1
        = U * ((2 : ℂ) • Matrix.diagonal (fun i => (fpos i : ℂ))) * Uᴴ -
            U * (1 : Matrix (Fin d) (Fin d) ℂ) * Uᴴ := by
          simp only [Matrix.smul_mul, Matrix.mul_smul]; rw [← h1]
      _ = U * ((2 : ℂ) • Matrix.diagonal (fun i => (fpos i : ℂ)) - 1) * Uᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * Matrix.diagonal (fun i => (fsgn i : ℂ)) * Uᴴ := by rw [hD]
  have htrW0 : (((2 : ℂ) • (U * Matrix.diagonal (fun i => (fpos i : ℂ)) * Uᴴ) - 1) * (ρ.mat - σ.mat)).trace.re =
      traceNorm (ρ.mat - σ.mat) := by
    rw [htn, hW0_eq, hspec, unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal,
      unitary_conj_trace hUL, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [fsgn]
    split_ifs with hi
    · simp [abs_of_nonneg hi]
    · simp [abs_of_neg (not_le.mp hi)]
  rw [helstrom_trace_id ρ σ _, htrW0, helstromError, traceDistance_eq_half_traceNorm]

private lemma exists_helstrom_povm {d : ℕ} (ρ σ : DensityMatrix d) :
    ∃ M0 : Matrix (Fin d) (Fin d) ℂ,
      M0.PosSemidef ∧ (1 - M0).PosSemidef ∧
      (1 / 2 : ℝ) * (((1 - M0) * ρ.mat).trace.re + (M0 * σ.mat).trace.re) = helstromError ρ σ := by
  have hH : (ρ.mat - σ.mat).IsHermitian :=
    ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  exact exists_helstrom_povm_of_spectral ρ σ hH.eigenvectorUnitary.val hH.eigenvalues
    (hermitian_eigenvector_unitary_left hH) (hermitian_eigenvector_unitary_right hH)
    (hermitian_spectral_eq hH) (traceNorm_hermitian_eq_sum_abs_eigenvalues hH)

/-- **POVM Variational Characterization of Helstrom Error:** -/
theorem helstromError_eq_inf_povm {d : ℕ} (ρ σ : DensityMatrix d) :
    helstromError ρ σ =
      sInf { r : ℝ | ∃ M : Matrix (Fin d) (Fin d) ℂ,
        M.PosSemidef ∧ (1 - M).PosSemidef ∧
        r = (1 / 2 : ℝ) * (((1 - M) * ρ.mat).trace.re + (M * σ.mat).trace.re) } := by
  have hlb := helstromError_le_povm_aux ρ σ
  obtain ⟨M0, hM0_psd, h1M0_psd, hM0_val⟩ := exists_helstrom_povm ρ σ
  apply le_antisymm
  · apply le_csInf
    · exact ⟨helstromError ρ σ, M0, hM0_psd, h1M0_psd, hM0_val.symm⟩
    · rintro r ⟨M, hM, h1M, rfl⟩; exact hlb M hM h1M
  · apply csInf_le
    · refine ⟨helstromError ρ σ, ?_⟩
      rintro r ⟨M, hM, h1M, rfl⟩; exact hlb M hM h1M
    · exact ⟨M0, hM0_psd, h1M0_psd, hM0_val.symm⟩

lemma helstromError_le_of_povm {d : ℕ} (ρ σ : DensityMatrix d)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) (h1M : (1 - M).PosSemidef) :
    helstromError ρ σ ≤ (1 / 2 : ℝ) * (((1 - M) * ρ.mat).trace.re + (M * σ.mat).trace.re) := by
  rw [helstromError_eq_inf_povm]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨N, hN, h1N, rfl⟩
    have h1 := (posSemidef_mul_trace_nonneg h1N ρ.posSemidef).1
    have h2 := (posSemidef_mul_trace_nonneg hN σ.posSemidef).1
    linarith
  · exact ⟨M, hM, h1M, rfl⟩

/-- **Pure-state trace distance formula:** `D(|u⟩⟨u|, |v⟩⟨v|) = √(1 - |⟨u | v⟩|²)`. -/
theorem traceDistance_pure_pure {d : ℕ} (u v : Fin d → ℂ)
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    traceDistance (pureState u hu) (pureState v hv) = Real.sqrt (1 - ‖vecInner u v‖ ^ 2) := by
  let A : Matrix (Fin d) (Fin d) ℂ := (pureState u hu).mat - (pureState v hv).mat
  have hA_herm : A.IsHermitian :=
    (pureState u hu).posSemidef.isHermitian.sub (pureState v hv).posSemidef.isHermitian
  have hc_le : ‖vecInner u v‖ ≤ 1 := by
    have hcs := vecInner_cauchy_schwarz u v
    rw [hu, hv, mul_one] at hcs
    nlinarith [norm_nonneg (vecInner u v)]
  have hs_nn : 0 ≤ 1 - ‖vecInner u v‖ ^ 2 := by nlinarith [norm_nonneg (vecInner u v)]
  set s : ℝ := Real.sqrt (1 - ‖vecInner u v‖ ^ 2)
  by_cases hs0 : s = 0
  · have hc1 : ‖vecInner u v‖ ^ 2 = 1 := by
      have := Real.sqrt_eq_zero'.mp hs0
      linarith
    have htr2 : (Aᴴ * A).trace = 0 := by
      rw [hA_herm.eq]
      have huv : ((pureState u hu).mat * (pureState v hv).mat).trace = ((‖vecInner u v‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : ((pureState u hu).mat * (pureState v hv).mat).trace =
            vecInner u v * vecInner v u := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, Matrix.of_apply,
            vecInner, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h1, ← vecInner_conj_symm u v, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hAA : (A * A).trace = ((2 * (1 - ‖vecInner u v‖ ^ 2) : ℝ) : ℂ) := by
        calc (A * A).trace
            = ((pureState u hu).mat * (pureState u hu).mat -
               (pureState u hu).mat * (pureState v hv).mat -
               (pureState v hv).mat * (pureState u hu).mat +
               (pureState v hv).mat * (pureState v hv).mat).trace := by
              congr 1; simp [A, Matrix.sub_mul, Matrix.mul_sub]; abel
          _ = (pureState u hu).mat.trace - ((pureState u hu).mat * (pureState v hv).mat).trace -
              ((pureState v hv).mat * (pureState u hu).mat).trace + (pureState v hv).mat.trace := by
              rw [pureState_mul_self u hu, pureState_mul_self v hv,
                Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
          _ = 1 - ((‖vecInner u v‖ ^ 2 : ℝ) : ℂ) - ((‖vecInner u v‖ ^ 2 : ℝ) : ℂ) + 1 := by
              rw [(pureState u hu).trace_one, (pureState v hv).trace_one, Matrix.trace_mul_comm (pureState v hv).mat, huv]
          _ = ((2 * (1 - ‖vecInner u v‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hAA, hc1]; simp
    have hA0 : A = 0 := by
      have hMM := (posSemidef_trace_eq_zero_iff (Matrix.posSemidef_conjTranspose_mul_self A)).mp htr2
      have htn0 : traceNorm A = 0 := by unfold traceNorm; rw [hMM]; simp
      exact traceNorm_eq_zero_iff.mp htn0
    rw [traceDistance_eq_half_traceNorm]
    change (1 / 2 : ℝ) * traceNorm A = s
    rw [hA0, hs0]; simp [traceNorm]
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    let α : ℂ := vecInner u v
    let e₁ : Fin d → ℂ := u
    let w : Fin d → ℂ := v - α • u
    let e₂ : Fin d → ℂ := (((s⁻¹ : ℝ) : ℂ)) • w
    have he11 : vecInner e₁ e₁ = 1 := by rw [vecInner_self, hu]; simp
    have he1w : vecInner e₁ w = 0 := by
      have h1 : vecInner u (v - α • u) = vecInner u v - α * vecInner u u := by
        simp [vecInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          ← Finset.mul_sum, mul_left_comm]
      rw [h1, vecInner_self, hu]; simp [α]
    have hww : vecInner w w = ((s ^ 2 : ℝ) : ℂ) := by
      have h1 : vecInner (v - α • u) (v - α • u) =
          vecInner v v - α * vecInner v u - star α * vecInner u v + (star α * α) * vecInner u u := by
        simp only [vecInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul,
          Finset.mul_sum]
        calc ∑ i : Fin d, (star (v i) - star (u i) * star α) * (v i - α * u i)
            = ∑ i : Fin d, (star (v i) * v i - α * (star (v i) * u i) - star α * (star (u i) * v i) +
                star α * α * (star (u i) * u i)) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, vecInner_self, vecInner_self, hu, hv, ← vecInner_conj_symm u v]
      have hα2 : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hα2' : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hα2]
      rw [Real.sq_sqrt hs_nn]
      calc (1 : ℂ) - α * star α - star α * α + star α * α * 1
          = 1 - ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [hα2, hα2']; ring
        _ = ((1 - ‖vecInner u v‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have he12 : vecInner e₁ e₂ = 0 := by rw [vecInner_smul_right, he1w, mul_zero]
    have he21 : vecInner e₂ e₁ = 0 := by rw [← vecInner_conj_symm, he12, star_zero]
    have he22 : vecInner e₂ e₂ = 1 := by
      rw [vecInner_smul_left, vecInner_smul_right, hww]
      rw [Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.ofReal_inv, Complex.ofReal_pow]
      have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      field_simp [hne]
    let P2 : Matrix (Fin d) (Fin d) ℂ := vecOuter e₁ e₁ + vecOuter e₂ e₂
    have hP2_psd : P2.PosSemidef := (vecOuter_posSemidef e₁).add (vecOuter_posSemidef e₂)
    have hmul : ∀ x y z t : Fin d → ℂ,
        vecOuter x y * vecOuter z t = vecInner y z • vecOuter x t := by
      intro x y z t; ext a b
      simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        vecInner, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hP2_sq : P2 * P2 = P2 := by
      simp only [P2, Matrix.add_mul, Matrix.mul_add, hmul, he11, he12, he21, he22,
        one_smul, zero_smul, add_zero, zero_add]
    have hAA : Aᴴ * A = ((s ^ 2 : ℝ) : ℂ) • P2 := by
      rw [hA_herm.eq]
      have hv_eq : v = α • e₁ + (s : ℂ) • e₂ := by
        funext k
        simp only [e₂, w, e₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_inv]
        have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
        field_simp [hne]; ring
      have hA_eq : A = ((s ^ 2 : ℝ) : ℂ) • vecOuter e₁ e₁ - (α * (s : ℂ)) • vecOuter e₁ e₂ -
          (star α * (s : ℂ)) • vecOuter e₂ e₁ - ((s ^ 2 : ℝ) : ℂ) • vecOuter e₂ e₂ := by
        ext i j
        have hv1 : v i = α * e₁ i + (s : ℂ) * e₂ i := congr_fun hv_eq i
        have hv2 : v j = α * e₁ j + (s : ℂ) * e₂ j := congr_fun hv_eq j
        have hαs' : (1 : ℂ) - α * (starRingEnd ℂ) α = (s : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Real.sq_sqrt hs_nn]
          push_cast; rfl
        simp only [A, pureState, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
          vecOuter, smul_eq_mul, hv1, hv2, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
          Complex.ofReal_pow, e₁]
        calc u i * (starRingEnd ℂ) (u j) -
              (α * u i + ↑s * e₂ i) * ((starRingEnd ℂ) α * (starRingEnd ℂ) (u j) + ↑s * (starRingEnd ℂ) (e₂ j))
            = (1 - α * (starRingEnd ℂ) α) * (u i * (starRingEnd ℂ) (u j)) -
              α * ↑s * (u i * (starRingEnd ℂ) (e₂ j)) -
              (starRingEnd ℂ) α * ↑s * (e₂ i * (starRingEnd ℂ) (u j)) -
              ↑s ^ 2 * (e₂ i * (starRingEnd ℂ) (e₂ j)) := by ring
          _ = _ := by rw [hαs']
      have hαs2 : ((s ^ 2 : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) + (α * (s : ℂ)) * (star α * (s : ℂ)) =
          ((s ^ 2 : ℝ) : ℂ) := by
        have hα2 : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hs2 : s ^ 2 = 1 - ‖α‖ ^ 2 := Real.sq_sqrt hs_nn
        calc ((s ^ 2 : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) + (α * (s : ℂ)) * (star α * (s : ℂ))
            = ((s ^ 2 : ℝ) : ℂ) * (((s ^ 2 : ℝ) : ℂ) + α * star α) := by push_cast; ring
          _ = ((s ^ 2 : ℝ) : ℂ) * (((s ^ 2 + ‖α‖ ^ 2 : ℝ) : ℂ)) := by rw [hα2]; push_cast; ring
          _ = ((s ^ 2 : ℝ) : ℂ) := by rw [hs2]; simp
      have h2 : star α * ↑s * (α * ↑s) + ((s ^ 2 : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by
        have : star α * ↑s * (α * ↑s) = α * ↑s * (star α * ↑s) := by ring
        rw [this, add_comm]; exact hαs2
      set c₁ : ℂ := ((s ^ 2 : ℝ) : ℂ)
      set c₂ : ℂ := α * (s : ℂ)
      set c₃ : ℂ := star α * (s : ℂ)
      let X1 : Matrix (Fin d) (Fin d) ℂ := c₁ • vecOuter e₁ e₁ - c₂ • vecOuter e₁ e₂
      let X2 : Matrix (Fin d) (Fin d) ℂ := c₃ • vecOuter e₂ e₁ + c₁ • vecOuter e₂ e₂
      have hA_split : A = X1 - X2 := by
        rw [hA_eq]; simp only [X1, X2]; abel
      have hX1X1 : X1 * X1 = (c₁ * c₁) • vecOuter e₁ e₁ - (c₁ * c₂) • vecOuter e₁ e₂ := by
        simp only [X1, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hmul,
          he11, he12, he21, one_smul, zero_smul, smul_zero, sub_zero, smul_smul]
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hX1X2 : X1 * X2 = -(c₂ * c₃) • vecOuter e₁ e₁ - (c₂ * c₁) • vecOuter e₁ e₂ := by
        simp only [X1, X2, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hmul,
          he11, he12, he22, one_smul, zero_smul, smul_zero, zero_sub, neg_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      have hX2X1 : X2 * X1 = (c₃ * c₁) • vecOuter e₂ e₁ - (c₃ * c₂) • vecOuter e₂ e₂ := by
        simp only [X1, X2, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hmul,
          he11, he21, one_smul, zero_smul, smul_zero, add_zero, smul_smul]
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hX2X2 : X2 * X2 = (c₁ * c₃) • vecOuter e₂ e₁ + (c₁ * c₁) • vecOuter e₂ e₂ := by
        simp only [X2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hmul,
          he12, he22, one_smul, zero_smul, smul_zero, zero_add, smul_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hsplit2 : ∀ P Q : Matrix (Fin d) (Fin d) ℂ,
          (P - Q) * (P - Q) = (P * P - P * Q) - (Q * P - Q * Q) := by
        intro P Q; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      rw [hA_split, hsplit2 X1 X2, hX1X1, hX1X2, hX2X1, hX2X2]
      ext i j
      simp only [P2, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      have h_a : c₁ * c₁ + c₂ * c₃ = c₁ := hαs2
      have h_b : c₃ * c₂ + c₁ * c₁ = c₁ := h2
      calc c₁ * c₁ * vecOuter e₁ e₁ i j - c₁ * c₂ * vecOuter e₁ e₂ i j -
            (-(c₂ * c₃) * vecOuter e₁ e₁ i j - c₂ * c₁ * vecOuter e₁ e₂ i j) -
            (c₃ * c₁ * vecOuter e₂ e₁ i j - c₃ * c₂ * vecOuter e₂ e₂ i j -
            (c₁ * c₃ * vecOuter e₂ e₁ i j + c₁ * c₁ * vecOuter e₂ e₂ i j))
          = (c₁ * c₁ + c₂ * c₃) * vecOuter e₁ e₁ i j + (c₃ * c₂ + c₁ * c₁) * vecOuter e₂ e₂ i j := by ring
        _ = c₁ * (vecOuter e₁ e₁ i j + vecOuter e₂ e₂ i j) := by rw [h_a, h_b]; ring
    have hsqrt : CFC.sqrt (Aᴴ * A) = (s : ℂ) • P2 := by
      have hsP2 : ((s : ℂ) • P2).PosSemidef := hP2_psd.smul (Complex.zero_le_real.mpr hs_pos.le)
      refine (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg hsP2.nonneg).mpr ?_
      rw [hAA, Matrix.smul_mul, Matrix.mul_smul, hP2_sq, smul_smul]
      congr 1; push_cast; ring
    have htn : traceNorm A = 2 * s := by
      unfold traceNorm
      rw [hsqrt, Matrix.trace_smul, smul_eq_mul]
      have hP2_tr : P2.trace = 2 := by
        simp only [P2, Matrix.trace_add, vecOuter_trace, he11, he22]; norm_num
      rw [hP2_tr]; simp; ring
    rw [traceDistance_eq_half_traceNorm]
    change (1 / 2 : ℝ) * traceNorm A = s
    rw [htn]; ring

/-- **Fuchs–van de Graaf Inequalities (Eq. 4):**
    `¼ F(ρ, σ)² ≤ ½ (1 - √(1 - F(ρ, σ)²)) ≤ P_e(ρ, σ) ≤ ½ F(ρ, σ)`. -/
theorem fuchs_van_de_graaf {d : ℕ} (ρ σ : DensityMatrix d) :
    (1 / 4 : ℝ) * rootFidelity ρ σ ^ 2 ≤ (1 / 2 : ℝ) * (1 - Real.sqrt (1 - rootFidelity ρ σ ^ 2)) ∧
    (1 / 2 : ℝ) * (1 - Real.sqrt (1 - rootFidelity ρ σ ^ 2)) ≤ helstromError ρ σ ∧
    helstromError ρ σ ≤ (1 / 2 : ℝ) * rootFidelity ρ σ := by
  have hF0 := rootFidelity_nonneg ρ σ
  have hF1 := rootFidelity_le_one ρ σ
  refine ⟨?_, ?_, ?_⟩
  · have hsq : 1 - rootFidelity ρ σ ^ 2 ≤ (1 - (1 / 2 : ℝ) * rootFidelity ρ σ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (rootFidelity ρ σ ^ 2)]
    have hle : Real.sqrt (1 - rootFidelity ρ σ ^ 2) ≤ 1 - (1 / 2 : ℝ) * rootFidelity ρ σ ^ 2 :=
      Real.sqrt_le_iff.mpr ⟨by nlinarith, hsq⟩
    linarith
  · obtain ⟨u, v, hu, hv, hu1, hv1, huv⟩ := uhlmann_exists ρ σ
    have hdp : traceDistance ρ σ ≤ traceDistance (pureState u hu1) (pureState v hv1) := by
      rw [traceDistance_eq_half_traceNorm, traceDistance_eq_half_traceNorm]
      have hsub : ρ.mat - σ.mat = partialTraceA ((pureState u hu1).mat - (pureState v hv1).mat) := by
        rw [← hu, ← hv]; ext a₁ a₂
        simp [partialTraceA, pureState, vecOuter, Finset.sum_sub_distrib]
      rw [hsub]
      linarith [traceNorm_partialTraceA_le ((pureState u hu1).mat - (pureState v hv1).mat)]
    rw [traceDistance_pure_pure u v hu1 hv1, huv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hF0] at hdp
    unfold helstromError; linarith
  · -- Powers-Størmer: `Tr((√ρ - √σ)²) ≤ ‖ρ - σ‖₁`
    have hPS : ((CFC.sqrt ρ.mat - CFC.sqrt σ.mat) * (CFC.sqrt ρ.mat - CFC.sqrt σ.mat)).trace.re ≤
        traceNorm (ρ.mat - σ.mat) := by
      let X : Matrix (Fin d) (Fin d) ℂ := CFC.sqrt ρ.mat - CFC.sqrt σ.mat
      let Y : Matrix (Fin d) (Fin d) ℂ := CFC.sqrt ρ.mat + CFC.sqrt σ.mat
      have hρ_psd : (CFC.sqrt ρ.mat).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)
      have hσ_psd : (CFC.sqrt σ.mat).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.mat)
      have hX_herm : X.IsHermitian := hρ_psd.isHermitian.sub hσ_psd.isHermitian
      let U : Matrix (Fin d) (Fin d) ℂ := hX_herm.eigenvectorUnitary
      have hUL := hermitian_eigenvector_unitary_left hX_herm
      have hUR := hermitian_eigenvector_unitary_right hX_herm
      let sgn : Fin d → ℂ := fun i => if 0 ≤ hX_herm.eigenvalues i then (1 : ℂ) else -1
      let S : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal sgn * Uᴴ
      have hS_herm : S.IsHermitian := by
        have hD : (Matrix.diagonal sgn).IsHermitian := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [sgn, Matrix.conjTranspose_apply, Matrix.diagonal_apply]; split_ifs <;> simp
          · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
        change Sᴴ = S
        simp [S, Matrix.mul_assoc, hD.eq]
      have hS_op : opNorm S ≤ 1 := by
        have hS_unitary : Sᴴ * S = 1 := by
          rw [hS_herm.eq, unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun i => sgn i * sgn i) = 1 := by
            ext i j; by_cases hij : i = j
            · subst hij; simp [sgn, Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> norm_num
            · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
          rw [h1, Matrix.mul_one, hUR]
        exact opNorm_isometry_le_one hS_unitary
      have hXY : (2 : ℂ) • (ρ.mat - σ.mat) = X * Y + Y * X := by
        have hρ_sq := CFC.sqrt_mul_sqrt_self ρ.mat ρ.posSemidef.nonneg
        have hσ_sq := CFC.sqrt_mul_sqrt_self σ.mat σ.posSemidef.nonneg
        simp only [X, Y, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, hρ_sq, hσ_sq]
        ext i j; simp; ring
      have hSX_eq : S * X = U * Matrix.diagonal (fun i : Fin d => ((|hX_herm.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [hermitian_spectral_eq hX_herm]
        change (U * Matrix.diagonal sgn * Uᴴ) * (U * Matrix.diagonal (fun i => (hX_herm.eigenvalues i : ℂ)) * Uᴴ) = _
        rw [unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, sgn]
          split_ifs with hi
          · simp [abs_of_nonneg hi]
          · simp [abs_of_neg (not_le.mp hi)]
        · simp [Matrix.diagonal_apply, hij]
      have hXS_eq : X * S = S * X := by
        have hSX_herm : (S * X).IsHermitian := by
          rw [hSX_eq]
          have hD : (Matrix.diagonal (fun i : Fin d => ((|hX_herm.eigenvalues i| : ℝ) : ℂ))).IsHermitian := by
            ext i j; by_cases hij : i = j
            · subst hij; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
          change (U * _ * Uᴴ)ᴴ = U * _ * Uᴴ
          simp [Matrix.mul_assoc, hD.eq]
        calc X * S = Xᴴ * Sᴴ := by rw [hX_herm.eq, hS_herm.eq]
          _ = (S * X)ᴴ := (Matrix.conjTranspose_mul S X).symm
          _ = S * X := hSX_herm.eq
      have htr_S : (S * (ρ.mat - σ.mat)).trace = (S * X * Y).trace := by
        have h1 : (2 : ℂ) * (S * (ρ.mat - σ.mat)).trace = (2 : ℂ) * (S * X * Y).trace := by
          rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hXY, Matrix.mul_add, Matrix.trace_add]
          have h2 : (S * (Y * X)).trace = (S * X * Y).trace := by
            calc (S * (Y * X)).trace = ((S * Y) * X).trace := by rw [← Matrix.mul_assoc]
              _ = (X * (S * Y)).trace := Matrix.trace_mul_comm _ _
              _ = ((X * S) * Y).trace := by rw [← Matrix.mul_assoc]
              _ = (S * X * Y).trace := by rw [hXS_eq]
          rw [← Matrix.mul_assoc, h2]; ring
        exact mul_left_cancel₀ (by norm_num) h1
      have htr_X2 : (X * X).trace.re = ∑ i : Fin d, |hX_herm.eigenvalues i| ^ 2 := by
        conv_lhs => rw [hermitian_spectral_eq hX_herm]
        rw [unitary_conj_mul hUL, Matrix.diagonal_mul_diagonal, unitary_conj_trace hUL,
          Matrix.trace_diagonal, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [sq, sq_abs]
      have htr_SXY : (S * X * Y).trace.re =
          ∑ i : Fin d, |hX_herm.eigenvalues i| * (vecInner (fun k => U k i) (Y.mulVec (fun k => U k i))).re := by
        rw [hSX_eq]
        have h1 : (Matrix.diagonal (fun i => ((|hX_herm.eigenvalues i| : ℝ) : ℂ)) * (Uᴴ * Y * U)).trace =
            ∑ i : Fin d, ((|hX_herm.eigenvalues i| : ℝ) : ℂ) * vecInner (fun k => U k i) (Y.mulVec (fun k => U k i)) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecInner, Matrix.mulVec,
            dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        have h2 : (U * Matrix.diagonal (fun i => ((|hX_herm.eigenvalues i| : ℝ) : ℂ)) * Uᴴ * Y).trace =
            (Matrix.diagonal (fun i => ((|hX_herm.eigenvalues i| : ℝ) : ℂ)) * (Uᴴ * Y * U)).trace := by
          calc (U * Matrix.diagonal (fun i => ((|hX_herm.eigenvalues i| : ℝ) : ℂ)) * Uᴴ * Y).trace
              = (U * (Matrix.diagonal (fun i => ((|hX_herm.eigenvalues i| : ℝ) : ℂ)) * Uᴴ * Y)).trace := by
                simp [Matrix.mul_assoc]
            _ = (Matrix.diagonal (fun i => ((|hX_herm.eigenvalues i| : ℝ) : ℂ)) * Uᴴ * Y * U).trace :=
                Matrix.trace_mul_comm _ _
            _ = (Matrix.diagonal (fun i => ((|hX_herm.eigenvalues i| : ℝ) : ℂ)) * (Uᴴ * Y * U)).trace := by
                simp [Matrix.mul_assoc]
        rw [h2, h1, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      have hle_eig : ∀ i : Fin d,
          |hX_herm.eigenvalues i| ≤ (vecInner (fun k => U k i) (Y.mulVec (fun k => U k i))).re := by
        intro i
        obtain ⟨hXu, hu_norm⟩ := hermitian_eigenvec_mulVec hX_herm i
        let u : Fin d → ℂ := fun k => U k i
        have hinnerX : (vecInner u (X.mulVec u)).re = hX_herm.eigenvalues i := by
          rw [hXu, vecInner_smul_right, vecInner_self, hu_norm]; simp
        have hYX1 : (Y - X).PosSemidef := by
          have : Y - X = (2 : ℂ) • CFC.sqrt σ.mat := by ext a b; simp [X, Y]; ring
          rw [this]; exact hσ_psd.smul (Complex.zero_le_real.mpr (by norm_num))
        have hYX2 : (Y + X).PosSemidef := by
          have : Y + X = (2 : ℂ) • CFC.sqrt ρ.mat := by ext a b; simp [X, Y]; ring
          rw [this]; exact hρ_psd.smul (Complex.zero_le_real.mpr (by norm_num))
        have h1 : 0 ≤ (vecInner u ((Y - X).mulVec u)).re :=
          (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hYX1).2 u)).1
        have h2 : 0 ≤ (vecInner u ((Y + X).mulVec u)).re :=
          (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hYX2).2 u)).1
        have hsub : vecInner u ((Y - X).mulVec u) = vecInner u (Y.mulVec u) - vecInner u (X.mulVec u) := by
          simp [Matrix.sub_mulVec, vecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        have hadd : vecInner u ((Y + X).mulVec u) = vecInner u (Y.mulVec u) + vecInner u (X.mulVec u) := by
          simp [Matrix.add_mulVec, vecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hsub, Complex.sub_re, hinnerX] at h1
        rw [hadd, Complex.add_re, hinnerX] at h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc (X * X).trace.re
          = ∑ i : Fin d, |hX_herm.eigenvalues i| ^ 2 := htr_X2
        _ ≤ ∑ i : Fin d, |hX_herm.eigenvalues i| *
              (vecInner (fun k => U k i) (Y.mulVec (fun k => U k i))).re := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [sq]; exact mul_le_mul_of_nonneg_left (hle_eig i) (abs_nonneg _)
        _ = (S * (ρ.mat - σ.mat)).trace.re := by rw [htr_S, htr_SXY]
        _ ≤ ‖(S * (ρ.mat - σ.mat)).trace‖ := Complex.re_le_norm _
        _ ≤ opNorm S * traceNorm (ρ.mat - σ.mat) := norm_trace_mul_le_opNorm_mul_traceNorm S _
        _ ≤ 1 * traceNorm (ρ.mat - σ.mat) := mul_le_mul_of_nonneg_right hS_op (traceNorm_nonneg _)
        _ = traceNorm (ρ.mat - σ.mat) := one_mul _
    have hexpand : ((CFC.sqrt ρ.mat - CFC.sqrt σ.mat) * (CFC.sqrt ρ.mat - CFC.sqrt σ.mat)).trace.re =
        2 - 2 * (CFC.sqrt ρ.mat * CFC.sqrt σ.mat).trace.re := by
      have hρ_sq := CFC.sqrt_mul_sqrt_self ρ.mat ρ.posSemidef.nonneg
      have hσ_sq := CFC.sqrt_mul_sqrt_self σ.mat σ.posSemidef.nonneg
      have h1 : ((CFC.sqrt ρ.mat - CFC.sqrt σ.mat) * (CFC.sqrt ρ.mat - CFC.sqrt σ.mat)).trace =
          2 - 2 * (CFC.sqrt ρ.mat * CFC.sqrt σ.mat).trace := by
        calc _ = (ρ.mat - CFC.sqrt ρ.mat * CFC.sqrt σ.mat - CFC.sqrt σ.mat * CFC.sqrt ρ.mat + σ.mat).trace := by
              congr 1; simp [Matrix.sub_mul, Matrix.mul_sub, hρ_sq, hσ_sq]; abel
          _ = ρ.mat.trace - (CFC.sqrt ρ.mat * CFC.sqrt σ.mat).trace -
              (CFC.sqrt σ.mat * CFC.sqrt ρ.mat).trace + σ.mat.trace := by
              rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
          _ = 2 - 2 * (CFC.sqrt ρ.mat * CFC.sqrt σ.mat).trace := by
              rw [ρ.trace_one, σ.trace_one, Matrix.trace_mul_comm (CFC.sqrt σ.mat)]; ring
      have := congr_arg Complex.re h1
      simpa [Complex.sub_re, Complex.mul_re] using this
    have htrF : (CFC.sqrt ρ.mat * CFC.sqrt σ.mat).trace.re ≤ rootFidelity ρ σ :=
      le_trans (Complex.re_le_norm _) (abs_trace_le_traceNorm _)
    rw [helstromError, traceDistance_eq_half_traceNorm]
    linarith

/-- **Pure-Mixed Helstrom Error Sandwich (Eq. 5):**
    `¼ ⟨v|ρ|v⟩ ≤ ½ (1 - √(1 - ⟨v|ρ|v⟩)) ≤ P_e(ρ, |v⟩⟨v|) ≤ ½ ⟨v|ρ|v⟩`. -/
theorem pure_mixed_helstrom_sandwich {d : ℕ} (ρ : DensityMatrix d)
    (v : Fin d → ℂ) (hv : vecNormSq v = 1) :
    (1 / 4 : ℝ) * (vecInner v (ρ.mat.mulVec v)).re ≤
      (1 / 2 : ℝ) * (1 - Real.sqrt (1 - (vecInner v (ρ.mat.mulVec v)).re)) ∧
    (1 / 2 : ℝ) * (1 - Real.sqrt (1 - (vecInner v (ρ.mat.mulVec v)).re)) ≤
      helstromError ρ (pureState v hv) ∧
    helstromError ρ (pureState v hv) ≤ (1 / 2 : ℝ) * (vecInner v (ρ.mat.mulVec v)).re := by
  have hρv_nn : 0 ≤ (vecInner v (ρ.mat.mulVec v)).re :=
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 v)).1
  have hF : rootFidelity ρ (pureState v hv) = Real.sqrt (vecInner v (ρ.mat.mulVec v)).re := by
    rw [rootFidelity_symm, rootFidelity_pure_mixed v hv ρ]
  have hF2 : rootFidelity ρ (pureState v hv) ^ 2 = (vecInner v (ρ.mat.mulVec v)).re := by
    rw [hF, Real.sq_sqrt hρv_nn]
  have hfvdg := fuchs_van_de_graaf ρ (pureState v hv)
  refine ⟨by rw [← hF2]; exact hfvdg.1, by rw [← hF2]; exact hfvdg.2.1, ?_⟩
  let M : Matrix (Fin d) (Fin d) ℂ := 1 - (pureState v hv).mat
  have h1M : (1 - M).PosSemidef := by
    have : 1 - M = (pureState v hv).mat := by simp [M]
    rw [this]; exact (pureState v hv).posSemidef
  have hM : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub (pureState v hv).posSemidef.isHermitian, fun x => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have h1 : star x ⬝ᵥ x = (vecNormSq x : ℂ) := by simpa [dotProduct, vecInner] using vecInner_self x
    have h2 : star x ⬝ᵥ (pureState v hv).mat.mulVec x = ((‖vecInner v x‖ ^ 2 : ℝ) : ℂ) := by
      have h3 : star x ⬝ᵥ (pureState v hv).mat.mulVec x = star (vecInner v x) * vecInner v x := by
        simp only [dotProduct, Matrix.mulVec, pureState, Matrix.of_apply, vecInner,
          star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h3, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [h1, h2, ← Complex.ofReal_sub, Complex.zero_le_real]
    have hcs := vecInner_cauchy_schwarz v x
    rw [hv, one_mul] at hcs
    linarith
  have hle := helstromError_le_of_povm ρ (pureState v hv) M hM h1M
  have htr1 : ((1 - M) * ρ.mat).trace.re = (vecInner v (ρ.mat.mulVec v)).re := by
    have h1 : 1 - M = vecOuter v v := by ext i j; simp [M, pureState, vecOuter]
    rw [h1, Matrix.trace_mul_comm, vecOuter_mul_trace]
  have htr2 : (M * (pureState v hv).mat).trace.re = 0 := by
    change ((1 - (pureState v hv).mat) * (pureState v hv).mat).trace.re = 0
    rw [Matrix.sub_mul, Matrix.one_mul, pureState_mul_self v hv, sub_self,
      Matrix.trace_zero, Complex.zero_re]
  rw [htr1, htr2, add_zero] at hle
  exact hle

/-! ### 4. State Quantum Chernoff Divergence -/

/-- Extended negative logarithm `-ln : ℝ → EReal` with `-ln x = +∞` for `x ≤ 0`. -/
noncomputable def negLogEReal (x : ℝ) : EReal :=
  if x ≤ 0 then ⊤ else ((-Real.log x : ℝ) : EReal)

/-- Quantum Chernoff overlap `Q_s(ρ ‖ σ) = Tr(ρ^s σ^{1-s})` via spectral decompositions. -/
noncomputable def stateChernoffQ {d : ℕ} (s : ℝ) (ρ σ : DensityMatrix d) : ℝ :=
  let hρ := ρ.posSemidef.isHermitian
  let hσ := σ.posSemidef.isHermitian
  let u : Fin d → Fin d → ℂ := fun i k => (hρ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) k i
  let v : Fin d → Fin d → ℂ := fun j k => (hσ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) k j
  ∑ i : Fin d, ∑ j : Fin d,
    (hρ.eigenvalues i) ^ s * (hσ.eigenvalues j) ^ (1 - s) * ‖vecInner (u i) (v j)‖ ^ 2

/-- State quantum Chernoff divergence `C_Ch(ρ, σ) = -ln inf_{s ∈ (0, 1)} Q_s(ρ ‖ σ)` in `EReal`. -/
noncomputable def stateChernoff {d : ℕ} (ρ σ : DensityMatrix d) : EReal :=
  negLogEReal (sInf { r : ℝ | ∃ s : ℝ, 0 < s ∧ s < 1 ∧ r = stateChernoffQ s ρ σ })

lemma stateChernoffQ_nonneg {d : ℕ} (s : ℝ) (ρ σ : DensityMatrix d) :
    0 ≤ stateChernoffQ s ρ σ := by
  unfold stateChernoffQ
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  refine mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
  · exact Real.rpow_nonneg (ρ.posSemidef.eigenvalues_nonneg i) s
  · exact Real.rpow_nonneg (σ.posSemidef.eigenvalues_nonneg j) (1 - s)

lemma stateChernoffQ_half_le_rootFidelity {d : ℕ} (ρ σ : DensityMatrix d) :
    stateChernoffQ (1 / 2 : ℝ) ρ σ ≤ rootFidelity ρ σ := by
  have hQ_eq : stateChernoffQ (1 / 2 : ℝ) ρ σ = (CFC.sqrt ρ.mat * CFC.sqrt σ.mat).trace.re := by
    rw [cfc_sqrt_spectral ρ.posSemidef, cfc_sqrt_spectral σ.posSemidef]
    set hρ := ρ.posSemidef.isHermitian
    set hσ := σ.posSemidef.isHermitian
    set U : Matrix (Fin d) (Fin d) ℂ := hρ.eigenvectorUnitary.val
    set V : Matrix (Fin d) (Fin d) ℂ := hσ.eigenvectorUnitary.val
    set Dρ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i) : ℂ))
    set Dσ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun j => (Real.sqrt (hσ.eigenvalues j) : ℂ))
    have htr1 : (U * Dρ * Uᴴ * (V * Dσ * Vᴴ)).trace = (Dρ * (Uᴴ * V) * Dσ * (Vᴴ * U)).trace := by
      have hassoc : U * Dρ * Uᴴ * (V * Dσ * Vᴴ) = U * (Dρ * (Uᴴ * V) * Dσ * Vᴴ) := by
        simp [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    have htr2 : (Dρ * (Uᴴ * V) * Dσ * (Vᴴ * U)).trace =
        ∑ i : Fin d, ∑ j : Fin d,
          ((Real.sqrt (hρ.eigenvalues i) * Real.sqrt (hσ.eigenvalues j) *
            ‖vecInner (fun k => U k i) (fun k => V k j)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hL : (Dρ * (Uᴴ * V) * Dσ) i j =
          (Real.sqrt (hρ.eigenvalues i) : ℂ) * (Uᴴ * V) i j * (Real.sqrt (hσ.eigenvalues j) : ℂ) := by
        simp [Dρ, Dσ, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hL]
      have huv : (Uᴴ * V) i j = vecInner (fun k => U k i) (fun k => V k j) := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vecInner]
      have hvu : (Vᴴ * U) j i = star (vecInner (fun k => U k i) (fun k => V k j)) := by
        rw [← huv]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul, mul_comm]
      rw [huv, hvu]
      have hnorm : vecInner (fun k => U k i) (fun k => V k j) *
          star (vecInner (fun k => U k i) (fun k => V k j)) =
          ((‖vecInner (fun k => U k i) (fun k => V k j)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc (Real.sqrt (hρ.eigenvalues i) : ℂ) * vecInner (fun k => U k i) (fun k => V k j) *
            (Real.sqrt (hσ.eigenvalues j) : ℂ) * star (vecInner (fun k => U k i) (fun k => V k j))
          = (Real.sqrt (hρ.eigenvalues i) : ℂ) * (Real.sqrt (hσ.eigenvalues j) : ℂ) *
            (vecInner (fun k => U k i) (fun k => V k j) *
              star (vecInner (fun k => U k i) (fun k => V k j))) := by ring
        _ = _ := by rw [hnorm]; push_cast; ring
    rw [htr1, htr2, Complex.re_sum]
    unfold stateChernoffQ
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_re, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow (hρ.eigenvalues i), Real.sqrt_eq_rpow (hσ.eigenvalues j)]
  rw [hQ_eq]
  exact le_trans (Complex.re_le_norm _) (abs_trace_le_traceNorm _)

end InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
