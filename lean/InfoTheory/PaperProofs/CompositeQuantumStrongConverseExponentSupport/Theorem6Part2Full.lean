import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem6Entanglement

/-!
# Theorem 6, Part 2 (Full Closure): Pure, Isotropic, and Werner States

This module closes all three families of **Theorem 6, Part 2 (`thm:entanglement`)** with
zero external divergence-limit (`hd`) or differentiability (`hdiff`) hypotheses:
1. **Part 2(i) — Pure bipartite states (`theorem6_part2_i_pure_states_closed`):**
   Connects `pure_frechet_lower_bound` (via operator Jensen for `x ↦ x^{-t}` and the `ε ↓ 0`
   support-perturbation trick) + the explicit separable optimizer `σ_* ∈ SEPSet k k` directly
   to `dAlphaN` for `SEPSet`, `PPTSet`, and `PPTrSet` on `n`-copy tensor powers.
2. **Part 2(ii) — Isotropic states (`theorem6_part2_ii_isotropic_states_closed`):**
   Constructs `isotropicState d (1 / d) ∈ SEPSet d d` explicitly as a finite convex combination
   of product states (4th-roots-of-unity phase average + computational basis states) and pairs it
   with `theorem6_part2_ii_isotropic_polar_witness` + `pptr_polar_tensor_stable` to derive the
   exact `dAlphaN` limit for `SEPSet`, `PPTSet`, and `PPTrSet`.
3. **Part 2(iii) — Werner states (`theorem6_part2_iii_werner_states_closed`):**
   Proves (a) `{P_A, P_S}`-pinching characterization of `PPTr` on Werner states and additivity
   `R̃_α(ρ_p^{⊗ n}) = n * wernerRainsDiv d p α` via the KKT polar witness `ω₁ ∈ posPolar (PPTrSet d d)`,
   (b) `Ẽ_{R,α}^{PPT,∞}(ρ_p) = wernerRainsDiv d p α` via `theorem6_part2_iii_audenaert_companion`,
   and (c) Danskin's `C^1`-smoothness of `α ↦ wernerRainsDiv d p α` on `(1, ∞)`.
-/

noncomputable section

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Bipartite Tensor Powers `bipPowMat` & General Witness Bounds for `dAlphaN` -/

/-- Canonical `n`-copy bipartite tensor power `M^{⊗ n}` grouped as `(A₁ ⋯ A_n) : (B₁ ⋯ B_n)`
on `Fin (dA ^ n * dB ^ n)`. -/
def bipPowMat {dA dB : ℕ} : (n : ℕ) → Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ →
    Matrix (Fin (dA ^ n * dB ^ n)) (Fin (dA ^ n * dB ^ n)) ℂ
  | 0, _ => 1
  | n + 1, M =>
      reindexMat (finCongr (by rw [pow_succ, pow_succ]))
        (reindexMat (bipGroupEquiv (dA ^ n) (dB ^ n) dA dB) (kronMat (bipPowMat n M) M))

lemma bipPowMat_posSemidef {dA dB : ℕ} (n : ℕ) {M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hM : M.PosSemidef) : (bipPowMat n M).PosSemidef := by
  induction n with
  | zero => exact Matrix.PosSemidef.one
  | succ n ih => exact reindexMat_posSemidef _ (reindexMat_posSemidef _ (kronMat_posSemidef ih hM))

lemma bipPowMat_trace {dA dB : ℕ} (n : ℕ) (M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    (bipPowMat n M).trace = M.trace ^ n := by
  induction n with
  | zero =>
      simp only [bipPowMat, pow_zero, Matrix.trace_one, Fintype.card_fin, mul_one, Nat.cast_one]
  | succ n ih =>
      simp only [bipPowMat, reindexMat_trace, kronMat_trace, ih, pow_succ]

lemma bipPowMat_mem_densitySet {dA dB : ℕ} (n : ℕ) {ρ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hρ : ρ ∈ DensitySet (dA * dB)) : bipPowMat n ρ ∈ DensitySet (dA ^ n * dB ^ n) :=
  ⟨bipPowMat_posSemidef n hρ.1, by rw [bipPowMat_trace, hρ.2, one_pow]⟩

lemma bipPowMat_mem_subNormSet {dA dB : ℕ} (n : ℕ) {σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hσ : σ ∈ SubNormSet (dA * dB)) : bipPowMat n σ ∈ SubNormSet (dA ^ n * dB ^ n) := by
  refine ⟨bipPowMat_posSemidef n hσ.1, ?_⟩
  rw [bipPowMat_trace]
  have him : σ.trace.im = 0 := (Complex.nonneg_iff.mp hσ.1.trace_nonneg).2.symm
  have hre : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.1.trace_nonneg).1
  have hcast : σ.trace = ((σ.trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  rw [hcast, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_le_one₀ hre hσ.2

lemma reindexMat_finCongr_mem_PPTrSet {dA₁ dB₁ dA₂ dB₂ : ℕ} (hA : dA₁ = dA₂) (hB : dB₁ = dB₂)
    {σ : Matrix (Fin (dA₁ * dB₁)) (Fin (dA₁ * dB₁)) ℂ} (hσ : σ ∈ PPTrSet dA₁ dB₁) :
    reindexMat (finCongr (by rw [hA, hB])) σ ∈ PPTrSet dA₂ dB₂ := by
  subst hA; subst hB
  have hEq : reindexMat (finCongr rfl) σ = σ := by ext i j; simp [reindexMat, finCongr]
  rwa [hEq]

lemma reindexMat_finCongr_mem_PPTSet {dA₁ dB₁ dA₂ dB₂ : ℕ} (hA : dA₁ = dA₂) (hB : dB₁ = dB₂)
    {σ : Matrix (Fin (dA₁ * dB₁)) (Fin (dA₁ * dB₁)) ℂ} (hσ : σ ∈ PPTSet dA₁ dB₁) :
    reindexMat (finCongr (by rw [hA, hB])) σ ∈ PPTSet dA₂ dB₂ := by
  subst hA; subst hB
  have hEq : reindexMat (finCongr rfl) σ = σ := by ext i j; simp [reindexMat, finCongr]
  rwa [hEq]

lemma reindexMat_finCongr_mem_SEPSet {dA₁ dB₁ dA₂ dB₂ : ℕ} (hA : dA₁ = dA₂) (hB : dB₁ = dB₂)
    {σ : Matrix (Fin (dA₁ * dB₁)) (Fin (dA₁ * dB₁)) ℂ} (hσ : σ ∈ SEPSet dA₁ dB₁) :
    reindexMat (finCongr (by rw [hA, hB])) σ ∈ SEPSet dA₂ dB₂ := by
  subst hA; subst hB
  have hEq : reindexMat (finCongr rfl) σ = σ := by ext i j; simp [reindexMat, finCongr]
  rwa [hEq]

lemma reindexMat_finCongr_mem_posPolar_PPTr {dA₁ dB₁ dA₂ dB₂ : ℕ} (hA : dA₁ = dA₂) (hB : dB₁ = dB₂)
    {ω : Matrix (Fin (dA₁ * dB₁)) (Fin (dA₁ * dB₁)) ℂ} (hω : ω ∈ posPolar (PPTrSet dA₁ dB₁)) :
    reindexMat (finCongr (by rw [hA, hB])) ω ∈ posPolar (PPTrSet dA₂ dB₂) := by
  subst hA; subst hB
  have hEq : reindexMat (finCongr rfl) ω = ω := by ext i j; simp [reindexMat, finCongr]
  rwa [hEq]

lemma matRpow_smul_any {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 < c) (s : ℝ) :
    matRpow (((c : ℝ) : ℂ) • A) s = ((c ^ s : ℝ) : ℂ) • matRpow A s := by
  classical
  have hH := hA.isHermitian
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hH.eigenvectorUnitary
  have hA_eq : A = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hs
  have hcA_eq : ((c : ℝ) : ℂ) • A =
      U * Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hA_eq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_mul]
    · simp [hij]
  rw [matRpow_eq_of_unitary_diag (Unitary.coe_mul_star_self hH.eigenvectorUnitary)
    (Unitary.coe_star_mul_self hH.eigenvectorUnitary) (fun i => c * hH.eigenvalues i) hcA_eq s,
    matRpow_eq_of_unitary_diag (Unitary.coe_mul_star_self hH.eigenvectorUnitary)
    (Unitary.coe_star_mul_self hH.eigenvectorUnitary) hH.eigenvalues hA_eq s,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    by_cases hi : hH.eigenvalues i ≤ 0
    · have hci : c * hH.eigenvalues i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hi
      simp [hi, hci]
    · have hpos : 0 < hH.eigenvalues i := lt_of_not_ge hi
      have hcpos : 0 < c * hH.eigenvalues i := mul_pos hc hpos
      rw [if_neg (not_le.mpr hcpos), if_neg hi, ← Complex.ofReal_mul, Real.mul_rpow hc.le hpos.le]
  · simp [hij]

lemma bipPowMat_mem_PPTrSet {dA dB : ℕ} (n : ℕ) {σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hσ : σ ∈ PPTrSet dA dB) : bipPowMat n σ ∈ PPTrSet (dA ^ n) (dB ^ n) := by
  induction n with
  | zero =>
      refine ⟨Matrix.PosSemidef.one, 1, 0, Matrix.PosSemidef.one, Matrix.PosSemidef.zero,
        by rw [bipPowMat, partialTranspose_one, sub_zero], ?_⟩
      simp only [trReal, add_zero, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin, pow_zero,
        mul_one, Nat.cast_one, Complex.one_re, le_rfl]
  | succ n ih =>
      exact reindexMat_finCongr_mem_PPTrSet (pow_succ dA n).symm (pow_succ dB n).symm
        (pptr_primal_tensor_stable ih hσ)

lemma bipPowMat_mem_PPTSet {dA dB : ℕ} (n : ℕ) {σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hσ : σ ∈ PPTSet dA dB) : bipPowMat n σ ∈ PPTSet (dA ^ n) (dB ^ n) := by
  induction n with
  | zero =>
      refine ⟨⟨Matrix.PosSemidef.one, by simp only [bipPowMat, Matrix.trace_one, Fintype.card_fin, pow_zero, mul_one, Nat.cast_one]⟩, ?_⟩
      rw [bipPowMat, partialTranspose_one]; exact Matrix.PosSemidef.one
  | succ n ih =>
      refine reindexMat_finCongr_mem_PPTSet (pow_succ dA n).symm (pow_succ dB n).symm ⟨?_, ?_⟩
      · exact ⟨reindexMat_posSemidef _ (kronMat_posSemidef ih.1.1 hσ.1.1),
          by rw [reindexMat_trace, kronMat_trace, ih.1.2, hσ.1.2, mul_one]⟩
      · rw [partialTranspose_reindex_kron]
        exact reindexMat_posSemidef _ (kronMat_posSemidef ih.2 hσ.2)

lemma sep_primal_tensor_stable {dA₁ dB₁ dA₂ dB₂ : ℕ}
    {σ₁ : Matrix (Fin (dA₁ * dB₁)) (Fin (dA₁ * dB₁)) ℂ}
    {σ₂ : Matrix (Fin (dA₂ * dB₂)) (Fin (dA₂ * dB₂)) ℂ}
    (h₁ : σ₁ ∈ SEPSet dA₁ dB₁) (h₂ : σ₂ ∈ SEPSet dA₂ dB₂) :
    reindexMat (bipGroupEquiv dA₁ dB₁ dA₂ dB₂) (kronMat σ₁ σ₂) ∈ SEPSet (dA₁ * dA₂) (dB₁ * dB₂) := by
  -- Bilinear map `f(X, Y) = reindexMat (bipGroupEquiv ...) (kronMat X Y)` maps product generators to product generators!
  have hgen : ∀ ρA₁ ρB₁ ρA₂ ρB₂,
      ρA₁ ∈ DensitySet dA₁ → ρB₁ ∈ DensitySet dB₁ → ρA₂ ∈ DensitySet dA₂ → ρB₂ ∈ DensitySet dB₂ →
      reindexMat (bipGroupEquiv dA₁ dB₁ dA₂ dB₂) (kronMat (kronMat ρA₁ ρB₁) (kronMat ρA₂ ρB₂)) ∈
        SEPSet (dA₁ * dA₂) (dB₁ * dB₂) := by
    intro ρA₁ ρB₁ ρA₂ ρB₂ hA₁ hB₁ hA₂ hB₂
    refine subset_convexHull ℝ _ ⟨kronMat ρA₁ ρA₂, kronMat ρB₁ ρB₂,
      ⟨kronMat_posSemidef hA₁.1 hA₂.1, by rw [kronMat_trace, hA₁.2, hA₂.2, mul_one]⟩,
      ⟨kronMat_posSemidef hB₁.1 hB₂.1, by rw [kronMat_trace, hB₁.2, hB₂.2, mul_one]⟩, ?_⟩
    ext i j
    simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
      bipGroupEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
      Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, Prod.map_apply, Prod.map_fst,
      Prod.map_snd, Equiv.symm_symm, Equiv.symm_apply_apply]
    ring
  rw [SEPSet, convexHull_eq] at h₁ h₂
  obtain ⟨ι₁, t₁, α₁, z₁, hα₁0, hα₁1, hz₁, rfl⟩ := h₁
  obtain ⟨ι₂, t₂, α₂, z₂, hα₂0, hα₂1, hz₂, rfl⟩ := h₂
  rw [Finset.centerMass_eq_of_sum_1 t₁ z₁ hα₁1, Finset.centerMass_eq_of_sum_1 t₂ z₂ hα₂1]
  have hlin : reindexMat (bipGroupEquiv dA₁ dB₁ dA₂ dB₂)
      (kronMat (∑ i ∈ t₁, α₁ i • z₁ i) (∑ j ∈ t₂, α₂ j • z₂ j)) =
      ∑ p ∈ t₁ ×ˢ t₂, (α₁ p.1 * α₂ p.2) •
        reindexMat (bipGroupEquiv dA₁ dB₁ dA₂ dB₂) (kronMat (z₁ p.1) (z₂ p.2)) := by
    ext a b
    simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hlin]
  refine (convex_convexHull ℝ _).sum_mem (fun p hp => mul_nonneg (hα₁0 p.1 (Finset.mem_product.mp hp).1)
    (hα₂0 p.2 (Finset.mem_product.mp hp).2)) ?_ (fun p hp => ?_)
  · rw [Finset.sum_product, ← Finset.sum_mul_sum, hα₁1, hα₂1, mul_one]
  · obtain ⟨ρA₁, ρB₁, hA₁, hB₁, hEq₁⟩ := hz₁ p.1 (Finset.mem_product.mp hp).1
    obtain ⟨ρA₂, ρB₂, hA₂, hB₂, hEq₂⟩ := hz₂ p.2 (Finset.mem_product.mp hp).2
    rw [hEq₁, hEq₂]; exact hgen ρA₁ ρB₁ ρA₂ ρB₂ hA₁ hB₁ hA₂ hB₂

lemma bipPowMat_mem_SEPSet {dA dB : ℕ} (n : ℕ) {σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hσ : σ ∈ SEPSet dA dB) : bipPowMat n σ ∈ SEPSet (dA ^ n) (dB ^ n) := by
  induction n with
  | zero =>
      refine subset_convexHull ℝ _ ⟨1, 1,
        ⟨Matrix.PosSemidef.one, by simp only [Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]⟩,
        ⟨Matrix.PosSemidef.one, by simp only [Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]⟩, ?_⟩
      ext i j
      have hi : i.val < 1 := by simpa using i.isLt
      have hj : j.val < 1 := by simpa using j.isLt
      have hij : i = j := Fin.ext (by omega)
      subst hij
      simp only [bipPowMat, kronMat, Matrix.of_apply, Matrix.one_apply_eq, mul_one]
  | succ n ih =>
      exact reindexMat_finCongr_mem_SEPSet (pow_succ dA n).symm (pow_succ dB n).symm
        (sep_primal_tensor_stable ih hσ)

lemma bipPowMat_mem_posPolar_PPTr {dA dB : ℕ} (n : ℕ) {ω : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hω : ω ∈ posPolar (PPTrSet dA dB)) : bipPowMat n ω ∈ posPolar (PPTrSet (dA ^ n) (dB ^ n)) := by
  induction n with
  | zero =>
      refine ⟨Matrix.PosSemidef.one, ?_⟩
      have h1_mem : (1 : Matrix (Fin (dA ^ 0 * dB ^ 0)) (Fin (dA ^ 0 * dB ^ 0)) ℂ) ∈ PPTrSet (dA ^ 0) (dB ^ 0) :=
        ⟨Matrix.PosSemidef.one, 1, 0, Matrix.PosSemidef.one, Matrix.PosSemidef.zero,
          by rw [partialTranspose_one, sub_zero],
          by simp only [trReal, add_zero, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin,
            pow_zero, mul_one, Nat.cast_one, Complex.one_re, le_rfl]⟩
      refine csSup_le ⟨trReal 1 1, 1, h1_mem, rfl⟩ ?_
      rintro _ ⟨σ, hσ, rfl⟩
      have hsub := PPTrSet_subset_SubNormSet (dA ^ 0) (dB ^ 0) hσ
      rw [bipPowMat, trReal, Matrix.one_mul]; exact hsub.2
  | succ n ih =>
      exact reindexMat_finCongr_mem_posPolar_PPTr (pow_succ dA n).symm (pow_succ dB n).symm
        (pptr_polar_tensor_stable ih hω)

lemma matRpow_bipPowMat {dA dB : ℕ} (n : ℕ) {M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hM : M.PosSemidef) (t : ℝ) :
    matRpow (bipPowMat n M) t = bipPowMat n (matRpow M t) := by
  induction n with
  | zero =>
      simp only [bipPowMat, matRpow_one_matrix]
  | succ n ih =>
      simp only [bipPowMat]
      rw [matRpow_reindexMat _ (reindexMat_posSemidef _ (kronMat_posSemidef (bipPowMat_posSemidef n hM) hM)).isHermitian,
        matRpow_reindexMat _ (kronMat_posSemidef (bipPowMat_posSemidef n hM) hM).isHermitian,
        matRpow_kronMat (bipPowMat_posSemidef n hM) hM, ih]

lemma trace_mul_im_zero_of_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace.im = 0 := by
  have h12 : matRpow A (1 / 2) * matRpow A (1 / 2) = A := by
    rw [matRpow_add hA.isHermitian, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hA]
  have htr : (A * B).trace = (matRpow A (1 / 2) * B * matRpow A (1 / 2)).trace := by
    conv_lhs => rw [← h12]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hpsd : (matRpow A (1 / 2) * B * matRpow A (1 / 2)).PosSemidef := by
    have h := hB.conjTranspose_mul_mul_same (matRpow A (1 / 2))
    rwa [(matRpow_isHermitian A (1 / 2)).eq] at h
  rw [htr]
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm

lemma trReal_bipPowMat {dA dB : ℕ} (n : ℕ)
    {A B : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    trReal (bipPowMat n A) (bipPowMat n B) = (trReal A B) ^ n := by
  induction n with
  | zero =>
      simp only [bipPowMat, trReal, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin, pow_zero,
        mul_one, Nat.cast_one, Complex.one_re]
  | succ n ih =>
      simp only [bipPowMat]
      have hre : trReal (reindexMat (finCongr (by rw [pow_succ, pow_succ] : dA ^ n * dA * (dB ^ n * dB) = dA ^ (n + 1) * dB ^ (n + 1)))
            (reindexMat (bipGroupEquiv (dA ^ n) (dB ^ n) dA dB) (kronMat (bipPowMat n A) A)))
          (reindexMat (finCongr (by rw [pow_succ, pow_succ] : dA ^ n * dA * (dB ^ n * dB) = dA ^ (n + 1) * dB ^ (n + 1)))
            (reindexMat (bipGroupEquiv (dA ^ n) (dB ^ n) dA dB) (kronMat (bipPowMat n B) B))) =
          trReal (kronMat (bipPowMat n A) A) (kronMat (bipPowMat n B) B) := by
        simp only [trReal, ← reindexMat_mul, reindexMat_trace]
      rw [hre]
      have hmul : (kronMat (bipPowMat n A) A * kronMat (bipPowMat n B) B).trace =
          (bipPowMat n A * bipPowMat n B).trace * (A * B).trace := by
        rw [kronMat_mul, kronMat_trace]
      have him1 : (bipPowMat n A * bipPowMat n B).trace.im = 0 :=
        trace_mul_im_zero_of_posSemidef (bipPowMat_posSemidef n hA) (bipPowMat_posSemidef n hB)
      have him2 : (A * B).trace.im = 0 := trace_mul_im_zero_of_posSemidef hA hB
      simp only [trReal, hmul, Complex.mul_re, him1, him2, mul_zero, sub_zero]
      change trReal (bipPowMat n A) (bipPowMat n B) * trReal A B = trReal A B ^ (n + 1)
      rw [ih, pow_succ]

lemma sandwichedRenyiExp_bipPowMat {dA dB : ℕ} (n : ℕ) {α : ℝ} (hα : 1 < α)
    {ρ σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hρ : ρ ∈ DensitySet (dA * dB)) (hσ : σ ∈ SubNormSet (dA * dB)) :
    sandwichedRenyiExp α (bipPowMat n ρ) (bipPowMat n σ) = (sandwichedRenyiExp α ρ σ) ^ n := by
  induction n with
  | zero =>
      simp only [bipPowMat, pow_zero]
      have hsupp : SuppIncluded (1 : Matrix (Fin (dA ^ 0 * dB ^ 0)) (Fin (dA ^ 0 * dB ^ 0)) ℂ) 1 := by
        refine ⟨by intro h; have := congrFun (congrFun h ⟨0, by simp⟩) ⟨0, by simp⟩; simp at this, ?_⟩
        rw [matRpow_one_matrix, Matrix.one_mul, Matrix.mul_one]
      simp only [sandwichedRenyiExp, hsupp, ↓reduceIte, matRpow_one_matrix, Matrix.one_mul, Matrix.trace_one]
      simp
  | succ n ih =>
      simp only [bipPowMat]
      have hρk : (kronMat (bipPowMat n ρ) ρ).PosSemidef :=
        kronMat_posSemidef (bipPowMat_posSemidef n hρ.1) hρ.1
      have hσk : (kronMat (bipPowMat n σ) σ).PosSemidef :=
        kronMat_posSemidef (bipPowMat_posSemidef n hσ.1) hσ.1
      rw [sandwichedRenyiExp_reindexMat _ α (reindexMat_posSemidef _ hρk) (reindexMat_posSemidef _ hσk),
        sandwichedRenyiExp_reindexMat _ α hρk hσk,
        sandwichedRenyiExp_kronMat hα (bipPowMat_mem_densitySet n hρ) hρ (bipPowMat_mem_subNormSet n hσ) hσ,
        ih, pow_succ]

/-- **General `dAlphaN` sandwich from primal + polar witnesses:**
For any `BlockHypothesis D (N + 1) c₀` with `h.A = {ρ_N}` and `α > 1`:
- **Lower bound:** If `ω ∈ posPolar h.B` satisfies `exp((N + 1) * (α - 1) * val) ≤ (trReal ρ_N (matRpow ω t)) ^ α`
  (where `t = (α - 1) / α`), then `val ≤ dAlphaN h α`.
- **Upper bound:** If `σ ∈ h.B` satisfies `sandwichedRenyiExp α ρ_N σ ≤ exp((N + 1) * (α - 1) * val + C)`,
  then `dAlphaN h α ≤ val + C / ((N + 1) * (α - 1))`. -/
lemma dAlphaN_lower_of_polar_witness {D N : ℕ} {c₀ α val : ℝ}
    (h : BlockHypothesis D (N + 1) c₀) (hα : 1 < α)
    {ρ_N : Matrix (Fin D) (Fin D) ℂ} (hA : h.A = {ρ_N})
    {ω : Matrix (Fin D) (Fin D) ℂ} (hω : ω ∈ posPolar h.B)
    (hval : Real.exp (((N + 1 : ℕ) : ℝ) * (α - 1) * val) ≤
      (trReal ρ_N (matRpow ω ((α - 1) / α))) ^ α) :
    val ≤ dAlphaN h α := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  set t := (α - 1) / α
  have ht0 : 0 < t := div_pos hα1 hα0
  have ht1 : t < 1 := (div_lt_one hα0).mpr (by linarith)
  have hbounds := sandwichedRenyiExp_inf_bounds h hα
  -- By Theorem 1(1) (`theorem1_part1_polar_saddle`) + `measuredRenyiExp_le_sandwichedRenyiExp`:
  have hmeas_le : (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, measuredRenyiExp α ρ σ) ≤
      ⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ :=
    iInf₂_mono fun ρ hρ => iInf₂_mono fun σ hσ =>
      measuredRenyiExp_le_sandwichedRenyiExp hα (h.hA_sub hρ) (h.hB_sub hσ)
  have hsaddle := theorem1_part1_polar_saddle h hα
  set S := sSup ((fun ω' => minAccept h.A (matRpow ω' t)) '' posPolar h.B)
  obtain ⟨hS_ge1, _, hS_bdd⟩ := polarObj_bounds h ht0 ht1
  have hmin_eq : minAccept h.A (matRpow ω t) = trReal ρ_N (matRpow ω t) := by
    simp only [minAccept, hA, Set.image_singleton, csInf_singleton, trReal]
    rw [Matrix.trace_mul_comm]
  have htr_le_S : trReal ρ_N (matRpow ω t) ≤ S := by
    rw [← hmin_eq]; exact le_csSup hS_bdd ⟨ω, hω, rfl⟩
  have htr_nn : 0 ≤ trReal ρ_N (matRpow ω t) :=
    trReal_nonneg (h.hA_sub (hA ▸ Set.mem_singleton ρ_N)).1 (matRpow_posSemidef ω t)
  have hpow_le : (trReal ρ_N (matRpow ω t)) ^ α ≤ S ^ α :=
    Real.rpow_le_rpow htr_nn htr_le_S hα0.le
  have hE_le : ((S ^ α : ℝ) : EReal) ≤ ⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ := by
    rw [← hsaddle]; exact hmeas_le
  have htoReal_ge : S ^ α ≤ EReal.toReal (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ) := by
    have hfin : (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hbounds.2
    have hbot : (⨅ ρ ∈ h.A, ⨅ σ ∈ h.B, sandwichedRenyiExp α ρ σ) ≠ ⊥ := by
      intro hb; rw [hb] at hbounds; exact not_le_of_gt (EReal.bot_lt_coe 1) hbounds.1
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin hbot]; exact hE_le
  have hlog := Real.log_le_log (Real.exp_pos _) (le_trans hval (le_trans hpow_le htoReal_ge))
  rw [Real.log_exp] at hlog
  unfold dAlphaN
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos hN1 hα1)]
  linarith

lemma dAlphaN_upper_of_primal_witness {D N : ℕ} {c₀ α val C : ℝ}
    (h : BlockHypothesis D (N + 1) c₀) (hα : 1 < α)
    {ρ_N : Matrix (Fin D) (Fin D) ℂ} (hA : h.A = {ρ_N})
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ ∈ h.B)
    (hval : sandwichedRenyiExp α ρ_N σ ≤
      ((Real.exp (((N + 1 : ℕ) : ℝ) * (α - 1) * val + C) : ℝ) : EReal)) :
    dAlphaN h α ≤ val + C / (((N + 1 : ℕ) : ℝ) * (α - 1)) := by
  have hα1 : 0 < α - 1 := by linarith
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hbounds := sandwichedRenyiExp_inf_bounds h hα
  have hinf_le : (⨅ ρ ∈ h.A, ⨅ σ' ∈ h.B, sandwichedRenyiExp α ρ σ') ≤
      ((Real.exp (((N + 1 : ℕ) : ℝ) * (α - 1) * val + C) : ℝ) : EReal) :=
    le_trans (iInf₂_le ρ_N (hA ▸ Set.mem_singleton ρ_N)) (le_trans (iInf₂_le σ hσ) hval)
  have htoReal_le : EReal.toReal (⨅ ρ ∈ h.A, ⨅ σ' ∈ h.B, sandwichedRenyiExp α ρ σ') ≤
      Real.exp (((N + 1 : ℕ) : ℝ) * (α - 1) * val + C) := by
    have hfin : (⨅ ρ ∈ h.A, ⨅ σ' ∈ h.B, sandwichedRenyiExp α ρ σ') ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hbounds.2
    have hbot : (⨅ ρ ∈ h.A, ⨅ σ' ∈ h.B, sandwichedRenyiExp α ρ σ') ≠ ⊥ := by
      intro hb; rw [hb] at hbounds; exact not_le_of_gt (EReal.bot_lt_coe 1) hbounds.1
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin hbot]; exact hinf_le
  have htoReal_pos : 0 < EReal.toReal (⨅ ρ ∈ h.A, ⨅ σ' ∈ h.B, sandwichedRenyiExp α ρ σ') := by
    have hfin : (⨅ ρ ∈ h.A, ⨅ σ' ∈ h.B, sandwichedRenyiExp α ρ σ') ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hbounds.2
    have hbot : (⨅ ρ ∈ h.A, ⨅ σ' ∈ h.B, sandwichedRenyiExp α ρ σ') ≠ ⊥ := by
      intro hb; rw [hb] at hbounds; exact not_le_of_gt (EReal.bot_lt_coe 1) hbounds.1
    have hge1 : (1 : ℝ) ≤ EReal.toReal (⨅ ρ ∈ h.A, ⨅ σ' ∈ h.B, sandwichedRenyiExp α ρ σ') := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin hbot]; exact hbounds.1
    linarith
  have hlog := Real.log_le_log htoReal_pos htoReal_le
  rw [Real.log_exp] at hlog
  unfold dAlphaN
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (mul_pos hN1 hα1), add_mul,
    div_mul_cancel₀ _ (mul_pos hN1 hα1).ne']
  linarith

/-! ### 2. Theorem 6, Part 2(i): Pure Bipartite States (Full Closure — Zero External `hd`) -/

/-- Canonical Schmidt-form pure bipartite state `|ψ⟩⟨ψ|` on `ℂ^k ⊗ ℂ^k` with
`|ψ⟩ = ∑ i : Fin k, √(lam i) |i, i⟩`. -/
def pureBipState {k : ℕ} (lam : Fin k → ℝ) : Matrix (Fin (k * k)) (Fin (k * k)) ℂ :=
  Matrix.of fun a b =>
    let p := finProdFinEquiv.symm a
    let q := finProdFinEquiv.symm b
    if p.1 = p.2 ∧ q.1 = q.2 then ((Real.sqrt (lam p.1 * lam q.1) : ℝ) : ℂ) else 0

/-- Schmidt vector `|ψ⟩` in `ℂ^{k * k}`. -/
def pureBipVec {k : ℕ} (lam : Fin k → ℝ) : Fin (k * k) → ℂ := fun a =>
  let p := finProdFinEquiv.symm a
  if p.1 = p.2 then ((Real.sqrt (lam p.1) : ℝ) : ℂ) else 0

lemma pureBipState_eq_outer {k : ℕ} {lam : Fin k → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    pureBipState lam = Matrix.vecMulVec (pureBipVec lam) (star (pureBipVec lam)) := by
  ext a b
  simp only [pureBipState, Matrix.of_apply, Matrix.vecMulVec_apply, pureBipVec, Pi.star_apply]
  by_cases ha : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm a).2 <;>
    by_cases hb : (finProdFinEquiv.symm b).1 = (finProdFinEquiv.symm b).2
  · rw [if_pos ⟨ha, hb⟩, if_pos ha, if_pos hb]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.sqrt_mul (hlam _)]
  · rw [if_neg (fun h => hb h.2), if_pos ha, if_neg hb, star_zero, mul_zero]
  · rw [if_neg (fun h => ha h.1), if_neg ha, zero_mul]
  · rw [if_neg (fun h => ha h.1), if_neg ha, zero_mul]

lemma pureBipState_mem_densitySet {k : ℕ} {lam : Fin k → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i : Fin k, lam i = 1) : pureBipState lam ∈ DensitySet (k * k) := by
  rw [pureBipState_eq_outer hlam]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
    have hq : star x ⬝ᵥ (Matrix.vecMulVec (pureBipVec lam) (star (pureBipVec lam))).mulVec x =
        star (star (pureBipVec lam) ⬝ᵥ x) * (star (pureBipVec lam) ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
        star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq, Complex.star_def, mul_comm, Complex.mul_conj, Complex.nonneg_iff]
    exact ⟨Complex.normSq_nonneg _, rfl⟩
  · simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hinner : ∀ i : Fin k, ∑ j : Fin k,
        pureBipVec lam (finProdFinEquiv (i, j)) * star (pureBipVec lam (finProdFinEquiv (i, j))) =
        ((lam i : ℝ) : ℂ) := fun i => by
      rw [Finset.sum_eq_single i]
      · simp only [pureBipVec, Equiv.symm_apply_apply, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i)]
      · intro j _ hji; simp [pureBipVec, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hinner, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- Exact operator-inverse compression inequality: for any `M.PosDef` and isometry `V` (`Vᴴ * V = 1`),
`matRpow (Vᴴ * M * V) (-1) ≤ Vᴴ * matRpow M (-1) * V`. -/
lemma matRpow_neg_one_compress_le {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef)
    {V : Matrix (Fin d) (Fin k) ℂ} (hV : Vᴴ * V = 1) (x : Fin k → ℂ) :
    (star x ⬝ᵥ (matRpow (Vᴴ * M * V) (-1)).mulVec x).re ≤
      (star (V.mulVec x) ⬝ᵥ (matRpow M (-1)).mulVec (V.mulVec x)).re := by
  have hVMV : (Vᴴ * M * V).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hM.isHermitian.eq, Matrix.mul_assoc], fun v hv => ?_⟩
    have hVv : V.mulVec v ≠ 0 := by
      intro h0; apply hv
      have := congrArg (Vᴴ.mulVec ·) h0
      rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have hq : star v ⬝ᵥ (Vᴴ * M * V).mulVec v = star (V.mulVec v) ⬝ᵥ M.mulVec (V.mulVec v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hq]; exact hM.dotProduct_mulVec_pos hVv
  set y : Fin k → ℂ := (matRpow (Vᴴ * M * V) (-1)).mulVec x
  set z : Fin d → ℂ := (matRpow M (1 / 2)).mulVec (V.mulVec y) - (matRpow M (-1 / 2)).mulVec (V.mulVec x)
  have hz_nn : 0 ≤ (star z ⬝ᵥ z).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hM12 : (matRpow M (1 / 2))ᴴ = matRpow M (1 / 2) := (matRpow_isHermitian M (1 / 2)).eq
  have hMm12 : (matRpow M (-1 / 2))ᴴ = matRpow M (-1 / 2) := (matRpow_isHermitian M (-1 / 2)).eq
  have hM_mul : matRpow M (1 / 2) * matRpow M (1 / 2) = M := by
    rw [matRpow_add hM.isHermitian, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hM.posSemidef]
  have hMm_mul : matRpow M (-1 / 2) * matRpow M (-1 / 2) = matRpow M (-1) := by
    rw [matRpow_add hM.isHermitian]; norm_num
  have hM_id : matRpow M (1 / 2) * matRpow M (-1 / 2) = 1 := by
    rw [matRpow_add hM.isHermitian, show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num, matRpow_zero_of_posDef hM]
  have hM_id' : matRpow M (-1 / 2) * matRpow M (1 / 2) = 1 := by
    rw [matRpow_add hM.isHermitian, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, matRpow_zero_of_posDef hM]
  have hVMV_y : (Vᴴ * M * V).mulVec y = x := by
    simp only [y, Matrix.mulVec_mulVec, matRpow_mul_neg_one hVMV, Matrix.one_mulVec]
  have hterm1 : star ((matRpow M (1 / 2)).mulVec (V.mulVec y)) ⬝ᵥ (matRpow M (1 / 2)).mulVec (V.mulVec y) =
      star y ⬝ᵥ x := by
    rw [star_mulVec_dotProduct_mulVec, hM12, hM_mul, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hVMV_y]
  have hterm2 : star ((matRpow M (1 / 2)).mulVec (V.mulVec y)) ⬝ᵥ (matRpow M (-1 / 2)).mulVec (V.mulVec x) =
      star y ⬝ᵥ x := by
    rw [star_mulVec_dotProduct_mulVec, hM12, hM_id, Matrix.one_mulVec,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hterm3 : star ((matRpow M (-1 / 2)).mulVec (V.mulVec x)) ⬝ᵥ (matRpow M (1 / 2)).mulVec (V.mulVec y) =
      star x ⬝ᵥ y := by
    rw [star_mulVec_dotProduct_mulVec, hMm12, hM_id', Matrix.one_mulVec,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hterm4 : star ((matRpow M (-1 / 2)).mulVec (V.mulVec x)) ⬝ᵥ (matRpow M (-1 / 2)).mulVec (V.mulVec x) =
      star (V.mulVec x) ⬝ᵥ (matRpow M (-1)).mulVec (V.mulVec x) := by
    rw [star_mulVec_dotProduct_mulVec, hMm12, hMm_mul]
  have hexpand : star z ⬝ᵥ z =
      star y ⬝ᵥ x - star y ⬝ᵥ x - star x ⬝ᵥ y + star (V.mulVec x) ⬝ᵥ (matRpow M (-1)).mulVec (V.mulVec x) := by
    simp only [z, star_sub, sub_dotProduct, dotProduct_sub, hterm1, hterm2, hterm3, hterm4]; ring
  rw [hexpand] at hz_nn
  simp only [sub_self, zero_sub, Complex.add_re, Complex.neg_re] at hz_nn
  linarith

/-- Matrix quadratic form integral representation for `matRpow A (-t)` (`A.PosDef`, `t ∈ (0, 1)`):
`betaConst (1 - t) * Re⟨u, A^{-t} u⟩ = ∫_0^∞ Re⟨u, (A + λ I)⁻¹ u⟩ * λ^{-t} dλ`. -/
lemma matRpow_neg_quadForm_integral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (u : Fin d → ℂ) :
    let f : ℝ → ℝ := fun lam =>
      (star u ⬝ᵥ (matRpow (A + (lam : ℂ) • 1) (-1)).mulVec u).re * lam ^ (-t)
    IntegrableOn f (Set.Ioi 0) ∧
    (∫ lam in Set.Ioi (0 : ℝ), f lam) = betaConst (1 - t) * (star u ⬝ᵥ (matRpow A (-t)).mulVec u).re := by
  classical
  intro f
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1
  have hs1 : 1 - t < 1 := by linarith
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hA.isHermitian.eigenvectorUnitary
  set v : Fin d → ℂ := star U *ᵥ u
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have heig_pos : ∀ i, 0 < hA.isHermitian.eigenvalues i := fun i => hA.eigenvalues_pos i
  -- Express `⟨u, A^{-t} u⟩` in eigenbasis:
  have hAt_val : (star u ⬝ᵥ (matRpow A (-t)).mulVec u).re =
      ∑ i : Fin d, ‖v i‖ ^ 2 * (hA.isHermitian.eigenvalues i) ^ (-t) := by
    simp only [matRpow, hA.isHermitian, ↓reduceDIte]
    have h1 : star u ⬝ᵥ ((U * Matrix.diagonal (fun i =>
        ((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ (-t) : ℝ) : ℂ)) * star U) *ᵥ u) =
        star v ⬝ᵥ (Matrix.diagonal (fun i =>
        ((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ (-t) : ℝ) : ℂ)) *ᵥ v) := by
      simp only [v]
      rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
      change star u ⬝ᵥ ((U * Matrix.diagonal _) * star U) *ᵥ u =
        star u ⬝ᵥ ((Uᴴᴴ * Matrix.diagonal _) * star U) *ᵥ u
      rw [Matrix.conjTranspose_conjTranspose]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_neg (not_le.mpr (heig_pos i))]
    have hmul : star (v i) * (((hA.isHermitian.eigenvalues i ^ (-t) : ℝ) : ℂ) * v i) =
        (((hA.isHermitian.eigenvalues i ^ (-t) : ℝ) : ℂ)) * (v i * star (v i)) := by ring
    rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, mul_comm]
  -- Express `f lam` as finite sum over eigenbasis:
  have hf_eq : ∀ lam ∈ Set.Ioi (0 : ℝ),
      f lam = ∑ i : Fin d, (‖v i‖ ^ 2 / hA.isHermitian.eigenvalues i) *
        ((hA.isHermitian.eigenvalues i / (hA.isHermitian.eigenvalues i + lam)) * lam ^ ((1 - t) - 1)) := by
    intro lam hlam
    have hlam0 : 0 < lam := hlam
    have hspec := hA.isHermitian.spectral_theorem
    have hshift : A + (lam : ℂ) • 1 =
        U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i + lam : ℝ) : ℂ)) * star U := by
      have h1 : (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (lam : ℂ)) * star U := by
        have hd1 : Matrix.diagonal (fun _ : Fin d => (lam : ℂ)) = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext a b; by_cases h : a = b <;> simp [h]
        rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUstar]
      have hA_eq : A = U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
      conv_lhs => rw [hA_eq, h1]
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      congr 2; ext i; simp [Complex.ofReal_add]
    have hmat_inv : matRpow (A + (lam : ℂ) • 1) (-1) =
        U * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) * star U := by
      rw [matRpow_eq_of_unitary_diag hUUstar hUstarU (fun i => hA.isHermitian.eigenvalues i + lam) hshift (-1)]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [if_neg (not_le.mpr (add_pos (heig_pos i) hlam0)), Real.rpow_neg_one]
      · simp [hij]
    simp only [f, hmat_inv]
    have h1 : star u ⬝ᵥ ((U * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) * star U) *ᵥ u) =
        star v ⬝ᵥ (Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) *ᵥ v) := by
      simp only [v]
      rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
      change star u ⬝ᵥ ((U * Matrix.diagonal _) * star U) *ᵥ u =
        star u ⬝ᵥ ((Uᴴᴴ * Matrix.diagonal _) * star U) *ᵥ u
      rw [Matrix.conjTranspose_conjTranspose]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : star (v i) * ((((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ) * v i) =
        ((((hA.isHermitian.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) * (v i * star (v i)) := by ring
    rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, show (1 - t) - 1 = -t by ring]
    field_simp [(heig_pos i).ne', (add_pos (heig_pos i) hlam0).ne']
  have hint_term : ∀ i : Fin d,
      IntegrableOn (fun lam : ℝ => (‖v i‖ ^ 2 / hA.isHermitian.eigenvalues i) *
        ((hA.isHermitian.eigenvalues i / (hA.isHermitian.eigenvalues i + lam)) * lam ^ ((1 - t) - 1))) (Set.Ioi 0) :=
    fun i => (integrableOn_rpow_kernel hs0 hs1 (heig_pos i).le).const_mul _
  have hint_sum : IntegrableOn (fun lam => ∑ i : Fin d, (‖v i‖ ^ 2 / hA.isHermitian.eigenvalues i) *
      ((hA.isHermitian.eigenvalues i / (hA.isHermitian.eigenvalues i + lam)) * lam ^ ((1 - t) - 1))) (Set.Ioi 0) :=
    integrableOn_finset_sum Finset.univ fun i _ => hint_term i
  refine ⟨hint_sum.congr_fun (fun lam hlam => (hf_eq lam hlam).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hf_eq,
    setIntegral_finset_sum Finset.univ (fun i _ => hint_term i), hAt_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, rpow_integral_rep hs0 hs1 (heig_pos i).le]
  have hpow : (hA.isHermitian.eigenvalues i) ^ (1 - t) / hA.isHermitian.eigenvalues i =
      (hA.isHermitian.eigenvalues i) ^ (-t) := by
    rw [Real.rpow_sub (heig_pos i), Real.rpow_one, div_div, mul_comm ((hA.isHermitian.eigenvalues i) ^ t),
      ← div_div, div_self (heig_pos i).ne', one_div, Real.rpow_neg (heig_pos i).le]
  have : ‖v i‖ ^ 2 / hA.isHermitian.eigenvalues i * (betaConst (1 - t) * hA.isHermitian.eigenvalues i ^ (1 - t)) =
      betaConst (1 - t) * (‖v i‖ ^ 2 * (hA.isHermitian.eigenvalues i ^ (1 - t) / hA.isHermitian.eigenvalues i)) := by ring
  rw [this, hpow]

/-- Operator Jensen inequality for `x ↦ x^{-t}` (`t ∈ (0, 1)`): for `M.PosDef` and isometry `V` (`Vᴴ * V = 1`),
`Re⟨x, (Vᴴ M V)^{-t} x⟩ ≤ Re⟨V x, M^{-t} V x⟩`. -/
lemma matRpow_neg_compress_le {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef)
    {V : Matrix (Fin d) (Fin k) ℂ} (hV : Vᴴ * V = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (x : Fin k → ℂ) :
    (star x ⬝ᵥ (matRpow (Vᴴ * M * V) (-t)).mulVec x).re ≤
      (star (V.mulVec x) ⬝ᵥ (matRpow M (-t)).mulVec (V.mulVec x)).re := by
  have hVMV : (Vᴴ * M * V).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hM.isHermitian.eq, Matrix.mul_assoc], fun v hv => ?_⟩
    have hVv : V.mulVec v ≠ 0 := by
      intro h0; apply hv
      have := congrArg (Vᴴ.mulVec ·) h0
      rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    have hq : star v ⬝ᵥ (Vᴴ * M * V).mulVec v = star (V.mulVec v) ⬝ᵥ M.mulVec (V.mulVec v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hq]; exact hM.dotProduct_mulVec_pos hVv
  have h1 := matRpow_neg_quadForm_integral hVMV ht0 ht1 x
  have h2 := matRpow_neg_quadForm_integral hM ht0 ht1 (V.mulVec x)
  have hpt : ∀ lam ∈ Set.Ioi (0 : ℝ),
      (star x ⬝ᵥ (matRpow (Vᴴ * M * V + (lam : ℂ) • 1) (-1)).mulVec x).re * lam ^ (-t) ≤
      (star (V.mulVec x) ⬝ᵥ (matRpow (M + (lam : ℂ) • 1) (-1)).mulVec (V.mulVec x)).re * lam ^ (-t) := by
    intro lam hlam
    have hlam0 : 0 < lam := hlam
    have hMlam : (M + (lam : ℂ) • 1).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hM.isHermitian.add (by simp [Matrix.IsHermitian]), fun v hv => ?_⟩
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      have h1 := hM.dotProduct_mulVec_pos hv
      have h2 : (0 : ℂ) < (lam : ℂ) * (star v ⬝ᵥ v) := by
        rw [Complex.pos_iff]
        have hvv : 0 < (star v ⬝ᵥ v).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
          refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
          · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
          · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_pos.mpr hi
        have hvv_im : (star v ⬝ᵥ v).im = 0 := by
          simp only [dotProduct, Pi.star_apply, Complex.im_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
        simp [hvv_im]; exact mul_pos hlam0 hvv
      exact add_pos h1 h2
    have hshift : Vᴴ * (M + (lam : ℂ) • 1) * V = Vᴴ * M * V + (lam : ℂ) • 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hlam0 _).le
    rw [← hshift]
    exact matRpow_neg_one_compress_le hMlam hV x
  have hint_le : betaConst (1 - t) * (star x ⬝ᵥ (matRpow (Vᴴ * M * V) (-t)).mulVec x).re ≤
      betaConst (1 - t) * (star (V.mulVec x) ⬝ᵥ (matRpow M (-t)).mulVec (V.mulVec x)).re := by
    rw [← h1.2, ← h2.2]
    exact setIntegral_mono_on h1.1 h2.1 measurableSet_Ioi hpt
  exact le_of_mul_le_mul_left hint_le (betaConst_pos (sub_pos.mpr ht1) (by linarith))

/-- Exact `ℓ₁` bound on the diagonal-block compression `A i j = σ (i, i) (j, j)` for any `σ ∈ PPTrSet k k`:
`∑ i, ∑ j, ‖σ (i, i) (j, j)‖ ≤ 1`. -/
lemma pptr_diag_block_l1_le_one {k : ℕ} {σ : Matrix (Fin (k * k)) (Fin (k * k)) ℂ}
    (hσ : σ ∈ PPTrSet k k) :
    ∑ i : Fin k, ∑ j : Fin k, ‖σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j))‖ ≤ 1 := by
  obtain ⟨_, Zp, Zm, hZp, hZm, hΓ, htr⟩ := hσ
  -- Define phase-weighted swap matrix `U` with `U (j, i) (i, j) = phase(i, j)` so `Uᴴ * U = 1`
  -- and `Re Tr(U * σ^Γ) = ∑ i, ∑ j, ‖σ (i, i) (j, j)‖`!
  let phase : Fin k → Fin k → ℂ := fun i j =>
    let z := σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j))
    if z = 0 then 1 else star z / ((‖z‖ : ℝ) : ℂ)
  have hphase_norm : ∀ i j, ‖phase i j‖ = 1 := fun i j => by
    simp only [phase]; split_ifs with hz
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hphase_mul : ∀ i j, phase i j * σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j)) =
      ((‖σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j))‖ : ℝ) : ℂ) := fun i j => by
    simp only [phase]; split_ifs with hz
    · simp [hz]
    · set z := σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j))
      rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]
  let U : Matrix (Fin (k * k)) (Fin (k * k)) ℂ := Matrix.of fun a b =>
    let p := finProdFinEquiv.symm a
    let q := finProdFinEquiv.symm b
    if p.1 = q.2 ∧ p.2 = q.1 then phase p.2 p.1 else 0
  have hU_unit : Uᴴ * U = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply]
    set pa := finProdFinEquiv.symm a; set pb := finProdFinEquiv.symm b
    rw [Finset.sum_eq_single (finProdFinEquiv (pa.2, pa.1))]
    · simp only [Equiv.symm_apply_apply, true_and, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp only [pa, pb, and_self, ↓reduceIte]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hphase_norm, one_pow, Complex.ofReal_one]
      · have hne : ¬ (pa.2 = pb.2 ∧ pa.1 = pb.1) := by
          intro h; apply hab
          apply finProdFinEquiv.symm.injective
          exact Prod.ext h.2 h.1
        rw [if_neg hne, mul_zero, if_neg hab]
    · intro c _ hc
      have hne : ¬ ((finProdFinEquiv.symm c).1 = pa.2 ∧ (finProdFinEquiv.symm c).2 = pa.1) := by
        intro h; apply hc
        exact (Equiv.symm_apply_eq finProdFinEquiv).mp (Prod.ext h.1 h.2)
      rw [if_neg hne, star_zero, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  -- Compute `(U * partialTranspose k k σ).trace.re = ∑ j, ∑ i, ‖σ (i, i) (j, j)‖`!
  have htr_U : (U * partialTranspose k k σ).trace.re =
      ∑ j : Fin k, ∑ i : Fin k, ‖σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j))‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (finProdFinEquiv (i, j))]
    · simp only [U, Matrix.of_apply, partialTranspose, Equiv.symm_apply_apply, and_self, ↓reduceIte]
      rw [hphase_mul, Complex.ofReal_re]
    · intro c _ hc
      have hne : ¬ (j = (finProdFinEquiv.symm c).2 ∧ i = (finProdFinEquiv.symm c).1) := by
        intro h; apply hc
        exact (Equiv.symm_apply_eq finProdFinEquiv).mp (Prod.ext h.2 h.1).symm
      simp only [U, Matrix.of_apply, Equiv.symm_apply_apply, hne, ↓reduceIte, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [Finset.sum_comm, ← htr_U, hΓ, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  -- For any unitary `U` and PSD `Z`, `|(U * Z).trace.re| ≤ trReal Z 1`!
  have hunit_bound : ∀ Z : Matrix (Fin (k * k)) (Fin (k * k)) ℂ, Z.PosSemidef →
      |(U * Z).trace.re| ≤ trReal Z 1 := by
    intro Z hZ
    classical
    set W : Matrix (Fin (k * k)) (Fin (k * k)) ℂ := ↑hZ.isHermitian.eigenvectorUnitary
    have hspec := hZ.isHermitian.spectral_theorem
    have hZ_spec : Z = W * Matrix.diagonal (fun r => ((hZ.isHermitian.eigenvalues r : ℝ) : ℂ)) * star W := by
      simpa [W, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
    have hUW : (U * Z).trace = ∑ r : Fin (k * k),
        ((hZ.isHermitian.eigenvalues r : ℝ) : ℂ) * (star (fun a => W a r) ⬝ᵥ U.mulVec (fun a => W a r)) := by
      conv_lhs => rw [hZ_spec]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (star W)]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.star_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hterm : ∑ x : Fin (k * k), (∑ y : Fin (k * k), (∑ z : Fin (k * k), star (W z r) * U z y) * W y x) *
          (if x = r then ((hZ.isHermitian.eigenvalues x : ℝ) : ℂ) else 0) =
          (∑ y : Fin (k * k), (∑ z : Fin (k * k), star (W z r) * U z y) * W y r) *
            ((hZ.isHermitian.eigenvalues r : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro x _ hxr; simp [hxr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hlhs : ∑ a : Fin (k * k), star (W a r) *
          ∑ b : Fin (k * k), U a b * ∑ x : Fin (k * k), W b x *
            (if x = r then ((hZ.isHermitian.eigenvalues x : ℝ) : ℂ) else 0) =
          ((hZ.isHermitian.eigenvalues r : ℝ) : ℂ) *
            ∑ a : Fin (k * k), star (W a r) * ∑ b : Fin (k * k), U a b * W b r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_comm ((hZ.isHermitian.eigenvalues r : ℝ) : ℂ), mul_assoc]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]; ring
        · intro x _ hxr; simp [hxr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      exact hlhs
    have hZ_tr : trReal Z 1 = ∑ r : Fin (k * k), hZ.isHermitian.eigenvalues r := by
      simp [trReal, Matrix.mul_one, hZ.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    rw [hUW, Complex.re_sum, hZ_tr]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => ?_)
    have hμ : 0 ≤ hZ.isHermitian.eigenvalues r := hZ.eigenvalues_nonneg r
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg hμ]
    -- `|(star w_r ⬝ᵥ U w_r).re| ≤ ‖star w_r ⬝ᵥ U w_r‖ ≤ ‖w_r‖ * ‖U w_r‖ = 1`!
    set w : Fin (k * k) → ℂ := fun a => W a r
    have hw_norm : ∑ a : Fin (k * k), ‖w a‖ ^ 2 = 1 := by
      have hW_unit : Wᴴ * W = 1 := Unitary.coe_star_mul_self hZ.isHermitian.eigenvectorUnitary
      have hrr := congrArg Complex.re (congrFun (congrFun hW_unit r) r)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.re_sum,
        Complex.one_re] at hrr
      rw [← hrr]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hUw_norm : ∑ a : Fin (k * k), ‖(U.mulVec w) a‖ ^ 2 = 1 := by
      have h1 : star (U.mulVec w) ⬝ᵥ (U.mulVec w) = star w ⬝ᵥ w := by
        rw [star_mulVec_dotProduct_mulVec, hU_unit, Matrix.one_mulVec]
      have hre := congrArg Complex.re h1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
      have hL : ∑ a, (star (U.mulVec w a) * U.mulVec w a).re = ∑ a, ‖U.mulVec w a‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hR : ∑ a, (star (w a) * w a).re = ∑ a, ‖w a‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [← hL, hre, hR, hw_norm]
    have hcs : |(star w ⬝ᵥ U.mulVec w).re| ≤ 1 := by
      have h1 : |(star w ⬝ᵥ U.mulVec w).re| ≤ ∑ a : Fin (k * k), ‖w a‖ * ‖U.mulVec w a‖ := by
        calc |(star w ⬝ᵥ U.mulVec w).re| ≤ ‖star w ⬝ᵥ U.mulVec w‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ a, ‖star (w a) * U.mulVec w a‖ := norm_sum_le _ _
          _ = ∑ a, ‖w a‖ * ‖U.mulVec w a‖ := Finset.sum_congr rfl fun a _ => by rw [norm_mul, norm_star]
      have h2 : ∑ a : Fin (k * k), ‖w a‖ * ‖U.mulVec w a‖ ≤
          (∑ a, ‖w a‖ ^ 2) / 2 + (∑ a, ‖U.mulVec w a‖ ^ 2) / 2 := by
        rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (‖w a‖ - ‖U.mulVec w a‖)]
      linarith
    exact mul_le_of_le_one_right hμ hcs
  have h1 := (abs_le.mp (hunit_bound Zp hZp)).2
  have h2 := (abs_le.mp (hunit_bound Zm hZm)).1
  have htr_split : trReal (Zp + Zm) 1 = trReal Zp 1 + trReal Zm 1 := by
    simp [trReal, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  linarith

/-- **Exact sandwiched Rényi formula for rank-1 pure states `|ψ⟩⟨ψ|`:**
If `σ.PosSemidef` and `SuppIncluded (pureBipState lam) σ`, then
`sandwichedRenyiExp α (pureBipState lam) σ = (((star ψ ⬝ᵥ (matRpow σ (-t)).mulVec ψ).re) ^ α : EReal)`
where `ψ = pureBipVec lam` and `t = (α - 1) / α`. -/
lemma sandwichedRenyiExp_pureBipState {k : ℕ} {α : ℝ} (hα : 1 < α)
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {σ : Matrix (Fin (k * k)) (Fin (k * k)) ℂ} (hσ : σ.PosSemidef)
    (hsupp : SuppIncluded (pureBipState lam) σ) :
    sandwichedRenyiExp α (pureBipState lam) σ =
      (((star (pureBipVec lam) ⬝ᵥ (matRpow σ (-((α - 1) / α))).mulVec (pureBipVec lam)).re ^ α : ℝ) : EReal) := by
  have hα0 : 0 < α := by linarith
  set t := (α - 1) / α
  simp only [sandwichedRenyiExp, hsupp, ↓reduceIte]
  congr 1
  -- `M := σ^{-t/2} (|ψ⟩⟨ψ|) σ^{-t/2} = |φ⟩⟨φ|` where `φ = σ^{-t/2} ψ`!
  set φ : Fin (k * k) → ℂ := (matRpow σ (-t / 2)).mulVec (pureBipVec lam)
  have hM_eq : matRpow σ (-t / 2) * pureBipState lam * matRpow σ (-t / 2) =
      Matrix.vecMulVec φ (star φ) := by
    rw [pureBipState_eq_outer hlam]
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, φ, Matrix.mulVec, dotProduct,
      Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hh : star (matRpow σ (-t / 2) b i) = matRpow σ (-t / 2) i b := by
      have := congrFun (congrFun (matRpow_isHermitian σ (-t / 2)).eq i) b
      simpa [Matrix.conjTranspose_apply] using this
    rw [hh]; ring
  rw [hM_eq]
  -- Compute `Tr((|φ⟩⟨φ|)^α) = (‖φ‖^2)^α` and `‖φ‖^2 = (star ψ ⬝ᵥ (matRpow σ (-t)).mulVec ψ).re`!
  have hnorm_eq : (star φ ⬝ᵥ φ).re = (star (pureBipVec lam) ⬝ᵥ (matRpow σ (-t)).mulVec (pureBipVec lam)).re := by
    have h1 : star φ ⬝ᵥ φ = star (pureBipVec lam) ⬝ᵥ (matRpow σ (-t)).mulVec (pureBipVec lam) := by
      simp only [φ]
      rw [star_mulVec_dotProduct_mulVec, (matRpow_isHermitian σ (-t / 2)).eq,
        matRpow_add hσ.isHermitian, show -t / 2 + -t / 2 = -t by ring]
    rw [h1]
  rw [← hnorm_eq]
  -- For any vector `φ`, `(matRpow (vecMulVec φ (star φ)) α).trace.re = (star φ ⬝ᵥ φ).re ^ α`!
  by_cases hφ0 : φ = 0
  · rw [hφ0]
    have hmat0 : Matrix.vecMulVec (0 : Fin (k * k) → ℂ) (star (0 : Fin (k * k) → ℂ)) = 0 := by
      ext a b; simp [Matrix.vecMulVec_apply]
    rw [hmat0]
    have hpow0 : matRpow (0 : Matrix (Fin (k * k)) (Fin (k * k)) ℂ) α = 0 := by
      have hspec := (Matrix.PosSemidef.zero (n := Fin (k * k)) (R := ℂ)).isHermitian
      simp only [matRpow, hspec, ↓reduceDIte]
      have heig0 : ∀ i, hspec.eigenvalues i = 0 := fun i => by
        have h0 := (Matrix.PosSemidef.zero (n := Fin (k * k)) (R := ℂ)).eigenvalues_nonneg i
        have htr := hspec.trace_eq_sum_eigenvalues
        simp only [Matrix.trace_zero] at htr
        have hsum0 : ∑ j, hspec.eigenvalues j = 0 := by
          have := congrArg Complex.re htr; simpa [Complex.re_sum] using this.symm
        exact le_antisymm (by
          by_contra hpos; push Not at hpos
          have := Finset.sum_pos' (fun j _ => (Matrix.PosSemidef.zero (n := Fin (k * k)) (R := ℂ)).eigenvalues_nonneg j)
            ⟨i, Finset.mem_univ i, hpos⟩
          linarith) h0
      simp [heig0]
    rw [hpow0, Matrix.trace_zero, Complex.zero_re, dotProduct_zero, Complex.zero_re, Real.zero_rpow hα0.ne']
  · -- `c := (star φ ⬝ᵥ φ).re > 0`, so `P := c⁻¹ • vecMulVec φ (star φ)` is a Hermitian projector (`P * P = P`, `Tr(P) = 1`)!
    set c : ℝ := (star φ ⬝ᵥ φ).re
    have hc_pos : 0 < c := by
      simp only [c, dotProduct, Pi.star_apply, Complex.re_sum]
      obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 0 := by by_contra hall; push Not at hall; exact hφ0 (funext hall)
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
      · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_pos.mpr hi
    have hφ_dot : star φ ⬝ᵥ φ = ((c : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.ofReal_im]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    let P : Matrix (Fin (k * k)) (Fin (k * k)) ℂ := ((c⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec φ (star φ)
    have hP_psd : P.PosSemidef := by
      refine posSemidef_smul_real ?_ (inv_nonneg.mpr hc_pos.le)
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
      have hq : star x ⬝ᵥ (Matrix.vecMulVec φ (star φ)).mulVec x = star (star φ ⬝ᵥ x) * (star φ ⬝ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
          star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq, Complex.star_def, mul_comm, Complex.mul_conj, Complex.nonneg_iff]
      exact ⟨Complex.normSq_nonneg _, rfl⟩
    have hP_idem : P * P = P := by
      ext a b
      simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply]
      have hsum : ∑ i : Fin (k * k), (((c⁻¹ : ℝ) : ℂ) * (φ a * star (φ i))) * (((c⁻¹ : ℝ) : ℂ) * (φ i * star (φ b))) =
          ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) * (φ a * star (φ b)) * (star φ ⬝ᵥ φ) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hφ_dot]
      calc ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) * (φ a * star (φ b)) * ((c : ℝ) : ℂ)
          = (((c⁻¹ : ℝ) : ℂ) * ((c : ℝ) : ℂ)) * (((c⁻¹ : ℝ) : ℂ) * (φ a * star (φ b))) := by ring
        _ = ((c⁻¹ : ℝ) : ℂ) * (φ a * star (φ b)) := by
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul]
    have hP_rpow : matRpow P α = P := by
      have hH := hP_psd.isHermitian
      set U : Matrix (Fin (k * k)) (Fin (k * k)) ℂ := ↑hH.eigenvectorUnitary
      have hP_spec : P = U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
      conv_rhs => rw [hP_spec]
      simp only [matRpow, hH, ↓reduceDIte]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        have heig_sq : hH.eigenvalues i ^ 2 = hH.eigenvalues i := by
          have h1 : (star U * (P * P) * U) i i = (star U * P * U) i i := by rw [hP_idem]
          have hD : star U * P * U = Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) := by
            conv_lhs => rw [hP_spec]
            have h1 : star U * (U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * star U) * U =
                (star U * U) * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * (star U * U) := by
              simp only [Matrix.mul_assoc]
            rw [h1, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.mul_one]
          have hD2 : star U * (P * P) * U = Matrix.diagonal (fun j => ((hH.eigenvalues j ^ 2 : ℝ) : ℂ)) := by
            have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
            have : star U * (P * P) * U = (star U * P * U) * (star U * P * U) := by
              calc star U * (P * P) * U = star U * (P * (1 * P)) * U := by rw [Matrix.one_mul]
                _ = star U * (P * ((U * star U) * P)) * U := by rw [hUU]
                _ = (star U * P * U) * (star U * P * U) := by simp only [Matrix.mul_assoc]
            rw [this, hD, Matrix.diagonal_mul_diagonal]
            congr 1; ext j; simp [sq]
          rw [hD2, hD, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h1
          exact_mod_cast h1
        rcases mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith) with h0 | h1
        · simp [h0]
        · have h1' : hH.eigenvalues i = 1 := sub_eq_zero.mp h1
          simp [h1', Real.one_rpow]
      · simp [hij]
    have hP_tr : P.trace = 1 := by
      simp only [P, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        ← Finset.mul_sum, Pi.star_apply]
      have : ∑ i : Fin (k * k), φ i * star (φ i) = star φ ⬝ᵥ φ := by
        simp only [dotProduct, Pi.star_apply]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this, hφ_dot, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one]
    have hvec_eq : Matrix.vecMulVec φ (star φ) = ((c : ℝ) : ℂ) • P := by
      simp only [P, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
    rw [hvec_eq, matRpow_smul_any hP_psd hc_pos α, hP_rpow, Matrix.trace_smul, hP_tr, smul_eq_mul, mul_one,
      Complex.ofReal_re]

/-- **1-copy pure-state Rains lower bound for EVERY `σ ∈ PPTrSet k k`:**
For any `k ≥ 1`, `α > 1`, positive Schmidt weights `lam : Fin k → ℝ` (`∑ lam_i = 1`), and ANY `σ ∈ PPTrSet k k`,
`((∑ i, (lam i) ^ (α / (2 * α - 1))) ^ (2 * α - 1) : EReal) ≤ sandwichedRenyiExp α (pureBipState lam) σ`! -/
lemma pureBipState_pptr_lower_bound {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 1 < α)
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i)
    {σ : Matrix (Fin (k * k)) (Fin (k * k)) ℂ} (hσ : σ ∈ PPTrSet k k) :
    (((∑ i : Fin k, (lam i) ^ (α / (2 * α - 1))) ^ (2 * α - 1) : ℝ) : EReal) ≤
      sandwichedRenyiExp α (pureBipState lam) σ := by
  by_cases hsupp : SuppIncluded (pureBipState lam) σ
  · rw [sandwichedRenyiExp_pureBipState hα (fun i => (hlam i).le) hσ.1 hsupp, EReal.coe_le_coe_iff]
    set t := (α - 1) / α
    have hα0 : 0 < α := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hα0
    have ht1 : t < 1 := (div_lt_one hα0).mpr (by linarith)
    have h1t : 1 + t = (2 * α - 1) / α := by simp only [t]; field_simp [hα0.ne']; ring
    have hexp_eq : 1 / (1 + t) = α / (2 * α - 1) := by rw [h1t]; field_simp [hα0.ne', (by linarith : 2 * α - 1 ≠ 0)]
    set Z := ∑ i : Fin k, (lam i) ^ (α / (2 * α - 1))
    have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hlam i) _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    -- Suffices to show `Z ^ (1 + t) ≤ (star ψ ⬝ᵥ (matRpow σ (-t)).mulVec ψ).re`!
    suffices hcore : Z ^ (1 + t) ≤ (star (pureBipVec lam) ⬝ᵥ (matRpow σ (-t)).mulVec (pureBipVec lam)).re by
      have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hZ_pos _).le hcore hα0.le
      rw [← Real.rpow_mul hZ_pos.le, h1t, div_mul_cancel₀ _ hα0.ne'] at hpow
      exact hpow
    -- Define isometry `V : Matrix (Fin (k * k)) (Fin k) ℂ` mapping `|i⟩ ↦ |i, i⟩`:
    let V : Matrix (Fin (k * k)) (Fin k) ℂ := Matrix.of fun a i =>
      if a = finProdFinEquiv (i, i) then 1 else 0
    have hV_iso : Vᴴ * V = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V, Matrix.of_apply]
      rw [Finset.sum_eq_single (finProdFinEquiv (i, i))]
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : finProdFinEquiv (i, i) ≠ finProdFinEquiv (j, j) := fun h => hij (Prod.mk.inj (finProdFinEquiv.injective h)).1
          simp [hne, hij]
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    let v : Fin k → ℂ := fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)
    have hVv : V.mulVec v = pureBipVec lam := by
      ext a
      simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply, v, pureBipVec]
      set p := finProdFinEquiv.symm a
      by_cases hp : p.1 = p.2
      · rw [if_pos hp, Finset.sum_eq_single p.1]
        · have ha : a = finProdFinEquiv (p.1, p.1) := by
            rw [← finProdFinEquiv.apply_symm_apply a]; congr 1; exact Prod.ext rfl hp.symm
          simp [ha]
        · intro i _ hi
          have hne : a ≠ finProdFinEquiv (i, i) := fun h => hi (by
            have := congrArg (Prod.fst ∘ finProdFinEquiv.symm) h
            simpa [p] using this.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hp]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : a ≠ finProdFinEquiv (i, i) := fun h => hp (by
          have := congrArg finProdFinEquiv.symm h
          simp only [Equiv.symm_apply_apply] at this
          have h1 : p.1 = i := congrArg Prod.fst this
          have h2 : p.2 = i := congrArg Prod.snd this
          rw [h1, h2])
        simp [hne]
    -- `ε ↓ 0` perturbation: for every `ε > 0`, `σ_ε := σ + ε • 1 > 0` satisfies
    -- (1) `⟨ψ| σ_ε^{-t} |ψ⟩ ≤ ⟨ψ| σ^{-t} |ψ⟩` (since `SuppIncluded (|ψ⟩⟨ψ|) σ`), and
    -- (2) `A_ε := Vᴴ σ_ε V` has `∑ ‖A_ε i j‖ ≤ 1 + k * ε`, so `pure_frechet_lower_bound` gives
    --     `Z^{1+t} ≤ (1 + k * ε)^t * ⟨ψ| σ^{-t} |ψ⟩`!
    have hε_bound : ∀ ε : ℝ, 0 < ε →
        Z ^ (1 + t) ≤ (1 + (k : ℝ) * ε) ^ t *
          (star (pureBipVec lam) ⬝ᵥ (matRpow σ (-t)).mulVec (pureBipVec lam)).re := by
      intro ε hε
      let σ_ε : Matrix (Fin (k * k)) (Fin (k * k)) ℂ := σ + ((ε : ℝ) : ℂ) • 1
      have hσε_pd : σ_ε.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hσ.1.isHermitian.add (by simp [Matrix.IsHermitian]), fun x hx => ?_⟩
        simp only [σ_ε, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        have h1 := hσ.1.dotProduct_mulVec_nonneg x
        have h2 : (0 : ℂ) < ((ε : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
          rw [Complex.pos_iff]
          have hxx : 0 < (star x ⬝ᵥ x).re := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra hall; push Not at hall; exact hx (funext hall)
            refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
            · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
            · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_pos.mpr hi
          have hxx_im : (star x ⬝ᵥ x).im = 0 := by
            simp only [dotProduct, Pi.star_apply, Complex.im_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
          simp [hxx_im]; exact mul_pos hε hxx
        exact add_pos_of_nonneg_of_pos h1 h2
      -- (1) `⟨ψ| σ_ε^{-t} |ψ⟩ ≤ ⟨ψ| σ^{-t} |ψ⟩` in the eigenbasis of `σ`:
      have hmono_ε : (star (pureBipVec lam) ⬝ᵥ (matRpow σ_ε (-t)).mulVec (pureBipVec lam)).re ≤
          (star (pureBipVec lam) ⬝ᵥ (matRpow σ (-t)).mulVec (pureBipVec lam)).re := by
        classical
        set U : Matrix (Fin (k * k)) (Fin (k * k)) ℂ := ↑hσ.1.isHermitian.eigenvectorUnitary
        set w : Fin (k * k) → ℂ := star U *ᵥ pureBipVec lam
        have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hσ.1.isHermitian.eigenvectorUnitary
        -- `SuppIncluded (|ψ⟩⟨ψ|) σ` implies `w r = 0` whenever `eigenvalues r ≤ 0`!
        have hw_zero : ∀ r, hσ.1.isHermitian.eigenvalues r ≤ 0 → w r = 0 := by
          intro r hr
          have hP0 := hsupp.2
          have hmul_v : (matRpow σ 0).mulVec (pureBipVec lam) = pureBipVec lam := by
            -- `matRpow σ 0 * |ψ⟩⟨ψ| = |ψ⟩⟨ψ|`: multiply on right by `ψ` (since `‖ψ‖^2 > 0`)!
            have hψ_norm : (star (pureBipVec lam) ⬝ᵥ pureBipVec lam) ≠ 0 := by
              intro h0
              have hre := congrArg Complex.re h0
              simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
              have hpos : 0 < ∑ a : Fin (k * k), (star (pureBipVec lam a) * pureBipVec lam a).re := by
                refine Finset.sum_pos' (fun a _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _)
                  ⟨finProdFinEquiv (⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _, ?_⟩
                simp only [pureBipVec, Equiv.symm_apply_apply, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
                  ← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt (hlam _).le]
                exact hlam ⟨0, hk⟩
              linarith
            have hact : (matRpow σ 0 * pureBipState lam).mulVec (pureBipVec lam) =
                (pureBipState lam).mulVec (pureBipVec lam) := by
              -- From `P * ρ * P = ρ`, since `P` is a projector, `P * ρ = ρ`:
              have hP_idem : matRpow σ 0 * matRpow σ 0 = matRpow σ 0 := by
                rw [matRpow_add hσ.1.isHermitian, add_zero]
              have hPρ : matRpow σ 0 * pureBipState lam = pureBipState lam := by
                calc matRpow σ 0 * pureBipState lam
                    = matRpow σ 0 * (matRpow σ 0 * pureBipState lam * matRpow σ 0) := by conv_lhs => rw [← hP0]
                  _ = (matRpow σ 0 * matRpow σ 0) * pureBipState lam * matRpow σ 0 := by simp [Matrix.mul_assoc]
                  _ = matRpow σ 0 * pureBipState lam * matRpow σ 0 := by rw [hP_idem]
                  _ = pureBipState lam := hP0
              rw [hPρ]
            rw [← Matrix.mulVec_mulVec, pureBipState_eq_outer (fun i => (hlam i).le)] at hact
            have hv1 : (Matrix.vecMulVec (pureBipVec lam) (star (pureBipVec lam))).mulVec (pureBipVec lam) =
                (star (pureBipVec lam) ⬝ᵥ pureBipVec lam) • pureBipVec lam := by
              ext a; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
                Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
            rw [hv1, Matrix.mulVec_smul] at hact
            exact smul_right_injective _ hψ_norm hact
          -- Now apply `star U *ᵥ` to `matRpow σ 0 *ᵥ ψ = ψ`:
          have hwr := congrFun (congrArg (star U *ᵥ ·) hmul_v) r
          have hstep : star U *ᵥ (matRpow σ 0 *ᵥ pureBipVec lam) =
              Matrix.diagonal (fun i => ((if hσ.1.isHermitian.eigenvalues i ≤ 0 then 0 else
                (hσ.1.isHermitian.eigenvalues i) ^ (0 : ℝ) : ℝ) : ℂ)) *ᵥ w := by
            simp only [matRpow, hσ.1.isHermitian, ↓reduceDIte, w]
            rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              Unitary.coe_star_mul_self, Matrix.one_mul, ← Matrix.mulVec_mulVec]
          rw [hstep] at hwr
          simp only [Matrix.mulVec_diagonal, hr, ↓reduceIte, Complex.ofReal_zero, zero_mul] at hwr
          exact hwr.symm
        -- Express both quadratic forms in the `U` eigenbasis:
        have hshift : σ_ε = U * Matrix.diagonal (fun i => ((hσ.1.isHermitian.eigenvalues i + ε : ℝ) : ℂ)) * star U := by
          have h1 : ((ε : ℝ) : ℂ) • (1 : Matrix (Fin (k * k)) (Fin (k * k)) ℂ) =
              U * Matrix.diagonal (fun _ => ((ε : ℝ) : ℂ)) * star U := by
            have hd1 : Matrix.diagonal (fun _ : Fin (k * k) => ((ε : ℝ) : ℂ)) = ((ε : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
              ext a b; by_cases h : a = b <;> simp [h]
            rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUstar]
          have hσ_eq : σ = U * Matrix.diagonal (fun i => ((hσ.1.isHermitian.eigenvalues i : ℝ) : ℂ)) * star U := by
            simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hσ.1.isHermitian.spectral_theorem
          conv_lhs => simp only [σ_ε]; rw [hσ_eq, h1]
          rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
          congr 2; ext i; simp [Complex.ofReal_add]
        have hmat_ε : matRpow σ_ε (-t) =
            U * Matrix.diagonal (fun i => (((hσ.1.isHermitian.eigenvalues i + ε) ^ (-t) : ℝ) : ℂ)) * star U := by
          rw [matRpow_eq_of_unitary_diag hUUstar (Unitary.coe_star_mul_self hσ.1.isHermitian.eigenvectorUnitary)
            (fun i => hσ.1.isHermitian.eigenvalues i + ε) hshift (-t)]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [if_neg (not_le.mpr (add_pos_of_nonneg_of_pos (hσ.1.eigenvalues_nonneg i) hε))]
          · simp [hij]
        have hquad_eq : ∀ f : Fin (k * k) → ℝ,
            (star (pureBipVec lam) ⬝ᵥ ((U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * star U).mulVec (pureBipVec lam))).re =
            ∑ i : Fin (k * k), ‖w i‖ ^ 2 * f i := fun f => by
          have h1 : star (pureBipVec lam) ⬝ᵥ ((U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * star U) *ᵥ pureBipVec lam) =
              star w ⬝ᵥ (Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) *ᵥ w) := by
            simp only [w]
            rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
            change star (pureBipVec lam) ⬝ᵥ ((U * Matrix.diagonal _) * star U) *ᵥ pureBipVec lam =
              star (pureBipVec lam) ⬝ᵥ ((Uᴴᴴ * Matrix.diagonal _) * star U) *ᵥ pureBipVec lam
            rw [Matrix.conjTranspose_conjTranspose]
          rw [h1]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmul : star (w i) * (((f i : ℝ) : ℂ) * w i) = (((f i : ℝ) : ℂ)) * (w i * star (w i)) := by ring
          rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq, mul_comm]
        rw [hmat_ε, hquad_eq]
        conv_rhs => simp only [matRpow, hσ.1.isHermitian, ↓reduceDIte]
        rw [hquad_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : hσ.1.isHermitian.eigenvalues i ≤ 0
        · rw [hw_zero i hi, norm_zero, zero_pow two_ne_zero, zero_mul, zero_mul]
        · rw [if_neg hi]
          have hpos : 0 < hσ.1.isHermitian.eigenvalues i := lt_of_not_ge hi
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [Real.rpow_neg (by linarith), Real.rpow_neg hpos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos t) (Real.rpow_le_rpow hpos.le (by linarith) ht0.le)
      -- (2) Compress `σ_ε` to `A_ε := Vᴴ * σ_ε * V` and scale by `c := 1 + k * ε`:
      set c : ℝ := 1 + (k : ℝ) * ε
      have hc_pos : 0 < c := by positivity
      let A_ε : Matrix (Fin k) (Fin k) ℂ := Vᴴ * σ_ε * V
      let A' : Matrix (Fin k) (Fin k) ℂ := ((c⁻¹ : ℝ) : ℂ) • A_ε
      have hAε_pd : A_ε.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by simp [A_ε, Matrix.IsHermitian, Matrix.conjTranspose_mul, hσε_pd.isHermitian.eq, Matrix.mul_assoc], fun x hx => ?_⟩
        have hVx : V.mulVec x ≠ 0 := by
          intro h0; apply hx
          have := congrArg (Vᴴ.mulVec ·) h0
          rw [Matrix.mulVec_mulVec, hV_iso, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
        have hq : star x ⬝ᵥ A_ε.mulVec x = star (V.mulVec x) ⬝ᵥ σ_ε.mulVec (V.mulVec x) := by
          simp only [A_ε]
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hq]; exact hσε_pd.dotProduct_mulVec_pos hVx
      have hA'_pd : A'.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by simp [A', Matrix.IsHermitian, hAε_pd.isHermitian.eq], fun x hx => ?_⟩
        simp only [A', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hpos := hAε_pd.dotProduct_mulVec_pos hx
        rw [Complex.pos_iff] at hpos ⊢
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        exact ⟨mul_pos (inv_pos.mpr hc_pos) hpos.1, by rw [← hpos.2, mul_zero]⟩
      have hAε_entry : ∀ i j, A_ε i j = σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j)) +
          if i = j then ((ε : ℝ) : ℂ) else 0 := fun i j => by
        simp only [A_ε, Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, σ_ε,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [Finset.sum_eq_single (finProdFinEquiv (j, j))]
        · rw [Finset.sum_eq_single (finProdFinEquiv (i, i))]
          · by_cases hij : i = j
            · subst hij; simp
            · have hne : finProdFinEquiv (i, i) ≠ finProdFinEquiv (j, j) :=
                fun h => hij (Prod.mk.inj (finProdFinEquiv.injective h)).1
              simp [hne, hij]
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hA'_l1 : ∑ i : Fin k, ∑ j : Fin k, ‖A' i j‖ ≤ 1 := by
        have hsum_Aε : ∑ i : Fin k, ∑ j : Fin k, ‖A_ε i j‖ ≤ c := by
          have h1 : ∀ i j : Fin k, ‖A_ε i j‖ ≤ ‖σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j))‖ +
              if i = j then ε else 0 := fun i j => by
            rw [hAε_entry i j]
            refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
            split_ifs <;> simp [abs_of_pos hε]
          calc ∑ i : Fin k, ∑ j : Fin k, ‖A_ε i j‖
              ≤ ∑ i : Fin k, ∑ j : Fin k, (‖σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j))‖ +
                  if i = j then ε else 0) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
            _ = (∑ i : Fin k, ∑ j : Fin k, ‖σ (finProdFinEquiv (i, i)) (finProdFinEquiv (j, j))‖) +
                (k : ℝ) * ε := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ 1 + (k : ℝ) * ε := add_le_add (pptr_diag_block_l1_le_one hσ) le_rfl
        have hscale : ∑ i : Fin k, ∑ j : Fin k, ‖A' i j‖ = c⁻¹ * ∑ i : Fin k, ∑ j : Fin k, ‖A_ε i j‖ := by
          simp only [A', Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), Finset.mul_sum]
        rw [hscale]
        calc c⁻¹ * ∑ i : Fin k, ∑ j : Fin k, ‖A_ε i j‖ ≤ c⁻¹ * c :=
              mul_le_mul_of_nonneg_left hsum_Aε (inv_nonneg.mpr hc_pos.le)
          _ = 1 := inv_mul_cancel₀ hc_pos.ne'
      have hfrechet := pure_frechet_lower_bound ht0 ht1 hlam hA'_pd hA'_l1
      rw [hexp_eq] at hfrechet
      have hA'_pow : matRpow A' (-t) = ((c ^ t : ℝ) : ℂ) • matRpow A_ε (-t) := by
        simp only [A']
        rw [matRpow_smul_any hAε_pd.posSemidef (inv_pos.mpr hc_pos) (-t), Real.inv_rpow hc_pos.le,
          Real.rpow_neg hc_pos.le, inv_inv]
      rw [hA'_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hfrechet
      have hcomp := matRpow_neg_compress_le hσε_pd hV_iso ht0 ht1 v
      rw [hVv] at hcomp
      exact le_trans hfrechet (mul_le_mul_of_nonneg_left (le_trans hcomp hmono_ε) (Real.rpow_pos_of_pos hc_pos t).le)
    -- Send `ε ↓ 0`:
    have htend : Filter.Tendsto (fun n : ℕ => (1 + (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ t *
        (star (pureBipVec lam) ⬝ᵥ (matRpow σ (-t)).mulVec (pureBipVec lam)).re)
        Filter.atTop (nhds ((star (pureBipVec lam) ⬝ᵥ (matRpow σ (-t)).mulVec (pureBipVec lam)).re)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => 1 + (k : ℝ) * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (k : ℝ))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      have hp : Filter.Tendsto (fun n : ℕ => (1 + (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ t) Filter.atTop (nhds 1) := by
        have hc : Filter.Tendsto ((fun x : ℝ => x ^ t) ∘ fun n : ℕ => 1 + (k : ℝ) * (1 / ((n : ℝ) + 1)))
            Filter.atTop (nhds 1) := by
          simpa [Real.one_rpow] using (Real.continuousAt_rpow_const (1 : ℝ) t (Or.inl one_ne_zero)).tendsto.comp h0
        exact hc
      simpa using hp.mul tendsto_const_nhds
    exact ge_of_tendsto htend (Eventually.of_forall fun n => hε_bound (1 / ((n : ℝ) + 1)) (by positivity))
  · simp [sandwichedRenyiExp, hsupp]

/-- Optimal separable state `σ_* = ∑_i q_i |i, i⟩⟨i, i| ∈ SEPSet k k` for `pureBipState lam`
with `q_i = lam_i^{α / (2α - 1)} / Z`. -/
def pureOptSepState {k : ℕ} (lam : Fin k → ℝ) (α : ℝ) : Matrix (Fin (k * k)) (Fin (k * k)) ℂ :=
  let Z := ∑ i : Fin k, (lam i) ^ (α / (2 * α - 1))
  Matrix.diagonal fun a =>
    let p := finProdFinEquiv.symm a
    if p.1 = p.2 then (((lam p.1) ^ (α / (2 * α - 1)) / Z : ℝ) : ℂ) else 0

lemma pureOptSepState_mem_SEPSet {k : ℕ} (hk : 0 < k) {α : ℝ}
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i) :
    pureOptSepState lam α ∈ SEPSet k k := by
  set Z := ∑ i : Fin k, (lam i) ^ (α / (2 * α - 1))
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hlam i) _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let q : Fin k → ℝ := fun i => (lam i) ^ (α / (2 * α - 1)) / Z
  let E : Fin k → Matrix (Fin k) (Fin k) ℂ := fun i => Matrix.diagonal fun j => if j = i then 1 else 0
  have hE_den : ∀ i, E i ∈ DensitySet k := fun i => by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]; intro j; split_ifs <;> simp
    · simp [E, Matrix.trace_diagonal]
  have heq : pureOptSepState lam α = ∑ i : Fin k, q i • kronMat (E i) (E i) := by
    ext a b
    simp only [pureOptSepState, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      kronMat, Matrix.of_apply, E, Complex.real_smul]
    by_cases hab : a = b
    · subst hab
      set p := finProdFinEquiv.symm a
      by_cases hp : p.1 = p.2
      · rw [if_pos rfl, if_pos hp]
        symm; rw [Finset.sum_eq_single p.1]
        · simp only [q, hp, Z, ↓reduceIte, mul_one, Complex.ofReal_div, Complex.ofReal_sum]
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_pos rfl, if_neg hp]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        by_cases h1 : p.1 = i
        · have h2 : p.2 ≠ i := fun h => hp (h1.trans h.symm)
          simp [h2]
        · simp [h1]
    · rw [if_neg hab]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 := fun h => hab (finProdFinEquiv.symm.injective (Prod.ext h1 h))
        rw [if_neg h2, mul_zero, mul_zero]
      · rw [if_neg h1, zero_mul, mul_zero]
  rw [heq]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => div_nonneg (Real.rpow_pos_of_pos (hlam i) _).le hZ_pos.le)
    (by simp only [q, ← Finset.sum_div]; exact div_self hZ_pos.ne')
    (fun i _ => subset_convexHull ℝ _ ⟨E i, E i, hE_den i, hE_den i, rfl⟩)

lemma sandwichedRenyiExp_pureOptSepState {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 1 < α)
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i) :
    sandwichedRenyiExp α (pureBipState lam) (pureOptSepState lam α) =
      (((∑ i : Fin k, (lam i) ^ (α / (2 * α - 1))) ^ (2 * α - 1) : ℝ) : EReal) := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α - 1 := by linarith
  set t := (α - 1) / α
  set Z := ∑ i : Fin k, (lam i) ^ (α / (2 * α - 1))
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hlam i) _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let d_fn : Fin (k * k) → ℝ := fun a =>
    let p := finProdFinEquiv.symm a
    if p.1 = p.2 then (lam p.1) ^ (α / (2 * α - 1)) / Z else 0
  have hd_nn : ∀ a, 0 ≤ d_fn a := fun a => by
    simp only [d_fn]; split_ifs
    · exact div_nonneg (Real.rpow_pos_of_pos (hlam _) _).le hZ_pos.le
    · exact le_rfl
  have hσ_diag : pureOptSepState lam α = Matrix.diagonal (fun a => ((d_fn a : ℝ) : ℂ)) := by
    ext a b; by_cases h : a = b
    · subst h; simp only [pureOptSepState, d_fn, Z, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [pureOptSepState, d_fn, h]
  have hσ_psd : (pureOptSepState lam α).PosSemidef := by
    rw [hσ_diag, Matrix.posSemidef_diagonal_iff]; intro a; rw [Complex.nonneg_iff]; exact ⟨hd_nn a, rfl⟩
  have hmat_diag : ∀ s : ℝ, matRpow (pureOptSepState lam α) s =
      Matrix.diagonal (fun a => ((if d_fn a ≤ 0 then 0 else (d_fn a) ^ s : ℝ) : ℂ)) := fun s => by
    have hfact : pureOptSepState lam α = (1 : Matrix (Fin (k * k)) (Fin (k * k)) ℂ) *
        Matrix.diagonal (fun a => ((d_fn a : ℝ) : ℂ)) * star (1 : Matrix (Fin (k * k)) (Fin (k * k)) ℂ) := by
      simp [hσ_diag]
    rw [matRpow_eq_of_unitary_diag (by simp) (by simp) d_fn hfact s]; simp
  have hsupp : SuppIncluded (pureBipState lam) (pureOptSepState lam α) := by
    refine ⟨?_, ?_⟩
    · intro h0
      have h := congrArg Complex.re (congrFun (congrFun h0 (finProdFinEquiv (⟨0, hk⟩, ⟨0, hk⟩)))
        (finProdFinEquiv (⟨0, hk⟩, ⟨0, hk⟩)))
      simp only [pureOptSepState, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply, ↓reduceIte,
        Matrix.zero_apply, Complex.ofReal_re, Complex.zero_re] at h
      have hpos : 0 < (lam ⟨0, hk⟩) ^ (α / (2 * α - 1)) / Z := div_pos (Real.rpow_pos_of_pos (hlam _) _) hZ_pos
      linarith
    · rw [hmat_diag 0]
      ext a b
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, pureBipState, Matrix.of_apply]
      by_cases hab : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm a).2 ∧
          (finProdFinEquiv.symm b).1 = (finProdFinEquiv.symm b).2
      · have hda : 0 < d_fn a := by
          simp only [d_fn, hab.1, ↓reduceIte]; exact div_pos (Real.rpow_pos_of_pos (hlam _) _) hZ_pos
        have hdb : 0 < d_fn b := by
          simp only [d_fn, hab.2, ↓reduceIte]; exact div_pos (Real.rpow_pos_of_pos (hlam _) _) hZ_pos
        rw [if_pos hab, if_neg (not_le.mpr hda), if_neg (not_le.mpr hdb), Real.rpow_zero, Real.rpow_zero,
          Complex.ofReal_one, one_mul, mul_one]
      · rw [if_neg hab, mul_zero, zero_mul]
  rw [sandwichedRenyiExp_pureBipState hα (fun i => (hlam i).le) hσ_psd hsupp, hmat_diag (-t)]
  congr 1
  have hdot : (star (pureBipVec lam) ⬝ᵥ (Matrix.diagonal (fun a => ((if d_fn a ≤ 0 then 0 else (d_fn a) ^ (-t) : ℝ) : ℂ))).mulVec
      (pureBipVec lam)).re = Z ^ ((2 * α - 1) / α) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hinner : ∀ i : Fin k, ∑ j : Fin k,
        (star (pureBipVec lam (finProdFinEquiv (i, j))) *
          (((if d_fn (finProdFinEquiv (i, j)) ≤ 0 then 0 else d_fn (finProdFinEquiv (i, j)) ^ (-t) : ℝ) : ℂ) *
            pureBipVec lam (finProdFinEquiv (i, j)))).re =
        Z ^ t * (lam i) ^ (α / (2 * α - 1)) := fun i => by
      rw [Finset.sum_eq_single i]
      · simp only [pureBipVec, d_fn, Equiv.symm_apply_apply, ↓reduceIte]
        have hqpos : 0 < (lam i) ^ (α / (2 * α - 1)) / Z := div_pos (Real.rpow_pos_of_pos (hlam i) _) hZ_pos
        rw [if_neg (not_le.mpr hqpos)]
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hsq : Real.sqrt (lam i) * (((lam i) ^ (α / (2 * α - 1)) / Z) ^ (-t) * Real.sqrt (lam i)) =
            lam i * ((lam i) ^ (α / (2 * α - 1)) / Z) ^ (-t) := by
          calc Real.sqrt (lam i) * (((lam i) ^ (α / (2 * α - 1)) / Z) ^ (-t) * Real.sqrt (lam i))
              = (Real.sqrt (lam i) * Real.sqrt (lam i)) * ((lam i) ^ (α / (2 * α - 1)) / Z) ^ (-t) := by ring
            _ = lam i * ((lam i) ^ (α / (2 * α - 1)) / Z) ^ (-t) := by rw [Real.mul_self_sqrt (hlam i).le]
        rw [hsq, Real.div_rpow (Real.rpow_pos_of_pos (hlam i) _).le hZ_pos.le,
          Real.rpow_neg hZ_pos.le, div_inv_eq_mul, ← Real.rpow_mul (hlam i).le]
        have hexp : 1 + α / (2 * α - 1) * (-t) = α / (2 * α - 1) := by
          have h1 : 2 * α - 1 ≠ 0 := h2α.ne'
          have h2 : α ≠ 0 := hα0.ne'
          simp only [t]
          have hmul : α / (2 * α - 1) * (-((α - 1) / α)) = -((α - 1) / (2 * α - 1)) := by
            rw [mul_neg, div_mul_div_comm, mul_comm (2 * α - 1) α, mul_div_mul_left _ _ h2]
          rw [hmul, ← sub_eq_add_neg]
          calc 1 - (α - 1) / (2 * α - 1) = (2 * α - 1) / (2 * α - 1) - (α - 1) / (2 * α - 1) := by rw [div_self h1]
            _ = ((2 * α - 1) - (α - 1)) / (2 * α - 1) := (sub_div _ _ _).symm
            _ = α / (2 * α - 1) := by ring
        have h1 : lam i * (lam i) ^ (α / (2 * α - 1) * (-t)) = (lam i) ^ (α / (2 * α - 1)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (lam i)]
          rw [← Real.rpow_add (hlam i), hexp]
        calc lam i * ((lam i) ^ (α / (2 * α - 1) * (-t)) * Z ^ t)
            = (lam i * (lam i) ^ (α / (2 * α - 1) * (-t))) * Z ^ t := by ring
          _ = Z ^ t * (lam i) ^ (α / (2 * α - 1)) := by rw [h1, mul_comm]
      · intro j _ hji; simp [pureBipVec, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [hinner, ← Finset.mul_sum]
    change Z ^ t * Z = Z ^ ((2 * α - 1) / α)
    conv_lhs => arg 2; rw [← Real.rpow_one Z]
    rw [← Real.rpow_add hZ_pos]
    congr 1; simp only [t]; field_simp [hα0.ne']; ring
  rw [hdot, ← Real.rpow_mul hZ_pos.le, div_mul_cancel₀ _ hα0.ne']

/-- **Theorem 6, Part 2(i) — Full closure (ZERO external `hd` hypothesis!):**
For any `k ≥ 1`, positive Schmidt weights `lam : Fin k → ℝ` (`∑ lam_i = 1`), and ANY sequence of
bipartite free-state sets `B_n` sandwiched between `SEP_n` and `PPTr_n` (in particular `SEP_n`,
`PPT_n`, or `PPTr_n`), the exact `n`-copy divergence equals `pureEntFormula lam α` for every `N`,
and `lowerExp = upperExp = hoeffdingAntiDiv (pureEntFormula lam) r` for all `r ∈ ℝ`! -/
theorem theorem6_part2_i_pure_states_closed {k : ℕ} (hk : 0 < k) {c₀ : ℝ}
    {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i) (hsum : ∑ i : Fin k, lam i = 1)
    (H : (N : ℕ) → BlockHypothesis (k ^ (N + 1) * k ^ (N + 1)) (N + 1) c₀)
    (hA : ∀ N : ℕ, (H N).A = {bipPowMat (N + 1) (pureBipState lam)})
    (hB_lo : ∀ N : ℕ, SEPSet (k ^ (N + 1)) (k ^ (N + 1)) ⊆ (H N).B)
    (hB_hi : ∀ N : ℕ, (H N).B ⊆ PPTrSet (k ^ (N + 1)) (k ^ (N + 1)))
    (r : ℝ) :
    (∀ α > 1, ∀ N : ℕ, dAlphaN (H N) α = pureEntFormula lam α) ∧
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (pureEntFormula lam) r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (pureEntFormula lam) r := by
  -- First prove `dAlphaN (H N) α = pureEntFormula lam α` for every `α > 1` and every `N : ℕ`!
  have hd_eq : ∀ α > 1, ∀ N : ℕ, dAlphaN (H N) α = pureEntFormula lam α := by
    intro α hα N
    set n := N + 1
    have hα1 : 0 < α - 1 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    set Z := ∑ i : Fin k, (lam i) ^ (α / (2 * α - 1))
    have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hlam i) _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hexp_pure : Real.exp ((n : ℝ) * (α - 1) * pureEntFormula lam α) = (Z ^ (2 * α - 1)) ^ n := by
      unfold pureEntFormula
      have h1 : (n : ℝ) * (α - 1) * ((2 * α - 1) / (α - 1) * Real.log Z) =
          (n : ℝ) * (Real.log Z * (2 * α - 1)) := by field_simp [hα1.ne']
      rw [h1, Real.exp_nat_mul, ← Real.rpow_def_of_pos hZ_pos]
    -- Upper bound: `bipPowMat n (pureOptSepState lam α) ∈ SEPSet ⊆ (H N).B`!
    have hup : dAlphaN (H N) α ≤ pureEntFormula lam α := by
      have hσ_mem : bipPowMat n (pureOptSepState lam α) ∈ (H N).B :=
        hB_lo N (bipPowMat_mem_SEPSet n (pureOptSepState_mem_SEPSet hk hlam))
      have hσ_sub : pureOptSepState lam α ∈ SubNormSet (k * k) :=
        PPTrSet_subset_SubNormSet k k (PPTSet_subset_PPTrSet k k (SEPSet_subset_PPTSet k k (pureOptSepState_mem_SEPSet hk hlam)))
      have hval : sandwichedRenyiExp α (bipPowMat n (pureBipState lam)) (bipPowMat n (pureOptSepState lam α)) ≤
          ((Real.exp ((n : ℝ) * (α - 1) * pureEntFormula lam α + 0) : ℝ) : EReal) := by
        rw [add_zero, hexp_pure, sandwichedRenyiExp_bipPowMat n hα (pureBipState_mem_densitySet (fun i => (hlam i).le) hsum) hσ_sub,
          sandwichedRenyiExp_pureOptSepState hk hα hlam]
        exact le_of_eq (by norm_cast)
      simpa using dAlphaN_upper_of_primal_witness (H N) hα (hA N) hσ_mem hval
    -- Lower bound: `bipPowMat n (pureBipState lam)` IS `pureBipState lam_n` on `Fin (k ^ n)`!
    have hlo : pureEntFormula lam α ≤ dAlphaN (H N) α := by
      -- Define `lam_n : Fin (k ^ n) → ℝ` recursively to match `bipPowMat n (pureBipState lam)`!
      have hpow_is_pure : ∀ m : ℕ, ∃ lam_m : Fin (k ^ m) → ℝ,
          (∀ i, 0 < lam_m i) ∧
          (∑ i : Fin (k ^ m), (lam_m i) ^ (α / (2 * α - 1)) = Z ^ m) ∧
          bipPowMat m (pureBipState lam) = pureBipState lam_m := by
        intro m; induction m with
        | zero =>
            refine ⟨fun _ => 1, fun _ => zero_lt_one, by simp only [Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, nsmul_eq_mul, Nat.cast_one, mul_one], ?_⟩
            ext a b
            have ha : a.val < 1 := by simpa using a.isLt
            have hb : b.val < 1 := by simpa using b.isLt
            have hab : a = b := Fin.ext (by omega)
            subst hab
            have h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm a).2 :=
              Fin.ext (by
                have h1a : (finProdFinEquiv.symm a).1.val < 1 := by simpa using (finProdFinEquiv.symm a).1.isLt
                have h2a : (finProdFinEquiv.symm a).2.val < 1 := by simpa using (finProdFinEquiv.symm a).2.isLt
                omega)
            simp only [bipPowMat, pureBipState, Matrix.one_apply_eq, Matrix.of_apply, h1, and_self,
              ↓reduceIte, mul_one, Real.sqrt_one, Complex.ofReal_one]
        | succ m ih =>
            obtain ⟨lam_m, hlm_pos, hlm_sum, hlm_eq⟩ := ih
            let e_pow : Fin (k ^ (m + 1)) ≃ Fin (k ^ m) × Fin k :=
              (finCongr (pow_succ k m)).trans finProdFinEquiv.symm
            let lam' : Fin (k ^ (m + 1)) → ℝ := fun idx => lam_m (e_pow idx).1 * lam (e_pow idx).2
            refine ⟨lam', fun idx => mul_pos (hlm_pos _) (hlam _), ?_, ?_⟩
            · rw [← Equiv.sum_comp e_pow.symm]
              simp only [lam', Equiv.apply_symm_apply, Fintype.sum_prod_type]
              have hsplit : ∀ a : Fin (k ^ m), ∑ b : Fin k, (lam_m a * lam b) ^ (α / (2 * α - 1)) =
                  (lam_m a) ^ (α / (2 * α - 1)) * Z := fun a => by
                simp only [Real.mul_rpow (hlm_pos a).le (hlam _).le, ← Finset.mul_sum]; rfl
              simp only [hsplit, ← Finset.sum_mul, hlm_sum, pow_succ]
            · simp only [bipPowMat, hlm_eq]
              ext a b
              simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
                pureBipState, bipGroupEquiv, e_pow, Equiv.trans_apply, Equiv.symm_trans_apply,
                Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.prodProdProdComm_symm,
                Equiv.prodProdProdComm_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
                Equiv.symm_symm, Equiv.symm_apply_apply, lam']
              set pa := finProdFinEquiv.symm a; set pb := finProdFinEquiv.symm b
              set pa1 := finProdFinEquiv.symm (finCongr (pow_succ k m) pa.1)
              set pa2 := finProdFinEquiv.symm (finCongr (pow_succ k m) pa.2)
              set pb1 := finProdFinEquiv.symm (finCongr (pow_succ k m) pb.1)
              set pb2 := finProdFinEquiv.symm (finCongr (pow_succ k m) pb.2)
              have hpow_eq_prod : k ^ m * k * (k ^ m * k) = k ^ (m + 1) * k ^ (m + 1) := by
                rw [pow_succ]
              have hcast_a : finProdFinEquiv.symm ((finCongr hpow_eq_prod).symm a) =
                  (finCongr (pow_succ k m) pa.1, finCongr (pow_succ k m) pa.2) := by
                apply finProdFinEquiv.injective
                simp only [Equiv.apply_symm_apply]
                apply Fin.ext
                change a.val = (pa.2.val + (k ^ m * k) * pa.1.val)
                have hpa_val : pa.2.val + k ^ (m + 1) * pa.1.val = a.val := by
                  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply a)
                  simpa [pa, finProdFinEquiv] using h
                rw [← pow_succ k m, hpa_val]
              have hcast_b : finProdFinEquiv.symm ((finCongr hpow_eq_prod).symm b) =
                  (finCongr (pow_succ k m) pb.1, finCongr (pow_succ k m) pb.2) := by
                apply finProdFinEquiv.injective
                simp only [Equiv.apply_symm_apply]
                apply Fin.ext
                change b.val = (pb.2.val + (k ^ m * k) * pb.1.val)
                have hpb_val : pb.2.val + k ^ (m + 1) * pb.1.val = b.val := by
                  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply b)
                  simpa [pb, finProdFinEquiv] using h
                rw [← pow_succ k m, hpb_val]
              rw [hcast_a, hcast_b]
              change (if pa1.1 = pa2.1 ∧ pb1.1 = pb2.1 then ((Real.sqrt (lam_m pa1.1 * lam_m pb1.1) : ℝ) : ℂ) else 0) *
                  (if pa1.2 = pa2.2 ∧ pb1.2 = pb2.2 then ((Real.sqrt (lam pa1.2 * lam pb1.2) : ℝ) : ℂ) else 0) =
                  if pa.1 = pa.2 ∧ pb.1 = pb.2 then
                    ((Real.sqrt (lam_m pa1.1 * lam pa1.2 * (lam_m pb1.1 * lam pb1.2)) : ℝ) : ℂ) else 0
              have hiff1 : pa1.1 = pa2.1 ∧ pa1.2 = pa2.2 ↔ pa.1 = pa.2 := by
                constructor
                · intro h; exact (finCongr (pow_succ k m)).injective (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2))
                · intro h; simp [pa1, pa2, h]
              have hiff2 : pb1.1 = pb2.1 ∧ pb1.2 = pb2.2 ↔ pb.1 = pb.2 := by
                constructor
                · intro h; exact (finCongr (pow_succ k m)).injective (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2))
                · intro h; simp [pb1, pb2, h]
              by_cases hpa : pa.1 = pa.2 <;> by_cases hpb : pb.1 = pb.2
              · have h1 := hiff1.mpr hpa; have h2 := hiff2.mpr hpb
                rw [if_pos ⟨h1.1, h2.1⟩, if_pos ⟨h1.2, h2.2⟩, if_pos ⟨hpa, hpb⟩, ← Complex.ofReal_mul,
                  ← Real.sqrt_mul (mul_nonneg (hlm_pos _).le (hlm_pos _).le)]
                congr 2; ring
              · split_ifs
                all_goals
                  first
                  | exact absurd (hiff2.mp ⟨‹_ ∧ _›.2, ‹_ ∧ _›.2⟩) hpb
                  | exact absurd ‹pa.1 = pa.2 ∧ pb.1 = pb.2›.2 hpb
                  | ring
              · split_ifs
                all_goals
                  first
                  | exact absurd (hiff1.mp ⟨‹_ ∧ _›.1, ‹_ ∧ _›.1⟩) hpa
                  | exact absurd ‹pa.1 = pa.2 ∧ pb.1 = pb.2›.1 hpa
                  | ring
              · split_ifs
                all_goals
                  first
                  | exact absurd (hiff1.mp ⟨‹_ ∧ _›.1, ‹_ ∧ _›.1⟩) hpa
                  | exact absurd ‹pa.1 = pa.2 ∧ pb.1 = pb.2›.1 hpa
                  | ring
      obtain ⟨lam_n, hln_pos, hln_sum, hln_eq⟩ := hpow_is_pure n
      have hbounds := sandwichedRenyiExp_inf_bounds (H N) hα
      have hinf_ge : (((Z ^ (2 * α - 1)) ^ n : ℝ) : EReal) ≤
          ⨅ ρ ∈ (H N).A, ⨅ σ ∈ (H N).B, sandwichedRenyiExp α ρ σ := by
        refine le_iInf₂ fun ρ hρ => le_iInf₂ fun σ hσ => ?_
        rw [hA N, Set.mem_singleton_iff] at hρ; subst hρ
        rw [hln_eq]
        have hlb := pureBipState_pptr_lower_bound (pow_pos hk n) hα hln_pos (hB_hi N hσ)
        have hpow_eq : (Z ^ n) ^ (2 * α - 1) = (Z ^ (2 * α - 1)) ^ n := by
          rw [← Real.rpow_natCast Z n, ← Real.rpow_mul hZ_pos.le, mul_comm (n : ℝ),
            Real.rpow_mul hZ_pos.le, Real.rpow_natCast]
        rw [hln_sum, hpow_eq] at hlb
        exact hlb
      have hfin : (⨅ ρ ∈ (H N).A, ⨅ σ ∈ (H N).B, sandwichedRenyiExp α ρ σ) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) hbounds.2
      have hbot : (⨅ ρ ∈ (H N).A, ⨅ σ ∈ (H N).B, sandwichedRenyiExp α ρ σ) ≠ ⊥ := by
        intro hb; rw [hb] at hbounds; exact not_le_of_gt (EReal.bot_lt_coe 1) hbounds.1
      have htoReal_ge : Real.exp ((n : ℝ) * (α - 1) * pureEntFormula lam α) ≤
          EReal.toReal (⨅ ρ ∈ (H N).A, ⨅ σ ∈ (H N).B, sandwichedRenyiExp α ρ σ) := by
        rw [hexp_pure, ← EReal.coe_le_coe_iff, EReal.coe_toReal hfin hbot]; exact hinf_ge
      have hlog := Real.log_le_log (Real.exp_pos _) htoReal_ge
      rw [Real.log_exp] at hlog
      unfold dAlphaN
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos hn_pos hα1)]
      linarith
    exact le_antisymm hup hlo
  -- Apply Theorem 2(1) via `theorem6_part2_i_pure_states`!
  have hd_tend : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (pureEntFormula lam α)) :=
    fun α hα => tendsto_const_nhds.congr fun N => (hd_eq α hα N).symm
  have hall := (theorem2_part2_corner_localization (D := fun N => k ^ (N + 1) * k ^ (N + 1)) H
    (fun N => bipPowMat (N + 1) (pureBipState lam)) hA hd_tend).2.2 (fun t ht => by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hα : 1 < 1 / (1 - t) := (one_lt_div h1t).mpr (by linarith [ht.1])
      have hinv : DifferentiableAt ℝ (fun u : ℝ => 1 / (1 - u)) t :=
        (differentiableAt_const (1 : ℝ)).div ((differentiableAt_const 1).sub differentiableAt_id) h1t.ne'
      exact differentiableAt_id.mul
        (DifferentiableAt.comp (g := pureEntFormula lam) (f := fun u : ℝ => 1 / (1 - u)) t
          (pureEntFormula_differentiableAt hk hlam hα) hinv)) r
  exact ⟨hd_eq, hall.1.trans hall.2, hall.2⟩

/-! ### 2b. General Two-Projector Commuting Rényi Formula (Shared by Isotropic & Werner States) -/

/-- For any orthogonal projector `P` (`P.PosSemidef`, `P * P = P`) and scalars `a, b ≥ 0`,
`matRpow (a • P + b • (1 - P)) s = (if a ≤ 0 then 0 else a^s) • P + (if b ≤ 0 then 0 else b^s) • (1 - P)`. -/
lemma matRpow_two_proj {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hP_psd : P.PosSemidef) (hP_idem : P * P = P) (a b s : ℝ) :
    matRpow (((a : ℝ) : ℂ) • P + ((b : ℝ) : ℂ) • (1 - P)) s =
      ((if a ≤ 0 then 0 else a ^ s : ℝ) : ℂ) • P +
      ((if b ≤ 0 then 0 else b ^ s : ℝ) : ℂ) • (1 - P) := by
  classical
  have hH := hP_psd.isHermitian
  set U : Matrix (Fin D) (Fin D) ℂ := ↑hH.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hP_spec : P = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have heig01 : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i => by
    have hD : star U * P * U = Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) := by
      conv_lhs => rw [hP_spec]
      have h1 : star U * (U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * star U) * U =
          (star U * U) * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * (star U * U) := by
        simp only [Matrix.mul_assoc]
      rw [h1, hUstarU, Matrix.one_mul, Matrix.mul_one]
    have hD2 : star U * (P * P) * U = Matrix.diagonal (fun j => ((hH.eigenvalues j ^ 2 : ℝ) : ℂ)) := by
      have : star U * (P * P) * U = (star U * P * U) * (star U * P * U) := by
        calc star U * (P * P) * U = star U * (P * (1 * P)) * U := by rw [Matrix.one_mul]
          _ = star U * (P * ((U * star U) * P)) * U := by rw [hUU]
          _ = (star U * P * U) * (star U * P * U) := by simp only [Matrix.mul_assoc]
      rw [this, hD, Matrix.diagonal_mul_diagonal]
      congr 1; ext j; simp [sq]
    have h1 : (star U * (P * P) * U) i i = (star U * P * U) i i := by rw [hP_idem]
    rw [hD2, hD, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h1
    have hsq : hH.eigenvalues i ^ 2 = hH.eigenvalues i := by exact_mod_cast h1
    rcases mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith) with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  have hone_d : (1 : Matrix (Fin D) (Fin D) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
  have hdiag : ((a : ℝ) : ℂ) • P + ((b : ℝ) : ℂ) • (1 - P) =
      U * Matrix.diagonal (fun i => ((a * hH.eigenvalues i + b * (1 - hH.eigenvalues i) : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hP_spec, hone_d]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext x y; by_cases h : x = y
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h]
  rw [matRpow_eq_of_unitary_diag hUU hUstarU _ hdiag s]
  conv_rhs => rw [hP_spec, hone_d]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext x y; by_cases h : x = y
  · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rcases heig01 x with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp only [Matrix.diagonal_apply_ne _ h, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_ne h]
    split_ifs <;> simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- For an orthogonal projector `P` with `Tr(P) = r₁` and `Tr(1 - P) = r₂` (`r₁, r₂ > 0`),
and commuting operators `ρ = (p/r₁) P + ((1-p)/r₂) (1-P)`, `σ = (x/r₁) P + (y/r₂) (1-P)`
with `p ∈ [0, 1]`, `x, y ≥ 0`, `p > 0 → x > 0`, `1 - p > 0 → y > 0`, and `α > 1`:
`sandwichedRenyiExp α ρ σ = (p^α * x^(1-α) + (1-p)^α * y^(1-α) : EReal)`! -/
lemma sandwichedRenyiExp_two_proj {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hP_psd : P.PosSemidef) (hP_idem : P * P = P)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hTrP : P.trace = ((r₁ : ℝ) : ℂ)) (hTrQ : (1 - P).trace = ((r₂ : ℝ) : ℂ))
    {α p x y : ℝ} (hα : 1 < α)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hsx : 0 < p → 0 < x) (hsy : 0 < 1 - p → 0 < y) :
    sandwichedRenyiExp α
      (((p / r₁ : ℝ) : ℂ) • P + (((1 - p) / r₂ : ℝ) : ℂ) • (1 - P))
      (((x / r₁ : ℝ) : ℂ) • P + ((y / r₂ : ℝ) : ℂ) • (1 - P)) =
      (((p ^ α * x ^ (1 - α) + (1 - p) ^ α * y ^ (1 - α) : ℝ) : EReal)) := by
  have hα0 : 0 < α := by linarith
  set Q := (1 : Matrix (Fin D) (Fin D) ℂ) - P
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hP_idem]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hP_idem]
  have hQQ : Q * Q = Q := by
    calc Q * Q = (1 - P) * 1 - (1 - P) * P := Matrix.mul_sub (1 - P) 1 P
      _ = (1 - P) - (1 * P - P * P) := by rw [Matrix.mul_one, Matrix.sub_mul]
      _ = 1 - P := by rw [Matrix.one_mul, hP_idem, sub_self, sub_zero]
      _ = Q := rfl
  have hmul_ab : ∀ a₁ b₁ a₂ b₂ : ℂ,
      (a₁ • P + b₁ • Q) * (a₂ • P + b₂ • Q) = (a₁ * a₂) • P + (b₁ * b₂) • Q := fun a₁ b₁ a₂ b₂ => by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hP_idem, hPQ, hQP, hQQ,
      smul_zero, add_zero, zero_add, smul_smul, mul_comm]
  have hsupp : SuppIncluded
      (((p / r₁ : ℝ) : ℂ) • P + (((1 - p) / r₂ : ℝ) : ℂ) • Q)
      (((x / r₁ : ℝ) : ℂ) • P + ((y / r₂ : ℝ) : ℂ) • Q) := by
    refine ⟨?_, ?_⟩
    · intro h0
      have htr := congrArg Matrix.trace h0
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hTrP, hTrQ, Matrix.trace_zero] at htr
      have hre := congrArg Complex.re htr
      simp only [Complex.add_re, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re,
        div_mul_cancel₀ _ hr₁.ne', div_mul_cancel₀ _ hr₂.ne'] at hre
      rcases lt_or_eq_of_le hp0 with hp_pos | rfl
      · linarith [hsx hp_pos]
      · linarith [hsy (by linarith : (0 : ℝ) < 1 - 0)]
    · rw [matRpow_two_proj hP_psd hP_idem (x / r₁) (y / r₂) 0, hmul_ab, hmul_ab]
      congr 1
      · congr 1
        rcases lt_or_eq_of_le hp0 with hp_pos | rfl
        · have hx_pos : 0 < x / r₁ := div_pos (hsx hp_pos) hr₁
          simp [not_le.mpr hx_pos]
        · simp
      · congr 1
        rcases lt_or_eq_of_le (sub_nonneg.mpr hp1) with h1p_pos | h1p_zero
        · have hy_pos : 0 < y / r₂ := div_pos (hsy h1p_pos) hr₂
          simp [not_le.mpr hy_pos]
        · simp [← h1p_zero]
  simp only [sandwichedRenyiExp, hsupp, ↓reduceIte]
  congr 1
  set t := (α - 1) / α
  rw [matRpow_two_proj hP_psd hP_idem (x / r₁) (y / r₂) (-t / 2), hmul_ab, hmul_ab]
  set c₁ : ℝ := (if x / r₁ ≤ 0 then 0 else (x / r₁) ^ (-t / 2)) * (p / r₁) *
    (if x / r₁ ≤ 0 then 0 else (x / r₁) ^ (-t / 2))
  set c₂ : ℝ := (if y / r₂ ≤ 0 then 0 else (y / r₂) ^ (-t / 2)) * ((1 - p) / r₂) *
    (if y / r₂ ≤ 0 then 0 else (y / r₂) ^ (-t / 2))
  have hcast : (((if x / r₁ ≤ 0 then 0 else (x / r₁) ^ (-t / 2) : ℝ) : ℂ) * ((p / r₁ : ℝ) : ℂ) *
      ((if x / r₁ ≤ 0 then 0 else (x / r₁) ^ (-t / 2) : ℝ) : ℂ)) • P +
      (((if y / r₂ ≤ 0 then 0 else (y / r₂) ^ (-t / 2) : ℝ) : ℂ) * (((1 - p) / r₂ : ℝ) : ℂ) *
      ((if y / r₂ ≤ 0 then 0 else (y / r₂) ^ (-t / 2) : ℝ) : ℂ)) • Q =
      ((c₁ : ℝ) : ℂ) • P + ((c₂ : ℝ) : ℂ) • Q := by
    simp only [c₁, c₂, Complex.ofReal_mul]
  rw [hcast, matRpow_two_proj hP_psd hP_idem c₁ c₂ α, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, hTrP, hTrQ]
  simp only [Complex.add_re, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hterm1 : (if c₁ ≤ 0 then 0 else c₁ ^ α) * r₁ = p ^ α * x ^ (1 - α) := by
    rcases lt_or_eq_of_le hp0 with hp_pos | rfl
    · have hx_pos : 0 < x := hsx hp_pos
      have hxr : 0 < x / r₁ := div_pos hx_pos hr₁
      have hc1_eq : c₁ = (p / r₁) * (x / r₁) ^ (-t) := by
        simp only [c₁, not_le.mpr hxr, ↓reduceIte]
        rw [mul_comm _ (p / r₁), mul_assoc, ← Real.rpow_add hxr, show -t / 2 + -t / 2 = -t by ring]
      have hc1_pos : 0 < c₁ := by rw [hc1_eq]; exact mul_pos (div_pos hp_pos hr₁) (Real.rpow_pos_of_pos hxr _)
      rw [if_neg (not_le.mpr hc1_pos), hc1_eq, Real.mul_rpow (div_pos hp_pos hr₁).le (Real.rpow_pos_of_pos hxr _).le,
        ← Real.rpow_mul hxr.le, show -t * α = 1 - α by simp only [t]; field_simp [hα0.ne']; ring,
        Real.div_rpow hp_pos.le hr₁.le, Real.div_rpow hx_pos.le hr₁.le]
      have hr1_pow : r₁ ^ α * r₁ ^ (1 - α) = r₁ := by
        rw [← Real.rpow_add hr₁, add_sub_cancel, Real.rpow_one]
      calc p ^ α / r₁ ^ α * (x ^ (1 - α) / r₁ ^ (1 - α)) * r₁
          = p ^ α * x ^ (1 - α) * (r₁ / (r₁ ^ α * r₁ ^ (1 - α))) := by ring
        _ = p ^ α * x ^ (1 - α) := by rw [hr1_pow, div_self hr₁.ne', mul_one]
    · have hc1 : c₁ = 0 := by simp [c₁]
      simp [hc1, Real.zero_rpow hα0.ne']
  have hterm2 : (if c₂ ≤ 0 then 0 else c₂ ^ α) * r₂ = (1 - p) ^ α * y ^ (1 - α) := by
    rcases lt_or_eq_of_le (sub_nonneg.mpr hp1) with h1p_pos | h1p_zero
    · have hy_pos : 0 < y := hsy h1p_pos
      have hyr : 0 < y / r₂ := div_pos hy_pos hr₂
      have hc2_eq : c₂ = ((1 - p) / r₂) * (y / r₂) ^ (-t) := by
        simp only [c₂, not_le.mpr hyr, ↓reduceIte]
        rw [mul_comm _ ((1 - p) / r₂), mul_assoc, ← Real.rpow_add hyr, show -t / 2 + -t / 2 = -t by ring]
      have hc2_pos : 0 < c₂ := by rw [hc2_eq]; exact mul_pos (div_pos h1p_pos hr₂) (Real.rpow_pos_of_pos hyr _)
      rw [if_neg (not_le.mpr hc2_pos), hc2_eq, Real.mul_rpow (div_pos h1p_pos hr₂).le (Real.rpow_pos_of_pos hyr _).le,
        ← Real.rpow_mul hyr.le, show -t * α = 1 - α by simp only [t]; field_simp [hα0.ne']; ring,
        Real.div_rpow h1p_pos.le hr₂.le, Real.div_rpow hy_pos.le hr₂.le]
      have hr2_pow : r₂ ^ α * r₂ ^ (1 - α) = r₂ := by
        rw [← Real.rpow_add hr₂, add_sub_cancel, Real.rpow_one]
      calc (1 - p) ^ α / r₂ ^ α * (y ^ (1 - α) / r₂ ^ (1 - α)) * r₂
          = (1 - p) ^ α * y ^ (1 - α) * (r₂ / (r₂ ^ α * r₂ ^ (1 - α))) := by ring
        _ = (1 - p) ^ α * y ^ (1 - α) := by rw [hr2_pow, div_self hr₂.ne', mul_one]
    · have h1p : 1 - p = 0 := h1p_zero.symm
      have hc2 : c₂ = 0 := by simp [c₂, h1p]
      simp [hc2, h1p, Real.zero_rpow hα0.ne']
  rw [hterm1, hterm2]

/-! ### 3. Theorem 6, Part 2(ii): Isotropic States (Full Closure — Zero External `hd`) -/

/-- Elementary zero-Haar-measure proof that `isotropicState d (1/d) ∈ SEPSet d d` for all `d ≥ 2`:
average `|u_f⟩⟨u_f| ⊗ |ū_f⟩⟨ū_f|` over the `4^d` fourth-roots-of-unity phase vectors
`u_f(a) = I^{f a} / √d` to get `M₁ ∈ SEPSet d d` with `d^2 • M₁ = 1 + d • Φ_d^+ - ∑_a |aa⟩⟨aa|`,
and mix with `M₂ = (1/d) ∑_a |aa⟩⟨aa| ∈ SEPSet d d`! -/
lemma isotropicState_one_div_mem_SEPSet {d : ℕ} (hd : 2 ≤ d) :
    isotropicState d (d : ℝ)⁻¹ ∈ SEPSet d d := by
  have hd_pos : 0 < d := by omega
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  -- Pure product states `|u_f⟩⟨u_f| ⊗ |ū_f⟩⟨ū_f|` for `f : Fin d → Fin 4`:
  let ph : Fin 4 → ℂ := fun z => Complex.I ^ (z : ℕ)
  have hph_conj : ∀ z : Fin 4, star (ph z) * ph z = 1 := fun z => by
    fin_cases z <;> simp [ph, Complex.star_def, Complex.I_sq]
  let u : (Fin d → Fin 4) → Fin d → ℂ := fun f a => ph (f a) / ((Real.sqrt d : ℝ) : ℂ)
  let rhoA : (Fin d → Fin 4) → Matrix (Fin d) (Fin d) ℂ := fun f => Matrix.vecMulVec (u f) (star (u f))
  let rhoB : (Fin d → Fin 4) → Matrix (Fin d) (Fin d) ℂ := fun f => Matrix.vecMulVec (star (u f)) (u f)
  have houter_den : ∀ (v : Fin d → ℂ), (∑ a : Fin d, v a * star (v a) = 1) →
      Matrix.vecMulVec v (star v) ∈ DensitySet d := fun v hv => by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
      have hq : star x ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec x = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
          star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq, Complex.star_def, mul_comm, Complex.mul_conj, Complex.nonneg_iff]
      exact ⟨Complex.normSq_nonneg _, rfl⟩
    · simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply] using hv
  have hrhoA_den : ∀ f, rhoA f ∈ DensitySet d := fun f => houter_den (u f) (by
    have hterm : ∀ a : Fin d, u f a * star (u f a) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := fun a => by
      simp only [u, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, mul_comm (ph (f a)), ← Complex.star_def, hph_conj, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hd_r.le, one_div, Complex.ofReal_inv]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hd_r.ne', Complex.ofReal_one])
  have hrhoB_den : ∀ f, rhoB f ∈ DensitySet d := fun f => by
    have hEq : rhoB f = Matrix.vecMulVec (star (u f)) (star (star (u f))) := by simp [rhoB]
    rw [hEq]; exact houter_den (star (u f)) (by
      have hterm : ∀ a : Fin d, star (u f a) * u f a = (((d : ℝ)⁻¹ : ℝ) : ℂ) := fun a => by
        simp only [u, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_div_comm, ← Complex.star_def, hph_conj, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hd_r.le, one_div, Complex.ofReal_inv]
      simp only [Pi.star_apply, star_star, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hd_r.ne', Complex.ofReal_one])
  let M₁ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
    (((4 : ℝ) ^ d)⁻¹) • ∑ f : Fin d → Fin 4, kronMat (rhoA f) (rhoB f)
  have hM₁_mem : M₁ ∈ SEPSet d d := by
    have hrew : M₁ = ∑ f : Fin d → Fin 4, (((4 : ℝ) ^ d)⁻¹) • kronMat (rhoA f) (rhoB f) := by
      simp [M₁, Finset.smul_sum]
    rw [hrew]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_
      (fun f _ => subset_convexHull ℝ _ ⟨rhoA f, rhoB f, hrhoA_den f, hrhoB_den f, rfl⟩)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  let E : Fin d → Matrix (Fin d) (Fin d) ℂ := fun a => Matrix.diagonal fun i => if i = a then 1 else 0
  have hE_den : ∀ a, E a ∈ DensitySet d := fun a =>
    ⟨by rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> simp, by simp [E, Matrix.trace_diagonal]⟩
  let M₂ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
    ((d : ℝ)⁻¹) • ∑ a : Fin d, kronMat (E a) (E a)
  have hM₂_mem : M₂ ∈ SEPSet d d := by
    have hrew : M₂ = ∑ a : Fin d, ((d : ℝ)⁻¹) • kronMat (E a) (E a) := by simp [M₂, Finset.smul_sum]
    rw [hrew]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ => inv_nonneg.mpr hd_r.le) ?_
      (fun a _ => subset_convexHull ℝ _ ⟨E a, E a, hE_den a, hE_den a, rfl⟩)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hd_r.ne'
  -- Key character-sum identity: for any `a b c e : Fin d`,
  -- `∑ f : Fin d → Fin 4, ph (f a) * star (ph (f c)) * star (ph (f b)) * ph (f e)`
  -- equals `4^d` if `(a = b ∧ c = e) ∨ (a = c ∧ b = e)` and `0` otherwise!
  have hchar_sum : ∀ a b c e : Fin d,
      (∑ f : Fin d → Fin 4, ph (f a) * star (ph (f c)) * star (ph (f b)) * ph (f e)) =
      if (a = b ∧ c = e) ∨ (a = c ∧ b = e) then (((4 : ℝ) ^ d : ℝ) : ℂ) else 0 := by
    intro a b c e
    -- Factor `∑_{f : Fin d → Fin 4} ∏_{x : Fin d} g_x (f x) = ∏_{x : Fin d} ∑_{z : Fin 4} g_x z`!
    let g : Fin d → Fin 4 → ℂ := fun x z =>
      (if x = a then ph z else 1) * (if x = c then star (ph z) else 1) *
      (if x = b then star (ph z) else 1) * (if x = e then ph z else 1)
    have hprod_eq : ∀ f : Fin d → Fin 4,
        ph (f a) * star (ph (f c)) * star (ph (f b)) * ph (f e) = ∏ x : Fin d, g x (f x) := fun f => by
      simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum]
    by_cases hcond : (a = b ∧ c = e) ∨ (a = c ∧ b = e)
    · rw [if_pos hcond]
      have hfactor : ∀ x : Fin d, ∑ z : Fin 4, g x z = 4 := fun x => by
        have hph2 : ∀ z : Fin 4, ph z * star (ph z) = 1 := fun z => by rw [mul_comm]; exact hph_conj z
        trans ∑ z : Fin 4, (1 : ℂ)
        · refine Finset.sum_congr rfl fun z _ => ?_
          rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hxa : x = a <;> by_cases hxc : x = c <;> simp only [g]
            · rw [if_pos hxa, if_pos hxc, if_pos hxa, if_pos hxc]
              calc ph z * star (ph z) * star (ph z) * ph z = (ph z * star (ph z)) * (star (ph z) * ph z) := by ring
                _ = 1 := by rw [hph2, hph_conj, mul_one]
            · rw [if_pos hxa, if_neg hxc, if_pos hxa, if_neg hxc, mul_one, mul_one]; exact hph2 z
            · rw [if_neg hxa, if_pos hxc, if_neg hxa, if_pos hxc, one_mul, mul_one]; exact hph_conj z
            · rw [if_neg hxa, if_neg hxc, if_neg hxa, if_neg hxc]; ring
          · by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp only [g]
            · rw [if_pos hxa, if_pos hxa, if_pos hxb, if_pos hxb]
              calc ph z * star (ph z) * star (ph z) * ph z = (ph z * star (ph z)) * (star (ph z) * ph z) := by ring
                _ = 1 := by rw [hph2, hph_conj, mul_one]
            · rw [if_pos hxa, if_pos hxa, if_neg hxb, if_neg hxb, mul_one, mul_one]; exact hph2 z
            · rw [if_neg hxa, if_neg hxa, if_pos hxb, if_pos hxb, one_mul, one_mul]; exact hph_conj z
            · rw [if_neg hxa, if_neg hxa, if_neg hxb, if_neg hxb]; ring
        · simp
      simp [hfactor]
    · rw [if_neg hcond]
      have hzero : ∃ x₀ : Fin d, ∑ z : Fin 4, g x₀ z = 0 := by
        by_cases hab : a = b
        · subst hab
          have hce : c ≠ e := fun h => hcond (Or.inl ⟨rfl, h⟩)
          refine ⟨c, ?_⟩
          by_cases hca : c = a
          · subst hca
            simp only [g, ↓reduceIte, hce, mul_one]
            rw [Fin.sum_univ_four]; simp [ph, Complex.I_sq]
          · simp only [g, hca, ↓reduceIte, hce, mul_one, one_mul]
            rw [Fin.sum_univ_four]; simp [ph, Complex.I_sq]
        · by_cases hac : a = c
          · subst hac
            have hbe : b ≠ e := fun h => hcond (Or.inr ⟨rfl, h⟩)
            refine ⟨b, ?_⟩
            have hba : b ≠ a := Ne.symm hab
            simp only [g, hba, ↓reduceIte, hbe, mul_one, one_mul]
            rw [Fin.sum_univ_four]; simp [ph, Complex.I_sq]
          · refine ⟨a, ?_⟩
            by_cases hae : a = e
            · subst hae
              simp only [g, ↓reduceIte, hab, hac, mul_one]
              rw [Fin.sum_univ_four]; simp [ph, Complex.I_sq]
            · simp only [g, ↓reduceIte, hab, hac, hae, mul_one]
              rw [Fin.sum_univ_four]; simp [ph, Complex.I_sq]
      obtain ⟨x₀, hx₀⟩ := hzero
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) hx₀
  -- Now verify `((d : ℝ) / (d + 1)) • M₁ + (1 / (d + 1)) • M₂ = isotropicState d (d : ℝ)⁻¹` entrywise!
  have hcomb : ((d : ℝ) / ((d : ℝ) + 1)) • M₁ + (1 / ((d : ℝ) + 1)) • M₂ = isotropicState d (d : ℝ)⁻¹ := by
    have hcoeff : (1 - (d : ℝ)⁻¹) / ((d : ℝ) ^ 2 - 1) = 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
      have hd_ne : (d : ℝ) ≠ 0 := hd_r.ne'
      have hd1_ne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'
      have hd2_ne : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
      field_simp; ring
    ext i j
    set p := finProdFinEquiv.symm i; set q := finProdFinEquiv.symm j
    have hM₁_ij : M₁ i j = if (p.1 = p.2 ∧ q.1 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2) then
        (((d : ℝ) ^ 2)⁻¹ : ℂ) else 0 := by
      simp only [M₁, Matrix.smul_apply, Matrix.sum_apply, kronMat, Matrix.of_apply, rhoA, rhoB,
        Matrix.vecMulVec_apply, Pi.star_apply, u, Complex.real_smul]
      have hterm : ∀ f : Fin d → Fin 4,
          (ph (f p.1) / ((Real.sqrt d : ℝ) : ℂ) * star (ph (f q.1) / ((Real.sqrt d : ℝ) : ℂ))) *
          (star (ph (f p.2) / ((Real.sqrt d : ℝ) : ℂ)) * (ph (f q.2) / ((Real.sqrt d : ℝ) : ℂ))) =
          (ph (f p.1) * star (ph (f q.1)) * star (ph (f p.2)) * ph (f q.2)) / (((d : ℝ) ^ 2 : ℝ) : ℂ) := fun f => by
        simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
        have hsq : (((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ)) *
            (((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ)) = (((d : ℝ) ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_r.le, ← Complex.ofReal_mul, sq]
        rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, hsq]
        congr 1; ring
      have hsum_eq : (∑ f : Fin d → Fin 4,
          (ph (f p.1) / ((Real.sqrt d : ℝ) : ℂ) * star (ph (f q.1) / ((Real.sqrt d : ℝ) : ℂ))) *
          (star (ph (f p.2) / ((Real.sqrt d : ℝ) : ℂ)) * (ph (f q.2) / ((Real.sqrt d : ℝ) : ℂ)))) =
          (∑ f : Fin d → Fin 4, ph (f p.1) * star (ph (f q.1)) * star (ph (f p.2)) * ph (f q.2)) /
            (((d : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => hterm f
      rw [hsum_eq, hchar_sum p.1 p.2 q.1 q.2]
      split_ifs
      · rw [← mul_div_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),
          Complex.ofReal_one, one_div, Complex.ofReal_pow]
      · rw [zero_div, mul_zero]
    have hM₂_ij : M₂ i j = if p.1 = p.2 ∧ q.1 = q.2 ∧ p.1 = q.1 then (((d : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
      simp only [M₂, Matrix.smul_apply, Matrix.sum_apply, kronMat, Matrix.of_apply, E,
        Matrix.diagonal_apply, Complex.real_smul]
      by_cases hcond : p.1 = p.2 ∧ q.1 = q.2 ∧ p.1 = q.1
      · rw [if_pos hcond]
        have hsum : (∑ a : Fin d, (if p.1 = q.1 then if p.1 = a then (1 : ℂ) else 0 else 0) *
            (if p.2 = q.2 then if p.2 = a then (1 : ℂ) else 0 else 0)) = 1 := by
          rw [Finset.sum_eq_single p.1]
          · have h22 : p.2 = q.2 := hcond.1.symm.trans (hcond.2.2.trans hcond.2.1)
            rw [if_pos hcond.2.2, if_pos rfl, if_pos h22, if_pos hcond.1.symm, mul_one]
          · intro a _ ha; simp [Ne.symm ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, mul_one]
      · rw [if_neg hcond]
        have hsum : (∑ a : Fin d, (if p.1 = q.1 then if p.1 = a then (1 : ℂ) else 0 else 0) *
            (if p.2 = q.2 then if p.2 = a then (1 : ℂ) else 0 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases h1 : p.1 = q.1
          · by_cases h2 : p.2 = q.2
            · by_cases h3 : p.1 = a
              · have h4 : p.2 ≠ a := fun h => hcond ⟨h3.trans h.symm, (h1.symm.trans (h3.trans h.symm)).trans h2, h1⟩
                simp [h4]
              · simp [h3]
            · simp [h2]
          · simp [h1]
        rw [hsum, mul_zero]
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hM₁_ij, hM₂_ij,
      isotropicState, maxEntState, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, hcoeff]
    have hij_iff : i = j ↔ p.1 = q.1 ∧ p.2 = q.2 := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · intro h; exact finProdFinEquiv.symm.injective (Prod.ext h.1 h.2)
    have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hd1_ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast hd1_pos.ne'
    have hd2_ne : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    have h1_c : (d : ℂ) / ((d : ℂ) + 1) * ((d : ℂ) ^ 2)⁻¹ + 1 / ((d : ℂ) + 1) * (d : ℂ)⁻¹ =
        (d : ℂ)⁻¹ * (d : ℂ)⁻¹ + 1 / ((d : ℂ) * ((d : ℂ) + 1)) * (1 - (d : ℂ)⁻¹) := by
      field_simp [hd_ne, hd1_ne, hd2_ne]; ring
    have h2_c : (d : ℂ) / ((d : ℂ) + 1) * ((d : ℂ) ^ 2)⁻¹ =
        (d : ℂ)⁻¹ * (d : ℂ)⁻¹ + 1 / ((d : ℂ) * ((d : ℂ) + 1)) * (-(d : ℂ)⁻¹) := by
      field_simp [hd_ne, hd1_ne, hd2_ne]; ring
    have h3_c : (d : ℂ) / ((d : ℂ) + 1) * ((d : ℂ) ^ 2)⁻¹ =
        1 / ((d : ℂ) * ((d : ℂ) + 1)) := by
      field_simp [hd_ne, hd1_ne, hd2_ne]
    by_cases h1 : p.1 = p.2 ∧ q.1 = q.2
    · by_cases h2 : p.1 = q.1
      · have hij : i = j := hij_iff.mpr ⟨h2, h1.1.symm.trans (h2.trans h1.2)⟩
        rw [if_pos (Or.inl h1), if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1, if_pos hij]
        push_cast; exact h1_c
      · have hij : i ≠ j := fun h => h2 (hij_iff.mp h).1
        rw [if_pos (Or.inl h1), if_neg (fun h => h2 h.2.2), if_pos h1, if_neg hij]
        push_cast; simpa [mul_zero, add_zero, zero_sub] using h2_c
    · by_cases hij : i = j
      · have h2 := hij_iff.mp hij
        rw [if_pos (Or.inr h2), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, if_pos hij]
        push_cast; simpa [mul_zero, add_zero, zero_add, sub_zero, mul_one] using h3_c
      · have h2 : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun h => hij (hij_iff.mpr h)
        rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, if_neg hij]
        simp
  rw [← hcomb]
  refine (convex_convexHull ℝ _) hM₁_mem hM₂_mem (div_nonneg hd_r.le hd1_pos.le)
    (div_nonneg zero_le_one hd1_pos.le) ?_
  field_simp [hd1_pos.ne']

lemma isotropicState_mem_densitySet {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    isotropicState d F ∈ DensitySet (d * d) := by
  have hd_pos : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hΦ_tr : (maxEntState d).trace = 1 := by
    have h := trace_partialTranspose d d (swapMat d)
    rw [partialTranspose_swapMat hd_pos, Matrix.trace_smul, trace_swapMat, smul_eq_mul] at h
    have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    exact mul_left_cancel₀ hd0 (by simpa using h)
  have h1Φ_tr : (1 - maxEntState d).trace = (((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, hΦ_tr, Fintype.card_fin]; push_cast; ring
  refine ⟨(posSemidef_smul_real (maxEntState_posSemidef d) hF0).add
      (posSemidef_smul_real (Matrix.le_iff.mp (maxEntState_le_one hd_pos)) (div_nonneg (sub_nonneg.mpr hF1) hd2.le)), ?_⟩
  simp only [isotropicState, Matrix.trace_add, Matrix.trace_smul, hΦ_tr, h1Φ_tr, smul_eq_mul, mul_one,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ hd2.ne', ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one]

/-- Exact sandwiched Rényi divergence between `isotropicState d F` and `isotropicState d (1/d)`. -/
lemma sandwichedRenyiExp_isotropicState {d : ℕ} (hd : 2 ≤ d) {F α : ℝ}
    (hF_lo : (d : ℝ)⁻¹ < F) (hF_hi : F ≤ 1) (hα : 1 < α) :
    sandwichedRenyiExp α (isotropicState d F) (isotropicState d (d : ℝ)⁻¹) =
      ((Real.exp ((α - 1) * binRenyiDiv F (d : ℝ)⁻¹ α) : ℝ) : EReal) := by
  have hd_pos : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hp_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hp_lt1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hΦ_tr : (maxEntState d).trace = 1 := by
    have h := trace_partialTranspose d d (swapMat d)
    rw [partialTranspose_swapMat hd_pos, Matrix.trace_smul, trace_swapMat, smul_eq_mul] at h
    have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    exact mul_left_cancel₀ hd0 (by simpa using h)
  have h1Φ_tr : (1 - maxEntState d).trace = (((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, hΦ_tr, Fintype.card_fin]; push_cast; ring
  have h2p := sandwichedRenyiExp_two_proj (maxEntState_posSemidef d) (maxEntState_mul_self hd_pos)
    zero_lt_one hd2 (by simpa using hΦ_tr) h1Φ_tr hα (p := F) (x := (d : ℝ)⁻¹) (y := 1 - (d : ℝ)⁻¹)
    (by linarith) hF_hi hp_pos.le (by linarith) (fun _ => hp_pos) (fun _ => by linarith)
  simp only [div_one] at h2p
  change sandwichedRenyiExp α (isotropicState d F) (isotropicState d (d : ℝ)⁻¹) = _ at h2p
  rw [h2p]
  congr 1
  unfold binRenyiDiv
  have hα1 : α - 1 ≠ 0 := by linarith
  have hZ_pos : 0 < F ^ α * ((d : ℝ)⁻¹) ^ (1 - α) + (1 - F) ^ α * (1 - (d : ℝ)⁻¹) ^ (1 - α) := by
    have h1 : 0 < F ^ α * ((d : ℝ)⁻¹) ^ (1 - α) :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hp_pos _)
    have h2 : 0 ≤ (1 - F) ^ α * (1 - (d : ℝ)⁻¹) ^ (1 - α) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    linarith
  rw [← mul_assoc, mul_inv_cancel₀ hα1, one_mul, Real.exp_log hZ_pos]

/-- **Theorem 6, Part 2(ii) — Full closure (ZERO external `hd` hypothesis!):**
For any `d ≥ 2`, `F ∈ (1/d, 1]`, and ANY sequence of bipartite free-state sets `B_n` sandwiched
between `SEP_n` and `PPTr_n` (in particular `SEP_n`, `PPT_n`, or `PPTr_n`), the exact `n`-copy
divergence equals `binRenyiDiv F (1/d) α` for every `N`, and
`lowerExp = upperExp = hoeffdingAntiDiv (binRenyiDiv F (1/d)) r` for all `r ∈ ℝ`! -/
theorem theorem6_part2_ii_isotropic_states_closed {d : ℕ} (hd : 2 ≤ d) {F c₀ : ℝ}
    (hF_lo : (d : ℝ)⁻¹ < F) (hF_hi : F ≤ 1)
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1) * d ^ (N + 1)) (N + 1) c₀)
    (hA : ∀ N : ℕ, (H N).A = {bipPowMat (N + 1) (isotropicState d F)})
    (hB_lo : ∀ N : ℕ, SEPSet (d ^ (N + 1)) (d ^ (N + 1)) ⊆ (H N).B)
    (hB_hi : ∀ N : ℕ, (H N).B ⊆ PPTrSet (d ^ (N + 1)) (d ^ (N + 1)))
    (r : ℝ) :
    (∀ α > 1, ∀ N : ℕ, dAlphaN (H N) α = binRenyiDiv F (d : ℝ)⁻¹ α) ∧
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (binRenyiDiv F (d : ℝ)⁻¹) r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (binRenyiDiv F (d : ℝ)⁻¹) r := by
  have hd_pos : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hd_eq : ∀ α > 1, ∀ N : ℕ, dAlphaN (H N) α = binRenyiDiv F (d : ℝ)⁻¹ α := by
    intro α hα N
    set n := N + 1
    have hα0 : 0 < α := by linarith
    have hα1 : 0 < α - 1 := by linarith
    -- Upper bound via `bipPowMat n (isotropicState d (1/d)) ∈ SEP_n ⊆ (H N).B`:
    have hup : dAlphaN (H N) α ≤ binRenyiDiv F (d : ℝ)⁻¹ α := by
      have hσ_mem : bipPowMat n (isotropicState d (d : ℝ)⁻¹) ∈ (H N).B :=
        hB_lo N (bipPowMat_mem_SEPSet n (isotropicState_one_div_mem_SEPSet hd))
      have hσ_sub : isotropicState d (d : ℝ)⁻¹ ∈ SubNormSet (d * d) :=
        PPTrSet_subset_SubNormSet d d (PPTSet_subset_PPTrSet d d (SEPSet_subset_PPTSet d d (isotropicState_one_div_mem_SEPSet hd)))
      have hρ_den : isotropicState d F ∈ DensitySet (d * d) :=
        isotropicState_mem_densitySet hd (by linarith) hF_hi
      have hval : sandwichedRenyiExp α (bipPowMat n (isotropicState d F)) (bipPowMat n (isotropicState d (d : ℝ)⁻¹)) ≤
          ((Real.exp ((n : ℝ) * (α - 1) * binRenyiDiv F (d : ℝ)⁻¹ α + 0) : ℝ) : EReal) := by
        rw [add_zero, sandwichedRenyiExp_bipPowMat n hα hρ_den hσ_sub,
          sandwichedRenyiExp_isotropicState hd hF_lo hF_hi hα]
        have hpow : (Real.exp ((α - 1) * binRenyiDiv F (d : ℝ)⁻¹ α)) ^ n =
            Real.exp ((n : ℝ) * (α - 1) * binRenyiDiv F (d : ℝ)⁻¹ α) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [← hpow]; exact le_of_eq (by norm_cast)
      simpa using dAlphaN_upper_of_primal_witness (H N) hα (hA N) hσ_mem hval
    -- Lower bound via polar witness `bipPowMat n ω₁ ∈ posPolar (PPTr_n) ⊆ posPolar (H N).B`:
    have hlo : binRenyiDiv F (d : ℝ)⁻¹ α ≤ dAlphaN (H N) α := by
      obtain ⟨hω₁_pol, hω₁_tr⟩ := theorem6_part2_ii_isotropic_polar_witness hd hF_lo hF_hi hα
      set Z : ℝ := F ^ α * ((d : ℝ)⁻¹) ^ (1 - α) + (1 - F) ^ α * (1 - (d : ℝ)⁻¹) ^ (1 - α)
      have hZ_pos : 0 < Z := by
        have h1 : 0 < F ^ α * ((d : ℝ)⁻¹) ^ (1 - α) :=
          mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hp_pos _)
        have h2 : 0 ≤ (1 - F) ^ α * (1 - (d : ℝ)⁻¹) ^ (1 - α) :=
          mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
        linarith
      let a : ℝ := (F / (d : ℝ)⁻¹) ^ α / Z
      let b : ℝ := ((1 - F) / (1 - (d : ℝ)⁻¹)) ^ α / Z
      let ω₁ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
        ((a : ℝ) : ℂ) • maxEntState d + ((b : ℝ) : ℂ) • (1 - maxEntState d)
      have hωn_pol : bipPowMat n ω₁ ∈ posPolar (H N).B := by
        have hpol_pptr := bipPowMat_mem_posPolar_PPTr n hω₁_pol
        have hbdd : BddAbove ((fun σ => trReal (bipPowMat n ω₁) σ) '' PPTrSet (d ^ n) (d ^ n)) := by
          refine ⟨trReal (bipPowMat n ω₁) 1, ?_⟩
          rintro _ ⟨σ, hσ, rfl⟩
          have hsub := PPTrSet_subset_SubNormSet (d ^ n) (d ^ n) hσ
          have hle1 : σ ≤ 1 := by
            classical
            rw [Matrix.le_iff]
            have hH := hsub.1.isHermitian
            set U : Matrix (Fin (d ^ n * d ^ n)) (Fin (d ^ n * d ^ n)) ℂ := ↑hH.eigenvectorUnitary
            have hσ_eq : σ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star U := by
              simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
            have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
            have h1_eq : (1 : Matrix (Fin (d ^ n * d ^ n)) (Fin (d ^ n * d ^ n)) ℂ) =
                U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
              rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
            have hdiff_eq : 1 - σ = U * Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * star U := by
              conv_lhs => rw [h1_eq, hσ_eq]
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
              congr 2; ext x y; by_cases h : x = y
              · subst h; simp [Complex.ofReal_sub]
              · simp [Matrix.diagonal_apply_ne _ h, Matrix.sub_apply, Matrix.one_apply_ne h]
            rw [hdiff_eq]
            have hD_psd : (Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
              rw [Matrix.posSemidef_diagonal_iff]; intro i
              rw [Complex.nonneg_iff]
              refine ⟨sub_nonneg.mpr ?_, rfl⟩
              have htr_eq : σ.trace.re = ∑ j, hH.eigenvalues j := by
                simp [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
              have hle_sum : hH.eigenvalues i ≤ ∑ j, hH.eigenvalues j :=
                Finset.single_le_sum (fun j _ => hsub.1.eigenvalues_nonneg j) (Finset.mem_univ i)
              linarith [hsub.2]
            have := hD_psd.mul_mul_conjTranspose_same U
            simpa [Matrix.star_eq_conjTranspose] using this
          have hdiff : trReal (bipPowMat n ω₁) 1 - trReal (bipPowMat n ω₁) σ =
              trReal (bipPowMat n ω₁) (1 - σ) := by
            simp [trReal, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
          linarith [trReal_nonneg hpol_pptr.1 (Matrix.le_iff.mp hle1)]
        refine ⟨hpol_pptr.1, ?_⟩
        refine csSup_le ?_ ?_
        · obtain ⟨σ₀, hσ₀⟩ := (H N).hB_ne
          exact ⟨trReal (bipPowMat n ω₁) σ₀, σ₀, hσ₀, rfl⟩
        · rintro _ ⟨σ, hσ, rfl⟩
          exact le_trans (le_csSup hbdd ⟨σ, hB_hi N hσ, rfl⟩) hpol_pptr.2
      have htr_n : trReal (bipPowMat n (isotropicState d F)) (matRpow (bipPowMat n ω₁) ((α - 1) / α)) =
          (Z ^ (1 / α)) ^ n := by
        rw [matRpow_bipPowMat n hω₁_pol.1,
          trReal_bipPowMat n (isotropicState_mem_densitySet hd (by linarith) hF_hi).1 (matRpow_posSemidef ω₁ _),
          hω₁_tr]
      have hval : Real.exp ((n : ℝ) * (α - 1) * binRenyiDiv F (d : ℝ)⁻¹ α) ≤
          (trReal (bipPowMat n (isotropicState d F)) (matRpow (bipPowMat n ω₁) ((α - 1) / α))) ^ α := by
        rw [htr_n, ← Real.rpow_natCast (Z ^ (1 / α)) n, ← Real.rpow_mul hZ_pos.le,
          ← Real.rpow_mul hZ_pos.le]
        have hexp : 1 / α * (n : ℝ) * α = (n : ℝ) := by field_simp [hα0.ne']
        rw [hexp, Real.rpow_natCast]
        unfold binRenyiDiv
        have h1 : (n : ℝ) * (α - 1) * ((α - 1)⁻¹ * Real.log Z) = (n : ℝ) * Real.log Z := by
          field_simp [hα1.ne']
        rw [h1, Real.exp_nat_mul, Real.exp_log hZ_pos]
      exact dAlphaN_lower_of_polar_witness (H N) hα (hA N) hωn_pol hval
    exact le_antisymm hup hlo
  have hd_tend : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (binRenyiDiv F (d : ℝ)⁻¹ α)) :=
    fun α hα => tendsto_const_nhds.congr fun N => (hd_eq α hα N).symm
  have hall := (theorem2_part2_corner_localization (D := fun N => d ^ (N + 1) * d ^ (N + 1)) H
    (fun N => bipPowMat (N + 1) (isotropicState d F)) hA hd_tend).2.2 (fun t ht => by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hα : 1 < 1 / (1 - t) := (one_lt_div h1t).mpr (by linarith [ht.1])
      have hinv : DifferentiableAt ℝ (fun u : ℝ => 1 / (1 - u)) t :=
        (differentiableAt_const (1 : ℝ)).div ((differentiableAt_const 1).sub differentiableAt_id) h1t.ne'
      exact differentiableAt_id.mul
        (DifferentiableAt.comp (g := binRenyiDiv F (d : ℝ)⁻¹) (f := fun u : ℝ => 1 / (1 - u)) t
          (binRenyiDiv_differentiableAt (by linarith) hF_hi hp_pos (by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (d : ℝ))]) hα) hinv)) r
  exact ⟨hd_eq, hall.1.trans hall.2, hall.2⟩

/-! ### 4. Theorem 6, Part 2(iii): Werner States (Full Closure — Zero External `hd` or `hdiff`) -/

/-- Helper: `posPolar` is antitone on subsets of `SubNormSet D`. -/
lemma posPolar_anti_subNorm {D : ℕ} {B₁ B₂ : Set (Matrix (Fin D) (Fin D) ℂ)}
    (hsub : B₁ ⊆ B₂) (hne : B₁.Nonempty) (hB₂ : B₂ ⊆ SubNormSet D)
    {ω : Matrix (Fin D) (Fin D) ℂ} (hω : ω ∈ posPolar B₂) : ω ∈ posPolar B₁ := by
  have hbdd : BddAbove ((fun σ => trReal ω σ) '' B₂) := by
    refine ⟨trReal ω 1, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    have hsn := hB₂ hσ
    have hle1 : σ ≤ 1 := by
      classical
      rw [Matrix.le_iff]
      have hH := hsn.1.isHermitian
      set U : Matrix (Fin D) (Fin D) ℂ := ↑hH.eigenvectorUnitary
      have hσ_eq : σ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have h1_eq : (1 : Matrix (Fin D) (Fin D) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
      have hdiff_eq : 1 - σ = U * Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * star U := by
        conv_lhs => rw [h1_eq, hσ_eq]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext x y; by_cases h : x = y
        · subst h; simp [Complex.ofReal_sub]
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.sub_apply, Matrix.one_apply_ne h]
      rw [hdiff_eq]
      have hD_psd : (Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i
        rw [Complex.nonneg_iff]
        refine ⟨sub_nonneg.mpr ?_, rfl⟩
        have htr_eq : σ.trace.re = ∑ j, hH.eigenvalues j := by
          simp [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
        have hle_sum : hH.eigenvalues i ≤ ∑ j, hH.eigenvalues j :=
          Finset.single_le_sum (fun j _ => hsn.1.eigenvalues_nonneg j) (Finset.mem_univ i)
        linarith [hsn.2]
      have := hD_psd.mul_mul_conjTranspose_same U
      simpa [Matrix.star_eq_conjTranspose] using this
    have hdiff : trReal ω 1 - trReal ω σ = trReal ω (1 - σ) := by
      simp [trReal, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    linarith [trReal_nonneg hω.1 (Matrix.le_iff.mp hle1)]
  refine ⟨hω.1, csSup_le ?_ ?_⟩
  · obtain ⟨σ₀, hσ₀⟩ := hne; exact ⟨trReal ω σ₀, σ₀, hσ₀, rfl⟩
  · rintro _ ⟨σ, hσ, rfl⟩; exact le_trans (le_csSup hbdd ⟨σ, hsub hσ, rfl⟩) hω.2

/-- For every `d ≥ 2` and `σ ∈ PPTrSet d d`, the `{P_A, P_S}`-pinched coordinates
`(trReal σ (projAsym d), trReal σ (projSym d))` lie in `wernerPolytope d`! -/
lemma pptr_werner_coords_mem_polytope {d : ℕ} (hd : 2 ≤ d)
    {σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ} (hσ : σ ∈ PPTrSet d d) :
    (trReal σ (projAsym d), trReal σ (projSym d)) ∈ wernerPolytope d := by
  have hd_pos : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hx0 : 0 ≤ trReal σ (projAsym d) := trReal_nonneg hσ.1 (projAsym_posSemidef d)
  have hy0 : 0 ≤ trReal σ (projSym d) := trReal_nonneg hσ.1 (projSym_posSemidef d)
  have hsum : trReal σ (projAsym d) + trReal σ (projSym d) ≤ 1 := by
    have hadd : projAsym d + projSym d = 1 := by
      simp [projAsym, projSym]; ext i j; simp; ring
    have h1 : trReal σ (projAsym d) + trReal σ (projSym d) = trReal σ 1 := by
      rw [← hadd]; simp [trReal, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    rw [h1]
    have hsub := PPTrSet_subset_SubNormSet d d hσ
    simpa [trReal] using hsub.2
  -- Test `σ^Γ = Zp - Zm` against `M := 1 - 2 • maxEntState d` (which satisfies `-1 ≤ M ≤ 1`)!
  have hpt : (((d : ℝ) + 2) / (d : ℝ)) * trReal σ (projAsym d) +
      (((d : ℝ) - 2) / (d : ℝ)) * trReal σ (projSym d) ≤ 1 := by
    obtain ⟨_, Zp, Zm, hZp, hZm, hΓ, htr⟩ := hσ
    let M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ := 1 - (2 : ℂ) • maxEntState d
    have h1subM : (1 - M).PosSemidef := by
      have : 1 - M = ((2 : ℝ) : ℂ) • maxEntState d := by simp [M]
      rw [this]; exact posSemidef_smul_real (maxEntState_posSemidef d) (by norm_num)
    have h1addM : (1 + M).PosSemidef := by
      have : 1 + M = ((2 : ℝ) : ℂ) • (1 - maxEntState d) := by
        simp [M, smul_sub]; ext i j; simp; ring
      rw [this]; exact posSemidef_smul_real (Matrix.le_iff.mp (maxEntState_le_one hd_pos)) (by norm_num)
    have hZp_le : trReal Zp M ≤ trReal Zp 1 := by
      have hdiff : trReal Zp 1 - trReal Zp M = trReal Zp (1 - M) := by
        simp [trReal, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      linarith [trReal_nonneg hZp h1subM]
    have hZm_ge : -trReal Zm 1 ≤ trReal Zm M := by
      have hsum' : trReal Zm 1 + trReal Zm M = trReal Zm (1 + M) := by
        simp [trReal, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      linarith [trReal_nonneg hZm h1addM]
    have htr_le1 : trReal (partialTranspose d d σ) M ≤ 1 := by
      rw [hΓ]
      have hsub : trReal (Zp - Zm) M = trReal Zp M - trReal Zm M := by
        simp [trReal, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      have hadd : trReal (Zp + Zm) 1 = trReal Zp 1 + trReal Zm 1 := by
        simp [trReal, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      linarith
    -- Compute `partialTranspose d d M = ((d+2)/d) • projAsym d + ((d-2)/d) • projSym d`!
    have hMΓ : partialTranspose d d M =
        ((((d : ℝ) + 2) / (d : ℝ) : ℝ) : ℂ) • projAsym d +
        ((((d : ℝ) - 2) / (d : ℝ) : ℝ) : ℂ) • projSym d := by
      have hΦΓ : partialTranspose d d (maxEntState d) = ((d : ℝ)⁻¹ : ℂ) • swapMat d := by
        have h := congrArg (partialTranspose d d) (partialTranspose_swapMat hd_pos)
        rw [partialTranspose_involutive, partialTranspose_smul] at h
        have h2 := congrArg (((d : ℝ)⁻¹ : ℂ) • ·) h
        simp only [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_ne,
          Complex.ofReal_one, one_smul] at h2
        simpa [Complex.ofReal_inv] using h2.symm
      simp only [M, partialTranspose_sub, partialTranspose_one, partialTranspose_smul, hΦΓ, smul_smul]
      ext i j
      simp only [projAsym, projSym, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; field_simp; ring
    have htr_eq : trReal (partialTranspose d d σ) M =
        (((d : ℝ) + 2) / (d : ℝ)) * trReal σ (projAsym d) +
        (((d : ℝ) - 2) / (d : ℝ)) * trReal σ (projSym d) := by
      have hpt_sym : trReal (partialTranspose d d σ) M = trReal σ (partialTranspose d d M) := by
        rw [← trReal_mul_partialTranspose d d (partialTranspose d d σ) M, partialTranspose_involutive]
      rw [hpt_sym, hMΓ]
      simp only [trReal, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    linarith
  exact ⟨hx0, hy0, hsum, hpt⟩

/-- Every `(x, y) ∈ wernerPolytope d` gives `wernerOp d x y ∈ PPTrSet d d` (and if `x ≤ y ∧ x + y = 1`,
`wernerOp d x y ∈ PPTSet d d`)! -/
lemma wernerOp_mem_PPTrSet {d : ℕ} (hd : 2 ≤ d) {x y : ℝ} (hxy : (x, y) ∈ wernerPolytope d) :
    wernerOp d x y ∈ PPTrSet d d := by
  have hd_pos : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr1 : 0 < (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
  have hr2 : 0 < (d : ℝ) * ((d : ℝ) + 1) / 2 := by nlinarith
  have hpsd : (wernerOp d x y).PosSemidef :=
    (posSemidef_smul_real (projAsym_posSemidef d) (div_nonneg hxy.1 hr1.le)).add
      (posSemidef_smul_real (projSym_posSemidef d) (div_nonneg hxy.2.1 hr2.le))
  -- Compute `(wernerOp d x y)^Γ = ((y - x) / d) • Φ + (x / (d(d-1)) + y / (d(d+1))) • (1 - Φ)`:
  set cΦ : ℝ := (y - x) / (d : ℝ)
  set cQ : ℝ := x / ((d : ℝ) * ((d : ℝ) - 1)) + y / ((d : ℝ) * ((d : ℝ) + 1))
  have hcQ_nn : 0 ≤ cQ := add_nonneg (div_nonneg hxy.1 (by nlinarith)) (div_nonneg hxy.2.1 (by nlinarith))
  have hΓ_eq : partialTranspose d d (wernerOp d x y) =
      ((cΦ : ℝ) : ℂ) • maxEntState d + ((cQ : ℝ) : ℂ) • (1 - maxEntState d) := by
    have hPAΓ : partialTranspose d d (projAsym d) =
        ((1 / 2 : ℝ) : ℂ) • (1 - ((d : ℝ) : ℂ) • maxEntState d) := by
      simp only [projAsym, partialTranspose_smul, partialTranspose_sub, partialTranspose_one,
        partialTranspose_swapMat hd_pos]
    have hPSΓ : partialTranspose d d (projSym d) =
        ((1 / 2 : ℝ) : ℂ) • (1 + ((d : ℝ) : ℂ) • maxEntState d) := by
      simp only [projSym, partialTranspose_smul, partialTranspose_add, partialTranspose_one,
        partialTranspose_swapMat hd_pos]
    simp only [wernerOp, partialTranspose_add, partialTranspose_smul, hPAΓ, hPSΓ]
    ext i j
    simp only [cΦ, cQ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hd_ne : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (d : ℝ) ≠ 0 by linarith)
    have hdm1 : (((d : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (d : ℝ) - 1 ≠ 0 by linarith)
    have hdp1 : (((d : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by linarith)
    push_cast at hdm1 hdp1 ⊢
    field_simp [hd_ne, hdm1, hdp1]; ring
  have hΦ_tr : (maxEntState d).trace = 1 := by
    have h := trace_partialTranspose d d (swapMat d)
    rw [partialTranspose_swapMat hd_pos, Matrix.trace_smul, trace_swapMat, smul_eq_mul] at h
    have hd0 : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    exact mul_left_cancel₀ hd0 (by simpa using h)
  have hQ_tr : (1 - maxEntState d).trace = (((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, hΦ_tr, Fintype.card_fin]; push_cast; ring
  have hQ_psd : (1 - maxEntState d).PosSemidef := Matrix.le_iff.mp (maxEntState_le_one hd_pos)
  by_cases hle : x ≤ y
  · have hcΦ_nn : 0 ≤ cΦ := div_nonneg (sub_nonneg.mpr hle) (by linarith)
    refine ⟨hpsd, partialTranspose d d (wernerOp d x y), 0, ?_, Matrix.PosSemidef.zero, (sub_zero _).symm, ?_⟩
    · rw [hΓ_eq]
      exact (posSemidef_smul_real (maxEntState_posSemidef d) hcΦ_nn).add (posSemidef_smul_real hQ_psd hcQ_nn)
    · rw [add_zero, hΓ_eq]
      simp only [trReal, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, hΦ_tr, hQ_tr, smul_eq_mul,
        mul_one, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
      have hcalc : cΦ + cQ * ((d : ℝ) ^ 2 - 1) = x + y := by
        simp only [cΦ, cQ]
        have hd_ne : (d : ℝ) ≠ 0 := by linarith
        have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
        have hdp1 : (d : ℝ) + 1 ≠ 0 := by linarith
        field_simp; ring
      rw [hcalc]; exact hxy.2.2.1
  · push_neg at hle
    have hneg_nn : 0 ≤ -cΦ := by simp only [cΦ, ← neg_div]; exact div_nonneg (by linarith) (by linarith)
    refine ⟨hpsd, ((cQ : ℝ) : ℂ) • (1 - maxEntState d), (((-cΦ : ℝ) : ℂ) • maxEntState d),
      posSemidef_smul_real hQ_psd hcQ_nn, posSemidef_smul_real (maxEntState_posSemidef d) hneg_nn, ?_, ?_⟩
    · rw [hΓ_eq]; ext i j; simp [Complex.ofReal_neg]; ring
    · simp only [trReal, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, hΦ_tr, hQ_tr, smul_eq_mul,
        mul_one, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
      have hcalc : cQ * ((d : ℝ) ^ 2 - 1) + -cΦ =
          (((d : ℝ) + 2) / (d : ℝ)) * x + (((d : ℝ) - 2) / (d : ℝ)) * y := by
        simp only [cΦ, cQ]
        have hd_ne : (d : ℝ) ≠ 0 := by linarith
        have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
        have hdp1 : (d : ℝ) + 1 ≠ 0 := by linarith
        field_simp; ring
      rw [hcalc]; exact hxy.2.2.2

lemma wernerOp_mem_PPTSet {d : ℕ} (hd : 2 ≤ d) {x y : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hsum : x + y = 1) (hle : x ≤ y) :
    wernerOp d x y ∈ PPTSet d d := by
  have hd_pos : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr1 : 0 < (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
  have hr2 : 0 < (d : ℝ) * ((d : ℝ) + 1) / 2 := by nlinarith
  have hpsd : (wernerOp d x y).PosSemidef :=
    (posSemidef_smul_real (projAsym_posSemidef d) (div_nonneg hx0 hr1.le)).add
      (posSemidef_smul_real (projSym_posSemidef d) (div_nonneg hy0 hr2.le))
  have htr : (wernerOp d x y).trace = 1 := by
    simp only [wernerOp, Matrix.trace_add, Matrix.trace_smul, trace_projAsym, trace_projSym, smul_eq_mul,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ hr1.ne', div_mul_cancel₀ _ hr2.ne',
      ← Complex.ofReal_add, hsum, Complex.ofReal_one]
  refine ⟨⟨hpsd, htr⟩, ?_⟩
  set cΦ : ℝ := (y - x) / (d : ℝ)
  set cQ : ℝ := x / ((d : ℝ) * ((d : ℝ) - 1)) + y / ((d : ℝ) * ((d : ℝ) + 1))
  have hΓ_eq : partialTranspose d d (wernerOp d x y) =
      ((cΦ : ℝ) : ℂ) • maxEntState d + ((cQ : ℝ) : ℂ) • (1 - maxEntState d) := by
    have hPAΓ : partialTranspose d d (projAsym d) =
        ((1 / 2 : ℝ) : ℂ) • (1 - ((d : ℝ) : ℂ) • maxEntState d) := by
      simp only [projAsym, partialTranspose_smul, partialTranspose_sub, partialTranspose_one,
        partialTranspose_swapMat hd_pos]
    have hPSΓ : partialTranspose d d (projSym d) =
        ((1 / 2 : ℝ) : ℂ) • (1 + ((d : ℝ) : ℂ) • maxEntState d) := by
      simp only [projSym, partialTranspose_smul, partialTranspose_add, partialTranspose_one,
        partialTranspose_swapMat hd_pos]
    simp only [wernerOp, partialTranspose_add, partialTranspose_smul, hPAΓ, hPSΓ]
    ext i j
    simp only [cΦ, cQ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hd_ne : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (d : ℝ) ≠ 0 by linarith)
    have hdm1 : (((d : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (d : ℝ) - 1 ≠ 0 by linarith)
    have hdp1 : (((d : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by linarith)
    push_cast at hdm1 hdp1 ⊢
    field_simp [hd_ne, hdm1, hdp1]; ring
  rw [hΓ_eq]
  exact (posSemidef_smul_real (maxEntState_posSemidef d) (div_nonneg (sub_nonneg.mpr hle) (by linarith))).add
    (posSemidef_smul_real (Matrix.le_iff.mp (maxEntState_le_one hd_pos))
      (add_nonneg (div_nonneg hx0 (by nlinarith)) (div_nonneg hy0 (by nlinarith))))

/-- Exact sandwiched Rényi exponential for Werner states:
`min_{(x, y) ∈ K_d} (p^α x^{1-α} + (1-p)^α y^{1-α})`. -/
noncomputable def wernerRainsExp (d : ℕ) (p α : ℝ) : ℝ :=
  if p = 1 then (((d : ℝ) + 2) / (d : ℝ)) ^ (α - 1)
  else if d = 2 ∨ ((d : ℝ) - 2) * p ^ α ≤ ((d : ℝ) + 2) * (1 - p) ^ α then
    p ^ α * ((1 / 2 : ℝ)) ^ (1 - α) + (1 - p) ^ α * ((1 / 2 : ℝ)) ^ (1 - α)
  else
    (p * (((d : ℝ) + 2) / (d : ℝ)) ^ ((α - 1) / α) +
     (1 - p) * (((d : ℝ) - 2) / (d : ℝ)) ^ ((α - 1) / α)) ^ α

/-- Exact sandwiched Rains divergence `R̃_α(ρ_p) = (1/(α - 1)) log (wernerRainsExp d p α)`
for Werner states `ρ_p = wernerOp d p (1 - p)`. -/
noncomputable def wernerRainsDiv (d : ℕ) (p α : ℝ) : ℝ :=
  Real.log (wernerRainsExp d p α) / (α - 1)

lemma wernerRainsExp_pos {d : ℕ} (hd : 2 ≤ d) {p α : ℝ} (hp_lo : 1 / 2 < p) (hp_hi : p ≤ 1) (hα : 1 < α) :
    0 < wernerRainsExp d p α := by
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold wernerRainsExp
  split_ifs with hp1 hcase
  · exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  · have h1 : 0 < p ^ α * ((1 / 2 : ℝ)) ^ (1 - α) :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by norm_num) _)
    have h2 : 0 ≤ (1 - p) ^ α * ((1 / 2 : ℝ)) ^ (1 - α) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by norm_num) _)
    linarith
  · push_neg at hcase
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by
      have : 3 ≤ d := by omega
      exact_mod_cast this
    have h1 : 0 < p * (((d : ℝ) + 2) / (d : ℝ)) ^ ((α - 1) / α) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)
    have h2 : 0 < (1 - p) * (((d : ℝ) - 2) / (d : ℝ)) ^ ((α - 1) / α) :=
      mul_pos (by have : p < 1 := lt_of_le_of_ne hp_hi hp1; linarith)
        (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)
    exact Real.rpow_pos_of_pos (add_pos h1 h2) α

lemma projAsym_mul_self (d : ℕ) : projAsym d * projAsym d = projAsym d := by
  simp only [projAsym, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, swapMat_mul_self]
  ext i j; simp; ring

lemma one_sub_projAsym (d : ℕ) : (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) - projAsym d = projSym d := by
  ext i j; simp [projAsym, projSym]; ring

/-- **1-copy Werner polar witness (`ω₁ ∈ posPolar (PPTrSet d d)`):**
Achieves `trReal (wernerOp d p (1 - p)) (matRpow ω₁ ((α - 1) / α)) = (wernerRainsExp d p α) ^ (1 / α)`! -/
lemma werner_polar_witness {d : ℕ} (hd : 2 ≤ d) {p α : ℝ}
    (hp_lo : 1 / 2 < p) (hp_hi : p ≤ 1) (hα : 1 < α) :
    ∃ ω₁ ∈ posPolar (PPTrSet d d),
      trReal (wernerOp d p (1 - p)) (matRpow ω₁ ((α - 1) / α)) =
        (wernerRainsExp d p α) ^ (1 / α) := by
  have hd_pos : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set t := (α - 1) / α
  have ht0 : 0 < t := div_pos hα1 hα0
  have hr1 : 0 < (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
  have hr2 : 0 < (d : ℝ) * ((d : ℝ) + 1) / 2 := by nlinarith
  have hPA_Q : (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) - projAsym d = projSym d := one_sub_projAsym d
  have hPA_PS : projAsym d * projSym d = 0 := by
    rw [← hPA_Q, Matrix.mul_sub, Matrix.mul_one, projAsym_mul_self, sub_self]
  have hPS_PA : projSym d * projAsym d = 0 := by
    rw [← hPA_Q, Matrix.sub_mul, Matrix.one_mul, projAsym_mul_self, sub_self]
  have hPS_sq : projSym d * projSym d = projSym d := by
    rw [← hPA_Q, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, projAsym_mul_self,
      sub_self, sub_zero]
  -- Helper: any `a, b ≥ 0` satisfying `∀ (x, y) ∈ wernerPolytope d, a * x + b * y ≤ 1`
  -- gives `ω₁ = a • projAsym d + b • projSym d ∈ posPolar (PPTrSet d d)` with exact `trReal`!
  have hbuild : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (∀ x y, (x, y) ∈ wernerPolytope d → a * x + b * y ≤ 1) →
      let ω₁ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ := ((a : ℝ) : ℂ) • projAsym d + ((b : ℝ) : ℂ) • projSym d
      ω₁ ∈ posPolar (PPTrSet d d) ∧
      trReal (wernerOp d p (1 - p)) (matRpow ω₁ t) =
        p * (if a ≤ 0 then 0 else a ^ t) + (1 - p) * (if b ≤ 0 then 0 else b ^ t) := by
    intro a b ha hb hlin ω₁
    have hω_psd : ω₁.PosSemidef :=
      (posSemidef_smul_real (projAsym_posSemidef d) ha).add (posSemidef_smul_real (projSym_posSemidef d) hb)
    refine ⟨⟨hω_psd, csSup_le ⟨trReal ω₁ (wernerOp d (1 / 2) (1 / 2)), wernerOp d (1 / 2) (1 / 2),
        wernerOp_mem_PPTrSet hd ⟨by norm_num, by norm_num, by norm_num, by
          have : (((d : ℝ) + 2) / (d : ℝ)) * (1 / 2) + (((d : ℝ) - 2) / (d : ℝ)) * (1 / 2) = 1 := by
            field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
          linarith⟩, rfl⟩ ?_⟩, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      have hcoords := pptr_werner_coords_mem_polytope hd hσ
      have htr_eq : trReal ω₁ σ = a * trReal σ (projAsym d) + b * trReal σ (projSym d) := by
        simp only [ω₁, trReal, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        rw [Matrix.trace_mul_comm (projAsym d) σ, Matrix.trace_mul_comm (projSym d) σ]
      rw [htr_eq]; exact hlin _ _ hcoords
    · have hpow : matRpow ω₁ t = ((if a ≤ 0 then 0 else a ^ t : ℝ) : ℂ) • projAsym d +
          ((if b ≤ 0 then 0 else b ^ t : ℝ) : ℂ) • projSym d := by
        simpa [ω₁, hPA_Q] using matRpow_two_proj (projAsym_posSemidef d) (projAsym_mul_self d) a b t
      rw [hpow]
      simp only [wernerOp, trReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, projAsym_mul_self, hPA_PS, hPS_PA, hPS_sq, smul_zero, add_zero, zero_add,
        Matrix.trace_add, Matrix.trace_smul, trace_projAsym, trace_projSym, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
      have h1 : (if a ≤ 0 then 0 else a ^ t) * (p / ((d : ℝ) * ((d : ℝ) - 1) / 2)) * ((d : ℝ) * ((d : ℝ) - 1) / 2) =
          p * (if a ≤ 0 then 0 else a ^ t) := by
        rw [mul_assoc, div_mul_cancel₀ _ hr1.ne', mul_comm]
      have h2 : (if b ≤ 0 then 0 else b ^ t) * ((1 - p) / ((d : ℝ) * ((d : ℝ) + 1) / 2)) * ((d : ℝ) * ((d : ℝ) + 1) / 2) =
          (1 - p) * (if b ≤ 0 then 0 else b ^ t) := by
        rw [mul_assoc, div_mul_cancel₀ _ hr2.ne', mul_comm]
      rw [h1, h2]
  by_cases hp1 : p = 1
  · -- Case 1: `p = 1`: `a = (d + 2) / d`, `b = 0`!
    set a := ((d : ℝ) + 2) / (d : ℝ)
    have ha_pos : 0 < a := div_pos (by linarith) (by linarith)
    obtain ⟨hpol, htr⟩ := hbuild a 0 ha_pos.le le_rfl (fun x y hxy => by
      have : 0 ≤ (((d : ℝ) - 2) / (d : ℝ)) * y := mul_nonneg (div_nonneg (by linarith) (by linarith)) hxy.2.1
      linarith [hxy.2.2.2])
    refine ⟨_, hpol, ?_⟩
    rw [htr, hp1, sub_self, one_mul, zero_mul, add_zero, if_neg (not_le.mpr ha_pos),
      wernerRainsExp, if_pos rfl, ← Real.rpow_mul ha_pos.le]
    congr 1; simp only [t]; ring
  · have hp_lt1 : p < 1 := lt_of_le_of_ne hp_hi hp1
    by_cases hcase : d = 2 ∨ ((d : ℝ) - 2) * p ^ α ≤ ((d : ℝ) + 2) * (1 - p) ^ α
    · -- Case 2: `d = 2` or `((d - 2) * p^α ≤ (d + 2) * (1 - p)^α)`: minimizer at `(1/2, 1/2)`!
      set G := p ^ α * ((1 / 2 : ℝ)) ^ (1 - α) + (1 - p) ^ α * ((1 / 2 : ℝ)) ^ (1 - α)
      have hG_pos : 0 < G := add_pos
        (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by norm_num) _))
        (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by norm_num) _))
      set a := (2 * p) ^ α / G
      set b := (2 * (1 - p)) ^ α / G
      have ha_pos : 0 < a := div_pos (Real.rpow_pos_of_pos (by linarith) _) hG_pos
      have hb_pos : 0 < b := div_pos (Real.rpow_pos_of_pos (by linarith) _) hG_pos
      have hab_avg : a + b = 2 := by
        have hG_eq : G = ((2 * p) ^ α + (2 * (1 - p)) ^ α) / 2 := by
          have h12 : ((1 / 2 : ℝ)) ^ (1 - α) = 2 ^ α / 2 := by
            rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
              Real.rpow_one, inv_div]
          simp only [G, h12, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ p),
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ 1 - p)]
          ring
        simp only [a, b, ← add_div, hG_eq]
        have hnum : (2 * p) ^ α + (2 * (1 - p)) ^ α ≠ 0 :=
          (add_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)).ne'
        field_simp
      have ha_gt_b : b < a := by
        simp only [a, b]
        exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (by linarith) (by linarith) hα0) hG_pos
      have ha_bound : ((d : ℝ) - 2) * a ≤ ((d : ℝ) + 2) * b := by
        rcases hcase with rfl | hineq
        · norm_num; linarith
        · simp only [a, b]
          rw [← mul_div_assoc, ← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hG_pos.le
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ p),
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ 1 - p)]
          have h2α : 0 ≤ (2 : ℝ) ^ α := (Real.rpow_pos_of_pos (by norm_num) _).le
          nlinarith
      obtain ⟨hpol, htr⟩ := hbuild a b ha_pos.le hb_pos.le (fun x y hxy => by
        -- Write `(a, b)` as a convex combination of `(1, 1)` and `((d+2)/d, (d-2)/d)`!
        set lam := (a - b) * (d : ℝ) / 4
        have hlam0 : 0 ≤ lam := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
        have hlam1 : lam ≤ 1 := by
          simp only [lam]; rw [div_le_one (by norm_num : (0 : ℝ) < 4)]
          -- `(a - b) * d ≤ 4 = 2 * (a + b) ↔ (d - 2) * a ≤ (d + 2) * b`!
          nlinarith [hab_avg, ha_bound]
        have ha_comb : a = (1 - lam) * 1 + lam * (((d : ℝ) + 2) / (d : ℝ)) := by
          simp only [lam]; field_simp [show (d : ℝ) ≠ 0 by linarith]; linarith
        have hb_comb : b = (1 - lam) * 1 + lam * (((d : ℝ) - 2) / (d : ℝ)) := by
          simp only [lam]; field_simp [show (d : ℝ) ≠ 0 by linarith]; linarith
        calc a * x + b * y
            = (1 - lam) * (x + y) + lam * ((((d : ℝ) + 2) / (d : ℝ)) * x + (((d : ℝ) - 2) / (d : ℝ)) * y) := by
              rw [ha_comb, hb_comb]; ring
          _ ≤ (1 - lam) * 1 + lam * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hxy.2.2.1 (by linarith))
                (mul_le_mul_of_nonneg_left hxy.2.2.2 hlam0)
          _ = 1 := by ring)
      refine ⟨_, hpol, ?_⟩
      rw [htr, if_neg (not_le.mpr ha_pos), if_neg (not_le.mpr hb_pos)]
      simp only [wernerRainsExp, hp1, hcase, ↓reduceIte]
      change p * a ^ t + (1 - p) * b ^ t = G ^ (1 / α)
      have h2p_pos : 0 < 2 * p := by linarith
      have h2q_pos : 0 < 2 * (1 - p) := by linarith
      simp only [a, b, Real.div_rpow (Real.rpow_pos_of_pos h2p_pos α).le hG_pos.le,
        Real.div_rpow (Real.rpow_pos_of_pos h2q_pos α).le hG_pos.le,
        ← Real.rpow_mul h2p_pos.le, ← Real.rpow_mul h2q_pos.le,
        show α * t = α - 1 by simp only [t]; field_simp [hα0.ne']]
      have h1 : p * (2 * p) ^ (α - 1) = p ^ α * ((1 / 2 : ℝ)) ^ (1 - α) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ p),
          one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
        have hp_pow : p * p ^ (α - 1) = p ^ α := by
          conv_lhs => arg 1; rw [← Real.rpow_one p]
          rw [← Real.rpow_add (by linarith : 0 < p), add_sub_cancel]
        calc p * ((2 : ℝ) ^ (α - 1) * p ^ (α - 1)) = (p * p ^ (α - 1)) * (2 : ℝ) ^ (α - 1) := by ring
          _ = p ^ α * (2 : ℝ) ^ (α - 1) := by rw [hp_pow]
      have h2 : (1 - p) * (2 * (1 - p)) ^ (α - 1) = (1 - p) ^ α * ((1 / 2 : ℝ)) ^ (1 - α) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ 1 - p),
          one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
        have hq_pow : (1 - p) * (1 - p) ^ (α - 1) = (1 - p) ^ α := by
          conv_lhs => arg 1; rw [← Real.rpow_one (1 - p)]
          rw [← Real.rpow_add (by linarith : 0 < 1 - p), add_sub_cancel]
        calc (1 - p) * ((2 : ℝ) ^ (α - 1) * (1 - p) ^ (α - 1)) =
              ((1 - p) * (1 - p) ^ (α - 1)) * (2 : ℝ) ^ (α - 1) := by ring
          _ = (1 - p) ^ α * (2 : ℝ) ^ (α - 1) := by rw [hq_pow]
      rw [← mul_div_assoc, ← mul_div_assoc, h1, h2, ← add_div]
      change G / G ^ t = G ^ (1 / α)
      conv_lhs => arg 1; rw [← Real.rpow_one G]
      rw [← Real.rpow_sub hG_pos]
      congr 1; simp only [t]; field_simp [hα0.ne']; ring
    · -- Case 3: `d ≥ 3` and `(d - 2) * p^α > (d + 2) * (1 - p)^α`: `a = (d+2)/d`, `b = (d-2)/d`!
      have hd3 : 3 ≤ d := by
        by_contra hlt; push_neg at hlt; exact hcase (Or.inl (by omega))
      have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      set a := ((d : ℝ) + 2) / (d : ℝ)
      set b := ((d : ℝ) - 2) / (d : ℝ)
      have ha_pos : 0 < a := div_pos (by linarith) (by linarith)
      have hb_pos : 0 < b := div_pos (by linarith) (by linarith)
      obtain ⟨hpol, htr⟩ := hbuild a b ha_pos.le hb_pos.le (fun x y hxy => hxy.2.2.2)
      refine ⟨_, hpol, ?_⟩
      rw [htr, if_neg (not_le.mpr ha_pos), if_neg (not_le.mpr hb_pos)]
      simp only [wernerRainsExp, hp1, hcase, ↓reduceIte]
      have hS_pos : 0 < p * a ^ t + (1 - p) * b ^ t :=
        add_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos ha_pos _))
          (mul_pos (by linarith) (Real.rpow_pos_of_pos hb_pos _))
      rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one]

/-- **Helper:** If `B + A ≥ 0` and `B - A ≥ 0`, then `bipPowMat n B + bipPowMat n A ≥ 0` and
`bipPowMat n B - bipPowMat n A ≥ 0` for all `n ≥ 1`!
(Used to certify `τ_n = (σ_*^{⊗ n} + σ̃_*^{⊗ n}) / (s^n + 1) ∈ PPTSet (d^n) (d^n)`.) -/
lemma bipPowMat_add_sub_posSemidef {dA dB : ℕ} {A B : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ}
    (hadd : (B + A).PosSemidef) (hsub : (B - A).PosSemidef) (n : ℕ) :
    (bipPowMat n B + bipPowMat n A).PosSemidef ∧ (bipPowMat n B - bipPowMat n A).PosSemidef := by
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · simp only [bipPowMat]; exact Matrix.PosSemidef.one.add Matrix.PosSemidef.one
      · simp only [bipPowMat, sub_self]; exact Matrix.PosSemidef.zero
  | succ n ih =>
      -- `kronMat B_n B ± kronMat A_n A = (1/2) (kronMat (B_n + A_n) (B ± A) + kronMat (B_n - A_n) (B ∓ A))`!
      have hk_add : kronMat (bipPowMat n B) B + kronMat (bipPowMat n A) A =
          ((1 / 2 : ℝ) : ℂ) • (kronMat (bipPowMat n B + bipPowMat n A) (B + A) +
            kronMat (bipPowMat n B - bipPowMat n A) (B - A)) := by
        ext i j; simp [kronMat, Matrix.of_apply]; ring
      have hk_sub : kronMat (bipPowMat n B) B - kronMat (bipPowMat n A) A =
          ((1 / 2 : ℝ) : ℂ) • (kronMat (bipPowMat n B + bipPowMat n A) (B - A) +
            kronMat (bipPowMat n B - bipPowMat n A) (B + A)) := by
        ext i j; simp [kronMat, Matrix.of_apply]; ring
      have h1 : (kronMat (bipPowMat n B) B + kronMat (bipPowMat n A) A).PosSemidef := by
        rw [hk_add]
        exact posSemidef_smul_real ((kronMat_posSemidef ih.1 hadd).add (kronMat_posSemidef ih.2 hsub)) (by norm_num)
      have h2 : (kronMat (bipPowMat n B) B - kronMat (bipPowMat n A) A).PosSemidef := by
        rw [hk_sub]
        exact posSemidef_smul_real ((kronMat_posSemidef ih.1 hsub).add (kronMat_posSemidef ih.2 hadd)) (by norm_num)
      constructor
      · have heq : bipPowMat (n + 1) B + bipPowMat (n + 1) A =
            reindexMat (finCongr (by rw [pow_succ, pow_succ]))
              (reindexMat (bipGroupEquiv (dA ^ n) (dB ^ n) dA dB)
                (kronMat (bipPowMat n B) B + kronMat (bipPowMat n A) A)) := by
          ext i j; simp [bipPowMat, reindexMat]
        rw [heq]; exact reindexMat_posSemidef _ (reindexMat_posSemidef _ h1)
      · have heq : bipPowMat (n + 1) B - bipPowMat (n + 1) A =
            reindexMat (finCongr (by rw [pow_succ, pow_succ]))
              (reindexMat (bipGroupEquiv (dA ^ n) (dB ^ n) dA dB)
                (kronMat (bipPowMat n B) B - kronMat (bipPowMat n A) A)) := by
          ext i j; simp [bipPowMat, reindexMat]
        rw [heq]; exact reindexMat_posSemidef _ (reindexMat_posSemidef _ h2)

/-- Helper: `partialTranspose` commutes with `bipPowMat`! -/
lemma partialTranspose_bipPowMat {dA dB : ℕ} (n : ℕ) (M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    partialTranspose (dA ^ n) (dB ^ n) (bipPowMat n M) = bipPowMat n (partialTranspose dA dB M) := by
  induction n with
  | zero => simp only [bipPowMat, partialTranspose_one]
  | succ n ih =>
      simp only [bipPowMat]
      have hre : ∀ {a₁ b₁ a₂ b₂ : ℕ} (hA : a₁ = a₂) (hB : b₁ = b₂)
          (X : Matrix (Fin (a₁ * b₁)) (Fin (a₁ * b₁)) ℂ),
          partialTranspose a₂ b₂ (reindexMat (finCongr (by rw [hA, hB])) X) =
          reindexMat (finCongr (by rw [hA, hB])) (partialTranspose a₁ b₁ X) := by
        intro a₁ b₁ a₂ b₂ hA hB X; subst hA; subst hB
        have hEq : ∀ Y : Matrix (Fin (a₁ * b₁)) (Fin (a₁ * b₁)) ℂ,
            reindexMat (finCongr rfl) Y = Y := fun Y => by ext i j; simp [reindexMat, finCongr]
        rw [hEq, hEq]
      rw [hre (pow_succ dA n).symm (pow_succ dB n).symm, partialTranspose_reindex_kron, ih]

/-- **Simultaneous-eigenbasis monotonicity in the second argument of `sandwichedRenyiExp`:**
If `ρ, σ, τ` are simultaneously diagonalized by a unitary `U` with nonnegative eigenvalues `lam, μ, ν`
such that `∀ i, c * μ i ≤ ν i` (`c > 0`) and `∀ i, 0 < lam i → 0 < μ i`, then
`sandwichedRenyiExp α ρ τ ≤ (c ^ (1 - α) : EReal) * sandwichedRenyiExp α ρ σ`! -/
lemma sandwichedRenyiExp_mono_snd_diag {D : ℕ} {α c : ℝ} (hα : 1 < α) (hc : 0 < c)
    {U ρ σ τ : Matrix (Fin D) (Fin D) ℂ}
    (hUU : U * star U = 1) (hUstarU : star U * U = 1)
    {lam μ ν : Fin D → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i)
    (hρ_eq : ρ = U * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U)
    (hσ_eq : σ = U * Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ)) * star U)
    (hτ_eq : τ = U * Matrix.diagonal (fun i => ((ν i : ℝ) : ℂ)) * star U)
    (hle : ∀ i, c * μ i ≤ ν i) (hsupp_fn : ∀ i, 0 < lam i → 0 < μ i) (hlam_ne : ∃ i, 0 < lam i) :
    sandwichedRenyiExp α ρ τ ≤ ((c ^ (1 - α) : ℝ) : EReal) * sandwichedRenyiExp α ρ σ := by
  have hα0 : 0 < α := by linarith
  have h1α : 1 - α < 0 := by linarith
  -- Evaluate `sandwichedRenyiExp α ρ X` for any `X = U * diag(ξ) * star U` with `lam i > 0 → ξ i > 0`:
  have heval : ∀ (X : Matrix (Fin D) (Fin D) ℂ) (ξ : Fin D → ℝ),
      (∀ i, 0 ≤ ξ i) → (X = U * Matrix.diagonal (fun i => ((ξ i : ℝ) : ℂ)) * star U) →
      (∀ i, 0 < lam i → 0 < ξ i) →
      sandwichedRenyiExp α ρ X =
        (((∑ i : Fin D, if lam i = 0 then 0 else lam i ^ α * ξ i ^ (1 - α) : ℝ) : EReal)) := by
    intro X ξ hξ hX_eq hsupp_ξ
    have hX_ne : X ≠ 0 := by
      intro h0
      obtain ⟨i₀, hi₀⟩ := hlam_ne
      have hD := congrArg (fun M => (star U * M * U) i₀ i₀) h0
      rw [hX_eq] at hD
      have hcancel : star U * (U * Matrix.diagonal (fun i => ((ξ i : ℝ) : ℂ)) * star U) * U =
          Matrix.diagonal (fun i => ((ξ i : ℝ) : ℂ)) := by
        calc star U * (U * Matrix.diagonal (fun i => ((ξ i : ℝ) : ℂ)) * star U) * U
            = (star U * U) * Matrix.diagonal (fun i => ((ξ i : ℝ) : ℂ)) * (star U * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => ((ξ i : ℝ) : ℂ)) := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
      rw [hcancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.diagonal_apply_eq, Matrix.zero_apply] at hD
      have hre : ξ i₀ = 0 := by exact_mod_cast hD
      linarith [hsupp_ξ i₀ hi₀]
    have hmul_diag : ∀ f g : Fin D → ℂ,
        (U * Matrix.diagonal f * star U) * (U * Matrix.diagonal g * star U) =
        U * Matrix.diagonal (fun i => f i * g i) * star U := fun f g => by
      calc (U * Matrix.diagonal f * star U) * (U * Matrix.diagonal g * star U)
          = U * Matrix.diagonal f * ((star U * U) * Matrix.diagonal g) * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal f * Matrix.diagonal g) * star U := by rw [hUstarU, Matrix.one_mul, ← Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => f i * g i) * star U := by rw [Matrix.diagonal_mul_diagonal]
    have hsupp : SuppIncluded ρ X := by
      refine ⟨hX_ne, ?_⟩
      rw [matRpow_eq_of_unitary_diag hUU hUstarU ξ hX_eq 0, hρ_eq, hmul_diag, hmul_diag]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        rcases eq_or_lt_of_le (hlam i) with h0 | hpos
        · simp [← h0]
        · rw [if_neg (not_le.mpr (hsupp_ξ i hpos)), Real.rpow_zero, Complex.ofReal_one, one_mul, mul_one]
      · simp [hij]
    simp only [sandwichedRenyiExp, hsupp, ↓reduceIte]
    congr 1
    set t := (α - 1) / α
    rw [matRpow_eq_of_unitary_diag hUU hUstarU ξ hX_eq (-t / 2), hρ_eq, hmul_diag, hmul_diag]
    let d_mid : Fin D → ℝ := fun i =>
      (if ξ i ≤ 0 then 0 else ξ i ^ (-t / 2)) * lam i * (if ξ i ≤ 0 then 0 else ξ i ^ (-t / 2))
    have hmid_eq : U * Matrix.diagonal (fun i =>
        ((if ξ i ≤ 0 then 0 else ξ i ^ (-t / 2) : ℝ) : ℂ) * ((lam i : ℝ) : ℂ) *
        ((if ξ i ≤ 0 then 0 else ξ i ^ (-t / 2) : ℝ) : ℂ)) * star U =
        U * Matrix.diagonal (fun i => ((d_mid i : ℝ) : ℂ)) * star U := by
      congr 2; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, d_mid, Complex.ofReal_mul]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hmid_eq, matRpow_eq_of_unitary_diag hUU hUstarU d_mid rfl α]
    rw [Matrix.trace_mul_comm _ (star U), ← Matrix.mul_assoc, hUstarU, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_re]
    rcases eq_or_lt_of_le (hlam i) with h0 | hpos
    · have hd0 : d_mid i = 0 := by simp [d_mid, ← h0]
      simp [← h0, hd0]
    · have hξpos : 0 < ξ i := hsupp_ξ i hpos
      have hd_eq : d_mid i = lam i * ξ i ^ (-t) := by
        simp only [d_mid, not_le.mpr hξpos, ↓reduceIte]
        rw [mul_comm _ (lam i), mul_assoc, ← Real.rpow_add hξpos, show -t / 2 + -t / 2 = -t by ring]
      have hd_pos : 0 < d_mid i := by rw [hd_eq]; exact mul_pos hpos (Real.rpow_pos_of_pos hξpos _)
      rw [if_neg (not_le.mpr hd_pos), if_neg hpos.ne', hd_eq,
        Real.mul_rpow hpos.le (Real.rpow_pos_of_pos hξpos _).le, ← Real.rpow_mul hξpos.le,
        show -t * α = 1 - α by simp only [t]; field_simp [hα0.ne']; ring]
  rw [heval τ ν hν hτ_eq (fun i hi => lt_of_lt_of_le (mul_pos hc (hsupp_fn i hi)) (hle i)),
    heval σ μ hμ hσ_eq hsupp_fn, ← EReal.coe_mul, EReal.coe_le_coe_iff, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h0 : lam i = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    have hpos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm h0)
    have hμpos : 0 < μ i := hsupp_fn i hpos
    have hνpos : 0 < ν i := lt_of_lt_of_le (mul_pos hc hμpos) (hle i)
    have hpow_le : ν i ^ (1 - α) ≤ c ^ (1 - α) * μ i ^ (1 - α) := by
      rw [← Real.mul_rpow hc.le hμpos.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc hμpos) (hle i) h1α.le
    calc lam i ^ α * ν i ^ (1 - α) ≤ lam i ^ α * (c ^ (1 - α) * μ i ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.rpow_pos_of_pos hpos _).le
      _ = c ^ (1 - α) * (lam i ^ α * μ i ^ (1 - α)) := by ring

/-- **Simultaneous diagonalization of `bipPowMat n (wernerOp d x y)`:**
A single unitary `U_n` simultaneously diagonalizes `bipPowMat n (wernerOp d x y)` for ALL `(x, y)`! -/
lemma bipPowMat_wernerOp_simul_diag {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∃ (U : Matrix (Fin (d ^ n * d ^ n)) (Fin (d ^ n * d ^ n)) ℂ)
      (ev : ℝ → ℝ → Fin (d ^ n * d ^ n) → ℝ),
      U * star U = 1 ∧ star U * U = 1 ∧
      (∀ x y : ℝ, bipPowMat n (wernerOp d x y) = U * Matrix.diagonal (fun i => ((ev x y i : ℝ) : ℂ)) * star U) ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ i, 0 ≤ ev x y i) ∧
      (∀ p x y : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ x → 0 ≤ y → (0 < p → 0 < x) → (0 < 1 - p → 0 < y) →
        ∀ i, 0 < ev p (1 - p) i → 0 < ev x y i) := by
  -- Use `U_n := bipPowMat n U₁` where `U₁` diagonalizes `projAsym d`!
  classical
  have hH := (projAsym_posSemidef d).isHermitian
  set U₁ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ := ↑hH.eigenvectorUnitary
  have hU₁_r : U₁ * star U₁ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU₁_l : star U₁ * U₁ = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hbip_mul : ∀ m (X Y : Matrix (Fin (d * d)) (Fin (d * d)) ℂ),
      bipPowMat m (X * Y) = bipPowMat m X * bipPowMat m Y := by
    intro m X Y; induction m with
    | zero => simp only [bipPowMat, Matrix.one_mul]
    | succ m ih =>
        simp only [bipPowMat, ih, ← reindexMat_mul, ← kronMat_mul]
  have hbip_star : ∀ m (X : Matrix (Fin (d * d)) (Fin (d * d)) ℂ),
      star (bipPowMat m X) = bipPowMat m (star X) := by
    intro m X; induction m with
    | zero => simp only [bipPowMat, star_one]
    | succ m ih =>
        ext i j
        simp only [bipPowMat, Matrix.star_apply, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
          kronMat, Matrix.of_apply, star_mul']
        rw [← ih, Matrix.star_apply, mul_comm]
  have h1 : ∀ m, bipPowMat m (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        simp only [bipPowMat, ih]
        ext i j
        have hpow_m : d ^ m * d * (d ^ m * d) = d ^ (m + 1) * d ^ (m + 1) := by rw [pow_succ]
        simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
          Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]
          have hne : (finProdFinEquiv.symm ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm
              ((finCongr hpow_m).symm i))).1 ≠
              (finProdFinEquiv.symm ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm
              ((finCongr hpow_m).symm j))).1 ∨
              (finProdFinEquiv.symm ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm
              ((finCongr hpow_m).symm i))).2 ≠
              (finProdFinEquiv.symm ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm
              ((finCongr hpow_m).symm j))).2 := by
            by_contra h; push_neg at h; apply hij
            exact (finCongr hpow_m).symm.injective ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm.injective
              (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2)))
          rcases hne with h1' | h2'
          · rw [if_neg h1', zero_mul]
          · rw [if_neg h2', mul_zero]
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr1 : 0 < (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
  have hr2 : 0 < (d : ℝ) * ((d : ℝ) + 1) / 2 := by nlinarith
  have hPA_spec : projAsym d = U₁ * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star U₁ := by
    simpa [U₁, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have hone_d : (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) = U₁ * Matrix.diagonal (fun _ => (1 : ℂ)) * star U₁ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU₁_r]
  have heig01 : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i => by
    have hD : star U₁ * projAsym d * U₁ = Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) := by
      conv_lhs => rw [hPA_spec]
      calc star U₁ * (U₁ * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * star U₁) * U₁
          = (star U₁ * U₁) * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * (star U₁ * U₁) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) := by rw [hU₁_l, Matrix.one_mul, Matrix.mul_one]
    have hD2 : star U₁ * (projAsym d * projAsym d) * U₁ =
        Matrix.diagonal (fun j => ((hH.eigenvalues j ^ 2 : ℝ) : ℂ)) := by
      have : star U₁ * (projAsym d * projAsym d) * U₁ = (star U₁ * projAsym d * U₁) * (star U₁ * projAsym d * U₁) := by
        calc star U₁ * (projAsym d * projAsym d) * U₁
            = star U₁ * (projAsym d * (1 * projAsym d)) * U₁ := by rw [Matrix.one_mul]
          _ = star U₁ * (projAsym d * ((U₁ * star U₁) * projAsym d)) * U₁ := by rw [hU₁_r]
          _ = (star U₁ * projAsym d * U₁) * (star U₁ * projAsym d * U₁) := by simp only [Matrix.mul_assoc]
      rw [this, hD, Matrix.diagonal_mul_diagonal]
      congr 1; ext j; simp [sq]
    have heq : (star U₁ * (projAsym d * projAsym d) * U₁) i i = (star U₁ * projAsym d * U₁) i i := by
      rw [projAsym_mul_self]
    rw [hD2, hD, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at heq
    have hsq : hH.eigenvalues i ^ 2 = hH.eigenvalues i := by exact_mod_cast heq
    rcases mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith) with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  let ev₁ : ℝ → ℝ → Fin (d * d) → ℝ := fun x y i =>
    (x / ((d : ℝ) * ((d : ℝ) - 1) / 2)) * hH.eigenvalues i +
    (y / ((d : ℝ) * ((d : ℝ) + 1) / 2)) * (1 - hH.eigenvalues i)
  have hw_diag : ∀ x y, wernerOp d x y = U₁ * Matrix.diagonal (fun i => ((ev₁ x y i : ℝ) : ℂ)) * star U₁ := fun x y => by
    rw [wernerOp, ← one_sub_projAsym d]
    conv_lhs => rw [hPA_spec, hone_d]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, ev₁]; push_cast; ring
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
  -- Define `ev` recursively on `m`:
  have hbip_diag_rec : ∀ m : ℕ, ∃ ev : ℝ → ℝ → Fin (d ^ m * d ^ m) → ℝ,
      (∀ x y, bipPowMat m (Matrix.diagonal (fun i => ((ev₁ x y i : ℝ) : ℂ))) =
        Matrix.diagonal (fun i => ((ev x y i : ℝ) : ℂ))) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → ∀ i, 0 ≤ ev x y i) ∧
      (∀ p x y, 0 ≤ p → p ≤ 1 → 0 ≤ x → 0 ≤ y → (0 < p → 0 < x) → (0 < 1 - p → 0 < y) →
        ∀ i, 0 < ev p (1 - p) i → 0 < ev x y i) := by
    intro m; induction m with
    | zero =>
        refine ⟨fun _ _ _ => 1, fun _ _ => ?_, fun _ _ _ _ _ => zero_le_one, fun _ _ _ _ _ _ _ _ _ _ _ => zero_lt_one⟩
        ext i j
        have hi : i.val < 1 := by simpa using i.isLt
        have hj : j.val < 1 := by simpa using j.isLt
        have hij : i = j := Fin.ext (by omega)
        subst hij; simp only [bipPowMat, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Complex.ofReal_one]
    | succ m ih =>
        obtain ⟨evm, hevm_eq, hevm_nn, hevm_pos⟩ := ih
        have hpow_m : d ^ m * d * (d ^ m * d) = d ^ (m + 1) * d ^ (m + 1) := by rw [pow_succ]
        let e : Fin (d ^ (m + 1) * d ^ (m + 1)) ≃ Fin (d ^ m * d ^ m) × Fin (d * d) :=
          (finCongr hpow_m).symm.trans ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm.trans finProdFinEquiv.symm)
        refine ⟨fun x y i => evm x y (e i).1 * ev₁ x y (e i).2, fun x y => ?_, fun x y hx hy i => ?_,
          fun p x y hp0 hp1 hx0 hy0 hsx hsy i hpos => ?_⟩
        · simp only [bipPowMat, hevm_eq]
          ext i j
          simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
            Matrix.diagonal_apply, e, Equiv.trans_apply]
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_mul]
          · rw [if_neg hij]
            have hne : (finProdFinEquiv.symm ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm
                ((finCongr hpow_m).symm i))).1 ≠
                (finProdFinEquiv.symm ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm
                ((finCongr hpow_m).symm j))).1 ∨
                (finProdFinEquiv.symm ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm
                ((finCongr hpow_m).symm i))).2 ≠
                (finProdFinEquiv.symm ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm
                ((finCongr hpow_m).symm j))).2 := by
              by_contra h; push_neg at h; apply hij
              exact (finCongr hpow_m).symm.injective ((bipGroupEquiv (d ^ m) (d ^ m) d d).symm.injective
                (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2)))
            rcases hne with h1' | h2'
            · rw [if_neg h1', zero_mul]
            · rw [if_neg h2', mul_zero]
        · refine mul_nonneg (hevm_nn x y hx hy _) ?_
          rcases heig01 (e i).2 with h0 | h1'
          · simp only [ev₁, h0, mul_zero, zero_add, sub_zero, mul_one]; exact div_nonneg hy hr2.le
          · simp only [ev₁, h1', mul_one, sub_self, mul_zero, add_zero]; exact div_nonneg hx hr1.le
        · have hm_nn : 0 ≤ evm p (1 - p) (e i).1 := hevm_nn p (1 - p) hp0 (sub_nonneg.mpr hp1) _
          have h1_nn : 0 ≤ ev₁ p (1 - p) (e i).2 := by
            rcases heig01 (e i).2 with h0 | h1'
            · simp only [ev₁, h0, mul_zero, zero_add, sub_zero, mul_one]; exact div_nonneg (sub_nonneg.mpr hp1) hr2.le
            · simp only [ev₁, h1', mul_one, sub_self, mul_zero, add_zero]; exact div_nonneg hp0 hr1.le
          have hm_pos : 0 < evm p (1 - p) (e i).1 := by
            rcases eq_or_lt_of_le hm_nn with h0 | hp'
            · exfalso; have hmul0 : evm p (1 - p) (e i).1 * ev₁ p (1 - p) (e i).2 = 0 := by rw [← h0, zero_mul]
              linarith
            · exact hp'
          have h1_pos : 0 < ev₁ p (1 - p) (e i).2 := by
            rcases eq_or_lt_of_le h1_nn with h0 | hp'
            · exfalso; have hmul0 : evm p (1 - p) (e i).1 * ev₁ p (1 - p) (e i).2 = 0 := by rw [← h0, mul_zero]
              linarith
            · exact hp'
          refine mul_pos (hevm_pos p x y hp0 hp1 hx0 hy0 hsx hsy _ hm_pos) ?_
          rcases heig01 (e i).2 with h0 | h1'
          · simp only [ev₁, h0, mul_zero, zero_add, sub_zero, mul_one] at h1_pos ⊢
            have h1p : 0 < 1 - p := by
              by_contra hle; push_neg at hle
              have : 1 - p = 0 := le_antisymm hle (sub_nonneg.mpr hp1)
              rw [this, zero_div] at h1_pos; linarith
            exact div_pos (hsy h1p) hr2
          · simp only [ev₁, h1', mul_one, sub_self, mul_zero, add_zero] at h1_pos ⊢
            have hp_pos : 0 < p := by
              by_contra hle; push_neg at hle
              have : p = 0 := le_antisymm hle hp0
              rw [this, zero_div] at h1_pos; linarith
            exact div_pos (hsx hp_pos) hr1
  obtain ⟨ev, hev_eq, hev_nn, hev_pos⟩ := hbip_diag_rec n
  exact ⟨bipPowMat n U₁, ev, by rw [hbip_star, ← hbip_mul, hU₁_r, h1],
    by rw [hbip_star, ← hbip_mul, hU₁_l, h1],
    fun x y => by rw [hw_diag x y, hbip_mul, hbip_mul, hev_eq x y, ← hbip_star],
    hev_nn, hev_pos⟩

/-- **Differentiability (`C^1`) of `α ↦ wernerRainsDiv d p α` on `(1, ∞)` (Danskin / explicit piecewise-analytic match):**
For all `d ≥ 2`, `p ∈ (1/2, 1]`, and `α > 1`, `DifferentiableAt ℝ (wernerRainsDiv d p) α`! -/
lemma wernerRainsDiv_differentiableAt {d : ℕ} (hd : 2 ≤ d) {p α : ℝ}
    (hp_lo : 1 / 2 < p) (hp_hi : p ≤ 1) (hα : 1 < α) :
    DifferentiableAt ℝ (wernerRainsDiv d p) α := by
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hasDerivAt_const_rpow_id : ∀ {c : ℝ}, 0 < c → ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => c ^ y) (c ^ x * Real.log c) x := fun {c} hc x => by
    have hd := (Real.hasDerivAt_exp (Real.log c * x)).comp x ((hasDerivAt_id x).const_mul (Real.log c))
    have hfun : (fun y : ℝ => c ^ y) = Real.exp ∘ fun y => Real.log c * y :=
      funext fun y => Real.rpow_def_of_pos hc y
    rw [hfun]
    convert hd using 1
    rw [← Real.rpow_def_of_pos hc x]; ring
  by_cases hp1 : p = 1
  · -- Case 1: `p = 1`: constant `Real.log ((d + 2) / d)` on `Set.Ioi 1`!
    have hconst : wernerRainsDiv d p =ᶠ[nhds α] fun _ => Real.log (((d : ℝ) + 2) / (d : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hα)] with x hx
      have hx1 : x - 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
      simp only [wernerRainsDiv, wernerRainsExp, hp1, ↓reduceIte,
        Real.log_rpow (div_pos (by linarith : (0 : ℝ) < (d : ℝ) + 2) (by linarith : (0 : ℝ) < (d : ℝ))),
        mul_div_cancel_left₀ _ hx1]
    exact (differentiableAt_const _).congr_of_eventuallyEq hconst
  · have hp_lt1 : p < 1 := lt_of_le_of_ne hp_hi hp1
    have hp_pos : 0 < p := by linarith
    have hq_pos : 0 < 1 - p := by linarith
    by_cases hd2 : d = 2
    · -- Case 2: `d = 2`: equals `binRenyiDiv p (1/2)` everywhere!
      have heq : wernerRainsDiv d p = binRenyiDiv p (1 / 2) := by
        ext x
        simp only [wernerRainsDiv, wernerRainsExp, binRenyiDiv, hp1, hd2, true_or, ↓reduceIte,
          div_eq_inv_mul]
        norm_num
      rw [heq]
      exact binRenyiDiv_differentiableAt hp_pos hp_hi (by norm_num) (by norm_num) hα
    · -- Case 3: `3 ≤ d` and `p ∈ (1/2, 1)`: piecewise smooth with matching value & derivative at `α_c`!
      have hd3 : 3 ≤ d := by omega
      have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      set a : ℝ := ((d : ℝ) + 2) / (d : ℝ)
      set b : ℝ := ((d : ℝ) - 2) / (d : ℝ)
      have ha_pos : 0 < a := div_pos (by linarith) (by linarith)
      have hb_pos : 0 < b := div_pos (by linarith) (by linarith)
      have hab_sum : a + b = 2 := by simp only [a, b]; field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
      set r_d : ℝ := ((d : ℝ) + 2) / ((d : ℝ) - 2)
      set r_p : ℝ := p / (1 - p)
      have hrd_gt1 : 1 < r_d := (one_lt_div (by linarith)).mpr (by linarith)
      have hrp_gt1 : 1 < r_p := (one_lt_div hq_pos).mpr (by linarith)
      have hlog_rp_pos : 0 < Real.log r_p := Real.log_pos hrp_gt1
      set α_c : ℝ := Real.log r_d / Real.log r_p
      -- Switching equivalence: `((d - 2) * p^x ≤ (d + 2) * (1 - p)^x) ↔ x ≤ α_c`!
      have hswitch : ∀ x : ℝ, ((d : ℝ) - 2) * p ^ x ≤ ((d : ℝ) + 2) * (1 - p) ^ x ↔ x ≤ α_c := fun x => by
        have h1 : ((d : ℝ) - 2) * p ^ x ≤ ((d : ℝ) + 2) * (1 - p) ^ x ↔ r_p ^ x ≤ r_d := by
          rw [show r_p ^ x = p ^ x / (1 - p) ^ x from Real.div_rpow hp_pos.le hq_pos.le x,
            div_le_iff₀ (Real.rpow_pos_of_pos hq_pos x), show r_d = ((d : ℝ) + 2) / ((d : ℝ) - 2) from rfl,
            div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < (d : ℝ) - 2), mul_comm (p ^ x)]
        rw [h1, ← Real.log_le_log_iff (Real.rpow_pos_of_pos (by linarith) x) (by linarith),
          Real.log_rpow (by linarith : 0 < r_p), ← le_div_iff₀ hlog_rp_pos]
      -- Define the two smooth log-branches `L₁(x) = log g₁(x)` and `L₂(x) = log g₂(x)`:
      let g₁ : ℝ → ℝ := fun x => p ^ x * ((1 / 2 : ℝ)) ^ (1 - x) + (1 - p) ^ x * ((1 / 2 : ℝ)) ^ (1 - x)
      let S : ℝ → ℝ := fun x => p * a ^ ((x - 1) / x) + (1 - p) * b ^ ((x - 1) / x)
      let L₁ : ℝ → ℝ := fun x => Real.log (g₁ x)
      let L₂ : ℝ → ℝ := fun x => x * Real.log (S x)
      have hg₁_eq : ∀ x : ℝ, g₁ x = ((2 * p) ^ x + (2 * (1 - p)) ^ x) / 2 := fun x => by
        have h12 : ((1 / 2 : ℝ)) ^ (1 - x) = (2 : ℝ) ^ x / 2 := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
            Real.rpow_one, inv_div]
        simp only [g₁, h12, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp_pos.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq_pos.le]
        ring
      have hg₁_pos : ∀ x : ℝ, 0 < g₁ x := fun x => by
        rw [hg₁_eq]; exact div_pos (add_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)) (by norm_num)
      have hS_pos : ∀ x : ℝ, 0 < S x := fun x =>
        add_pos (mul_pos hp_pos (Real.rpow_pos_of_pos ha_pos _)) (mul_pos hq_pos (Real.rpow_pos_of_pos hb_pos _))
      have hlog_eq : ∀ x : ℝ, Real.log (wernerRainsExp d p x) = if x ≤ α_c then L₁ x else L₂ x := fun x => by
        simp only [wernerRainsExp, hp1, hd2, false_or, ↓reduceIte, hswitch x]
        split_ifs
        · rfl
        · exact Real.log_rpow (hS_pos x) x
      -- Derivatives of `L₁` and `L₂` at any `x > 0`:
      have hL₁_deriv : ∀ x : ℝ, HasDerivAt L₁
          (((2 * p) ^ x * Real.log (2 * p) + (2 * (1 - p)) ^ x * Real.log (2 * (1 - p))) /
            ((2 * p) ^ x + (2 * (1 - p)) ^ x)) x := fun x => by
        have h2p : 0 < 2 * p := by linarith
        have h2q : 0 < 2 * (1 - p) := by linarith
        have hnum : HasDerivAt (fun y => (2 * p) ^ y + (2 * (1 - p)) ^ y)
            ((2 * p) ^ x * Real.log (2 * p) + (2 * (1 - p)) ^ x * Real.log (2 * (1 - p))) x :=
          (hasDerivAt_const_rpow_id h2p x).add (hasDerivAt_const_rpow_id h2q x)
        have hfun : L₁ = fun y => Real.log (((2 * p) ^ y + (2 * (1 - p)) ^ y) / 2) := funext fun y => by simp [L₁, hg₁_eq]
        rw [hfun]
        have hden : (2 * p) ^ x + (2 * (1 - p)) ^ x ≠ 0 :=
          (add_pos (Real.rpow_pos_of_pos h2p _) (Real.rpow_pos_of_pos h2q _)).ne'
        have hd := (hnum.div_const 2).log (div_ne_zero hden two_ne_zero)
        convert hd using 1
        field_simp [hden]
      have hL₂_deriv : ∀ x : ℝ, 0 < x → HasDerivAt L₂
          (Real.log (S x) + (p * a ^ ((x - 1) / x) * Real.log a + (1 - p) * b ^ ((x - 1) / x) * Real.log b) /
            (x * S x)) x := fun x hx => by
        have hq_deriv : HasDerivAt (fun y : ℝ => (y - 1) / y) (1 / x ^ 2) x := by
          have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
          have hd := h1.div (hasDerivAt_id x) hx.ne'
          change HasDerivAt (fun y : ℝ => (y - 1) / y) ((1 * x - (x - 1) * 1) / x ^ 2) x at hd
          convert hd using 1; ring
        have hSa : HasDerivAt (fun y : ℝ => p * a ^ ((y - 1) / y))
            (p * (a ^ ((x - 1) / x) * Real.log a * (1 / x ^ 2))) x := by
          have hcomp : HasDerivAt (fun y : ℝ => a ^ ((y - 1) / y))
              (a ^ ((x - 1) / x) * Real.log a * (1 / x ^ 2)) x :=
            HasDerivAt.comp x (hasDerivAt_const_rpow_id ha_pos ((x - 1) / x)) hq_deriv
          exact hcomp.const_mul p
        have hSb : HasDerivAt (fun y : ℝ => (1 - p) * b ^ ((y - 1) / y))
            ((1 - p) * (b ^ ((x - 1) / x) * Real.log b * (1 / x ^ 2))) x := by
          have hcomp : HasDerivAt (fun y : ℝ => b ^ ((y - 1) / y))
              (b ^ ((x - 1) / x) * Real.log b * (1 / x ^ 2)) x :=
            HasDerivAt.comp x (hasDerivAt_const_rpow_id hb_pos ((x - 1) / x)) hq_deriv
          exact hcomp.const_mul (1 - p)
        have hS_deriv : HasDerivAt S
            (p * (a ^ ((x - 1) / x) * Real.log a * (1 / x ^ 2)) +
             (1 - p) * (b ^ ((x - 1) / x) * Real.log b * (1 / x ^ 2))) x := hSa.add hSb
        have hd := (hasDerivAt_id x).mul (hS_deriv.log (hS_pos x).ne')
        change HasDerivAt L₂ (1 * Real.log (S x) + x *
          ((p * (a ^ ((x - 1) / x) * Real.log a * (1 / x ^ 2)) +
            (1 - p) * (b ^ ((x - 1) / x) * Real.log b * (1 / x ^ 2))) / S x)) x at hd
        convert hd using 1
        have hx_ne : x ≠ 0 := hx.ne'
        have hS_ne : S x ≠ 0 := (hS_pos x).ne'
        field_simp [hx_ne, hS_ne]
      -- Now `wernerRainsDiv d p x = Real.log (wernerRainsExp d p x) / (x - 1)`:
      -- Suffices to show `DifferentiableAt ℝ (fun x => Real.log (wernerRainsExp d p x)) α`!
      suffices hlog_diff : DifferentiableAt ℝ (fun x => Real.log (wernerRainsExp d p x)) α by
        exact hlog_diff.div ((differentiableAt_id).sub (differentiableAt_const 1)) hα1.ne'
      rcases lt_trichotomy α α_c with hlt | rfl | hgt
      · have hev : (fun x => Real.log (wernerRainsExp d p x)) =ᶠ[nhds α] L₁ := by
          filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hlt)] with x hx
          rw [hlog_eq x, if_pos (le_of_lt (Set.mem_Iio.mp hx))]
        exact (hL₁_deriv α).differentiableAt.congr_of_eventuallyEq hev
      · -- At `α = α_c`: `L₁ α_c = L₂ α_c` AND `L₁'(α_c) = L₂'(α_c)`!
        have hratio : r_p ^ α_c = r_d := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < r_p),
            show Real.log r_p * α_c = Real.log r_d by simp only [α_c]; field_simp [hlog_rp_pos.ne'],
            Real.exp_log (by linarith)]
        have hpow_rel : b * p ^ α_c = a * (1 - p) ^ α_c := by
          have h1 : p ^ α_c / (1 - p) ^ α_c = a / b := by
            rw [← Real.div_rpow hp_pos.le hq_pos.le, hratio]
            simp only [r_d, a, b]; field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 2 ≠ 0 by linarith]
          rw [div_eq_div_iff (Real.rpow_pos_of_pos hq_pos α_c).ne' hb_pos.ne'] at h1
          linarith
        have h2p_rel : b * (2 * p) ^ α_c = a * (2 * (1 - p)) ^ α_c := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp_pos.le,
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq_pos.le]
          linarith [show (2 : ℝ) ^ α_c * (b * p ^ α_c) = (2 : ℝ) ^ α_c * (a * (1 - p) ^ α_c) by rw [hpow_rel]]
        have ha_sub : a ^ ((α_c - 1) / α_c) / a = a ^ (-(1 / α_c)) := by
          conv_lhs => arg 2; rw [← Real.rpow_one a]
          rw [← Real.rpow_sub ha_pos]; congr 1; field_simp [hα0.ne']; ring
        have hb_sub : b ^ ((α_c - 1) / α_c) / b = b ^ (-(1 / α_c)) := by
          conv_lhs => arg 2; rw [← Real.rpow_one b]
          rw [← Real.rpow_sub hb_pos]; congr 1; field_simp [hα0.ne']; ring
        have hu_rel : p * a ^ ((α_c - 1) / α_c) / a = (1 - p) * b ^ ((α_c - 1) / α_c) / b := by
          have h1 : p * a ^ (-(1 / α_c)) = (1 - p) * b ^ (-(1 / α_c)) := by
            have hinv : (a / b) ^ (1 / α_c) = p / (1 - p) := by
              have hab_eq : a / b = r_d := by
                simp only [r_d, a, b]; field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 2 ≠ 0 by linarith]
              rw [hab_eq, ← hratio, ← Real.rpow_mul (by linarith : 0 ≤ r_p), mul_one_div_cancel hα0.ne', Real.rpow_one]
            rw [Real.div_rpow ha_pos.le hb_pos.le] at hinv
            rw [Real.rpow_neg ha_pos.le, Real.rpow_neg hb_pos.le]
            have ha1 : 0 < a ^ (1 / α_c) := Real.rpow_pos_of_pos ha_pos _
            have hb1 : 0 < b ^ (1 / α_c) := Real.rpow_pos_of_pos hb_pos _
            rw [div_eq_div_iff hb1.ne' hq_pos.ne'] at hinv
            field_simp [ha1.ne', hb1.ne']; linarith
          rw [mul_div_assoc, mul_div_assoc, ha_sub, hb_sub, h1]
        have hS_val_a : S α_c = 2 * p * a ^ (-(1 / α_c)) := by
          have h1 : p * a ^ ((α_c - 1) / α_c) = a * (p * a ^ (-(1 / α_c))) := by
            rw [← ha_sub]; field_simp [ha_pos.ne']
          have h2 : (1 - p) * b ^ ((α_c - 1) / α_c) = b * (p * a ^ (-(1 / α_c))) := by
            have h3 : (1 - p) * b ^ ((α_c - 1) / α_c) / b = p * a ^ (-(1 / α_c)) := by
              rw [← hu_rel, mul_div_assoc, ha_sub]
            rw [← h3, mul_div_cancel₀ _ hb_pos.ne']
          simp only [S, h1, h2]
          calc a * (p * a ^ (-(1 / α_c))) + b * (p * a ^ (-(1 / α_c)))
              = (a + b) * (p * a ^ (-(1 / α_c))) := by ring
            _ = 2 * p * a ^ (-(1 / α_c)) := by rw [hab_sum]; ring
        have hS_val_b : S α_c = 2 * (1 - p) * b ^ (-(1 / α_c)) := by
          have h1 : p * a ^ ((α_c - 1) / α_c) = a * ((1 - p) * b ^ (-(1 / α_c))) := by
            have h3 : p * a ^ ((α_c - 1) / α_c) / a = (1 - p) * b ^ (-(1 / α_c)) := by
              rw [hu_rel, mul_div_assoc, hb_sub]
            rw [← h3, mul_div_cancel₀ _ ha_pos.ne']
          have h2 : (1 - p) * b ^ ((α_c - 1) / α_c) = b * ((1 - p) * b ^ (-(1 / α_c))) := by
            rw [← hb_sub]; field_simp [hb_pos.ne']
          simp only [S, h1, h2]
          calc a * ((1 - p) * b ^ (-(1 / α_c))) + b * ((1 - p) * b ^ (-(1 / α_c)))
              = (a + b) * ((1 - p) * b ^ (-(1 / α_c))) := by ring
            _ = 2 * (1 - p) * b ^ (-(1 / α_c)) := by rw [hab_sum]; ring
        have hL_eq : L₁ α_c = L₂ α_c := by
          simp only [L₁, L₂, hg₁_eq]
          rw [← Real.log_rpow (hS_pos α_c)]
          congr 1
          rw [hS_val_a, Real.mul_rpow (by linarith : 0 ≤ 2 * p) (Real.rpow_pos_of_pos ha_pos _).le,
            ← Real.rpow_mul ha_pos.le, neg_mul, one_div_mul_cancel hα0.ne', Real.rpow_neg_one]
          have hsum2 : (2 * p) ^ α_c + (2 * (1 - p)) ^ α_c = (2 / a) * (2 * p) ^ α_c := by
            have : (2 * (1 - p)) ^ α_c = (b / a) * (2 * p) ^ α_c := by
              field_simp [ha_pos.ne']; linarith [h2p_rel]
            rw [this]; field_simp [ha_pos.ne']; linarith [hab_sum]
          rw [hsum2]; field_simp [ha_pos.ne']
        set D_c : ℝ := (a / 2) * Real.log (2 * p) + (b / 2) * Real.log (2 * (1 - p))
        have hD1 : HasDerivAt L₁ D_c α_c := by
          convert hL₁_deriv α_c using 1
          have hsum2 : (2 * p) ^ α_c + (2 * (1 - p)) ^ α_c = (2 / a) * (2 * p) ^ α_c := by
            have : (2 * (1 - p)) ^ α_c = (b / a) * (2 * p) ^ α_c := by
              field_simp [ha_pos.ne']; linarith [h2p_rel]
            rw [this]; field_simp [ha_pos.ne']; linarith [hab_sum]
          have h2p_ne : (2 * p) ^ α_c ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
          have hq_eq : (2 * (1 - p)) ^ α_c = (b / a) * (2 * p) ^ α_c := by
            field_simp [ha_pos.ne']; linarith [h2p_rel]
          rw [hsum2, hq_eq]; simp only [D_c]; field_simp [ha_pos.ne', h2p_ne]
        have hD2 : HasDerivAt L₂ D_c α_c := by
          convert hL₂_deriv α_c hα0 using 1
          have hloga : Real.log (S α_c) = Real.log (2 * p) - Real.log a / α_c := by
            rw [hS_val_a, Real.log_mul (by linarith) (Real.rpow_pos_of_pos ha_pos _).ne',
              Real.log_rpow ha_pos]; ring
          have hlogb : Real.log (S α_c) = Real.log (2 * (1 - p)) - Real.log b / α_c := by
            rw [hS_val_b, Real.log_mul (by linarith) (Real.rpow_pos_of_pos hb_pos _).ne',
              Real.log_rpow hb_pos]; ring
          have hu_frac : p * a ^ ((α_c - 1) / α_c) = (a / 2) * S α_c := by
            rw [hS_val_a, ← ha_sub]; field_simp [ha_pos.ne']
          have hv_frac : (1 - p) * b ^ ((α_c - 1) / α_c) = (b / 2) * S α_c := by
            rw [hS_val_b, ← hb_sub]; field_simp [hb_pos.ne']
          rw [hu_frac, hv_frac]
          have hlogS_avg : Real.log (S α_c) =
              (a / 2) * (Real.log (2 * p) - Real.log a / α_c) +
              (b / 2) * (Real.log (2 * (1 - p)) - Real.log b / α_c) := by
            rw [← hloga, ← hlogb]
            calc Real.log (S α_c) = ((a + b) / 2) * Real.log (S α_c) := by rw [hab_sum]; norm_num
              _ = (a / 2) * Real.log (S α_c) + (b / 2) * Real.log (S α_c) := by ring
          rw [hlogS_avg]; simp only [D_c]; field_simp [hα0.ne', (hS_pos α_c).ne']; ring
        have hleft : HasDerivWithinAt (fun x => Real.log (wernerRainsExp d p x)) D_c (Set.Iic α_c) α_c :=
          hD1.hasDerivWithinAt.congr (fun x hx => by rw [hlog_eq x, if_pos (Set.mem_Iic.mp hx)])
            (by rw [hlog_eq α_c, if_pos le_rfl])
        have hright : HasDerivWithinAt (fun x => Real.log (wernerRainsExp d p x)) D_c (Set.Ici α_c) α_c :=
          hD2.hasDerivWithinAt.congr (fun x hx => by
            by_cases hle : x ≤ α_c
            · have heq : x = α_c := le_antisymm hle hx
              rw [heq, hlog_eq α_c, if_pos le_rfl, hL_eq]
            · rw [hlog_eq x, if_neg hle]) (by rw [hlog_eq α_c, if_pos le_rfl, hL_eq])
        have huniv : HasDerivWithinAt (fun x => Real.log (wernerRainsExp d p x)) D_c Set.univ α_c := by
          have hunion : Set.Iic α_c ∪ Set.Ici α_c = Set.univ := Set.Iic_union_Ici
          rw [← hunion]
          exact hleft.union hright
        exact (hasDerivWithinAt_univ.mp huniv).differentiableAt
      · have hev : (fun x => Real.log (wernerRainsExp d p x)) =ᶠ[nhds α] L₂ := by
          filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hgt)] with x hx
          rw [hlog_eq x, if_neg (not_le.mpr (Set.mem_Ioi.mp hx))]
        exact (hL₂_deriv α hα0).differentiableAt.congr_of_eventuallyEq hev

/-- **Theorem 6, Part 2(iii) — Full closure (ZERO external `hd` or `hdiff` hypothesis!):**
For any `d ≥ 2`, `p ∈ (1/2, 1]`, and ANY sequence of bipartite free-state sets `B_n` sandwiched
between `PPT_n` and `PPTr_n` (in particular BOTH `PPT_n` AND `PPTr_n`!), the `n`-copy divergence
converges to `wernerRainsDiv d p α` for every `α > 1` (with exact additivity `dAlphaN = wernerRainsDiv d p α`
for `PPTr_n`), `α ↦ wernerRainsDiv d p α` is differentiable on `(1, ∞)`, and
`lowerExp = upperExp = hoeffdingAntiDiv (wernerRainsDiv d p) r` for all `r ∈ ℝ`! -/
theorem theorem6_part2_iii_werner_states_closed {d : ℕ} (hd : 2 ≤ d) {p c₀ : ℝ}
    (hp_lo : 1 / 2 < p) (hp_hi : p ≤ 1)
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1) * d ^ (N + 1)) (N + 1) c₀)
    (hA : ∀ N : ℕ, (H N).A = {bipPowMat (N + 1) (wernerOp d p (1 - p))})
    (hB_lo : ∀ N : ℕ, PPTSet (d ^ (N + 1)) (d ^ (N + 1)) ⊆ (H N).B)
    (hB_hi : ∀ N : ℕ, (H N).B ⊆ PPTrSet (d ^ (N + 1)) (d ^ (N + 1)))
    (r : ℝ) :
    (∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (wernerRainsDiv d p α))) ∧
    (∀ α > 1, DifferentiableAt ℝ (wernerRainsDiv d p) α) ∧
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (wernerRainsDiv d p) r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv (wernerRainsDiv d p) r := by
  have hd_pos : 0 < d := by omega
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr1 : 0 < (d : ℝ) * ((d : ℝ) - 1) / 2 := by nlinarith
  have hr2 : 0 < (d : ℝ) * ((d : ℝ) + 1) / 2 := by nlinarith
  have hρ_den : wernerOp d p (1 - p) ∈ DensitySet (d * d) := by
    refine ⟨(posSemidef_smul_real (projAsym_posSemidef d) (div_nonneg (by linarith) hr1.le)).add
        (posSemidef_smul_real (projSym_posSemidef d) (div_nonneg (by linarith) hr2.le)), ?_⟩
    simp only [wernerOp, Matrix.trace_add, Matrix.trace_smul, trace_projAsym, trace_projSym, smul_eq_mul,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ hr1.ne', div_mul_cancel₀ _ hr2.ne',
      ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one]
  -- Prove `dAlphaN (H N) α → wernerRainsDiv d p α` for every `α > 1`!
  have hd_tend : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (wernerRainsDiv d p α)) := by
    intro α hα
    have hα0 : 0 < α := by linarith
    have hα1 : 0 < α - 1 := by linarith
    have hG_pos : 0 < wernerRainsExp d p α := wernerRainsExp_pos hd hp_lo hp_hi hα
    -- Lower bound for ALL `N`: `wernerRainsDiv d p α ≤ dAlphaN (H N) α` via `werner_polar_witness`!
    have hlo : ∀ N : ℕ, wernerRainsDiv d p α ≤ dAlphaN (H N) α := fun N => by
      set n := N + 1
      obtain ⟨ω₁, hω₁_pol, hω₁_tr⟩ := werner_polar_witness hd hp_lo hp_hi hα
      have hωn_pol : bipPowMat n ω₁ ∈ posPolar (H N).B :=
        posPolar_anti_subNorm (hB_hi N) (H N).hB_ne (PPTrSet_subset_SubNormSet _ _)
          (bipPowMat_mem_posPolar_PPTr n hω₁_pol)
      have htr_n : trReal (bipPowMat n (wernerOp d p (1 - p))) (matRpow (bipPowMat n ω₁) ((α - 1) / α)) =
          ((wernerRainsExp d p α) ^ (1 / α)) ^ n := by
        rw [matRpow_bipPowMat n hω₁_pol.1, trReal_bipPowMat n hρ_den.1 (matRpow_posSemidef ω₁ _), hω₁_tr]
      have hval : Real.exp ((n : ℝ) * (α - 1) * wernerRainsDiv d p α) ≤
          (trReal (bipPowMat n (wernerOp d p (1 - p))) (matRpow (bipPowMat n ω₁) ((α - 1) / α))) ^ α := by
        rw [htr_n, ← Real.rpow_natCast _ n, ← Real.rpow_mul hG_pos.le, ← Real.rpow_mul hG_pos.le]
        have hexp : 1 / α * (n : ℝ) * α = (n : ℝ) := by field_simp [hα0.ne']
        rw [hexp, Real.rpow_natCast]
        unfold wernerRainsDiv
        have h1 : (n : ℝ) * (α - 1) * (Real.log (wernerRainsExp d p α) / (α - 1)) =
            (n : ℝ) * Real.log (wernerRainsExp d p α) := by field_simp [hα1.ne']
        rw [h1, Real.exp_nat_mul, Real.exp_log hG_pos]
      exact dAlphaN_lower_of_polar_witness (H N) hα (hA N) hωn_pol hval
    -- Upper bound: `dAlphaN (H N) α ≤ wernerRainsDiv d p α + Real.log 2 / (N + 1)` via PPT trial state!
    have hup : ∀ N : ℕ, dAlphaN (H N) α ≤ wernerRainsDiv d p α + Real.log 2 / ((N + 1 : ℕ) : ℝ) := fun N => by
      set n := N + 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hPA_tr : (projAsym d).trace = (((d : ℝ) * ((d : ℝ) - 1) / 2 : ℝ) : ℂ) := trace_projAsym d
      have hQ_tr : (1 - projAsym d).trace = (((d : ℝ) * ((d : ℝ) + 1) / 2 : ℝ) : ℂ) := by
        rw [one_sub_projAsym]; exact trace_projSym d
      by_cases hmid : p ≠ 1 ∧ (d = 2 ∨ ((d : ℝ) - 2) * p ^ α ≤ ((d : ℝ) + 2) * (1 - p) ^ α)
      · -- Case A: `(1/2, 1/2)` is optimal AND `wernerOp d (1/2) (1/2) ∈ PPTSet d d` directly!
        have hσ_ppt : wernerOp d (1 / 2) (1 / 2) ∈ PPTSet d d :=
          wernerOp_mem_PPTSet hd (by norm_num) (by norm_num) (by norm_num) le_rfl
        have hσ_mem : bipPowMat n (wernerOp d (1 / 2) (1 / 2)) ∈ (H N).B :=
          hB_lo N (bipPowMat_mem_PPTSet n hσ_ppt)
        have h1copy : sandwichedRenyiExp α (wernerOp d p (1 - p)) (wernerOp d (1 / 2) (1 / 2)) =
            ((wernerRainsExp d p α : ℝ) : EReal) := by
          have h2p := sandwichedRenyiExp_two_proj (projAsym_posSemidef d) (projAsym_mul_self d)
            hr1 hr2 hPA_tr hQ_tr hα (p := p) (x := 1 / 2) (y := 1 / 2)
            (by linarith) hp_hi (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
          rw [one_sub_projAsym] at h2p
          change sandwichedRenyiExp α (wernerOp d p (1 - p)) (wernerOp d (1 / 2) (1 / 2)) = _ at h2p
          rw [h2p]; congr 1; simp [wernerRainsExp, hmid.1, hmid.2]
        have hval : sandwichedRenyiExp α (bipPowMat n (wernerOp d p (1 - p)))
            (bipPowMat n (wernerOp d (1 / 2) (1 / 2))) ≤
            ((Real.exp ((n : ℝ) * (α - 1) * wernerRainsDiv d p α + 0) : ℝ) : EReal) := by
          rw [add_zero, sandwichedRenyiExp_bipPowMat n hα hρ_den
              (PPTrSet_subset_SubNormSet d d (PPTSet_subset_PPTrSet d d hσ_ppt)), h1copy]
          have hexp : Real.exp ((n : ℝ) * (α - 1) * wernerRainsDiv d p α) = (wernerRainsExp d p α) ^ n := by
            unfold wernerRainsDiv
            rw [show (n : ℝ) * (α - 1) * (Real.log (wernerRainsExp d p α) / (α - 1)) =
              (n : ℝ) * Real.log (wernerRainsExp d p α) by field_simp [hα1.ne'],
              Real.exp_nat_mul, Real.exp_log hG_pos]
          rw [hexp]; exact le_of_eq (by norm_cast)
        have hle := dAlphaN_upper_of_primal_witness (H N) hα (hA N) hσ_mem hval
        have hlog2 : 0 ≤ Real.log 2 / (n : ℝ) := div_nonneg (Real.log_nonneg (by norm_num)) hn_pos.le
        linarith [show (0 : ℝ) / ((n : ℝ) * (α - 1)) = 0 by simp]
      · -- Case B: `p = 1` or `(d ≥ 3 ∧ (d - 2) * p^α > (d + 2) * (1 - p)^α)`:
        -- First check `d = 2 ∧ p = 1`: here `x* = d/(d+2) = 1/2, y* = 0`, wait: `wernerOp 2 (1/2) (1/2) ∈ PPTSet 2 2`
        -- ALSO gives `sandwichedRenyiExp α (wernerOp 2 1 0) (wernerOp 2 (1/2) (1/2)) = 1^α * (1/2)^{1-α} = 2^{α-1} = wernerRainsExp 2 1 α`!!
        by_cases hd2 : d = 2
        · have hp1 : p = 1 := by by_contra hne; exact hmid ⟨hne, Or.inl hd2⟩
          subst hd2; subst hp1
          have hσ_ppt : wernerOp 2 (1 / 2) (1 / 2) ∈ PPTSet 2 2 :=
            wernerOp_mem_PPTSet le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
          have hσ_mem : bipPowMat n (wernerOp 2 (1 / 2) (1 / 2)) ∈ (H N).B :=
            hB_lo N (bipPowMat_mem_PPTSet n hσ_ppt)
          have h1copy : sandwichedRenyiExp α (wernerOp 2 1 (1 - 1)) (wernerOp 2 (1 / 2) (1 / 2)) =
              ((wernerRainsExp 2 1 α : ℝ) : EReal) := by
            have h2p := sandwichedRenyiExp_two_proj (projAsym_posSemidef 2) (projAsym_mul_self 2)
              hr1 hr2 hPA_tr hQ_tr hα (p := 1) (x := 1 / 2) (y := 1 / 2)
              (by norm_num) le_rfl (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
            rw [one_sub_projAsym] at h2p
            change sandwichedRenyiExp α (wernerOp 2 1 (1 - 1)) (wernerOp 2 (1 / 2) (1 / 2)) = _ at h2p
            rw [h2p]; congr 1
            simp only [wernerRainsExp, ↓reduceIte, sub_self, Real.one_rpow, one_mul,
              Real.zero_rpow hα0.ne', zero_mul, add_zero]
            norm_num
            rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), show (1 - α : ℝ) = -(α - 1) by ring,
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
          have hval : sandwichedRenyiExp α (bipPowMat n (wernerOp 2 1 (1 - 1)))
              (bipPowMat n (wernerOp 2 (1 / 2) (1 / 2))) ≤
              ((Real.exp ((n : ℝ) * (α - 1) * wernerRainsDiv 2 1 α + 0) : ℝ) : EReal) := by
            rw [add_zero, sandwichedRenyiExp_bipPowMat n hα hρ_den
                (PPTrSet_subset_SubNormSet 2 2 (PPTSet_subset_PPTrSet 2 2 hσ_ppt)), h1copy]
            have hexp : Real.exp ((n : ℝ) * (α - 1) * wernerRainsDiv 2 1 α) = (wernerRainsExp 2 1 α) ^ n := by
              unfold wernerRainsDiv
              rw [show (n : ℝ) * (α - 1) * (Real.log (wernerRainsExp 2 1 α) / (α - 1)) =
                (n : ℝ) * Real.log (wernerRainsExp 2 1 α) by field_simp [hα1.ne'],
                Real.exp_nat_mul, Real.exp_log hG_pos]
            rw [hexp]; exact le_of_eq (by norm_cast)
          have hle := dAlphaN_upper_of_primal_witness (H N) hα (hA N) hσ_mem hval
          have hlog2 : 0 ≤ Real.log 2 / (n : ℝ) := div_nonneg (Real.log_nonneg (by norm_num)) hn_pos.le
          linarith [show (0 : ℝ) / ((n : ℝ) * (α - 1)) = 0 by simp]
        · -- Genuine `d ≥ 3` boundary case: construct `(x*, y*) ∈ K_d` with `x* > 1/2` and `a x* + b y* = 1`,
          -- then use `theorem6_part2_iii_audenaert_companion` to build `τ_n = (σ_*^{⊗ n} + σ̃_*^{⊗ n}) / (s^n + 1) ∈ PPT_n`!
          have hd3 : 3 ≤ d := by omega
          have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
          set a : ℝ := ((d : ℝ) + 2) / (d : ℝ)
          set b : ℝ := ((d : ℝ) - 2) / (d : ℝ)
          have ha_pos : 0 < a := div_pos (by linarith) (by linarith)
          have hb_pos : 0 < b := div_pos (by linarith) (by linarith)
          -- Construct `(x*, y*)` achieving `wernerRainsExp d p α` with `x* > 1/2` and `a x* + b y* = 1`:
          have hexists_opt : ∃ x y : ℝ, (x, y) ∈ wernerPolytope d ∧ 1 / 2 < x ∧
              a * x + b * y = 1 ∧ (0 < p → 0 < x) ∧ (0 < 1 - p → 0 < y) ∧
              sandwichedRenyiExp α (wernerOp d p (1 - p)) (wernerOp d x y) =
                ((wernerRainsExp d p α : ℝ) : EReal) := by
            by_cases hp1 : p = 1
            · subst hp1
              refine ⟨(d : ℝ) / ((d : ℝ) + 2), 0, ⟨div_nonneg (by linarith) (by linarith), le_rfl, ?_, ?_⟩,
                ?_, ?_, fun _ => div_pos (by linarith) (by linarith), fun h => by linarith, ?_⟩
              · rw [add_zero, div_le_one (by linarith)]; linarith
              · simp only [mul_zero, add_zero]
                have hd_ne : (d : ℝ) ≠ 0 := by linarith
                have hd2_ne : (d : ℝ) + 2 ≠ 0 := by linarith
                field_simp [hd_ne, hd2_ne]
                exact le_rfl
              · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
              · simp only [a, mul_zero, add_zero]; field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 2 ≠ 0 by linarith]
              · have h2p := sandwichedRenyiExp_two_proj (projAsym_posSemidef d) (projAsym_mul_self d)
                  hr1 hr2 hPA_tr hQ_tr hα (p := 1) (x := (d : ℝ) / ((d : ℝ) + 2)) (y := 0)
                  (by norm_num) le_rfl (div_nonneg (by linarith) (by linarith)) le_rfl
                  (fun _ => div_pos (by linarith) (by linarith)) (fun h => by linarith)
                rw [one_sub_projAsym] at h2p
                change sandwichedRenyiExp α (wernerOp d 1 (1 - 1)) (wernerOp d ((d : ℝ) / ((d : ℝ) + 2)) 0) = _ at h2p
                rw [h2p]; congr 1
                simp only [wernerRainsExp, ↓reduceIte, sub_self, Real.one_rpow, one_mul,
                  Real.zero_rpow hα0.ne', zero_mul, add_zero]
                rw [show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg (div_nonneg (by linarith) (by linarith)),
                  ← Real.inv_rpow (div_nonneg (by linarith) (by linarith)), inv_div]
            · have hp_lt1 : p < 1 := lt_of_le_of_ne hp_hi hp1
              have hstrict : ((d : ℝ) + 2) * (1 - p) ^ α < ((d : ℝ) - 2) * p ^ α := by
                by_contra hle; push_neg at hle; exact hmid ⟨hp1, Or.inr hle⟩
              set t := (α - 1) / α
              set u := p * a ^ t
              set v := (1 - p) * b ^ t
              have hu_pos : 0 < u := mul_pos (by linarith) (Real.rpow_pos_of_pos ha_pos _)
              have hv_pos : 0 < v := mul_pos (by linarith) (Real.rpow_pos_of_pos hb_pos _)
              have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
              set x := u / (a * (u + v))
              set y := v / (b * (u + v))
              have hx_pos : 0 < x := div_pos hu_pos (mul_pos ha_pos huv_pos)
              have hy_pos : 0 < y := div_pos hv_pos (mul_pos hb_pos huv_pos)
              have hline : a * x + b * y = 1 := by
                simp only [x, y]; field_simp [ha_pos.ne', hb_pos.ne', huv_pos.ne']
              have hx_gt : 1 / 2 < x := by
                -- `x > 1/2 ↔ 2 u > a (u + v) ↔ (2 - a) u > a v ↔ b u > a v ↔ (b p)^α a^{α-1} > (a (1-p))^α b^{α-1} ↔ b p^α > a (1-p)^α`!
                have h2a : 2 - a = b := by simp only [a, b]; field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
                have hbu_av : a * v < b * u := by
                  have hpow : (a * v) ^ α < (b * u) ^ α := by
                    simp only [u, v, Real.mul_rpow ha_pos.le (by linarith : 0 ≤ (1 - p) * b ^ t),
                      Real.mul_rpow hb_pos.le (by linarith : 0 ≤ p * a ^ t),
                      Real.mul_rpow (by linarith : 0 ≤ 1 - p) (Real.rpow_pos_of_pos hb_pos _).le,
                      Real.mul_rpow (by linarith : 0 ≤ p) (Real.rpow_pos_of_pos ha_pos _).le,
                      ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hb_pos.le,
                      show t * α = α - 1 by simp only [t]; field_simp [hα0.ne']]
                    have ha_fac : a ^ α = a * a ^ (α - 1) := by
                      conv_rhs => arg 1; rw [← Real.rpow_one a]
                      rw [← Real.rpow_add ha_pos, add_sub_cancel]
                    have hb_fac : b ^ α = b * b ^ (α - 1) := by
                      conv_rhs => arg 1; rw [← Real.rpow_one b]
                      rw [← Real.rpow_add hb_pos, add_sub_cancel]
                    rw [ha_fac, hb_fac]
                    have hba_lt : a * (1 - p) ^ α < b * p ^ α := by
                      simp only [a, b]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
                      exact div_lt_div_of_pos_right hstrict (by linarith)
                    have hpos_fac : 0 < a ^ (α - 1) * b ^ (α - 1) :=
                      mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)
                    nlinarith
                  exact (Real.rpow_lt_rpow_iff (mul_pos ha_pos hv_pos).le (mul_pos hb_pos hu_pos).le hα0).mp hpow
                simp only [x]
                rw [div_lt_div_iff₀ (by norm_num) (mul_pos ha_pos huv_pos)]
                nlinarith [h2a, hbu_av]
              have hsum_le : x + y ≤ 1 := by
                -- Since `a x + b y = 1` and `a + b = 2` and `a > 1 > b` and `x > 1/2`, `x + y < 1`!
                have h1 : (2 / (d : ℝ)) * (x - y) = (a * x + b * y) - (x + y) := by
                  simp only [a, b]; field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
                have hy_lt : y < 1 / 2 := by
                  have h2a : 2 - a = b := by simp only [a, b]; field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
                  nlinarith [hline, hx_gt, h2a, ha_pos, hb_pos]
                have hpos : 0 ≤ (2 / (d : ℝ)) * (x - y) := mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by linarith)
                linarith
              refine ⟨x, y, ⟨hx_pos.le, hy_pos.le, hsum_le, by simpa [a, b] using hline.le⟩,
                hx_gt, hline, fun _ => hx_pos, fun _ => hy_pos, ?_⟩
              have h2p := sandwichedRenyiExp_two_proj (projAsym_posSemidef d) (projAsym_mul_self d)
                hr1 hr2 hPA_tr hQ_tr hα (p := p) (x := x) (y := y)
                (by linarith) hp_hi hx_pos.le hy_pos.le (fun _ => hx_pos) (fun _ => hy_pos)
              rw [one_sub_projAsym] at h2p
              change sandwichedRenyiExp α (wernerOp d p (1 - p)) (wernerOp d x y) = _ at h2p
              rw [h2p]; congr 1
              have hnot : ¬ (d = 2 ∨ ((d : ℝ) - 2) * p ^ α ≤ ((d : ℝ) + 2) * (1 - p) ^ α) :=
                fun h => hmid ⟨hp1, h⟩
              simp only [wernerRainsExp, hp1, hnot, ↓reduceIte]
              -- `p^α x^{1-α} + (1-p)^α y^{1-α} = (u + v)^α`!
              have ht1 : p ^ α * x ^ (1 - α) = u * (u + v) ^ (α - 1) := by
                simp only [x, Real.div_rpow hu_pos.le (mul_pos ha_pos huv_pos).le,
                  Real.mul_rpow ha_pos.le huv_pos.le]
                have hu_pow : u ^ (1 - α) = p ^ (1 - α) * a ^ (t * (1 - α)) := by
                  simp only [u, Real.mul_rpow (by linarith : 0 ≤ p) (Real.rpow_pos_of_pos ha_pos _).le,
                    ← Real.rpow_mul ha_pos.le]
                rw [hu_pow, div_eq_mul_inv, mul_inv, ← Real.rpow_neg ha_pos.le, ← Real.rpow_neg huv_pos.le,
                  show -(1 - α) = α - 1 by ring]
                have hp_pow : p ^ α * p ^ (1 - α) = p := by
                  rw [← Real.rpow_add (by linarith : 0 < p), add_sub_cancel, Real.rpow_one]
                have ha_pow : a ^ (t * (1 - α)) * a ^ (α - 1) = a ^ t := by
                  rw [← Real.rpow_add ha_pos]; congr 1; simp only [t]; field_simp [hα0.ne']; ring
                calc p ^ α * (p ^ (1 - α) * a ^ (t * (1 - α)) * (a ^ (α - 1) * (u + v) ^ (α - 1)))
                    = (p ^ α * p ^ (1 - α)) * (a ^ (t * (1 - α)) * a ^ (α - 1)) * (u + v) ^ (α - 1) := by ring
                  _ = u * (u + v) ^ (α - 1) := by rw [hp_pow, ha_pow]
              have ht2 : (1 - p) ^ α * y ^ (1 - α) = v * (u + v) ^ (α - 1) := by
                simp only [y, Real.div_rpow hv_pos.le (mul_pos hb_pos huv_pos).le,
                  Real.mul_rpow hb_pos.le huv_pos.le]
                have hv_pow : v ^ (1 - α) = (1 - p) ^ (1 - α) * b ^ (t * (1 - α)) := by
                  simp only [v, Real.mul_rpow (by linarith : 0 ≤ 1 - p) (Real.rpow_pos_of_pos hb_pos _).le,
                    ← Real.rpow_mul hb_pos.le]
                rw [hv_pow, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hb_pos.le, ← Real.rpow_neg huv_pos.le,
                  show -(1 - α) = α - 1 by ring]
                have hq_pow : (1 - p) ^ α * (1 - p) ^ (1 - α) = 1 - p := by
                  rw [← Real.rpow_add (by linarith : 0 < 1 - p), add_sub_cancel, Real.rpow_one]
                have hb_pow : b ^ (t * (1 - α)) * b ^ (α - 1) = b ^ t := by
                  rw [← Real.rpow_add hb_pos]; congr 1; simp only [t]; field_simp [hα0.ne']; ring
                calc (1 - p) ^ α * ((1 - p) ^ (1 - α) * b ^ (t * (1 - α)) * (b ^ (α - 1) * (u + v) ^ (α - 1)))
                    = ((1 - p) ^ α * (1 - p) ^ (1 - α)) * (b ^ (t * (1 - α)) * b ^ (α - 1)) * (u + v) ^ (α - 1) := by ring
                  _ = v * (u + v) ^ (α - 1) := by rw [hq_pow, hb_pow]
              rw [ht1, ht2, ← add_mul]
              conv_lhs => arg 1; rw [← Real.rpow_one (u + v)]
              rw [← Real.rpow_add huv_pos, add_sub_cancel]
          obtain ⟨x, y, hxy_K, hx_gt, hline, hsx, hsy, h1copy⟩ := hexists_opt
          -- Audenaert et al. companion state `σ̃_*` and `τ_n = (σ_*^{⊗ n} + σ̃_*^{⊗ n}) / (s^n + 1) ∈ PPT_n`!
          obtain ⟨hxt0, hyt0, hxy_t1, hs_lt1, hs_ge, hσt_den, hΓ_add, hΓ_sub⟩ :=
            theorem6_part2_iii_audenaert_companion hd3 hx_gt hxy_K.2.1 hline
          set s := x + y
          set x_tilde := (x + ((d : ℝ) - 1) * y) / (d : ℝ)
          set y_tilde := (((d : ℝ) + 1) * x - y) / (d : ℝ)
          have hs_pos : 0 < s := by linarith [hxy_K.2.1]
          have hsn_pos : 0 < s ^ n + 1 := by positivity
          have hsn_le2 : s ^ n + 1 ≤ 2 := by
            have : s ^ n ≤ 1 := pow_le_one₀ hs_pos.le hs_lt1.le
            linarith
          let σ_star := wernerOp d x y
          let σ_tilde := wernerOp d x_tilde y_tilde
          let τ_n : Matrix (Fin (d ^ n * d ^ n)) (Fin (d ^ n * d ^ n)) ℂ :=
            (((s ^ n + 1)⁻¹ : ℝ) : ℂ) • (bipPowMat n σ_star + bipPowMat n σ_tilde)
          have hσs_sub : σ_star ∈ SubNormSet (d * d) := PPTrSet_subset_SubNormSet d d (wernerOp_mem_PPTrSet hd hxy_K)
          have hσs_tr : σ_star.trace = ((s : ℝ) : ℂ) := by
            simp only [σ_star, wernerOp, Matrix.trace_add, Matrix.trace_smul, trace_projAsym, trace_projSym,
              smul_eq_mul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr1.ne', div_mul_cancel₀ _ hr2.ne',
              ← Complex.ofReal_add, s]
          have hbip_tr : ∀ (m : ℕ) (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ),
              (bipPowMat m M).trace = M.trace ^ m := by
            intro m M; induction m with
            | zero => simp only [bipPowMat, Matrix.trace_one, Fintype.card_fin, pow_zero, mul_one, Nat.cast_one]
            | succ m ih =>
                simp only [bipPowMat, reindexMat_trace, kronMat_trace, ih, pow_succ]
          have hτ_ppt : τ_n ∈ PPTSet (d ^ n) (d ^ n) := by
            refine ⟨⟨posSemidef_smul_real ((bipPowMat_posSemidef n hσs_sub.1).add (bipPowMat_posSemidef n hσt_den.1))
                (inv_nonneg.mpr hsn_pos.le), ?_⟩, ?_⟩
            · simp only [τ_n, Matrix.trace_smul, Matrix.trace_add, hbip_tr, hσs_tr, smul_eq_mul]
              have hσt_tr : σ_tilde.trace = 1 := hσt_den.2
              rw [hσt_tr, one_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
                ← Complex.ofReal_mul, inv_mul_cancel₀ hsn_pos.ne', Complex.ofReal_one]
            · simp only [τ_n, partialTranspose_smul, partialTranspose_add, partialTranspose_bipPowMat]
              have hpt_add := (bipPowMat_add_sub_posSemidef hΓ_add hΓ_sub n).1
              rw [add_comm] at hpt_add
              exact posSemidef_smul_real hpt_add (inv_nonneg.mpr hsn_pos.le)
          -- Simultaneous diagonalization gives `sandwichedRenyiExp α ρ^{⊗ n} τ_n ≤ 2^{α-1} * sandwichedRenyiExp α ρ^{⊗ n} σ_*^{⊗ n}`!
          obtain ⟨U, ev, hUU, hUstarU, hdiag, hev_nn, hev_pos⟩ := bipPowMat_wernerOp_simul_diag hd n
          have hτ_diag : τ_n = U * Matrix.diagonal (fun i =>
              (((s ^ n + 1)⁻¹ * (ev x y i + ev x_tilde y_tilde i) : ℝ) : ℂ)) * star U := by
            simp only [τ_n, σ_star, σ_tilde, hdiag x y, hdiag x_tilde y_tilde]
            rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
            congr 2; ext i j; by_cases hij : i = j
            · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
              push_cast; rfl
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, Matrix.add_apply]
          have hlam_ne : ∃ i, 0 < ev p (1 - p) i := by
            by_contra hall; push_neg at hall
            have h0 : bipPowMat n (wernerOp d p (1 - p)) = 0 := by
              rw [hdiag p (1 - p)]
              have hD0 : Matrix.diagonal (fun i => ((ev p (1 - p) i : ℝ) : ℂ)) = 0 := by
                ext i j; by_cases hij : i = j
                · subst hij
                  have := le_antisymm (hall i) (hev_nn p (1 - p) (by linarith) (by linarith) i)
                  simp [this]
                · simp [hij]
              rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
            have htr1 : (bipPowMat n (wernerOp d p (1 - p))).trace = 1 := by
              rw [hbip_tr, hρ_den.2, one_pow]
            rw [h0, Matrix.trace_zero] at htr1
            exact zero_ne_one htr1
          have hmono := sandwichedRenyiExp_mono_snd_diag hα (c := 1 / 2) (by norm_num) hUU hUstarU
            (hev_nn p (1 - p) (by linarith) (by linarith))
            (hev_nn x y hxy_K.1 hxy_K.2.1)
            (fun i => mul_nonneg (inv_nonneg.mpr hsn_pos.le)
              (add_nonneg (hev_nn x y hxy_K.1 hxy_K.2.1 i) (hev_nn x_tilde y_tilde hxt0 hyt0 i)))
            (hdiag p (1 - p)) (hdiag x y) hτ_diag
            (fun i => by
              have h1 : (1 / 2 : ℝ) * ev x y i ≤ (s ^ n + 1)⁻¹ * ev x y i := by
                refine mul_le_mul_of_nonneg_right ?_ (hev_nn x y hxy_K.1 hxy_K.2.1 i)
                rw [one_div]; exact inv_anti₀ hsn_pos hsn_le2
              have h2 : 0 ≤ (s ^ n + 1)⁻¹ * ev x_tilde y_tilde i :=
                mul_nonneg (inv_nonneg.mpr hsn_pos.le) (hev_nn x_tilde y_tilde hxt0 hyt0 i)
              linarith [mul_add (s ^ n + 1)⁻¹ (ev x y i) (ev x_tilde y_tilde i)])
            (hev_pos p x y (by linarith) hp_hi hxy_K.1 hxy_K.2.1 hsx hsy) hlam_ne
          have hval : sandwichedRenyiExp α (bipPowMat n (wernerOp d p (1 - p))) τ_n ≤
              ((Real.exp ((n : ℝ) * (α - 1) * wernerRainsDiv d p α + (α - 1) * Real.log 2) : ℝ) : EReal) := by
            refine le_trans hmono ?_
            rw [sandwichedRenyiExp_bipPowMat n hα hρ_den hσs_sub, h1copy]
            have h2pow : ((1 / 2 : ℝ) ^ (1 - α)) = Real.exp ((α - 1) * Real.log 2) := by
              rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), show (1 - α : ℝ) = -(α - 1) by ring,
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, Real.rpow_def_of_pos (by norm_num), mul_comm]
            have hexp : Real.exp ((n : ℝ) * (α - 1) * wernerRainsDiv d p α) = (wernerRainsExp d p α) ^ n := by
              unfold wernerRainsDiv
              rw [show (n : ℝ) * (α - 1) * (Real.log (wernerRainsExp d p α) / (α - 1)) =
                (n : ℝ) * Real.log (wernerRainsExp d p α) by field_simp [hα1.ne'],
                Real.exp_nat_mul, Real.exp_log hG_pos]
            rw [Real.exp_add, hexp, ← h2pow, mul_comm]
            exact le_of_eq (by norm_cast)
          have hle := dAlphaN_upper_of_primal_witness (H N) hα (hA N) (hB_lo N hτ_ppt) hval
          have hsimp : (α - 1) * Real.log 2 / ((n : ℝ) * (α - 1)) = Real.log 2 / (n : ℝ) := by
            field_simp [hα1.ne', hn_pos.ne']
          linarith [hsimp]
    -- Squeeze `wernerRainsDiv d p α ≤ dAlphaN (H N) α ≤ wernerRainsDiv d p α + Real.log 2 / (N + 1)`!
    have htend_up : Filter.Tendsto (fun N : ℕ => wernerRainsDiv d p α + Real.log 2 / ((N + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (wernerRainsDiv d p α)) := by
      have h0 : Filter.Tendsto (fun N : ℕ => Real.log 2 * (1 / ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := Real.log 2)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h1 : (fun N : ℕ => wernerRainsDiv d p α + Real.log 2 / ((N + 1 : ℕ) : ℝ)) =
          fun N : ℕ => wernerRainsDiv d p α + Real.log 2 * (1 / ((N : ℝ) + 1)) := by
        ext N; push_cast; ring
      rw [h1]; simpa using tendsto_const_nhds.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_up hlo hup
  have hdiff : ∀ α > 1, DifferentiableAt ℝ (wernerRainsDiv d p) α :=
    fun α hα => wernerRainsDiv_differentiableAt hd hp_lo hp_hi hα
  have hall := (theorem2_part2_corner_localization (D := fun N => d ^ (N + 1) * d ^ (N + 1)) H
    (fun N => bipPowMat (N + 1) (wernerOp d p (1 - p))) hA hd_tend).2.2 (fun t ht => by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hα : 1 < 1 / (1 - t) := (one_lt_div h1t).mpr (by linarith [ht.1])
      have hinv : DifferentiableAt ℝ (fun u : ℝ => 1 / (1 - u)) t :=
        (differentiableAt_const (1 : ℝ)).div ((differentiableAt_const 1).sub differentiableAt_id) h1t.ne'
      exact differentiableAt_id.mul
        (DifferentiableAt.comp (g := wernerRainsDiv d p) (f := fun u : ℝ => 1 / (1 - u)) t (hdiff _ hα) hinv)) r
  exact ⟨hd_tend, hdiff, hall.1.trans hall.2, hall.2⟩

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
