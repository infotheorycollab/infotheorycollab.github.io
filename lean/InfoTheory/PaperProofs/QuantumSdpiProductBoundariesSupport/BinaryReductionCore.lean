import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.ConcreteInstantiations

/-!
# Simultaneous Diagonalization and Binary-Mixture Core (for Theorem 1(2))

Helper module for `BinaryReduction.lean`:
- `densityMatrix_ext`, `mul_star_eq_norm_sq`, `posSemidef_conj`
- `simultaneous_diag_hermitian`: simultaneous unitary diagonalization of commuting Hermitian matrices
- `bernKl`, `bernKl_pos`, `umegakiD_same_basis`, `binaryPureMix`, `umegakiD_binaryPureMix`
- `binaryMix_ratio_perturb_interior`: lower-semicontinuity perturbation at `p ∈ {0, 1}` via pinching
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

lemma densityMatrix_ext {d : ℕ} {ρ σ : DensityMatrix d} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; simp_all

lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

lemma star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

lemma posSemidef_conj {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef)
    (V : Matrix (Fin m) (Fin n) ℂ) : (Vᴴ * A * V).PosSemidef := by
  have h1 := hA.conjTranspose_mul_mul_same V
  simpa [Matrix.mul_assoc] using h1

lemma dotProduct_single_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin d) :
    star (Pi.single k (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single k 1) = M k k := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, star_one, one_mul, Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hjk; rw [Pi.single_eq_of_ne hjk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro i _ hik; rw [Pi.single_eq_of_ne hik, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma posSemidef_diag_entry {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (k : Fin d) :
    0 ≤ (A k k).re ∧ (A k k).im = 0 := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single k 1)
  rw [dotProduct_single_mulVec] at h
  have h2 := Complex.nonneg_iff.mp h
  exact ⟨h2.1, h2.2.symm⟩

lemma posSemidef_mulVec_eq_zero_of_quad_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {v : Fin d → ℂ} (hv : star v ⬝ᵥ A.mulVec v = 0) :
    A.mulVec v = 0 := by
  let hAH := hA.isHermitian
  let UA := hermEigUnitary hAH
  have h1 : star v ⬝ᵥ (UA * (Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * UAᴴ)).mulVec v =
      star (UAᴴ.mulVec v) ⬝ᵥ (Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ))).mulVec (UAᴴ.mulVec v) := by
    have hst : star (UAᴴ.mulVec v) = star v ᵥ* UA := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hst]
  have hquad : ∑ i : Fin d, ((hAH.eigenvalues i * ‖(UAᴴ.mulVec v) i‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have hsp := hermEig_spectral hAH
    rw [hsp, Matrix.mul_assoc] at hv
    rw [h1] at hv
    rw [← hv]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul, ← star_mul_eq_norm_sq ((UAᴴ.mulVec v) i)]
    ring
  have hre := congrArg Complex.re hquad
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hsum0 : ∑ i : Fin d, hAH.eigenvalues i * ‖(UAᴴ.mulVec v) i‖ ^ 2 = 0 := by
    simpa [Complex.ofReal_re, ← Complex.ofReal_pow] using hre
  have hterm0 : ∀ i : Fin d, hAH.eigenvalues i * ‖(UAᴴ.mulVec v) i‖ ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hA.eigenvalues_nonneg k) (sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
  have hDv : (Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ))).mulVec (UAᴴ.mulVec v) = 0 := by
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.mp (hterm0 i) with h1 | h2
    · simp [h1]
    · have hv0 : (UAᴴ.mulVec v) i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
      simp [hv0]
  rw [hermEig_spectral hAH, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hDv, Matrix.mulVec_zero]

/-! ### 1. Simultaneous Diagonalization of Commuting Hermitian Matrices -/

/-- Block-diagonal unitary diagonalizing a Hermitian matrix `B'` that commutes with `diag(a)`. -/
private theorem block_diag_unitary_of_comm_diag {d : ℕ} (a : Fin d → ℝ)
    {B' : Matrix (Fin d) (Fin d) ℂ} (hB' : B'.IsHermitian)
    (hblock : ∀ i j : Fin d, a i ≠ a j → B' i j = 0) :
    ∃ (W : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℝ),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      W * Matrix.diagonal (fun k => (a k : ℂ)) = Matrix.diagonal (fun k => (a k : ℂ)) * W ∧
      W * Matrix.diagonal (fun k => (b k : ℂ)) * Wᴴ = B' := by
  let fib (v : ℝ) : Finset (Fin d) := Finset.univ.filter (fun i => a i = v)
  let eqv (v : ℝ) : { i : Fin d // i ∈ fib v } ≃ Fin (fib v).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (fib v))
  let Bblock (v : ℝ) : Matrix (Fin (fib v).card) (Fin (fib v).card) ℂ :=
    Matrix.of fun r s => B' ((eqv v).symm r).1 ((eqv v).symm s).1
  have hBblock : ∀ v : ℝ, (Bblock v).IsHermitian := fun v => by
    ext r s
    simp only [Bblock, Matrix.conjTranspose_apply, Matrix.of_apply]
    have := congrFun (congrFun hB'.eq ((eqv v).symm r).1) ((eqv v).symm s).1
    simpa [Matrix.conjTranspose_apply] using this
  let Wblock (v : ℝ) := hermEigUnitary (hBblock v)
  let bblock (v : ℝ) := (hBblock v).eigenvalues
  have hmem : ∀ i : Fin d, i ∈ fib (a i) := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  let W : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j =>
    if h : a i = a j then
      Wblock (a i) (eqv (a i) ⟨i, hmem i⟩)
        (eqv (a i) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.symm⟩⟩)
    else 0
  let b : Fin d → ℝ := fun i => bblock (a i) (eqv (a i) ⟨i, hmem i⟩)
  have hW_zero : ∀ i j : Fin d, a i ≠ a j → W i j = 0 := fun i j h => by
    simp [W, h]
  have hW_fib : ∀ (v : ℝ) (i j : Fin d) (hi : i ∈ fib v) (hj : j ∈ fib v),
      W i j = Wblock v (eqv v ⟨i, hi⟩) (eqv v ⟨j, hj⟩) := by
    intro v i j hi hj
    have hai : a i = v := (Finset.mem_filter.mp hi).2
    have haj : a j = v := (Finset.mem_filter.mp hj).2
    dsimp only [W, Matrix.of_apply]
    rw [dif_pos (hai.trans haj.symm)]
    cases hai
    rfl
  have hb_fib : ∀ (v : ℝ) (k : Fin d) (hk : k ∈ fib v),
      b k = bblock v (eqv v ⟨k, hk⟩) := by
    intro v k hk
    have hak : a k = v := (Finset.mem_filter.mp hk).2
    dsimp only [b]
    cases hak
    rfl
  have hW_l : Wᴴ * W = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : a i = a j
    · let v := a i
      have hi : i ∈ fib v := hmem i
      have hj : j ∈ fib v := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩
      have hsum : ∑ k : Fin d, Wᴴ i k * W k j =
          ∑ r : Fin (fib v).card, (Wblock v)ᴴ (eqv v ⟨i, hi⟩) r * Wblock v r (eqv v ⟨j, hj⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => a k = v)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬ a k = v), Wᴴ i k * W k j = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hne : a k ≠ a i := (Finset.mem_filter.mp hk).2
            simp [Matrix.conjTranspose_apply, hW_zero k i hne]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun k hk => eqv v ⟨k, hk⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ heq => congrArg Subtype.val ((eqv v).injective heq))
          (fun r _ => ⟨((eqv v).symm r).1, ((eqv v).symm r).2, by simp⟩)
          (fun k hk => ?_)
        simp only [Matrix.conjTranspose_apply]
        rw [hW_fib v k i hk hi, hW_fib v k j hk hj]
      rw [hsum, ← Matrix.mul_apply, hermEigUnitary_mul_self (hBblock v), Matrix.one_apply]
      have hiff : eqv v ⟨i, hi⟩ = eqv v ⟨j, hj⟩ ↔ i = j := by
        constructor
        · intro h; exact congrArg Subtype.val ((eqv v).injective h)
        · intro h; subst h; rfl
      by_cases h : i = j
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (mt hiff.mp h)]
    · have hne : i ≠ j := fun h => hij (congrArg a h)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : a k = a i
      · rw [hW_zero k j (hki.symm ▸ hij), mul_zero]
      · simp [Matrix.conjTranspose_apply, hW_zero k i hki]
  have hW_r : W * Wᴴ = 1 := by
    have hdet : W.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hW_l
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hinv : W⁻¹ = Wᴴ := by
      calc W⁻¹ = 1 * W⁻¹ := (Matrix.one_mul _).symm
        _ = (Wᴴ * W) * W⁻¹ := by rw [hW_l]
        _ = Wᴴ * (W * W⁻¹) := Matrix.mul_assoc _ _ _
        _ = Wᴴ * 1 := by rw [Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hdet)]
        _ = Wᴴ := Matrix.mul_one _
    rw [← hinv, Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hdet)]
  have hW_comm : W * Matrix.diagonal (fun k => (a k : ℂ)) =
      Matrix.diagonal (fun k => (a k : ℂ)) * W := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : a i = a j
    · rw [h, mul_comm]
    · rw [hW_zero i j h, zero_mul, mul_zero]
  have hB'_diag : W * Matrix.diagonal (fun k => (b k : ℂ)) * Wᴴ = B' := by
    ext i j
    by_cases hij : a i = a j
    · let v := a i
      have hi : i ∈ fib v := hmem i
      have hj : j ∈ fib v := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩
      have hspec := congrFun (congrFun (hermEig_spectral (hBblock v)) (eqv v ⟨i, hi⟩)) (eqv v ⟨j, hj⟩)
      simp only [Bblock, Matrix.of_apply, Equiv.symm_apply_apply] at hspec
      rw [hspec]
      simp only [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      have hrew_l : ∀ k : Fin d, (∑ x : Fin d, W i x * Matrix.diagonal (fun m => (b m : ℂ)) x k) = W i k * (b k : ℂ) := fun k => by
        rw [← Matrix.mul_apply, Matrix.mul_diagonal]
      have hrew_r : ∀ r : Fin (fib v).card,
          (∑ x : Fin (fib v).card, Wblock v (eqv v ⟨i, hi⟩) x * Matrix.diagonal (fun m => (bblock v m : ℂ)) x r) =
          Wblock v (eqv v ⟨i, hi⟩) r * (bblock v r : ℂ) := fun r => by
        rw [← Matrix.mul_apply, Matrix.mul_diagonal]
      simp_rw [hrew_l]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => a k = v)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬ a k = v),
          W i k * (b k : ℂ) * star (W j k) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hne : a i ≠ a k := Ne.symm (Finset.mem_filter.mp hk).2
          rw [hW_zero i k hne, zero_mul, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun k hk => eqv v ⟨k, hk⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq => congrArg Subtype.val ((eqv v).injective heq))
        (fun r _ => ⟨((eqv v).symm r).1, ((eqv v).symm r).2, by simp⟩)
        (fun k hk => ?_)
      have hr := hrew_r (eqv v ⟨k, hk⟩)
      dsimp only [Wblock, bblock] at hr ⊢
      rw [hr, hW_fib v i k hi hk, hW_fib v j k hj hk, hb_fib v k hk]
    · rw [hblock i j hij]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hrew_l : (∑ x : Fin d, W i x * Matrix.diagonal (fun m => (b m : ℂ)) x k) = W i k * (b k : ℂ) := by
        rw [← Matrix.mul_apply, Matrix.mul_diagonal]
      rw [hrew_l]
      by_cases hik : a i = a k
      · rw [hW_zero j k (fun h => hij (hik.trans h.symm)), star_zero, mul_zero]
      · rw [hW_zero i k hik, zero_mul, zero_mul]
  exact ⟨W, b, hW_l, hW_r, hW_comm, hB'_diag⟩

/-- Two commuting Hermitian matrices on `Fin d` admit a simultaneous unitary diagonalization. -/
theorem simultaneous_diag_hermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : A * B = B * A) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ ∧
      B = U * Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ := by
  let U₁ := hermEigUnitary hA
  have hU₁_l : U₁ᴴ * U₁ = 1 := hermEigUnitary_mul_self hA
  have hU₁_r : U₁ * U₁ᴴ = 1 := hermEigUnitary_self_mul hA
  let a : Fin d → ℝ := hA.eigenvalues
  let B' : Matrix (Fin d) (Fin d) ℂ := U₁ᴴ * B * U₁
  have hB'_herm : B'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hB.eq, ← Matrix.mul_assoc]
  have hB'_block : ∀ i j : Fin d, a i ≠ a j → B' i j = 0 := by
    intro i j hij
    have hA_eq : U₁ᴴ * A * U₁ = Matrix.diagonal (fun k => (a k : ℂ)) :=
      hermEigUnitary_diag hA
    have hDcomm : Matrix.diagonal (fun k => (a k : ℂ)) * B' =
        B' * Matrix.diagonal (fun k => (a k : ℂ)) := by
      calc Matrix.diagonal (fun k => (a k : ℂ)) * B'
          = (U₁ᴴ * A * U₁) * (U₁ᴴ * B * U₁) := by rw [hA_eq]
        _ = U₁ᴴ * A * (U₁ * U₁ᴴ) * B * U₁ := by simp only [Matrix.mul_assoc]
        _ = U₁ᴴ * (A * B) * U₁ := by rw [hU₁_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U₁ᴴ * (B * A) * U₁ := by rw [hcomm]
        _ = U₁ᴴ * B * (U₁ * U₁ᴴ) * A * U₁ := by rw [hU₁_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U₁ᴴ * B * U₁) * (U₁ᴴ * A * U₁) := by simp only [Matrix.mul_assoc]
        _ = B' * Matrix.diagonal (fun k => (a k : ℂ)) := by rw [hA_eq]
    have hent := congrFun (congrFun hDcomm i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
    have hsub : ((a i : ℂ) - (a j : ℂ)) * B' i j = 0 := by linear_combination hent
    have hne : (a i : ℂ) - (a j : ℂ) ≠ 0 := by
      rw [sub_ne_zero, ne_eq, Complex.ofReal_inj]; exact hij
    exact (mul_eq_zero.mp hsub).resolve_left hne
  obtain ⟨W, b, hW_l, hW_r, hW_comm, hB'_diag⟩ :=
    block_diag_unitary_of_comm_diag a hB'_herm hB'_block
  refine ⟨U₁ * W, a, b, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc Wᴴ * U₁ᴴ * (U₁ * W) = Wᴴ * (U₁ᴴ * U₁) * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU₁_l, Matrix.mul_one, hW_l]
  · rw [Matrix.conjTranspose_mul]
    calc U₁ * W * (Wᴴ * U₁ᴴ) = U₁ * (W * Wᴴ) * U₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW_r, Matrix.mul_one, hU₁_r]
  · rw [Matrix.conjTranspose_mul]
    calc A = U₁ * Matrix.diagonal (fun k => (a k : ℂ)) * U₁ᴴ := hermEig_spectral hA
      _ = U₁ * (Matrix.diagonal (fun k => (a k : ℂ)) * (W * Wᴴ)) * U₁ᴴ := by rw [hW_r, Matrix.mul_one]
      _ = U₁ * ((Matrix.diagonal (fun k => (a k : ℂ)) * W) * Wᴴ) * U₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = U₁ * ((W * Matrix.diagonal (fun k => (a k : ℂ))) * Wᴴ) * U₁ᴴ := by rw [← hW_comm]
      _ = U₁ * W * Matrix.diagonal (fun k => (a k : ℂ)) * (Wᴴ * U₁ᴴ) := by simp only [Matrix.mul_assoc]
  · rw [Matrix.conjTranspose_mul]
    calc B = (U₁ * U₁ᴴ) * B * (U₁ * U₁ᴴ) := by rw [hU₁_r, Matrix.one_mul, Matrix.mul_one]
      _ = U₁ * B' * U₁ᴴ := by simp only [B', Matrix.mul_assoc]
      _ = U₁ * (W * Matrix.diagonal (fun k => (b k : ℂ)) * Wᴴ) * U₁ᴴ := by rw [hB'_diag]
      _ = U₁ * W * Matrix.diagonal (fun k => (b k : ℂ)) * (Wᴴ * U₁ᴴ) := by simp only [Matrix.mul_assoc]

/-! ### 2. Binary Bernoulli KL Divergence and Same-Basis Relative Entropy -/

/-- Binary Bernoulli KL divergence `D(Bern(p) ‖ Bern(q))` in nats, for `p ∈ [0, 1]`, `q ∈ (0, 1)`. -/
def bernKl (p q : ℝ) : ℝ :=
  (if 0 < p then p * Real.log (p / q) else 0) +
  (if 0 < 1 - p then (1 - p) * Real.log ((1 - p) / (1 - q)) else 0)

lemma bernKl_pos {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hne : p ≠ q) :
    0 < bernKl p q := by
  unfold bernKl
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hkl1 := scalar_klein_nonneg (a := p) (b := q) hp0 hq0
  have hkl2 := scalar_klein_nonneg (a := 1 - p) (b := 1 - q) (sub_nonneg.mpr hp1) h1q
  have hsum_nn : 0 ≤ (if 0 < p then p * Real.log (p / q) else 0) +
      (if 0 < 1 - p then (1 - p) * Real.log ((1 - p) / (1 - q)) else 0) := by
    have h1 : (if 0 < p then p * Real.log (p / q) else 0) =
        (if 0 < p then p * (Real.log p - Real.log q) else 0) := by
      split_ifs with h
      · rw [Real.log_div h.ne' hq0.ne']
      · rfl
    have h2 : (if 0 < 1 - p then (1 - p) * Real.log ((1 - p) / (1 - q)) else 0) =
        (if 0 < 1 - p then (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) else 0) := by
      split_ifs with h
      · rw [Real.log_div h.ne' h1q.ne']
      · rfl
    rw [h1, h2]; linarith
  by_contra hle
  have heq0 : (if 0 < p then p * Real.log (p / q) else 0) +
      (if 0 < 1 - p then (1 - p) * Real.log ((1 - p) / (1 - q)) else 0) = 0 :=
    le_antisymm (not_lt.mp hle) hsum_nn
  by_cases hp : 0 < p
  · have hlog1 : Real.log (q / p) < q / p - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hq0 hp) (by rw [ne_eq, div_eq_one_iff_eq hp.ne']; exact hne.symm)
    have hterm1 : p - q < p * Real.log (p / q) := by
      have hneg : Real.log (p / q) = -Real.log (q / p) := by
        rw [Real.log_div hp.ne' hq0.ne', Real.log_div hq0.ne' hp.ne']; ring
      rw [hneg]
      have hmul := mul_lt_mul_of_pos_left hlog1 hp
      rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at hmul
      linarith
    have hterm2 : (1 - p) - (1 - q) ≤
        if 0 < 1 - p then (1 - p) * Real.log ((1 - p) / (1 - q)) else 0 := by
      split_ifs with h1p
      · rw [Real.log_div h1p.ne' h1q.ne']
        simpa [h1p] using hkl2
      · have : 1 - p = 0 := le_antisymm (not_lt.mp h1p) (sub_nonneg.mpr hp1)
        linarith
    simp only [hp, ↓reduceIte] at heq0
    linarith
  · have hp0' : p = 0 := le_antisymm (not_lt.mp hp) hp0
    subst hp0'
    simp only [lt_irrefl, ↓reduceIte, zero_add, sub_zero, zero_lt_one, one_mul] at heq0
    have hpos : 0 < Real.log (1 / (1 - q)) := Real.log_pos (by rw [one_lt_div h1q]; linarith)
    linarith

lemma umegakiD_same_basis {d : ℕ} (ρ σ : DensityMatrix d)
    {U : Matrix (Fin d) (Fin d) ℂ} {P Q : Fin d → ℝ}
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ j, 0 ≤ Q j)
    (hU_l : Uᴴ * U = 1) (hU_r : U * Uᴴ = 1)
    (hρ : ρ.mat = U * Matrix.diagonal (fun i => (P i : ℂ)) * Uᴴ)
    (hσ : σ.mat = U * Matrix.diagonal (fun j => (Q j : ℂ)) * Uᴴ) :
    umegakiD ρ σ = klDivENN P Q := by
  rw [umegakiD_eq_of_spectral ρ σ hP hQ hU_l hU_r hU_l hU_r hρ hσ]
  unfold klDivENN SpectralSuppSub umegakiDoubleSum
  have hiff : (∀ i j : Fin d, 0 < P i → 0 < ‖(Uᴴ * U) i j‖ ^ 2 → 0 < Q j) ↔
      ¬ ∃ i : Fin d, 0 < P i ∧ Q i ≤ 0 := by
    rw [hU_l]
    constructor
    · rintro h ⟨i, hPi, hQi⟩
      have h1 : 0 < ‖(1 : Matrix (Fin d) (Fin d) ℂ) i i‖ ^ 2 := by simp
      exact absurd (h i i hPi h1) (not_lt.mpr hQi)
    · intro h i j hPi hW
      by_cases hij : i = j
      · subst hij
        by_contra hle
        exact h ⟨i, hPi, not_lt.mp hle⟩
      · simp [Matrix.one_apply_ne hij] at hW
  by_cases hcond : ∃ i : Fin d, 0 < P i ∧ Q i ≤ 0
  · rw [if_pos hcond, if_neg (fun hs => hiff.mp hs hcond)]
  · rw [if_neg hcond, if_pos (hiff.mpr hcond)]
    congr 1
    rw [hU_l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, norm_one, one_pow, one_mul]
      split_ifs with hPi
      · have hQi : 0 < Q i := lt_of_not_ge fun hle => hcond ⟨i, hPi, hle⟩
        rw [Real.log_div hPi.ne' hQi.ne']
      · rfl
    · intro j _ hji
      simp [Matrix.one_apply_ne hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Binary mixture of two orthonormal pure states `|φ₀⟩⟨φ₀|` and `|φ₁⟩⟨φ₁|` with weight `p`. -/
def binaryPureMix {d : ℕ} (φ₀ φ₁ : Fin d → ℂ)
    (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : DensityMatrix d :=
  mixDensity p hp0 hp1 (pureState φ₀ hφ₀) (pureState φ₁ hφ₁)

lemma binaryPureMix_comm {d : ℕ} (φ₀ φ₁ : Fin d → ℂ)
    (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1)
    (horth : ∑ i, star (φ₀ i) * φ₁ i = 0)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0 hp1).mat * (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0 hq1).mat =
    (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0 hq1).mat * (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0 hp1).mat := by
  have hP0P1 : (pureState φ₀ hφ₀).mat * (pureState φ₁ hφ₁).mat = 0 := by
    ext i j
    simp only [pureState, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    calc ∑ k : Fin d, φ₀ i * star (φ₀ k) * (φ₁ k * star (φ₁ j))
        = φ₀ i * (∑ k : Fin d, star (φ₀ k) * φ₁ k) * star (φ₁ j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [horth, mul_zero, zero_mul]
  have hP1P0 : (pureState φ₁ hφ₁).mat * (pureState φ₀ hφ₀).mat = 0 := by
    have h := congrArg Matrix.conjTranspose hP0P1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
      (pureState φ₀ hφ₀).posSemidef.isHermitian.eq,
      (pureState φ₁ hφ₁).posSemidef.isHermitian.eq] at h
    exact h
  dsimp only [binaryPureMix, mixDensity]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hP0P1, hP1P0, smul_zero, add_zero, zero_add, pureState_mul_self]
  rw [smul_smul, smul_smul, smul_smul, smul_smul, mul_comm ((p : ℂ)) (q : ℂ),
    mul_comm (((1 - p : ℝ) : ℂ)) (((1 - q : ℝ) : ℂ))]

/-- `D(ρ_p ‖ ρ_q) = D(Bern(p) ‖ Bern(q))` for binary mixtures of two orthonormal pure states. -/
lemma umegakiD_binaryPureMix {d : ℕ} (φ₀ φ₁ : Fin d → ℂ)
    (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1)
    (horth : ∑ i, star (φ₀ i) * φ₁ i = 0)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    umegakiD (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0 hp1)
      (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le) =
      ENNReal.ofReal (bernKl p q) := by
  let ρ := binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0 hp1
  let σ := binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le
  let K : Matrix (Fin d) (Fin 2) ℂ := Matrix.of fun i b => if b = 0 then φ₀ i else φ₁ i
  have hK_iso : Kᴴ * K = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply, Matrix.one_apply]
    fin_cases r <;> fin_cases s
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      have : ∑ x : Fin d, star (φ₀ x) * φ₀ x = ∑ x : Fin d, ((‖φ₀ x‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun x _ => star_mul_eq_norm_sq (φ₀ x)
      rw [this, ← Complex.ofReal_sum, hφ₀, Complex.ofReal_one]
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
      exact horth
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, one_ne_zero, ↓reduceIte]
      have hconj := congrArg star horth
      simp only [star_sum, star_mul', star_star, star_zero] at hconj
      simpa [mul_comm] using hconj
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      have : ∑ x : Fin d, star (φ₁ x) * φ₁ x = ∑ x : Fin d, ((‖φ₁ x‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun x _ => star_mul_eq_norm_sq (φ₁ x)
      rw [this, ← Complex.ofReal_sum, hφ₁, Complex.ofReal_one]
  let Φ : QuantumChannel 2 d :=
    { numKraus := 1
      kraus := fun _ => K
      tracePreserving := by simp [hK_iso] }
  let Pperp := 1 - K * Kᴴ
  have hPperp_herm : Pperp.IsHermitian := by
    dsimp only [Pperp]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPperp_sq : Pperpᴴ * Pperp = Pperp := by
    rw [hPperp_herm.eq]
    dsimp only [Pperp]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    have h4 : (K * Kᴴ) * (K * Kᴴ) = K * Kᴴ := by
      calc (K * Kᴴ) * (K * Kᴴ) = K * (Kᴴ * K) * Kᴴ := by simp only [Matrix.mul_assoc]
        _ = K * Kᴴ := by rw [hK_iso, Matrix.mul_one]
    rw [h4]; abel
  let rowP (i : Fin d) : Matrix (Fin 2) (Fin d) ℂ :=
    Matrix.of fun r c => if r = 0 then Pperp i c else 0
  let Ψ : QuantumChannel d 2 :=
    { numKraus := d + 1
      kraus := Fin.cases Kᴴ rowP
      tracePreserving := by
        change ∑ idx : Fin (d + 1), (Fin.cases Kᴴ rowP idx)ᴴ * Fin.cases Kᴴ rowP idx = 1
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, Matrix.conjTranspose_conjTranspose]
        have htail : ∑ i : Fin d, (rowP i)ᴴ * rowP i = Pperp := by
          ext r c
          rw [Matrix.sum_apply, ← hPperp_sq, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          simp [rowP, Matrix.conjTranspose_apply, hPperp_herm.eq]
        rw [htail]
        dsimp only [Pperp]; abel }
  let dP : DensityMatrix 2 :=
    { mat := diagProbMat ![p, 1 - p]
      posSemidef := Matrix.PosSemidef.diagonal fun i => by
        fin_cases i
        · exact Complex.zero_le_real.mpr hp0
        · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hp1)
      trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
  let dQ : DensityMatrix 2 :=
    { mat := diagProbMat ![q, 1 - q]
      posSemidef := Matrix.PosSemidef.diagonal fun i => by
        fin_cases i
        · exact Complex.zero_le_real.mpr hq0.le
        · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hq1.le)
      trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
  have hΦ_eq : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1),
      Φ.applyMat (diagProbMat ![x, 1 - x]) = (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ x hx0 hx1).mat := by
    intro x hx0 hx1
    ext i j
    simp only [Φ, QuantumChannel.applyMat, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_two,
      diagProbMat, Matrix.diagonal_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      binaryPureMix, mixDensity, pureState, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp [Fin.isValue]; ring
  have hΨ_eq : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ), Ψ.applyMat (Φ.applyMat X) = X := by
    intro X
    have hΦX : Φ.applyMat X = K * X * Kᴴ := by simp [Φ, QuantumChannel.applyMat]
    rw [hΦX]
    unfold QuantumChannel.applyMat Ψ
    dsimp only
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Matrix.conjTranspose_conjTranspose]
    have h1 : Kᴴ * (K * X * Kᴴ) * K = X := by
      calc Kᴴ * (K * X * Kᴴ) * K = (Kᴴ * K) * X * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hK_iso, Matrix.one_mul, Matrix.mul_one]
    have hPK : Pperp * K = 0 := by
      dsimp only [Pperp]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hK_iso, Matrix.mul_one, sub_self]
    have h2 : ∑ i : Fin d, rowP i * (K * X * Kᴴ) * (rowP i)ᴴ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hleft : rowP i * K = 0 := by
        ext r s
        simp only [rowP, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
        by_cases hr : r = 0
        · subst hr
          have := congrFun (congrFun hPK i) s
          simpa [Matrix.mul_apply] using this
        · simp [hr]
      calc rowP i * (K * X * Kᴴ) * (rowP i)ᴴ
          = ((rowP i * K) * X) * Kᴴ * (rowP i)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hleft, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, h2, add_zero]
  have hρ_eq : applyDensity Φ dP = ρ := densityMatrix_ext (hΦ_eq p hp0 hp1)
  have hσ_eq : applyDensity Φ dQ = σ := densityMatrix_ext (hΦ_eq q hq0.le hq1.le)
  have hdP_eq : applyDensity Ψ ρ = dP := densityMatrix_ext (by rw [← hρ_eq]; exact hΨ_eq dP.mat)
  have hdQ_eq : applyDensity Ψ σ = dQ := densityMatrix_ext (by rw [← hσ_eq]; exact hΨ_eq dQ.mat)
  have heq : umegakiD ρ σ = umegakiD dP dQ := le_antisymm
    (by rw [← hρ_eq, ← hσ_eq]; exact umegakiD_dpi Φ dP dQ)
    (by rw [← hdP_eq, ← hdQ_eq]; exact umegakiD_dpi Ψ ρ σ)
  rw [heq, umegakiD_diag_eq_kl ![p, 1 - p] ![q, 1 - q] dP dQ rfl rfl]
  unfold klDivENN bernKl
  have hno : ¬ ∃ b : Fin 2, 0 < ![p, 1 - p] b ∧ ![q, 1 - q] b ≤ 0 := by
    rintro ⟨b, _, hle⟩
    fin_cases b <;> simp at hle <;> linarith
  rw [if_neg hno, Fin.sum_univ_two]
  rfl

/-! ### 3. Lower-Semicontinuity Perturbation at Binary Endpoints `p ∈ {0, 1}` -/

/-- For a binary mixture `S(p) = p A + (1-p) B` and fixed `q ∈ (0, 1)`, `p₀ ∈ {0, 1}`,
the divergence ratio at `p₀` is approached from below by interior points `p ∈ (0, 1) \ {q}`. -/
lemma binaryMix_ratio_perturb_interior {d : ℕ} (A B : DensityMatrix d)
    {p₀ q : ℝ} (hp₀ : p₀ = 0 ∨ p₀ = 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1), p ≠ q ∧
        (umegakiD (mixDensity p₀ (by rcases hp₀ with rfl | rfl <;> norm_num)
            (by rcases hp₀ with rfl | rfl <;> norm_num) A B)
          (mixDensity q hq0.le hq1.le A B)).toReal / bernKl p₀ q - ε ≤
        (umegakiD (mixDensity p hp0.le hp1.le A B)
          (mixDensity q hq0.le hq1.le A B)).toReal / bernKl p q := by
  intro ε hε
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0
    have htr := A.trace_one
    simp [Matrix.trace] at htr
  have hp₀0 : 0 ≤ p₀ := by rcases hp₀ with rfl | rfl <;> norm_num
  have hp₀1 : p₀ ≤ 1 := by rcases hp₀ with rfl | rfl <;> norm_num
  have hp₀_ne_q : p₀ ≠ q := by rcases hp₀ with rfl | rfl <;> linarith
  let ρ₀ := mixDensity p₀ hp₀0 hp₀1 A B
  let σ := mixDensity q hq0.le hq1.le A B
  have hker_all : ∀ (p : ℝ) (hp0' : 0 ≤ p) (hp1' : p ≤ 1),
      KernelSub (mixDensity p hp0' hp1' A B).mat σ.mat := by
    intro p hp0' hp1' v hv
    have hvσ : star v ⬝ᵥ σ.mat.mulVec v = 0 := by rw [hv, dotProduct_zero]
    have hA_nn : 0 ≤ star v ⬝ᵥ A.mat.mulVec v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp A.posSemidef).2 v
    have hB_nn : 0 ≤ star v ⬝ᵥ B.mat.mulVec v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp B.posSemidef).2 v
    have hlin : star v ⬝ᵥ σ.mat.mulVec v =
        (q : ℂ) * (star v ⬝ᵥ A.mat.mulVec v) + ((1 - q : ℝ) : ℂ) * (star v ⬝ᵥ B.mat.mulVec v) := by
      simp [σ, mixDensity, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [hlin] at hvσ
    have hre := congrArg Complex.re hvσ
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at hre
    have hAre : 0 ≤ (star v ⬝ᵥ A.mat.mulVec v).re := (Complex.nonneg_iff.mp hA_nn).1
    have hBre : 0 ≤ (star v ⬝ᵥ B.mat.mulVec v).re := (Complex.nonneg_iff.mp hB_nn).1
    have hA0 : star v ⬝ᵥ A.mat.mulVec v = 0 :=
      Complex.ext (by rw [Complex.zero_re]; nlinarith [sub_pos.mpr hq1]) (Complex.nonneg_iff.mp hA_nn).2.symm
    have hB0 : star v ⬝ᵥ B.mat.mulVec v = 0 :=
      Complex.ext (by rw [Complex.zero_re]; nlinarith [sub_pos.mpr hq1]) (Complex.nonneg_iff.mp hB_nn).2.symm
    have hAv := posSemidef_mulVec_eq_zero_of_quad_eq_zero A.posSemidef hA0
    have hBv := posSemidef_mulVec_eq_zero_of_quad_eq_zero B.posSemidef hB0
    simp [mixDensity, Matrix.add_mulVec, Matrix.smul_mulVec, hAv, hBv]
  let hρ₀H := ρ₀.posSemidef.isHermitian
  let hσH := σ.posSemidef.isHermitian
  let U₀ := hermEigUnitary hρ₀H
  let V := hermEigUnitary hσH
  let a₀ := hρ₀H.eigenvalues
  let b := hσH.eigenvalues
  let P := pinchingChannel U₀ (hermEigUnitary_mul_self hρ₀H) (hermEigUnitary_self_mul hρ₀H)
  let Smat (p : ℝ) : Matrix (Fin d) (Fin d) ℂ := (p : ℂ) • A.mat + ((1 - p : ℝ) : ℂ) • B.mat
  let d_diag (p : ℝ) (k : Fin d) : ℝ := ((U₀ᴴ * Smat p * U₀) k k).re
  let e_diag (p : ℝ) (j : Fin d) : ℝ := ((Vᴴ * Smat p * V) j j).re
  let lb (p : ℝ) : ℝ :=
    (∑ k : Fin d, if 0 < d_diag p k then d_diag p k * Real.log (d_diag p k) else 0) -
    (∑ j : Fin d, if 0 < b j then e_diag p j * Real.log (b j) else 0)
  have hlb_le : ∀ (p : ℝ) (hp0' : 0 ≤ p) (hp1' : p ≤ 1),
      lb p ≤ (umegakiD (mixDensity p hp0' hp1' A B) σ).toReal := by
    intro p hp0' hp1'
    let ρp := mixDensity p hp0' hp1' A B
    have hker := hker_all p hp0' hp1'
    have hρpH := ρp.posSemidef.isHermitian
    let Up := hermEigUnitary hρpH
    let ap := hρpH.eigenvalues
    have hap : ∀ i, 0 ≤ ap i := fun i => ρp.posSemidef.eigenvalues_nonneg i
    have hb : ∀ j, 0 ≤ b j := fun j => σ.posSemidef.eigenvalues_nonneg j
    have hsub : SpectralSuppSub Up V ap b :=
      (spectralSuppSub_iff_kernelSub hap hb
        (hermEigUnitary_mul_self hρpH) (hermEigUnitary_self_mul hρpH)
        (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
        (hermEig_spectral hρpH) (hermEig_spectral hσH)).mpr hker
    have hD_eq : (umegakiD ρp σ).toReal = umegakiDoubleSum Up V ap b := by
      unfold umegakiD
      rw [if_pos hker, ENNReal.toReal_ofReal (umegakiDoubleSum_nonneg ρp σ hap hb
        (hermEigUnitary_mul_self hρpH) (hermEigUnitary_self_mul hρpH)
        (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
        (hermEig_spectral hρpH) (hermEig_spectral hσH) hsub)]
    have hsplit : umegakiDoubleSum Up V ap b =
        (∑ i : Fin d, if 0 < ap i then ap i * Real.log (ap i) else 0) -
        (∑ j : Fin d, if 0 < b j then e_diag p j * Real.log (b j) else 0) := by
      unfold umegakiDoubleSum
      have h1 : ∀ i : Fin d,
          ∑ j : Fin d, ‖(Upᴴ * V) i j‖ ^ 2 * (if 0 < ap i then ap i * (Real.log (ap i) - Real.log (b j)) else 0) =
          (if 0 < ap i then ap i * Real.log (ap i) else 0) -
          ∑ j : Fin d, ‖(Upᴴ * V) i j‖ ^ 2 * (if 0 < ap i then ap i * Real.log (b j) else 0) := fun i => by
        by_cases hai : 0 < ap i
        · simp only [hai, ↓reduceIte, mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
            unitary_overlap_row_sum (hermEigUnitary_mul_self hρpH) (hermEigUnitary_self_mul hσH) i,
            one_mul]
        · simp [hai]
      simp_rw [h1, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have he_eq : e_diag p j = ∑ i : Fin d, ‖(Upᴴ * V) i j‖ ^ 2 * ap i := by
        have hmat : Smat p = ρp.mat := rfl
        dsimp only [e_diag]
        rw [hmat, hermEig_spectral hρpH]
        have hconj : Vᴴ * (Up * Matrix.diagonal (fun i => (ap i : ℂ)) * Upᴴ) * V =
            (Upᴴ * V)ᴴ * Matrix.diagonal (fun i => (ap i : ℂ)) * (Upᴴ * V) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
        rw [hconj, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
        have : (starRingEnd ℂ) ((Upᴴ * V) i j) * (ap i : ℂ) * (Upᴴ * V) i j =
            ((‖(Upᴴ * V) i j‖ ^ 2 * ap i : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← Complex.star_def, ← star_mul_eq_norm_sq]; ring
        rw [this, Complex.ofReal_re]
      by_cases hbj : 0 < b j
      · simp only [hbj, ↓reduceIte, he_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hai : 0 < ap i
        · simp [hai]; ring
        · have ha0 : ap i = 0 := le_antisymm (not_lt.mp hai) (hap i)
          simp [hai, ha0]
      · simp only [hbj, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hai : 0 < ap i
        · by_cases hW : 0 < ‖(Upᴴ * V) i j‖ ^ 2
          · exact absurd (hsub i j hai hW) hbj
          · have hW0 : ‖(Upᴴ * V) i j‖ ^ 2 = 0 := le_antisymm (not_lt.mp hW) (sq_nonneg _)
            simp [hW0]
        · simp [hai]
    let τ_unif := maxMixedState d hd_pos
    have hdpi := umegakiD_dpi P ρp τ_unif
    have hPτ : applyDensity P τ_unif = τ_unif := by
      refine densityMatrix_ext ?_
      change P.applyMat τ_unif.mat = τ_unif.mat
      rw [pinchingChannel_applyMat]
      have hτ : τ_unif.mat = ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext r c; simp [τ_unif, maxMixedState, Matrix.one_apply, div_eq_mul_inv]
      rw [hτ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hermEigUnitary_mul_self hρ₀H]
      have hd1 : Matrix.diagonal (fun k : Fin d => (((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) k k) =
          ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext r c; by_cases hrc : r = c <;> simp [hrc]
      rw [hd1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hermEigUnitary_self_mul hρ₀H]
    have hτ_sp : ∀ (W : Matrix (Fin d) (Fin d) ℂ), Wᴴ * W = 1 → W * Wᴴ = 1 →
        τ_unif.mat = W * Matrix.diagonal (fun _ : Fin d => ((1 / (d : ℝ) : ℝ) : ℂ)) * Wᴴ := by
      intro W _ hWr
      have hτ : τ_unif.mat = ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext r c; simp [τ_unif, maxMixedState, Matrix.one_apply, div_eq_mul_inv]
      have hd1 : Matrix.diagonal (fun _ : Fin d => ((1 / (d : ℝ) : ℝ) : ℂ)) =
          ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext r c; by_cases hrc : r = c <;> simp [hrc]
      rw [hd1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hWr, hτ]
    have hdp_nn : ∀ k : Fin d, 0 ≤ d_diag p k := fun k => by
      have h := posSemidef_diag_entry (posSemidef_conj ρp.posSemidef U₀) k
      exact h.1
    have hPρ_sp : (applyDensity P ρp).mat =
        U₀ * Matrix.diagonal (fun k => (d_diag p k : ℂ)) * U₀ᴴ := by
      change P.applyMat ρp.mat = _
      rw [pinchingChannel_applyMat]
      congr 2; ext r c
      by_cases hrc : r = c
      · subst hrc
        simp only [Matrix.diagonal_apply_eq, d_diag]
        have h := posSemidef_diag_entry (posSemidef_conj ρp.posSemidef U₀) r
        exact Complex.ext rfl (by simp [h.2])
      · simp [Matrix.diagonal_apply_ne _ hrc]
    have h1d_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    have hD_rhs : umegakiD ρp τ_unif = klDivENN ap (fun _ => 1 / (d : ℝ)) :=
      umegakiD_same_basis ρp τ_unif hap (fun _ => h1d_pos.le)
        (hermEigUnitary_mul_self hρpH) (hermEigUnitary_self_mul hρpH)
        (hermEig_spectral hρpH) (hτ_sp Up (hermEigUnitary_mul_self hρpH) (hermEigUnitary_self_mul hρpH))
    have hD_lhs : umegakiD (applyDensity P ρp) τ_unif = klDivENN (d_diag p) (fun _ => 1 / (d : ℝ)) :=
      umegakiD_same_basis (applyDensity P ρp) τ_unif hdp_nn (fun _ => h1d_pos.le)
        (hermEigUnitary_mul_self hρ₀H) (hermEigUnitary_self_mul hρ₀H)
        hPρ_sp (hτ_sp U₀ (hermEigUnitary_mul_self hρ₀H) (hermEigUnitary_self_mul hρ₀H))
    rw [hPτ, hD_lhs, hD_rhs] at hdpi
    have hno1 : ¬ ∃ k : Fin d, 0 < d_diag p k ∧ 1 / (d : ℝ) ≤ 0 := by
      rintro ⟨_, _, h⟩; exact not_le.mpr h1d_pos h
    have hno2 : ¬ ∃ k : Fin d, 0 < ap k ∧ 1 / (d : ℝ) ≤ 0 := by
      rintro ⟨_, _, h⟩; exact not_le.mpr h1d_pos h
    unfold klDivENN at hdpi
    rw [if_neg hno1, if_neg hno2] at hdpi
    have htr_a : ∑ i : Fin d, ap i = 1 := by
      have ht := ρp.trace_one
      rw [hermEig_spectral hρpH, Matrix.trace_mul_cycle, hermEigUnitary_mul_self,
        Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum] at ht
      exact Complex.ofReal_injective ht
    have htr_d : ∑ k : Fin d, d_diag p k = 1 := by
      have ht : (U₀ᴴ * ρp.mat * U₀).trace = 1 := by
        rw [Matrix.trace_mul_cycle, hermEigUnitary_self_mul, Matrix.one_mul, ρp.trace_one]
      have hre := congrArg Complex.re ht
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum, d_diag, Smat, ρp, mixDensity] using hre
    have hnn_rhs : 0 ≤ ∑ i : Fin d, if 0 < ap i then ap i * Real.log (ap i / (1 / (d : ℝ))) else 0 := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        scalar_klein_nonneg (a := ap i) (b := 1 / (d : ℝ)) (hap i) h1d_pos
      have htr2 : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by simp [Finset.sum_const, hd_pos.ne']
      have heq_l : ∀ i : Fin d,
          (if 0 < ap i then ap i * (Real.log (ap i) - Real.log (1 / (d : ℝ))) else 0) =
          (if 0 < ap i then ap i * Real.log (ap i / (1 / (d : ℝ))) else 0) := fun i => by
        split_ifs with h
        · rw [Real.log_div h.ne' h1d_pos.ne']
        · rfl
      simp_rw [heq_l] at hsum
      rw [Finset.sum_sub_distrib, htr_a, htr2, sub_self] at hsum
      exact hsum
    have hkl_le : (∑ k : Fin d, if 0 < d_diag p k then d_diag p k * Real.log (d_diag p k / (1 / (d : ℝ))) else 0) ≤
        (∑ i : Fin d, if 0 < ap i then ap i * Real.log (ap i / (1 / (d : ℝ))) else 0) :=
      (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hdpi
    have hcancel_d : (∑ k : Fin d, if 0 < d_diag p k then d_diag p k * Real.log (d_diag p k / (1 / (d : ℝ))) else 0) =
        (∑ k : Fin d, if 0 < d_diag p k then d_diag p k * Real.log (d_diag p k) else 0) - Real.log (1 / (d : ℝ)) := by
      have hrew : ∀ k : Fin d,
          (if 0 < d_diag p k then d_diag p k * Real.log (d_diag p k / (1 / (d : ℝ))) else 0) =
          (if 0 < d_diag p k then d_diag p k * Real.log (d_diag p k) else 0) - d_diag p k * Real.log (1 / (d : ℝ)) := fun k => by
        by_cases hk : 0 < d_diag p k
        · simp only [hk, ↓reduceIte, Real.log_div hk.ne' h1d_pos.ne']; ring
        · have hk0 : d_diag p k = 0 := le_antisymm (not_lt.mp hk) (hdp_nn k)
          simp [hk, hk0]
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, htr_d, one_mul]
    have hcancel_a : (∑ i : Fin d, if 0 < ap i then ap i * Real.log (ap i / (1 / (d : ℝ))) else 0) =
        (∑ i : Fin d, if 0 < ap i then ap i * Real.log (ap i) else 0) - Real.log (1 / (d : ℝ)) := by
      have hrew : ∀ i : Fin d,
          (if 0 < ap i then ap i * Real.log (ap i / (1 / (d : ℝ))) else 0) =
          (if 0 < ap i then ap i * Real.log (ap i) else 0) - ap i * Real.log (1 / (d : ℝ)) := fun i => by
        by_cases hi : 0 < ap i
        · simp only [hi, ↓reduceIte, Real.log_div hi.ne' h1d_pos.ne']; ring
        · have hi0 : ap i = 0 := le_antisymm (not_lt.mp hi) (hap i)
          simp [hi, hi0]
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, htr_a, one_mul]
    rw [hcancel_d, hcancel_a] at hkl_le
    rw [hD_eq, hsplit]
    dsimp only [lb]
    linarith
  have hlb_eq : lb p₀ = (umegakiD ρ₀ σ).toReal := by
    have hker₀ := hker_all p₀ hp₀0 hp₀1
    have ha₀ : ∀ i, 0 ≤ a₀ i := fun i => ρ₀.posSemidef.eigenvalues_nonneg i
    have hb : ∀ j, 0 ≤ b j := fun j => σ.posSemidef.eigenvalues_nonneg j
    have hsub₀ : SpectralSuppSub U₀ V a₀ b :=
      (spectralSuppSub_iff_kernelSub ha₀ hb
        (hermEigUnitary_mul_self hρ₀H) (hermEigUnitary_self_mul hρ₀H)
        (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
        (hermEig_spectral hρ₀H) (hermEig_spectral hσH)).mpr hker₀
    have hD_eq : (umegakiD ρ₀ σ).toReal = umegakiDoubleSum U₀ V a₀ b := by
      unfold umegakiD
      rw [if_pos hker₀, ENNReal.toReal_ofReal (umegakiDoubleSum_nonneg ρ₀ σ ha₀ hb
        (hermEigUnitary_mul_self hρ₀H) (hermEigUnitary_self_mul hρ₀H)
        (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
        (hermEig_spectral hρ₀H) (hermEig_spectral hσH) hsub₀)]
    have hd_eq : ∀ k : Fin d, d_diag p₀ k = a₀ k := fun k => by
      dsimp only [d_diag]
      have hmat : ρ₀.mat = Smat p₀ := rfl
      rw [← hmat, hermEigUnitary_diag hρ₀H, Matrix.diagonal_apply_eq, Complex.ofReal_re]
    rw [hD_eq]
    dsimp only [lb]
    simp_rw [hd_eq]
    unfold umegakiDoubleSum
    have h1 : ∀ i : Fin d,
        ∑ j : Fin d, ‖(U₀ᴴ * V) i j‖ ^ 2 * (if 0 < a₀ i then a₀ i * (Real.log (a₀ i) - Real.log (b j)) else 0) =
        (if 0 < a₀ i then a₀ i * Real.log (a₀ i) else 0) -
        ∑ j : Fin d, ‖(U₀ᴴ * V) i j‖ ^ 2 * (if 0 < a₀ i then a₀ i * Real.log (b j) else 0) := fun i => by
      by_cases hai : 0 < a₀ i
      · simp only [hai, ↓reduceIte, mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
          unitary_overlap_row_sum (hermEigUnitary_mul_self hρ₀H) (hermEigUnitary_self_mul hσH) i,
          one_mul]
      · simp [hai]
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he_eq : e_diag p₀ j = ∑ i : Fin d, ‖(U₀ᴴ * V) i j‖ ^ 2 * a₀ i := by
      dsimp only [e_diag]
      have hmat : ρ₀.mat = Smat p₀ := rfl
      rw [← hmat, hermEig_spectral hρ₀H]
      have hconj : Vᴴ * (U₀ * Matrix.diagonal (fun i => (a₀ i : ℂ)) * U₀ᴴ) * V =
          (U₀ᴴ * V)ᴴ * Matrix.diagonal (fun i => (a₀ i : ℂ)) * (U₀ᴴ * V) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hconj, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
      have : (starRingEnd ℂ) ((U₀ᴴ * V) i j) * (a₀ i : ℂ) * (U₀ᴴ * V) i j =
          ((‖(U₀ᴴ * V) i j‖ ^ 2 * a₀ i : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← Complex.star_def, ← star_mul_eq_norm_sq]; ring
      rw [this, Complex.ofReal_re]
    by_cases hbj : 0 < b j
    · simp only [hbj, ↓reduceIte, he_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hai : 0 < a₀ i
      · simp [hai]; ring
      · have ha0 : a₀ i = 0 := le_antisymm (not_lt.mp hai) (ha₀ i)
        simp [hai, ha0]
    · simp only [hbj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hai : 0 < a₀ i
      · by_cases hW : 0 < ‖(U₀ᴴ * V) i j‖ ^ 2
        · exact absurd (hsub₀ i j hai hW) hbj
        · have hW0 : ‖(U₀ᴴ * V) i j‖ ^ 2 = 0 := le_antisymm (not_lt.mp hW) (sq_nonneg _)
          simp [hW0]
      · simp [hai]
  -- Affine continuity of `d_diag` and `e_diag` along `pt t = (1 - t) * p₀ + t * q`.
  let pt : ℝ → ℝ := fun t => (1 - t) * p₀ + t * q
  have hpt_cont : Continuous pt :=
    ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  have hpt0 : pt 0 = p₀ := by simp [pt]
  have hd_aff : ∀ k : Fin d, ∃ c₁ c₂ : ℝ, ∀ t, d_diag (pt t) k = pt t * c₁ + (1 - pt t) * c₂ := fun k => by
    refine ⟨((U₀ᴴ * A.mat * U₀) k k).re, ((U₀ᴴ * B.mat * U₀) k k).re, fun t => ?_⟩
    dsimp only [d_diag, Smat]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have he_aff : ∀ j : Fin d, ∃ c₁ c₂ : ℝ, ∀ t, e_diag (pt t) j = pt t * c₁ + (1 - pt t) * c₂ := fun j => by
    refine ⟨((Vᴴ * A.mat * V) j j).re, ((Vᴴ * B.mat * V) j j).re, fun t => ?_⟩
    dsimp only [e_diag, Smat]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hd_cont : ∀ k : Fin d, Continuous (fun t => d_diag (pt t) k) := fun k => by
    obtain ⟨c₁, c₂, hc⟩ := hd_aff k
    rw [show (fun t => d_diag (pt t) k) = fun t => pt t * c₁ + (1 - pt t) * c₂ from funext hc]
    exact (hpt_cont.mul continuous_const).add ((continuous_const.sub hpt_cont).mul continuous_const)
  have he_cont : ∀ j : Fin d, Continuous (fun t => e_diag (pt t) j) := fun j => by
    obtain ⟨c₁, c₂, hc⟩ := he_aff j
    rw [show (fun t => e_diag (pt t) j) = fun t => pt t * c₁ + (1 - pt t) * c₂ from funext hc]
    exact (hpt_cont.mul continuous_const).add ((continuous_const.sub hpt_cont).mul continuous_const)
  have hlb_cont : Continuous (fun t => lb (pt t)) := by
    have h1 : ∀ k : Fin d, Continuous (fun t =>
        if 0 < d_diag (pt t) k then d_diag (pt t) k * Real.log (d_diag (pt t) k) else 0) := fun k => by
      have hrew : (fun t => if 0 < d_diag (pt t) k then d_diag (pt t) k * Real.log (d_diag (pt t) k) else 0) =
          (fun t => max (d_diag (pt t) k) 0 * Real.log (max (d_diag (pt t) k) 0)) := by
        ext t
        by_cases h : 0 < d_diag (pt t) k
        · rw [if_pos h, max_eq_left h.le]
        · rw [if_neg h, max_eq_right (not_lt.mp h), zero_mul]
      rw [hrew]
      exact Real.continuous_mul_log.comp ((hd_cont k).max continuous_const)
    have hsum_cont : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ → ℝ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun t => ∑ i ∈ s, f i t) := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        have hstep : (fun t => ∑ i ∈ Finset.cons a s ha, f i t) =
            fun t => f a t + ∑ i ∈ s, f i t := funext fun t => Finset.sum_cons ha
        rw [hstep]
        exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
    dsimp only [lb]
    refine Continuous.sub (hsum_cont Finset.univ _ fun k _ => h1 k)
      (hsum_cont Finset.univ _ fun j _ => ?_)
    split_ifs
    · exact (he_cont j).mul continuous_const
    · exact continuous_const
  have hbern_cont : Continuous (fun t => bernKl (pt t) q) := by
    have h1 : ∀ t, (if 0 < pt t then pt t * Real.log (pt t / q) else 0) =
        max (pt t) 0 * Real.log (max (pt t) 0) - max (pt t) 0 * Real.log q := fun t => by
      by_cases h : 0 < pt t
      · rw [if_pos h, max_eq_left h.le, Real.log_div h.ne' hq0.ne']; ring
      · rw [if_neg h, max_eq_right (not_lt.mp h)]; simp
    have h2 : ∀ t, (if 0 < 1 - pt t then (1 - pt t) * Real.log ((1 - pt t) / (1 - q)) else 0) =
        max (1 - pt t) 0 * Real.log (max (1 - pt t) 0) - max (1 - pt t) 0 * Real.log (1 - q) := fun t => by
      by_cases h : 0 < 1 - pt t
      · rw [if_pos h, max_eq_left h.le, Real.log_div h.ne' (sub_pos.mpr hq1).ne']; ring
      · rw [if_neg h, max_eq_right (not_lt.mp h)]; simp
    unfold bernKl
    simp_rw [h1, h2]
    exact ((Real.continuous_mul_log.comp (hpt_cont.max continuous_const)).sub
      ((hpt_cont.max continuous_const).mul continuous_const)).add
      ((Real.continuous_mul_log.comp ((continuous_const.sub hpt_cont).max continuous_const)).sub
        (((continuous_const.sub hpt_cont).max continuous_const).mul continuous_const))
  have hbern0_pos : 0 < bernKl (pt 0) q := by
    rw [hpt0]; exact bernKl_pos hp₀0 hp₀1 hq0 hq1 hp₀_ne_q
  have hratio_cont : ContinuousAt (fun t => lb (pt t) / bernKl (pt t) q) 0 :=
    hlb_cont.continuousAt.div hbern_cont.continuousAt hbern0_pos.ne'
  have htend : Tendsto (fun t => lb (pt t) / bernKl (pt t) q) (𝓝[>] (0 : ℝ))
      (𝓝 (lb p₀ / bernKl p₀ q)) := by
    rw [← hpt0]
    exact hratio_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), lb p₀ / bernKl p₀ q - ε < lb (pt t) / bernKl (pt t) q :=
    htend.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t h1 h2
    exact ⟨h1, h2⟩
  rcases (hev1.and hev2).exists with ⟨t, hlt, ht0, ht1⟩
  have hpt_pos : 0 < pt t := by
    dsimp only [pt]; rcases hp₀ with rfl | rfl <;> nlinarith
  have hpt_lt1 : pt t < 1 := by
    dsimp only [pt]; rcases hp₀ with rfl | rfl <;> nlinarith
  have hpt_ne_q : pt t ≠ q := by
    dsimp only [pt]; intro h
    have : (1 - t) * (p₀ - q) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact hp₀_ne_q (sub_eq_zero.mp h2)
  have hbern_t_pos : 0 < bernKl (pt t) q := bernKl_pos hpt_pos.le hpt_lt1.le hq0 hq1 hpt_ne_q
  refine ⟨pt t, hpt_pos, hpt_lt1, hpt_ne_q, ?_⟩
  rw [← hlb_eq]
  have hstep := div_le_div_of_nonneg_right (hlb_le (pt t) hpt_pos.le hpt_lt1.le) hbern_t_pos.le
  linarith

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
