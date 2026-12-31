import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Lemma2Part2

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Filter Topology

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-!
# Lemma 2, Part 2 Assembly: Universal Tilting Test (`lemma2_part2_univ_test`)

Completes Lemma 2 (`lem:holder-univ`) of `main.tex` / Appendix B:
- `(1+δ)`-adic spectral binning of `ω ∈ regPolarSet (H n₀).B ε`.
- `m`-fold polar tensor-stability of `kronListMat`.
- Construction of `T_{m (n₀+1)}^{univ}(r)` with uniform threshold `m₀(ε_tol, n₀, d, c₀)`
  completely independent of `K` and `r > 0`.
-/

/-! ### 1. `(1+δ)`-adic Spectral Binning -/

/-- For any `ω ∈ regPolarSet (H n₀).B ε` (`0 < ε < 1/2`), `δ > 0`, and
`L = max 1 ⌈((n₀ + 1) c₀ + log(1/ε)) / log(1 + δ)⌉`, there exist PSD projections
`P : Fin L → Matrix (Fin D) (Fin D) ℂ` with `∑ k, P k = 1` such that
`w_k = ε (1 + δ)^(k + 1)` sandwiches `ω`:
`(1 + δ)⁻¹ ∑ k, w_k P_k ≤ ω ≤ ∑ k, w_k P_k`, and `ω^u ≤ ∑ k, w_k^u P_k` for all `u ∈ [0, 1]`. -/
lemma spectral_binning {D n : ℕ} {c₀ ε δ : ℝ} (H : BlockHypothesis D n c₀)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) {ω : Matrix (Fin D) (Fin D) ℂ} (hω : ω ∈ regPolarSet H.B ε)
    (L : ℕ) (hL_pos : 0 < L)
    (hL_ge : ((n : ℝ) * c₀ + Real.log (1 / ε)) / Real.log (1 + δ) ≤ (L : ℝ)) :
    let w : Fin L → ℝ := fun k => ε * (1 + δ) ^ (k.val + 1)
    ∃ P : Fin L → Matrix (Fin D) (Fin D) ℂ,
      (∀ k, (P k).PosSemidef) ∧
      (∑ k : Fin L, P k = 1) ∧
      (((1 + δ)⁻¹ : ℝ) : ℂ) • (∑ k : Fin L, ((w k : ℝ) : ℂ) • P k) ≤ ω ∧
      ω ≤ ∑ k : Fin L, ((w k : ℝ) : ℂ) • P k ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, matRpow ω u ≤ ∑ k : Fin L, (((w k) ^ u : ℝ) : ℂ) • P k) := by
  classical
  intro w
  have hlog1δ : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hω_hi := le_exp_c0_of_mem_posPolar H hω.1
  -- Eigenvalues of `ω` lie in `[ε, exp(n * c₀)]`!
  have hspec_bd : ∀ i : Fin D, ε ≤ hω.1.1.isHermitian.eigenvalues i ∧
      hω.1.1.isHermitian.eigenvalues i ≤ Real.exp ((n : ℝ) * c₀) := by
    intro i
    set v : Fin D → ℂ := ⇑(hω.1.1.isHermitian.eigenvectorBasis i)
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have hU := congrFun (congrFun (Unitary.coe_star_mul_self hω.1.1.isHermitian.eigenvectorUnitary) i) i
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply] at hU
      simpa [dotProduct, v, Pi.star_apply] using hU
    have hωv : ω.mulVec v = ((hω.1.1.isHermitian.eigenvalues i : ℝ) : ℂ) • v :=
      hω.1.1.isHermitian.mulVec_eigenvectorBasis i
    have hlo := Complex.nonneg_iff.mp ((Matrix.le_iff.mp hω.2).dotProduct_mulVec_nonneg v)
    have hhi := Complex.nonneg_iff.mp ((Matrix.le_iff.mp hω_hi).dotProduct_mulVec_nonneg v)
    rw [Matrix.sub_mulVec, dotProduct_sub, hωv, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hlo hhi
    have hlo' : 0 ≤ hω.1.1.isHermitian.eigenvalues i - ε := by
      have h := hlo.1; rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h; exact h
    have hhi' : 0 ≤ Real.exp ((n : ℝ) * c₀) - hω.1.1.isHermitian.eigenvalues i := by
      have h := hhi.1; rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h; exact h
    exact ⟨by linarith, by linarith⟩
  -- Bin index for each eigenvalue `i : Fin D`!
  let bin : Fin D → Fin L := fun i =>
    ⟨min (L - 1) (Nat.floor (Real.log (hω.1.1.isHermitian.eigenvalues i / ε) / Real.log (1 + δ))),
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hL_pos zero_lt_one)⟩
  have hbin_bd : ∀ i : Fin D, (1 + δ)⁻¹ * w (bin i) ≤ hω.1.1.isHermitian.eigenvalues i ∧
      hω.1.1.isHermitian.eigenvalues i ≤ w (bin i) := by
    intro i
    set lam := hω.1.1.isHermitian.eigenvalues i
    have hlam_lo : ε ≤ lam := (hspec_bd i).1
    have hlam_hi : lam ≤ Real.exp ((n : ℝ) * c₀) := (hspec_bd i).2
    have hlam_pos : 0 < lam := lt_of_lt_of_le hε0 hlam_lo
    have hratio_ge1 : 1 ≤ lam / ε := (one_le_div hε0).mpr hlam_lo
    have hlog_nn : 0 ≤ Real.log (lam / ε) / Real.log (1 + δ) :=
      div_nonneg (Real.log_nonneg hratio_ge1) hlog1δ.le
    constructor
    · -- `(1 + δ)⁻¹ * (ε * (1 + δ)^(k+1)) = ε * (1 + δ)^k ≤ lam`!
      have hsimp : (1 + δ)⁻¹ * w (bin i) = ε * (1 + δ) ^ (bin i).val := by
        simp only [w, pow_succ]; field_simp [(by linarith : (1 + δ) ≠ 0)]
      rw [hsimp]
      have hk_le : ((bin i).val : ℝ) ≤ Real.log (lam / ε) / Real.log (1 + δ) := by
        have h1 : (bin i).val ≤ Nat.floor (Real.log (lam / ε) / Real.log (1 + δ)) := min_le_right _ _
        exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le hlog_nn)
      have h2 : ((bin i).val : ℝ) * Real.log (1 + δ) ≤ Real.log (lam / ε) :=
        (le_div_iff₀ hlog1δ).mp hk_le
      have h3 : (1 + δ) ^ (bin i).val ≤ lam / ε := by
        have hexp := Real.exp_le_exp.mpr h2
        rw [Real.exp_log (div_pos hlam_pos hε0), mul_comm ((bin i).val : ℝ),
          ← Real.rpow_def_of_pos (by linarith : 0 < 1 + δ), Real.rpow_natCast] at hexp
        exact hexp
      have h4 := (le_div_iff₀ hε0).mp h3
      linarith
    · -- `lam ≤ ε * (1 + δ)^(k+1)`!
      by_cases hcase : Nat.floor (Real.log (lam / ε) / Real.log (1 + δ)) ≤ L - 1
      · have hval : (bin i).val = Nat.floor (Real.log (lam / ε) / Real.log (1 + δ)) := min_eq_right hcase
        have hlt : Real.log (lam / ε) / Real.log (1 + δ) < ((bin i).val + 1 : ℕ) := by
          rw [hval, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        have h2 : Real.log (lam / ε) < (((bin i).val + 1 : ℕ) : ℝ) * Real.log (1 + δ) :=
          (div_lt_iff₀ hlog1δ).mp hlt
        have hexp := Real.exp_le_exp.mpr h2.le
        rw [Real.exp_log (div_pos hlam_pos hε0)] at hexp
        have hrhs : Real.exp ((((bin i).val + 1 : ℕ) : ℝ) * Real.log (1 + δ)) = (1 + δ) ^ ((bin i).val + 1) := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by linarith : 0 < 1 + δ), Real.rpow_natCast]
        rw [hrhs] at hexp
        have := (div_le_iff₀ hε0).mp hexp
        simpa [w, mul_comm] using this
      · push Not at hcase
        have hval : (bin i).val + 1 = L := by
          have : (bin i).val = L - 1 := min_eq_left hcase.le
          omega
        simp only [w, hval]
        have h1 : (n : ℝ) * c₀ + Real.log (1 / ε) ≤ (L : ℝ) * Real.log (1 + δ) :=
          (div_le_iff₀ hlog1δ).mp hL_ge
        have hexp := Real.exp_le_exp.mpr h1
        rw [Real.exp_add, Real.exp_log (one_div_pos.mpr hε0), mul_comm (L : ℝ),
          ← Real.rpow_def_of_pos (by linarith : 0 < 1 + δ), Real.rpow_natCast] at hexp
        have h2 : Real.exp ((n : ℝ) * c₀) ≤ ε * (1 + δ) ^ L := by
          have := mul_le_mul_of_nonneg_left hexp hε0.le
          have hl : ε * (Real.exp ((n : ℝ) * c₀) * (1 / ε)) = Real.exp ((n : ℝ) * c₀) := by
            field_simp [hε0.ne']
          linarith
        linarith
  -- Define spectral projections `P k` in the eigenbasis `U` of `ω`!
  set U : Matrix (Fin D) (Fin D) ℂ := ↑hω.1.1.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hω.1.1.isHermitian.eigenvectorUnitary
  let P : Fin L → Matrix (Fin D) (Fin D) ℂ := fun k =>
    U * Matrix.diagonal (fun i : Fin D => if bin i = k then (1 : ℂ) else 0) * Uᴴ
  have hP_psd : ∀ k, (P k).PosSemidef := fun k => by
    have hdiag : (Matrix.diagonal (fun i : Fin D => if bin i = k then (1 : ℂ) else 0)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i
      split_ifs <;> simp [Complex.nonneg_iff]
    exact hdiag.mul_mul_conjTranspose_same U
  have hP_sum : ∑ k : Fin L, P k = 1 := by
    have hdiag_sum : ∑ k : Fin L, Matrix.diagonal (fun i : Fin D => if bin i = k then (1 : ℂ) else 0) = 1 := by
      ext i j; simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp only [P, ← Finset.sum_mul, ← Finset.mul_sum, hdiag_sum, Matrix.mul_one, hUU]
  -- Helper: linear combination of `P k` in eigenbasis `U`!
  have hP_lin : ∀ c : Fin L → ℝ, ∑ k : Fin L, ((c k : ℝ) : ℂ) • P k =
      U * Matrix.diagonal (fun i : Fin D => ((c (bin i) : ℝ) : ℂ)) * Uᴴ := fun c => by
    have hdiag : ∑ k : Fin L, ((c k : ℝ) : ℂ) • Matrix.diagonal (fun i : Fin D => if bin i = k then (1 : ℂ) else 0) =
        Matrix.diagonal (fun i : Fin D => ((c (bin i) : ℝ) : ℂ)) := by
      ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    calc ∑ k : Fin L, ((c k : ℝ) : ℂ) • P k
        = ∑ k : Fin L, U * (((c k : ℝ) : ℂ) • Matrix.diagonal (fun i : Fin D => if bin i = k then (1 : ℂ) else 0)) * Uᴴ := by
          refine Finset.sum_congr rfl fun k _ => by simp only [P, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * (∑ k : Fin L, ((c k : ℝ) : ℂ) • Matrix.diagonal (fun i : Fin D => if bin i = k then (1 : ℂ) else 0)) * Uᴴ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = U * Matrix.diagonal (fun i : Fin D => ((c (bin i) : ℝ) : ℂ)) * Uᴴ := by rw [hdiag]
  have hω_diag : ω = U * Matrix.diagonal (fun i : Fin D => ((hω.1.1.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h := hω.1.1.isHermitian.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hdiag_le : ∀ (f g : Fin D → ℝ), (∀ i, f i ≤ g i) →
      U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ ≤
        U * Matrix.diagonal (fun i => ((g i : ℝ) : ℂ)) * Uᴴ := fun f g hfg => by
    rw [Matrix.le_iff]
    have heq : U * Matrix.diagonal (fun i => ((g i : ℝ) : ℂ)) * Uᴴ -
        U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ =
        U * Matrix.diagonal (fun i => (((g i - f i : ℝ) : ℂ))) * Uᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
      by_cases h : i = j <;> simp [h]
    rw [heq]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i =>
      Complex.nonneg_iff.mpr ⟨by simp; linarith [hfg i], by simp⟩).mul_mul_conjTranspose_same U
  refine ⟨P, hP_psd, hP_sum, ?_, ?_, ?_⟩
  · rw [hP_lin w, hω_diag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    have hsc : (((1 + δ)⁻¹ : ℝ) : ℂ) • Matrix.diagonal (fun i : Fin D => ((w (bin i) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin D => (((1 + δ)⁻¹ * w (bin i) : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hsc]; exact hdiag_le _ _ fun i => (hbin_bd i).1
  · rw [hP_lin w, hω_diag]; exact hdiag_le _ _ fun i => (hbin_bd i).2
  · intro u hu
    rw [hP_lin (fun k => (w k) ^ u)]
    have hpow_eq : matRpow ω u =
        U * Matrix.diagonal (fun i : Fin D => (((hω.1.1.isHermitian.eigenvalues i) ^ u : ℝ) : ℂ)) * Uᴴ := by
      simp only [matRpow, hω.1.1.isHermitian, ↓reduceDIte]
      congr 2; ext i j; by_cases hij : i = j
      · subst hij
        have hpos : 0 < hω.1.1.isHermitian.eigenvalues i := lt_of_lt_of_le hε0 (hspec_bd i).1
        simp [Matrix.diagonal_apply_eq, not_le.mpr hpos]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hpow_eq]
    exact hdiag_le _ _ fun i =>
      Real.rpow_le_rpow (lt_of_lt_of_le hε0 (hspec_bd i).1).le (hbin_bd i).2 hu.1

/-! ### 2. `m`-Fold Polar Tensor-Stability for `kronListMat` -/

lemma kronListMat_const_mem_posPolar {d n₀ : ℕ} {c₀ : ℝ}
    (H : (n : ℕ) → BlockHypothesis (d ^ (n + 1)) (n + 1) c₀)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    {ω : Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ} (hω : ω ∈ posPolar (H n₀).B) :
    ∀ (m : ℕ) (hm : 0 < m),
      reindexMat (finCongr (by rw [← pow_mul, mul_comm, Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos n₀))]))
        (kronListMat m (fun _ : Fin m => ω)) ∈ posPolar (H (m * (n₀ + 1) - 1)).B := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction k with
  | zero =>
      have heq_idx : 1 * (n₀ + 1) - 1 = n₀ := by omega
      have hcast : ∀ h_eq : (d ^ (n₀ + 1)) ^ 1 = d ^ (1 * (n₀ + 1) - 1 + 1),
          reindexMat (finCongr h_eq) (kronListMat 1 (fun _ => ω)) =
          reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) heq_idx.symm)) ω := by
        intro h_eq
        ext i j
        simp only [kronListMat, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
          Matrix.of_apply, Matrix.one_apply, finProdFinEquiv_symm_apply, finCongr_symm,
          finPowSuccEquiv, Fin.divNat, Fin.modNat]
        have hmod : ∀ x : Fin (d ^ (n₀ + 1) * (d ^ (n₀ + 1)) ^ 0),
            (⟨x.val % (d ^ (n₀ + 1)) ^ 0, Nat.mod_lt _ (by simp)⟩ : Fin ((d ^ (n₀ + 1)) ^ 0)) =
            ⟨0, by simp⟩ := fun x => by ext; simp [pow_zero, Nat.mod_one]
        simp only [hmod, ↓reduceIte, mul_one]
        congr 1 <;> apply Fin.ext <;> simp [pow_zero, Nat.div_one, finCongr] <;> rfl
      rw [hcast]
      have htrans : ∀ (n' : ℕ) (hn' : n' = n₀),
          reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hn'.symm)) ω ∈ posPolar (H n').B := by
        rintro _ rfl; simpa [reindexMat] using hω
      exact htrans _ heq_idx
  | succ k ih =>
      have hk1 : 0 < k + 1 := Nat.succ_pos k
      have hprev := ih hk1
      have hcomb := hB_polar n₀ ((k + 1) * (n₀ + 1) - 1) ω hω _ hprev
      have hidx : n₀ + ((k + 1) * (n₀ + 1) - 1) + 1 = (k + 2) * (n₀ + 1) - 1 := by
        have h1 : 1 ≤ (k + 1) * (n₀ + 1) := Nat.mul_pos hk1 (Nat.succ_pos n₀)
        have h2 : (k + 2) * (n₀ + 1) = (k + 1) * (n₀ + 1) + (n₀ + 1) := by ring
        omega
      have hmat_eq : ∀ (h_eq : (d ^ (n₀ + 1)) ^ (k + 2) = d ^ ((k + 2) * (n₀ + 1) - 1 + 1))
          (h_prev_eq : (d ^ (n₀ + 1)) ^ (k + 1) = d ^ ((k + 1) * (n₀ + 1) - 1 + 1)),
          reindexMat (finCongr h_eq) (kronListMat (k + 2) (fun _ => ω)) =
          reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hidx))
            (reindexMat (finPowAddSuccEquiv d n₀ ((k + 1) * (n₀ + 1) - 1))
              (kronMat ω (reindexMat (finCongr h_prev_eq) (kronListMat (k + 1) (fun _ => ω))))) := by
        intro h_eq h_prev_eq
        ext i j
        simp only [kronListMat, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
          kronMat, Matrix.of_apply, finPowSuccEquiv, finPowAddSuccEquiv, finCongr_symm,
          finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
        congr 1
        · congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, h_prev_eq]
        · congr 1 <;> congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, h_prev_eq]
      rw [hmat_eq _ (by rw [← pow_mul, mul_comm, Nat.sub_add_cancel (Nat.mul_pos hk1 (Nat.succ_pos n₀))])]
      have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
          M ∈ posPolar (H m₁).B →
          reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hm₁₂)) M ∈ posPolar (H m₂).B := by
        rintro _ _ rfl M hM; simpa [reindexMat] using hM
      exact htrans _ _ hidx _ hcomb

/-! ### 3. Type-Class Cardinality Bound -/

/-- Type vector of a sequence `f : Fin m → Fin L`. -/
def typeOf {m L : ℕ} (f : Fin m → Fin L) : Fin L → ℕ :=
  fun k => (Finset.univ.filter (fun j : Fin m => f j = k)).card

/-- Set of all occurring types in `Fin m → Fin L`. -/
def typeSet (m L : ℕ) : Finset (Fin L → ℕ) :=
  Finset.univ.image (typeOf : (Fin m → Fin L) → (Fin L → ℕ))

lemma typeSet_card_le (m L : ℕ) : (typeSet m L).card ≤ (m + 1) ^ L := by
  have hsub : typeSet m L ⊆ Fintype.piFinset (fun _ : Fin L => Finset.range (m + 1)) := by
    intro c hc
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_range]
    rcases Finset.mem_image.mp hc with ⟨f, _, rfl⟩
    have hle : (Finset.univ.filter (fun j : Fin m => f j = k)).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact Nat.lt_succ_of_le hle
  calc (typeSet m L).card
      ≤ (Fintype.piFinset (fun _ : Fin L => Finset.range (m + 1))).card := Finset.card_le_card hsub
    _ = ∏ _ : Fin L, (Finset.range (m + 1)).card := Fintype.card_piFinset _
    _ = (m + 1) ^ L := by simp

lemma typeOf_prod_eq {m L : ℕ} (w : Fin L → ℝ) (f : Fin m → Fin L) :
    ∏ j : Fin m, w (f j) = ∏ k : Fin L, (w k) ^ (typeOf f k) := by
  have hpart : (Finset.univ : Finset (Fin m)) =
      Finset.univ.biUnion (fun k : Fin L => Finset.univ.filter (fun j : Fin m => f j = k)) := by
    ext j; simp
  calc ∏ j : Fin m, w (f j)
      = ∏ j ∈ Finset.univ.biUnion (fun k : Fin L => Finset.univ.filter (fun j : Fin m => f j = k)), w (f j) := by
        rw [← hpart]
    _ = ∏ k : Fin L, ∏ j ∈ Finset.univ.filter (fun j : Fin m => f j = k), w (f j) := by
        rw [Finset.prod_biUnion]
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
    _ = ∏ k : Fin L, (w k) ^ (typeOf f k) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        have hconst : ∏ j ∈ Finset.univ.filter (fun j : Fin m => f j = k), w (f j) =
            ∏ _ ∈ Finset.univ.filter (fun j : Fin m => f j = k), w k :=
          Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        rw [hconst, Finset.prod_const]; rfl

/-! ### 4. Lemma 2, Part 2 (`lem:holder-univ` Part 2 / Appendix B) -/

/-- Asymptotic tail lemma: for any `n₀ ≥ 1`, `M ≥ 0`, `J, L : ℕ`, `ε_half > 0`,
there exists `m₀ ≥ 1` such that for all `m ≥ m₀`,
`(2 √(2 m) M + log(2 (J + 1) (m + 1)^L)) / (m n₀) ≤ ε_half`. -/
lemma exists_m0_tail_bound {n₀ : ℕ} (hn₀ : 0 < n₀) (M : ℝ) (hM : 0 ≤ M) (J L : ℕ)
    {ε_half : ℝ} (hε : 0 < ε_half) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      (2 * Real.sqrt (2 * (m : ℝ)) * M + Real.log (2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L))) /
        ((m : ℝ) * (n₀ : ℝ)) ≤ ε_half := by
  -- Term 1: `2 √(2 m) M / (m n₀) = (2 √2 M / n₀) / √m → 0`!
  -- Term 2: `log(2 (J + 1)) / (m n₀) + (L / n₀) * (log(m + 1) / m) → 0`!
  have ht1 : Filter.Tendsto (fun m : ℕ => 2 * Real.sqrt (2 * (m : ℝ)) * M / ((m : ℝ) * (n₀ : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun m : ℕ => (2 * Real.sqrt 2 * M / (n₀ : ℝ)) * (1 / Real.sqrt (m : ℝ)))
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h0 : Filter.Tendsto (fun m : ℕ => 1 / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hsq
      simpa using tendsto_const_nhds.mul h0
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hn_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hm_pos.ne', hsq_pos.ne', hn_pos.ne']
    rw [Real.sq_sqrt hm_pos.le]
  have ht2 : Filter.Tendsto (fun m : ℕ => Real.log (2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L)) /
      ((m : ℝ) * (n₀ : ℝ))) Filter.atTop (nhds 0) := by
    -- Bound `log(m + 1) ≤ 2 √(m + 1) ≤ 4 √m` for `m ≥ 1` (since `log x ≤ x` applied to `√(m+1)`!)
    have hdom : Filter.Tendsto (fun m : ℕ => (Real.log (2 * ((J : ℝ) + 1)) +
        4 * (L : ℝ) * Real.sqrt (m : ℝ)) / ((m : ℝ) * (n₀ : ℝ))) Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun m : ℕ => Real.log (2 * ((J : ℝ) + 1)) / ((m : ℝ) * (n₀ : ℝ)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hn₀))
      have hb : Filter.Tendsto (fun m : ℕ => 4 * (L : ℝ) * Real.sqrt (m : ℝ) / ((m : ℝ) * (n₀ : ℝ)))
          Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        have h0 : Filter.Tendsto (fun m : ℕ => (4 * (L : ℝ) / (n₀ : ℝ)) * (1 / Real.sqrt (m : ℝ)))
            Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := 4 * (L : ℝ) / (n₀ : ℝ))).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsq)
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have hn_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
        field_simp [hm_pos.ne', hsq_pos.ne', hn_pos.ne']
        rw [Real.sq_sqrt hm_pos.le]
      simpa [add_div] using ha.add hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hge1 : 1 ≤ 2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L) := by
        have h1 : (1 : ℝ) ≤ 2 * ((J : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) J]
        have h2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ L := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        nlinarith
      exact div_nonneg (Real.log_nonneg hge1) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hn_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      -- `log(m + 1) = 2 * log(√(m + 1)) ≤ 2 * √(m + 1) ≤ 4 * √m`!
      have hlog_le : Real.log ((m : ℝ) + 1) ≤ 4 * Real.sqrt (m : ℝ) := by
        have hsq_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        have h1 : Real.log (Real.sqrt ((m : ℝ) + 1)) ≤ Real.sqrt ((m : ℝ) + 1) := by
          linarith [Real.log_le_sub_one_of_pos hsq_pos]
        have h2 : Real.log ((m : ℝ) + 1) = 2 * Real.log (Real.sqrt ((m : ℝ) + 1)) := by
          rw [Real.log_sqrt (by positivity)]; ring
        have h3 : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (m : ℝ))]
          apply Real.sqrt_le_sqrt
          rw [mul_pow, Real.sq_sqrt hm_pos.le]
          have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
          linarith
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hsum := ht1.add ht2
  rw [add_zero] at hsum
  have hev := (tendsto_order.mp hsum).2 ε_half hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨m₁, hm₁⟩ := hev
  refine ⟨max 1 m₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m hm => ?_⟩
  have hlt := hm₁ m (le_trans (le_max_right _ _) hm)
  rw [add_div]; exact hlt.le

set_option maxHeartbeats 800000 in
/-- **Lemma 2, Part 2 (`lem:holder-univ` Part 2 / Appendix B):**
For every `ε_tol > 0`, there exists `m₀ = m₀(ε_tol, n₀, d, c₀) ≥ 1` **independent of both `K` and `r > 0`**
such that for every nonempty `K ⊆ DensitySet (d^(n₀+1))`, every `r > 0`, and every `m ≥ m₀`,
there exists a test `T ∈ EffectSet (d^(m*(n₀+1)))` satisfying
`μ_{B_{m(n₀+1)}}(T) ≤ exp(-m(n₀+1) r)` and
`Tr(T τ) ≥ exp(-m(n₀+1) (H_{n₀+1}(K, B_{n₀+1}; r) + ε_tol))`
for every `τ` in the convex hull of `m`-fold product states from `K`. -/
theorem lemma2_part2_univ_test {d n₀ : ℕ} {c₀ : ℝ}
    (H : (n : ℕ) → BlockHypothesis (d ^ (n + 1)) (n + 1) c₀)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    {ε_tol : ℝ} (hε_tol : 0 < ε_tol) :
    ∃ m₀ : ℕ, ∃ hm₀ : 0 < m₀,
      ∀ (K : Set (Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ)),
        K.Nonempty → K ⊆ DensitySet (d ^ (n₀ + 1)) →
        ∀ (r : ℝ), 0 < r → ∀ (m : ℕ) (hm : m₀ ≤ m),
          ∃ T ∈ EffectSet (d ^ (m * (n₀ + 1) - 1 + 1)),
            supportFunc (H (m * (n₀ + 1) - 1)).B T ≤ Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) ∧
            ∀ (τ : Matrix (Fin (d ^ (m * (n₀ + 1) - 1 + 1))) (Fin (d ^ (m * (n₀ + 1) - 1 + 1))) ℂ),
              τ ∈ convexHull ℝ { M | ∃ (ρ_seq : Fin m → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
                (∀ j, ρ_seq j ∈ K) ∧
                M = reindexMat (finCongr (by rw [← pow_mul, mul_comm, Nat.sub_add_cancel (Nat.mul_pos (lt_of_lt_of_le hm₀ hm) (Nat.succ_pos n₀))]))
                  (kronListMat m ρ_seq) } →
              Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * (blockHoeffding (n₀ + 1) K (H n₀).B r + ε_tol)) ≤
                trReal T τ := by
  classical
  have hc₀ : 0 ≤ c₀ := (H n₀).hc₀
  have hn₀_pos : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n₀)
  -- Step 1: Choose `ε, δ, η > 0` depending ONLY on `(ε_tol, n₀, d, c₀)`!
  set C_frob : ℝ := ((d ^ (n₀ + 1) : ℕ) : ℝ) * Real.exp (2 * ((n₀ + 1 : ℕ) : ℝ) * c₀)
  have hC_nn : 0 ≤ C_frob := by positivity
  -- Pick `ε` so `ε < 1/2`, `ε * (1 + C_frob) < 1/2`, and `-(1/(n₀+1)) * log(1 - ε*(1 + C_frob)) < ε_tol / 6`!
  -- Since `1 - exp(-x) ≤ x`, choosing `α := min (1/2) (1 - exp(-(n₀+1) * ε_tol / 6)) > 0` and `ε := α / (2 * (1 + C_frob))`:
  set α_eps : ℝ := min (1 / 2) (1 - Real.exp (-((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6))
  have hα_pos : 0 < α_eps := lt_min (by norm_num) (by
    have : Real.exp (-((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith)
  set ε : ℝ := α_eps / (2 * (1 + C_frob))
  have hε0 : 0 < ε := div_pos hα_pos (by positivity)
  have hε_lt_half : ε < 1 / 2 := by
    have h1 : α_eps ≤ 1 / 2 := min_le_left _ _
    have h2 : 2 ≤ 2 * (1 + C_frob) := by linarith
    have : ε ≤ (1 / 2) / 2 := div_le_div₀ (by norm_num) h1 (by norm_num) h2
    linarith
  have hε_small : ε * (1 + C_frob) ≤ α_eps / 2 := by
    simp only [ε]; field_simp [(by positivity : 1 + C_frob ≠ 0)]; linarith
  have h1_sub_pos : 0 < 1 - ε * (1 + C_frob) := by linarith [min_le_left (1 / 2 : ℝ) (1 - Real.exp (-((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6))]
  set δ₁ : ℝ := -(1 / ((n₀ + 1 : ℕ) : ℝ)) * Real.log (1 - ε * (1 + C_frob))
  have hδ₁_le : δ₁ ≤ ε_tol / 6 := by
    have hge : Real.exp (-((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6) ≤ 1 - ε * (1 + C_frob) := by
      have : α_eps ≤ 1 - Real.exp (-((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6) := min_le_right _ _
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hge
    rw [Real.log_exp] at hlog
    simp only [δ₁]
    rw [neg_mul, neg_le, one_div_mul_eq_div, le_div_iff₀ hn₀_pos]
    linarith
  -- Choose `η := ((n₀ + 1) * ε_tol) / 6 > 0` and `δ := exp(((n₀ + 1) * ε_tol) / 6) - 1 > 0`!
  set η : ℝ := ((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6
  have hη0 : 0 < η := by positivity
  set δ : ℝ := Real.exp (((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6) - 1
  have hδ0 : 0 < δ := by linarith [Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6)]
  have hlog1δ : Real.log (1 + δ) = ((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6 := by
    simp only [δ, add_sub_cancel, Real.log_exp]
  have hbudget1 : δ₁ + (η + Real.log (1 + δ)) / ((n₀ + 1 : ℕ) : ℝ) ≤ ε_tol / 2 := by
    rw [hlog1δ]; simp only [η]
    have hsimp : (((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6 + ((n₀ + 1 : ℕ) : ℝ) * ε_tol / 6) / ((n₀ + 1 : ℕ) : ℝ) =
        ε_tol / 3 := by field_simp [hn₀_pos.ne']; ring
    linarith
  -- Grid size `J` and bin count `L` (completely independent of `K` and `r`!)
  have h1_eη : 0 < 1 - Real.exp (-η) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη0)]
  set J : ℕ := max 1 (Nat.ceil (holderL (n₀ + 1) c₀ ε / (ε ^ 3 * (1 - Real.exp (-η)) ^ 2)))
  have hJ_pos : 0 < J := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set L : ℕ := max 1 (Nat.ceil ((((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 / ε)) / Real.log (1 + δ)))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL_ge : (((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 / ε)) / Real.log (1 + δ) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  set M_val : ℝ := ((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 / ε) + Real.log (1 + δ)
  have hM_nn : 0 ≤ M_val := by
    have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
    have hlogδ : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
    positivity
  -- Choose `m₀ ≥ 1` via `exists_m0_tail_bound`!
  obtain ⟨m₀, hm₀_pos, hm₀_bd⟩ := exists_m0_tail_bound (Nat.succ_pos n₀) M_val hM_nn J L (half_pos hε_tol)
  refine ⟨m₀, hm₀_pos, fun K hK_ne hK_sub r hr m hm => ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le hm₀_pos hm
  have hmn_pos : 0 < m * (n₀ + 1) := Nat.mul_pos hm_pos (Nat.succ_pos n₀)
  let D₀ : ℕ := d ^ (n₀ + 1)
  let D_tot : ℕ := d ^ (m * (n₀ + 1) - 1 + 1)
  let e_tot : Fin (D₀ ^ m) ≃ Fin D_tot :=
    finCongr (by simp only [D₀, D_tot, ← pow_mul, mul_comm, Nat.sub_add_cancel hmn_pos])
  -- Step 2: Get universal `1/2`-Hölder curve `ω_curve` from Lemma 2, Part 1!
  obtain ⟨ω_curve, hcurve_prop, hcurve0, hcurve_hol⟩ :=
    lemma2_part1_holder_curve (H n₀) hε0 hε_lt_half K hK_ne hK_sub
  -- Grid points `t_ℓ = ℓ / J ∈ [0, 1]` for `ℓ : Fin (J + 1)`!
  let t_grid : Fin (J + 1) → ℝ := fun ℓ => (ℓ.val : ℝ) / (J : ℝ)
  have ht_grid_Icc : ∀ ℓ : Fin (J + 1), t_grid ℓ ∈ Set.Icc (0 : ℝ) 1 := fun ℓ =>
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hJ_pos)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp ℓ.isLt))⟩
  -- Spectral binning of `ω_curve (t_grid ℓ)` for each `ℓ : Fin (J + 1)`!
  let w : Fin L → ℝ := fun k => ε * (1 + δ) ^ (k.val + 1)
  have hw_pos : ∀ k, 0 < w k := fun k => mul_pos hε0 (pow_pos (by linarith) _)
  have hbin_ex : ∀ ℓ : Fin (J + 1), ∃ P : Fin L → Matrix (Fin D₀) (Fin D₀) ℂ,
      (∀ k, (P k).PosSemidef) ∧ (∑ k : Fin L, P k = 1) ∧
      (((1 + δ)⁻¹ : ℝ) : ℂ) • (∑ k : Fin L, ((w k : ℝ) : ℂ) • P k) ≤ ω_curve (t_grid ℓ) ∧
      ω_curve (t_grid ℓ) ≤ ∑ k : Fin L, ((w k : ℝ) : ℂ) • P k ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, matRpow (ω_curve (t_grid ℓ)) u ≤ ∑ k : Fin L, (((w k) ^ u : ℝ) : ℂ) • P k) :=
    fun ℓ => spectral_binning (H n₀) hε0 hδ0 (hcurve_prop (t_grid ℓ) (ht_grid_Icc ℓ)).1 L hL_pos hL_ge
  choose P_bin hP_psd hP_sum hP_lo hP_hi hP_pow using hbin_ex
  -- Type-class projections `proj_c^{(ℓ)}` on `Fin D_tot`!
  let proj_c : Fin (J + 1) → (Fin L → ℕ) → Matrix (Fin D_tot) (Fin D_tot) ℂ := fun ℓ c =>
    reindexMat e_tot (∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
      kronListMat m (fun j => P_bin ℓ (f j)))
  have hProj_psd : ∀ ℓ c, (proj_c ℓ c).PosSemidef := fun ℓ c =>
    reindexMat_posSemidef e_tot (posSemidef_finset_sum _ _ fun f _ =>
      kronListMat_posSemidef m _ fun j => hP_psd ℓ (f j))
  have hProj_sum : ∀ ℓ, ∑ c ∈ typeSet m L, proj_c ℓ c = 1 := fun ℓ => by
    have hsum_all : ∑ c ∈ typeSet m L,
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
          kronListMat m (fun j => P_bin ℓ (f j)) =
        ∑ f : Fin m → Fin L, kronListMat m (fun j => P_bin ℓ (f j)) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext f; simp [typeSet]
      · intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro f hf₁ hf₂
        exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
    have h1 : ∑ f : Fin m → Fin L, kronListMat m (fun j => P_bin ℓ (f j)) = 1 := by
      rw [kronListMat_sum (P_bin ℓ) m]
      simp only [hP_sum ℓ, kronListMat_one m]
    have hre : ∑ c ∈ typeSet m L, proj_c ℓ c = reindexMat e_tot
        (∑ c ∈ typeSet m L, ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
          kronListMat m (fun j => P_bin ℓ (f j))) := by
      ext i j; simp [proj_c, reindexMat, Matrix.sum_apply]
    rw [hre, hsum_all, h1]
    ext i j; simp [reindexMat, Matrix.one_apply]
  -- Support function bound: `supportFunc B (proj_c ℓ c) ≤ (1 + δ)^m / W(c)`!
  let W_type : (Fin L → ℕ) → ℝ := fun c => ∏ k : Fin L, (w k) ^ (c k)
  have hW_pos : ∀ c, 0 < W_type c := fun c => Finset.prod_pos fun k _ => pow_pos (hw_pos k) _
  have hProj_mu : ∀ ℓ, ∀ c ∈ typeSet m L,
      supportFunc (H (m * (n₀ + 1) - 1)).B (proj_c ℓ c) ≤ ((1 + δ) ^ m) / W_type c := by
    intro ℓ c hc
    -- `ω_tilde := (1+δ)⁻¹ ∑ k, w_k P_k ≤ ω_curve (t_grid ℓ) ∈ posPolar (H n₀).B`!
    set ω_tilde : Matrix (Fin D₀) (Fin D₀) ℂ :=
      (((1 + δ)⁻¹ : ℝ) : ℂ) • (∑ k : Fin L, ((w k : ℝ) : ℂ) • P_bin ℓ k)
    have hωt_psd : ω_tilde.PosSemidef :=
      posSemidef_smul_real (posSemidef_finset_sum _ _ fun k _ => posSemidef_smul_real (hP_psd ℓ k) (hw_pos k).le)
        (inv_nonneg.mpr (by linarith))
    have hωt_pol : ω_tilde ∈ posPolar (H n₀).B := by
      refine ⟨hωt_psd, ?_⟩
      refine le_trans ?_ (hcurve_prop (t_grid ℓ) (ht_grid_Icc ℓ)).1.1.2
      unfold supportFunc
      refine csSup_le ((H n₀).hB_ne.image _) ?_
      rintro _ ⟨σ, hσ, rfl⟩
      have hbdd : BddAbove (trReal (ω_curve (t_grid ℓ)) '' (H n₀).B) :=
        ((H n₀).hB_comp.image (continuous_trReal_right _)).bddAbove
      exact le_trans (trReal_mono_left ((H n₀).hB_sub hσ).1 (hP_lo ℓ)) (le_csSup hbdd ⟨σ, hσ, rfl⟩)
    -- By polar tensor-stability, `reindexMat e_tot (kronListMat m (fun _ => ω_tilde)) ∈ posPolar B_{mn}`!
    have hkron_pol := kronListMat_const_mem_posPolar H hB_polar hωt_pol m hm_pos
    -- And `((1+δ)⁻¹ ^ m * W_type c) • proj_c ℓ c ≤ reindexMat e_tot (kronListMat m (fun _ => ω_tilde))`!
    have hdom : ((((1 + δ)⁻¹ ^ m * W_type c : ℝ) : ℂ)) • proj_c ℓ c ≤
        reindexMat e_tot (kronListMat m (fun _ => ω_tilde)) := by
      have hfull : kronListMat m (fun _ : Fin m => ω_tilde) =
          ∑ f : Fin m → Fin L, ((((1 + δ)⁻¹ ^ m * ∏ j : Fin m, w (f j) : ℝ) : ℂ)) •
            kronListMat m (fun j => P_bin ℓ (f j)) := by
        have h1 : ω_tilde = ∑ k : Fin L, ((((1 + δ)⁻¹ * w k : ℝ) : ℂ)) • P_bin ℓ k := by
          simp only [ω_tilde, Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
        have h2 := kronListMat_sum (fun k => ((((1 + δ)⁻¹ * w k : ℝ) : ℂ)) • P_bin ℓ k) m
        rw [← h1] at h2
        rw [← h2]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [kronListMat_smul]
        congr 1
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      -- Subset sum of PSD terms is `≤` full sum!
      have hsub_le : ((((1 + δ)⁻¹ ^ m * W_type c : ℝ) : ℂ)) •
          (∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
            kronListMat m (fun j => P_bin ℓ (f j))) ≤
          kronListMat m (fun _ : Fin m => ω_tilde) := by
        rw [hfull, Finset.smul_sum]
        have hmatch : ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
            ((((1 + δ)⁻¹ ^ m * W_type c : ℝ) : ℂ)) • kronListMat m (fun j => P_bin ℓ (f j)) =
            ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
            ((((1 + δ)⁻¹ ^ m * ∏ j : Fin m, w (f j) : ℝ) : ℂ)) • kronListMat m (fun j => P_bin ℓ (f j)) := by
          refine Finset.sum_congr rfl fun f hf => ?_
          rw [typeOf_prod_eq w f, (Finset.mem_filter.mp hf).2]
        rw [hmatch, Matrix.le_iff]
        have hdiff : ∑ f : Fin m → Fin L, ((((1 + δ)⁻¹ ^ m * ∏ j : Fin m, w (f j) : ℝ) : ℂ)) •
              kronListMat m (fun j => P_bin ℓ (f j)) -
            ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
              ((((1 + δ)⁻¹ ^ m * ∏ j : Fin m, w (f j) : ℝ) : ℂ)) • kronListMat m (fun j => P_bin ℓ (f j)) =
            ∑ f ∈ (Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c))ᶜ,
              ((((1 + δ)⁻¹ ^ m * ∏ j : Fin m, w (f j) : ℝ) : ℂ)) • kronListMat m (fun j => P_bin ℓ (f j)) := by
          rw [sub_eq_iff_eq_add, add_comm, Finset.sum_compl_add_sum]
        rw [hdiff]
        exact posSemidef_finset_sum _ _ fun f _ => posSemidef_smul_real
          (kronListMat_posSemidef m _ fun j => hP_psd ℓ (f j))
          (mul_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _) (Finset.prod_nonneg fun j _ => (hw_pos _).le))
      rw [Matrix.le_iff] at hsub_le ⊢
      have hre : reindexMat e_tot (kronListMat m (fun _ => ω_tilde)) -
          ((((1 + δ)⁻¹ ^ m * W_type c : ℝ) : ℂ)) • proj_c ℓ c =
          reindexMat e_tot (kronListMat m (fun _ => ω_tilde) -
            ((((1 + δ)⁻¹ ^ m * W_type c : ℝ) : ℂ)) •
              ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
                kronListMat m (fun j => P_bin ℓ (f j))) := by
        ext i j; simp [proj_c, reindexMat]
      rw [hre]; exact reindexMat_posSemidef e_tot hsub_le
    -- Taking `supportFunc B` gives `((1+δ)⁻¹^m * W_type c) * supportFunc B (proj_c ℓ c) ≤ 1`!
    have hcoeff_pos : 0 < (1 + δ)⁻¹ ^ m * W_type c := mul_pos (pow_pos (inv_pos.mpr (by linarith)) _) (hW_pos c)
    have hsup_le : ((1 + δ)⁻¹ ^ m * W_type c) * supportFunc (H (m * (n₀ + 1) - 1)).B (proj_c ℓ c) ≤ 1 := by
      rw [← supportFunc_smul (H (m * (n₀ + 1) - 1)).hB_ne (H (m * (n₀ + 1) - 1)).hB_comp hcoeff_pos.le]
      refine le_trans ?_ hkron_pol.2
      unfold supportFunc
      refine csSup_le ((H (m * (n₀ + 1) - 1)).hB_ne.image _) ?_
      rintro _ ⟨σ, hσ, rfl⟩
      have hbdd : BddAbove (trReal (reindexMat e_tot (kronListMat m (fun _ => ω_tilde))) '' (H (m * (n₀ + 1) - 1)).B) :=
        ((H (m * (n₀ + 1) - 1)).hB_comp.image (continuous_trReal_right _)).bddAbove
      exact le_trans (trReal_mono_left ((H (m * (n₀ + 1) - 1)).hB_sub hσ).1 hdom) (le_csSup hbdd ⟨σ, hσ, rfl⟩)
    have hmul := (le_div_iff₀' hcoeff_pos).mpr hsup_le
    have hrhs_eq : 1 / ((1 + δ)⁻¹ ^ m * W_type c) = (1 + δ) ^ m / W_type c := by
      rw [inv_pow]; field_simp [(pow_pos (by linarith : 0 < 1 + δ) m).ne', (hW_pos c).ne']
    rwa [hrhs_eq] at hmul
  -- Step 3: Define `T^{(ℓ)}` and `T^{univ}`!
  have hts_ne : (typeSet m L).Nonempty := ⟨typeOf (fun _ => ⟨0, hL_pos⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hts_pos : (0 : ℝ) < ((typeSet m L).card : ℝ) := Nat.cast_pos.mpr hts_ne.card_pos
  let coeff : Fin (J + 1) → (Fin L → ℕ) → ℝ := fun ℓ c =>
    if supportFunc (H (m * (n₀ + 1) - 1)).B (proj_c ℓ c) ≤ 0 then 1
    else min 1 (Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) / supportFunc (H (m * (n₀ + 1) - 1)).B (proj_c ℓ c))
  have hcoeff_Icc : ∀ ℓ c, 0 ≤ coeff ℓ c ∧ coeff ℓ c ≤ 1 := fun ℓ c => by
    simp only [coeff]; split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · push Not at h
      exact ⟨le_min zero_le_one (div_nonneg (Real.exp_pos _).le h.le), min_le_left _ _⟩
  let T_grid : Fin (J + 1) → Matrix (Fin D_tot) (Fin D_tot) ℂ := fun ℓ =>
    ((((typeSet m L).card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ c ∈ typeSet m L, ((coeff ℓ c : ℝ) : ℂ) • proj_c ℓ c
  let T_univ : Matrix (Fin D_tot) (Fin D_tot) ℂ :=
    ((((J + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ ℓ : Fin (J + 1), T_grid ℓ
  -- Verify `T_univ ∈ EffectSet D_tot` and `supportFunc B T_univ ≤ exp(-m(n₀+1) r)`!
  have hT_grid_eff : ∀ ℓ, T_grid ℓ ∈ EffectSet D_tot := fun ℓ => by
    refine ⟨posSemidef_smul_real (posSemidef_finset_sum _ _ fun c _ =>
      posSemidef_smul_real (hProj_psd ℓ c) (hcoeff_Icc ℓ c).1) (inv_nonneg.mpr hts_pos.le), ?_⟩
    have hle1 : ∑ c ∈ typeSet m L, ((coeff ℓ c : ℝ) : ℂ) • proj_c ℓ c ≤ 1 := by
      rw [← hProj_sum ℓ, Matrix.le_iff, ← Finset.sum_sub_distrib]
      refine posSemidef_finset_sum _ _ fun c _ => ?_
      have hsub : proj_c ℓ c - ((coeff ℓ c : ℝ) : ℂ) • proj_c ℓ c = ((1 - coeff ℓ c : ℝ) : ℂ) • proj_c ℓ c := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [hsub]; exact posSemidef_smul_real (hProj_psd ℓ c) (by linarith [(hcoeff_Icc ℓ c).2])
    have hsc : ((((typeSet m L).card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ c ∈ typeSet m L, ((coeff ℓ c : ℝ) : ℂ) • proj_c ℓ c ≤
        ((((typeSet m L).card : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin D_tot) (Fin D_tot) ℂ) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact posSemidef_smul_real (Matrix.le_iff.mp hle1) (inv_nonneg.mpr hts_pos.le)
    refine le_trans hsc ?_
    rw [Matrix.le_iff]
    have hsub : (1 : Matrix (Fin D_tot) (Fin D_tot) ℂ) - ((((typeSet m L).card : ℝ)⁻¹ : ℝ) : ℂ) • 1 =
        ((1 - ((typeSet m L).card : ℝ)⁻¹ : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hsub]
    have h1le : (1 : ℝ) ≤ ((typeSet m L).card : ℝ) := Nat.one_le_cast.mpr hts_ne.card_pos
    exact posSemidef_smul_real Matrix.PosSemidef.one (by linarith [inv_le_one_of_one_le₀ h1le])
  have hT_univ_eff : T_univ ∈ EffectSet D_tot := by
    refine ⟨posSemidef_smul_real (posSemidef_finset_sum _ _ fun ℓ _ => (hT_grid_eff ℓ).1) (by positivity), ?_⟩
    have hsum_le : ∑ ℓ : Fin (J + 1), T_grid ℓ ≤ (((J + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin D_tot) (Fin D_tot) ℂ) := by
      have h1 : (((J + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin D_tot) (Fin D_tot) ℂ) =
          ∑ _ℓ : Fin (J + 1), (1 : Matrix (Fin D_tot) (Fin D_tot) ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
      rw [h1, Matrix.le_iff, ← Finset.sum_sub_distrib]
      exact posSemidef_finset_sum _ _ fun ℓ _ => Matrix.le_iff.mp (hT_grid_eff ℓ).2
    rw [Matrix.le_iff]
    have hJ1_pos : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by positivity
    have hsc := posSemidef_smul_real (Matrix.le_iff.mp hsum_le) (inv_nonneg.mpr hJ1_pos.le)
    rwa [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hJ1_pos.ne',
      Complex.ofReal_one, one_smul] at hsc
  have hT_univ_mu : supportFunc (H (m * (n₀ + 1) - 1)).B T_univ ≤ Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) := by
    unfold supportFunc
    refine csSup_le ((H (m * (n₀ + 1) - 1)).hB_ne.image _) ?_
    rintro _ ⟨σ, hσ, rfl⟩
    have hgrid_bd : ∀ ℓ : Fin (J + 1), trReal (T_grid ℓ) σ ≤ Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) := fun ℓ => by
      simp only [T_grid, trReal_smul_left]
      have htr_sum : trReal (∑ c ∈ typeSet m L, ((coeff ℓ c : ℝ) : ℂ) • proj_c ℓ c) σ =
          ∑ c ∈ typeSet m L, coeff ℓ c * trReal (proj_c ℓ c) σ := by
        simp only [trReal, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ => by simp [Matrix.smul_mul]
      rw [htr_sum]
      have hterm : ∀ c ∈ typeSet m L, coeff ℓ c * trReal (proj_c ℓ c) σ ≤ Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) := by
        intro c _
        have hbdd : BddAbove (trReal (proj_c ℓ c) '' (H (m * (n₀ + 1) - 1)).B) :=
          ((H (m * (n₀ + 1) - 1)).hB_comp.image (continuous_trReal_right _)).bddAbove
        have hle_sup : trReal (proj_c ℓ c) σ ≤ supportFunc (H (m * (n₀ + 1) - 1)).B (proj_c ℓ c) :=
          le_csSup hbdd ⟨σ, hσ, rfl⟩
        have htr_nn : 0 ≤ trReal (proj_c ℓ c) σ := trReal_nonneg (hProj_psd ℓ c) ((H (m * (n₀ + 1) - 1)).hB_sub hσ).1
        simp only [coeff]; split_ifs with h0
        · linarith [Real.exp_pos (-((m * (n₀ + 1) : ℕ) : ℝ) * r)]
        · push Not at h0
          calc min 1 (Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) / supportFunc (H (m * (n₀ + 1) - 1)).B (proj_c ℓ c)) *
                trReal (proj_c ℓ c) σ
              ≤ (Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) / supportFunc (H (m * (n₀ + 1) - 1)).B (proj_c ℓ c)) *
                supportFunc (H (m * (n₀ + 1) - 1)).B (proj_c ℓ c) :=
                mul_le_mul (min_le_right _ _) hle_sup htr_nn (div_nonneg (Real.exp_pos _).le h0.le)
            _ = Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) := div_mul_cancel₀ _ h0.ne'
      calc ((typeSet m L).card : ℝ)⁻¹ * ∑ c ∈ typeSet m L, coeff ℓ c * trReal (proj_c ℓ c) σ
          ≤ ((typeSet m L).card : ℝ)⁻¹ * ∑ _c ∈ typeSet m L, Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hts_pos.le)
        _ = Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hts_pos.ne', one_mul]
    simp only [T_univ, trReal_smul_left]
    have htr_sum : trReal (∑ ℓ : Fin (J + 1), T_grid ℓ) σ = ∑ ℓ : Fin (J + 1), trReal (T_grid ℓ) σ := by
      simp only [trReal, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rw [htr_sum]
    have hJ1_pos : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by positivity
    calc ((J + 1 : ℕ) : ℝ)⁻¹ * ∑ ℓ : Fin (J + 1), trReal (T_grid ℓ) σ
        ≤ ((J + 1 : ℕ) : ℝ)⁻¹ * ∑ _ℓ : Fin (J + 1), Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hgrid_bd ℓ) (inv_nonneg.mpr hJ1_pos.le)
      _ = Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hJ1_pos.ne', one_mul]
  refine ⟨T_univ, hT_univ_eff, hT_univ_mu, ?_⟩
  -- Step 4: By linearity of `trReal T_univ ·`, it suffices to prove the lower bound on product generators!
  set B_low : ℝ := Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * (blockHoeffding (n₀ + 1) K (H n₀).B r + ε_tol))
  have hconv_half : Convex ℝ { τ : Matrix (Fin D_tot) (Fin D_tot) ℂ | B_low ≤ trReal T_univ τ } := by
    intro τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab
    show B_low ≤ trReal T_univ (a • τ₁ + b • τ₂)
    have hsmul : ∀ (c : ℝ) (M : Matrix (Fin D_tot) (Fin D_tot) ℂ), c • M = ((c : ℝ) : ℂ) • M := fun _ _ => rfl
    rw [trReal_add_right, hsmul a τ₁, hsmul b τ₂, trReal_smul_right, trReal_smul_right]
    have h1 : B_low ≤ trReal T_univ τ₁ := hτ₁
    have h2 : B_low ≤ trReal T_univ τ₂ := hτ₂
    calc B_low = a * B_low + b * B_low := by linear_combination -B_low * hab
      _ ≤ a * trReal T_univ τ₁ + b * trReal T_univ τ₂ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  intro τ hτ
  refine convexHull_min ?_ hconv_half hτ
  rintro _ ⟨ρ_seq, hρ_seq, rfl⟩
  show B_low ≤ trReal T_univ (reindexMat e_tot (kronListMat m ρ_seq))
  -- Step 5: Exact-curve slope matching via `exists_diag_maximizer_Ioc`!
  let Λ_ex : ℝ → ℝ → ℝ := fun t u =>
    (1 / ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ))) *
      ∑ j : Fin m, Real.log (trReal (ρ_seq j) (matRpow (ω_curve t) u))
  have htr_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin m,
      ε ^ u ≤ trReal (ρ_seq j) (matRpow (ω_curve t) u) := by
    intro t ht u hu j
    have hlo := (hcurve_prop t ht).1.2
    have hpow : (((ε ^ u : ℝ) : ℂ)) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) ≤ matRpow (ω_curve t) u := by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [Real.rpow_zero, Complex.ofReal_one, one_smul,
          matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 hlo)]
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · rw [Real.rpow_one, matRpow_one (hcurve_prop t ht).1.1.1]; exact hlo
        · have hlh := loewner_heinz (posSemidef_smul_real Matrix.PosSemidef.one hε0.le)
            (hcurve_prop t ht).1.1.1 hlo hu0 hu1
          rwa [matRpow_smul Matrix.PosSemidef.one hε0 hu0 hu1, matRpow_one_matrix u] at hlh
    have htr := trReal_mono_right (hK_sub (hρ_seq j)).1 hpow
    rw [trReal_smul_right, trReal_one_right, (hK_sub (hρ_seq j)).2, Complex.one_re, mul_one] at htr
    exact htr
  -- Joint continuity of `(t, u) ↦ u * r - Λ_ex t u` on `[0, 1] × [0, 1]`!
  have hΛ_cont : ContinuousOn (fun p : ℝ × ℝ => p.2 * r - Λ_ex p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    -- Show `(t, u) ↦ trReal (ρ_seq j) (matRpow (ω_curve t) u)` is continuous on `[0, 1] × [0, 1]`!
    have htr_cont : ∀ j : Fin m, ContinuousOn (fun p : ℝ × ℝ => trReal (ρ_seq j) (matRpow (ω_curve p.1) p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      intro j ⟨t₀, u₀⟩ ⟨ht₀, hu₀⟩
      -- Triangle inequality: `|Tr(ρ ω(t)^u) - Tr(ρ ω(t₀)^u₀)| ≤ |Tr(ρ ω(t)^u) - Tr(ρ ω(t)^u₀)| + |Tr(ρ ω(t)^u₀) - Tr(ρ ω(t₀)^u₀)|`
      -- First term `≤ L_{n₀+1, ε} |u - u₀|`; second term `→ 0` as `t → t₀` by `1/2`-Hölder + Löwner-Heinz!
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro γ hγ
      have hω₀_pd := posDef_of_ge_smul_one hε0 (hcurve_prop t₀ ht₀).1.2
      set v₀ := trReal (ρ_seq j) (matRpow (ω_curve t₀) u₀)
      have hv₀_pos : 0 < v₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hε0 u₀) (htr_pos t₀ ht₀ u₀ hu₀ j)
      set η' : ℝ := min (1 / 2) (γ / (4 * (v₀ + 1)))
      have hη'_pos : 0 < η' := lt_min (by norm_num) (div_pos hγ (by positivity))
      set Lh := holderL (n₀ + 1) c₀ ε
      have hLh_pos : 0 < Lh := mul_pos (Real.exp_pos _) (lt_of_lt_of_le (Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hε0 |>.mpr (by linarith))) (le_max_right _ _))
      set δ_u : ℝ := γ / (4 * (Lh + 1))
      set δ_t : ℝ := (ε ^ 3 * η' ^ 2) / (Lh + 1)
      have hδ_u : 0 < δ_u := div_pos hγ (by positivity)
      have hδ_t : 0 < δ_t := div_pos (by positivity) (by positivity)
      have hopen : IsOpen {p : ℝ × ℝ | |p.1 - t₀| < δ_t ∧ |p.2 - u₀| < δ_u} :=
        (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
          (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
      have hnhds : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | |p.1 - t₀| < δ_t ∧ |p.2 - u₀| < δ_u} ∈
          nhdsWithin (t₀, u₀) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        inter_mem_nhdsWithin _ (hopen.mem_nhds ⟨by simpa using hδ_t, by simpa using hδ_u⟩)
      filter_upwards [hnhds] with ⟨t, u⟩ ⟨⟨ht, hu⟩, ⟨hdt, hdu⟩⟩
      -- Bound 1: `|Tr(ρ ω(t)^u) - Tr(ρ ω(t)^u₀)| ≤ Lh * |u - u₀| < γ / 4`!
      have hb1 : |trReal (ρ_seq j) (matRpow (ω_curve t) u) - trReal (ρ_seq j) (matRpow (ω_curve t) u₀)| ≤ Lh * |u - u₀| := by
        have hω := (hcurve_prop t ht).1
        have hω_hi := le_exp_c0_of_mem_posPolar (H n₀) hω.1
        -- Use eigenbasis of `ω_curve t` (same 10 lines as in Part 1)!
        set U : Matrix (Fin D₀) (Fin D₀) ℂ := ↑hω.1.1.isHermitian.eigenvectorUnitary
        have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hω.1.1.isHermitian.eigenvectorUnitary
        have hspec : ∀ i : Fin D₀, ε ≤ hω.1.1.isHermitian.eigenvalues i ∧
            hω.1.1.isHermitian.eigenvalues i ≤ Real.exp (((n₀ + 1 : ℕ) : ℝ) * c₀) := by
          intro i
          set v : Fin D₀ → ℂ := ⇑(hω.1.1.isHermitian.eigenvectorBasis i)
          have hv_norm : star v ⬝ᵥ v = 1 := by
            have hU := congrFun (congrFun (Unitary.coe_star_mul_self hω.1.1.isHermitian.eigenvectorUnitary) i) i
            simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply,
              Matrix.IsHermitian.eigenvectorUnitary_apply] at hU
            simpa [dotProduct, v, Pi.star_apply] using hU
          have hωv := hω.1.1.isHermitian.mulVec_eigenvectorBasis i
          have hlo := Complex.nonneg_iff.mp ((Matrix.le_iff.mp hω.2).dotProduct_mulVec_nonneg v)
          have hhi := Complex.nonneg_iff.mp ((Matrix.le_iff.mp hω_hi).dotProduct_mulVec_nonneg v)
          rw [Matrix.sub_mulVec, dotProduct_sub, hωv, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_smul, dotProduct_smul, hv_norm, Complex.real_smul, smul_eq_mul, mul_one, mul_one] at hlo hhi
          have hlo' : 0 ≤ hω.1.1.isHermitian.eigenvalues i - ε := by
            have h := hlo.1; simpa [Complex.sub_re, Complex.ofReal_re] using h
          have hhi' : 0 ≤ Real.exp (((n₀ + 1 : ℕ) : ℝ) * c₀) - hω.1.1.isHermitian.eigenvalues i := by
            have h := hhi.1; simp only [Complex.sub_re, Complex.ofReal_re] at h; exact h
          exact ⟨by linarith, by linarith⟩
        have hpow_eq : ∀ s : ℝ, matRpow (ω_curve t) s =
            U * Matrix.diagonal (fun i : Fin D₀ => (((hω.1.1.isHermitian.eigenvalues i) ^ s : ℝ) : ℂ)) * Uᴴ := fun s => by
          simp only [matRpow, hω.1.1.isHermitian, ↓reduceDIte]
          congr 2; ext i k; by_cases hik : i = k
          · subst hik; simp [Matrix.diagonal_apply_eq, not_le.mpr (lt_of_lt_of_le hε0 (hspec i).1)]
          · simp [Matrix.diagonal_apply_ne _ hik]
        have hbd_i : ∀ i : Fin D₀, |(hω.1.1.isHermitian.eigenvalues i) ^ u -
            (hω.1.1.isHermitian.eigenvalues i) ^ u₀| ≤ Lh * |u - u₀| := fun i => by
          simpa [Lh, holderL, Real.log_exp] using
            rpow_lipschitz_on_Icc hε0 (by linarith) (Real.one_le_exp (by positivity))
              (hspec i).1 (hspec i).2 hu hu₀
        have h1_mat : ((Lh * |u - u₀| : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) =
            U * Matrix.diagonal (fun _ : Fin D₀ => ((Lh * |u - u₀| : ℝ) : ℂ)) * Uᴴ := by
          rw [show Matrix.diagonal (fun _ : Fin D₀ => ((Lh * |u - u₀| : ℝ) : ℂ)) =
            ((Lh * |u - u₀| : ℝ) : ℂ) • 1 by ext i k; by_cases h : i = k <;> simp [h],
            Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
        have hle_pos : matRpow (ω_curve t) u - matRpow (ω_curve t) u₀ ≤ ((Lh * |u - u₀| : ℝ) : ℂ) • 1 := by
          rw [Matrix.le_iff]
          have heq : ((Lh * |u - u₀| : ℝ) : ℂ) • 1 - (matRpow (ω_curve t) u - matRpow (ω_curve t) u₀) =
              U * Matrix.diagonal (fun i => (((Lh * |u - u₀| - ((hω.1.1.isHermitian.eigenvalues i) ^ u -
                (hω.1.1.isHermitian.eigenvalues i) ^ u₀) : ℝ) : ℂ))) * Uᴴ := by
            rw [h1_mat, hpow_eq u, hpow_eq u₀, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext i k; by_cases h : i = k <;> simp [h]
          rw [heq]; exact (Matrix.posSemidef_diagonal_iff.mpr fun i =>
            Complex.nonneg_iff.mpr ⟨by simp; linarith [(abs_le.mp (hbd_i i)).2], by simp⟩).mul_mul_conjTranspose_same U
        have hle_neg : matRpow (ω_curve t) u₀ - matRpow (ω_curve t) u ≤ ((Lh * |u - u₀| : ℝ) : ℂ) • 1 := by
          rw [Matrix.le_iff]
          have heq : ((Lh * |u - u₀| : ℝ) : ℂ) • 1 - (matRpow (ω_curve t) u₀ - matRpow (ω_curve t) u) =
              U * Matrix.diagonal (fun i => (((Lh * |u - u₀| - ((hω.1.1.isHermitian.eigenvalues i) ^ u₀ -
                (hω.1.1.isHermitian.eigenvalues i) ^ u) : ℝ) : ℂ))) * Uᴴ := by
            rw [h1_mat, hpow_eq u, hpow_eq u₀, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext i k; by_cases h : i = k <;> simp [h]
          rw [heq]; exact (Matrix.posSemidef_diagonal_iff.mpr fun i =>
            Complex.nonneg_iff.mpr ⟨by simp; linarith [(abs_le.mp (hbd_i i)).1], by simp⟩).mul_mul_conjTranspose_same U
        have htr1 := trReal_mono_right (hK_sub (hρ_seq j)).1 hle_pos
        have htr2 := trReal_mono_right (hK_sub (hρ_seq j)).1 hle_neg
        rw [trReal_sub_right, trReal_smul_right, trReal_one_right, (hK_sub (hρ_seq j)).2, Complex.one_re, mul_one] at htr1 htr2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      -- Bound 2: `|Tr(ρ ω(t)^u₀) - Tr(ρ ω(t₀)^u₀)| ≤ η' * (3/2) * v₀ < γ / 2` via `1/2`-Hölder + Löwner-Heinz!
      have hfrob_le : Real.sqrt (frobNormSq (ω_curve t - ω_curve t₀)) ≤ ε * η' := by
        have hh := hcurve_hol t ht t₀ ht₀
        refine le_trans hh (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        have h1 : (Lh / ε) * |t - t₀| ≤ (Lh / ε) * δ_t :=
          mul_le_mul_of_nonneg_left hdt.le (div_nonneg hLh_pos.le hε0.le)
        have h2 : (Lh / ε) * δ_t ≤ (ε * η') ^ 2 := by
          simp only [δ_t]
          have : (Lh / ε) * (ε ^ 3 * η' ^ 2 / (Lh + 1)) = (Lh / (Lh + 1)) * (ε * η') ^ 2 := by
            field_simp [hε0.ne', (by positivity : Lh + 1 ≠ 0)]
          rw [this]
          exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))
        exact le_trans h1 h2
      have hω1 : ω_curve t ≤ ((1 + η' : ℝ) : ℂ) • ω_curve t₀ := by
        rw [Matrix.le_iff]
        have ha := Matrix.le_iff.mp (hermitian_le_sqrt_frobNormSq ((hcurve_prop t ht).1.1.1.isHermitian.sub (hcurve_prop t₀ ht₀).1.1.1.isHermitian))
        have hb : (((ε * η' : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) - (ω_curve t - ω_curve t₀)).PosSemidef := by
          have hdiff : ((ε * η' : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) - (ω_curve t - ω_curve t₀) =
              (((ε * η' - Real.sqrt (frobNormSq (ω_curve t - ω_curve t₀)) : ℝ) : ℂ) • 1) +
              (((Real.sqrt (frobNormSq (ω_curve t - ω_curve t₀)) : ℝ) : ℂ) • 1 - (ω_curve t - ω_curve t₀)) := by
            ext i k; simp; ring
          rw [hdiff]; exact (posSemidef_smul_real Matrix.PosSemidef.one (by linarith)).add ha
        have hc : (((η' : ℝ) : ℂ) • ω_curve t₀ - ((ε * η' : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)).PosSemidef := by
          have hEq : ((η' : ℝ) : ℂ) • ω_curve t₀ - ((ε * η' : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) =
              ((η' : ℝ) : ℂ) • (ω_curve t₀ - ((ε : ℝ) : ℂ) • 1) := by ext i k; simp; ring
          rw [hEq]; exact posSemidef_smul_real (Matrix.le_iff.mp (hcurve_prop t₀ ht₀).1.2) hη'_pos.le
        have hsum : ((1 + η' : ℝ) : ℂ) • ω_curve t₀ - ω_curve t =
            (((η' : ℝ) : ℂ) • ω_curve t₀ - ((ε * η' : ℝ) : ℂ) • 1) + (((ε * η' : ℝ) : ℂ) • 1 - (ω_curve t - ω_curve t₀)) := by
          ext i k; simp; ring
        rw [hsum]; exact hc.add hb
      have hω2 : ω_curve t₀ ≤ ((1 + η' : ℝ) : ℂ) • ω_curve t := by
        rw [Matrix.le_iff]
        have hfrob_sym : Real.sqrt (frobNormSq (ω_curve t₀ - ω_curve t)) ≤ ε * η' := by
          have heq : frobNormSq (ω_curve t₀ - ω_curve t) = frobNormSq (ω_curve t - ω_curve t₀) := by
            simp only [frobNormSq, Matrix.sub_apply]; refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun k _ => by rw [norm_sub_rev]
          rwa [heq]
        have ha := Matrix.le_iff.mp (hermitian_le_sqrt_frobNormSq ((hcurve_prop t₀ ht₀).1.1.1.isHermitian.sub (hcurve_prop t ht).1.1.1.isHermitian))
        have hb : (((ε * η' : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) - (ω_curve t₀ - ω_curve t)).PosSemidef := by
          have hdiff : ((ε * η' : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) - (ω_curve t₀ - ω_curve t) =
              (((ε * η' - Real.sqrt (frobNormSq (ω_curve t₀ - ω_curve t)) : ℝ) : ℂ) • 1) +
              (((Real.sqrt (frobNormSq (ω_curve t₀ - ω_curve t)) : ℝ) : ℂ) • 1 - (ω_curve t₀ - ω_curve t)) := by
            ext i k; simp; ring
          rw [hdiff]; exact (posSemidef_smul_real Matrix.PosSemidef.one (by linarith)).add ha
        have hc : (((η' : ℝ) : ℂ) • ω_curve t - ((ε * η' : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)).PosSemidef := by
          have hEq : ((η' : ℝ) : ℂ) • ω_curve t - ((ε * η' : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) =
              ((η' : ℝ) : ℂ) • (ω_curve t - ((ε : ℝ) : ℂ) • 1) := by ext i k; simp; ring
          rw [hEq]; exact posSemidef_smul_real (Matrix.le_iff.mp (hcurve_prop t ht).1.2) hη'_pos.le
        have hsum : ((1 + η' : ℝ) : ℂ) • ω_curve t - ω_curve t₀ =
            (((η' : ℝ) : ℂ) • ω_curve t - ((ε * η' : ℝ) : ℂ) • 1) + (((ε * η' : ℝ) : ℂ) • 1 - (ω_curve t₀ - ω_curve t)) := by
          ext i k; simp; ring
        rw [hsum]; exact hc.add hb
      have hpow1 : matRpow (ω_curve t) u₀ ≤ (((1 + η') ^ u₀ : ℝ) : ℂ) • matRpow (ω_curve t₀) u₀ := by
        rcases eq_or_lt_of_le hu₀.1 with hu0 | hu_pos
        · have h0 : u₀ = 0 := hu0.symm
          rw [h0, Real.rpow_zero, Complex.ofReal_one, one_smul,
            matRpow_zero_of_posDef hω₀_pd, matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 (hcurve_prop t ht).1.2)]
        · rcases eq_or_lt_of_le hu₀.2 with hu1 | hu_lt
          · subst hu1
            rw [Real.rpow_one, matRpow_one (hcurve_prop t₀ ht₀).1.1.1,
              matRpow_one (hcurve_prop t ht).1.1.1]; exact hω1
          · have hlh := loewner_heinz (hcurve_prop t ht).1.1.1 (posSemidef_smul_real (hcurve_prop t₀ ht₀).1.1.1 (by linarith)) hω1 hu_pos hu_lt
            rwa [matRpow_smul (hcurve_prop t₀ ht₀).1.1.1 (by linarith : 0 < 1 + η') hu_pos hu_lt] at hlh
      have hpow2 : matRpow (ω_curve t₀) u₀ ≤ (((1 + η') ^ u₀ : ℝ) : ℂ) • matRpow (ω_curve t) u₀ := by
        rcases eq_or_lt_of_le hu₀.1 with hu0 | hu_pos
        · have h0 : u₀ = 0 := hu0.symm
          rw [h0, Real.rpow_zero, Complex.ofReal_one, one_smul,
            matRpow_zero_of_posDef hω₀_pd, matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 (hcurve_prop t ht).1.2)]
        · rcases eq_or_lt_of_le hu₀.2 with hu1 | hu_lt
          · subst hu1
            rw [Real.rpow_one, matRpow_one (hcurve_prop t₀ ht₀).1.1.1,
              matRpow_one (hcurve_prop t ht).1.1.1]; exact hω2
          · have hlh := loewner_heinz (hcurve_prop t₀ ht₀).1.1.1 (posSemidef_smul_real (hcurve_prop t ht).1.1.1 (by linarith)) hω2 hu_pos hu_lt
            rwa [matRpow_smul (hcurve_prop t ht).1.1.1 (by linarith : 0 < 1 + η') hu_pos hu_lt] at hlh
      have htr1 := trReal_mono_right (hK_sub (hρ_seq j)).1 hpow1
      have htr2 := trReal_mono_right (hK_sub (hρ_seq j)).1 hpow2
      rw [trReal_smul_right] at htr1 htr2
      have hpow_le : (1 + η') ^ u₀ ≤ 1 + η' :=
        le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hu₀.2) (by rw [Real.rpow_one])
      have hη'_bd : η' * (v₀ + 1) ≤ γ / 4 := by
        have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (γ / (4 * (v₀ + 1)))) (by positivity : 0 ≤ v₀ + 1)
        have h2 : γ / (4 * (v₀ + 1)) * (v₀ + 1) = γ / 4 := by field_simp [(by positivity : v₀ + 1 ≠ 0)]
        linarith
      have hη'_half : η' ≤ 1 / 2 := min_le_left _ _
      have hvt_nn : 0 ≤ trReal (ρ_seq j) (matRpow (ω_curve t) u₀) :=
        trReal_nonneg (hK_sub (hρ_seq j)).1 (matRpow_posSemidef _ _)
      have hdu_bd : Lh * |u - u₀| < γ / 4 := by
        have h1 : Lh * |u - u₀| < Lh * δ_u := mul_lt_mul_of_pos_left hdu hLh_pos
        have h2 : Lh * δ_u ≤ γ / 4 := by
          simp only [δ_u]
          have : Lh * (γ / (4 * (Lh + 1))) = (Lh / (Lh + 1)) * (γ / 4) := by
            field_simp [(by positivity : Lh + 1 ≠ 0)]
          rw [this]; exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        linarith
      rw [Real.dist_eq, abs_lt]
      have h1 := (abs_le.mp hb1).1
      have h2 := (abs_le.mp hb1).2
      constructor <;> nlinarith
    -- Compose with `Real.log` and sum over `j : Fin m`!
    refine (continuousOn_snd.mul continuousOn_const).sub (continuousOn_const.mul ?_)
    have hlog_c : ∀ j : Fin m, ContinuousOn (fun p : ℝ × ℝ => Real.log (trReal (ρ_seq j) (matRpow (ω_curve p.1) p.2)))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := fun j =>
      ContinuousOn.log (htr_cont j) fun p hp =>
        (lt_of_lt_of_le (Real.rpow_pos_of_pos hε0 p.2) (htr_pos p.1 hp.1 p.2 hp.2 j)).ne'
    have hfin_sum : ∀ s : Finset (Fin m), ContinuousOn
        (fun p : ℝ × ℝ => ∑ j ∈ s, Real.log (trReal (ρ_seq j) (matRpow (ω_curve p.1) p.2)))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a t ha ih =>
          exact ((hlog_c a).add ih).congr fun p _ => by simp [Finset.sum_insert ha]
    exact hfin_sum Finset.univ
  -- Concavity of `u ↦ u * r - Λ_ex t u` on `[0, 1]` (via Hölder's inequality for `u ↦ log Tr(ρ ω^u)`!)
  have hΛ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => u * r - Λ_ex t u) := by
    intro t ht
    have hlog_conv : ∀ j : Fin m, ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun u => Real.log (trReal (ρ_seq j) (matRpow (ω_curve t) u))) := by
      intro j
      refine ⟨convex_Icc 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          rw [ha1]; simp
        · -- Write `Tr(ρ ω^u) = ∑ i, p_i * λ_i^u` in the eigenbasis of `ω_curve t`, and apply Hölder!
          have hω := (hcurve_prop t ht).1
          set U : Matrix (Fin D₀) (Fin D₀) ℂ := ↑hω.1.1.isHermitian.eigenvectorUnitary
          let lam : Fin D₀ → ℝ := hω.1.1.isHermitian.eigenvalues
          have hlam_pos : ∀ i, 0 < lam i := fun i => (posDef_of_ge_smul_one hε0 hω.2).eigenvalues_pos i
          let p_wt : Fin D₀ → ℝ := fun i => ((Uᴴ * ρ_seq j * U) i i).re
          have hp_nn : ∀ i, 0 ≤ p_wt i := fun i => by
            have hpsd := (hK_sub (hρ_seq j)).1.conjTranspose_mul_mul_same U
            have h := Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (Pi.single i 1))
            have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ * ρ_seq j * U).mulVec (Pi.single i 1) =
                (Uᴴ * ρ_seq j * U) i i := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            rw [heq] at h; exact h.1
          have htr_eq : ∀ u : ℝ, trReal (ρ_seq j) (matRpow (ω_curve t) u) = ∑ i : Fin D₀, p_wt i * (lam i) ^ u := fun u => by
            simp only [trReal, matRpow, hω.1.1.isHermitian, ↓reduceDIte, Matrix.star_eq_conjTranspose]
            have hcyc : (ρ_seq j * (U * Matrix.diagonal (fun i : Fin D₀ =>
                ((if lam i ≤ 0 then 0 else (lam i) ^ u : ℝ) : ℂ)) * Uᴴ)).trace =
                ((Uᴴ * ρ_seq j * U) * Matrix.diagonal (fun i : Fin D₀ =>
                ((if lam i ≤ 0 then 0 else (lam i) ^ u : ℝ) : ℂ))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
            rw [hcyc]
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr (hlam_pos i))]
            simp [p_wt, U, Complex.mul_re]
          rw [htr_eq (a * u₁ + b * u₂), htr_eq u₁, htr_eq u₂]
          have hS1_pos : 0 < ∑ i : Fin D₀, p_wt i * (lam i) ^ u₁ := by
            rw [← htr_eq u₁]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos hε0 u₁) (htr_pos t ht u₁ hu₁ j)
          have hS2_pos : 0 < ∑ i : Fin D₀, p_wt i * (lam i) ^ u₂ := by
            rw [← htr_eq u₂]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos hε0 u₂) (htr_pos t ht u₂ hu₂ j)
          have hholder : ∑ i : Fin D₀, p_wt i * (lam i) ^ (a * u₁ + b * u₂) ≤
              (∑ i : Fin D₀, p_wt i * (lam i) ^ u₁) ^ a * (∑ i : Fin D₀, p_wt i * (lam i) ^ u₂) ^ b := by
            have hconj : (1 / a).HolderConjugate (1 / b) :=
              Real.holderConjugate_iff.mpr ⟨(one_lt_one_div ha_pos (by linarith)), by simp [hab]⟩
            have hle := Real.inner_le_Lp_mul_Lq Finset.univ
              (fun i : Fin D₀ => (p_wt i * (lam i) ^ u₁) ^ a)
              (fun i : Fin D₀ => (p_wt i * (lam i) ^ u₂) ^ b) hconj
            simp only [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (hp_nn _) (Real.rpow_nonneg (hlam_pos _).le _)) _)] at hle
            have hlhs : ∑ i : Fin D₀, (p_wt i * (lam i) ^ u₁) ^ a * (p_wt i * (lam i) ^ u₂) ^ b =
                ∑ i : Fin D₀, p_wt i * (lam i) ^ (a * u₁ + b * u₂) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Real.mul_rpow (hp_nn i) (Real.rpow_nonneg (hlam_pos i).le _),
                Real.mul_rpow (hp_nn i) (Real.rpow_nonneg (hlam_pos i).le _),
                ← Real.rpow_mul (hlam_pos i).le, ← Real.rpow_mul (hlam_pos i).le]
              calc (p_wt i) ^ a * (lam i) ^ (u₁ * a) * ((p_wt i) ^ b * (lam i) ^ (u₂ * b))
                  = ((p_wt i) ^ a * (p_wt i) ^ b) * ((lam i) ^ (u₁ * a) * (lam i) ^ (u₂ * b)) := by ring
                _ = p_wt i * (lam i) ^ (a * u₁ + b * u₂) := by
                    congr 1
                    · rcases eq_or_lt_of_le (hp_nn i) with hp0 | hp_pos
                      · rw [← hp0, Real.zero_rpow ha_pos.ne', zero_mul]
                      · rw [← Real.rpow_add hp_pos, hab, Real.rpow_one]
                    · rw [← Real.rpow_add (hlam_pos i)]; congr 1; ring
            have hr1 : (∑ i : Fin D₀, ((p_wt i * (lam i) ^ u₁) ^ a) ^ (1 / a)) ^ (1 / (1 / a)) =
                (∑ i : Fin D₀, p_wt i * (lam i) ^ u₁) ^ a := by
              simp only [one_div_one_div]
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Real.rpow_mul (mul_nonneg (hp_nn i) (Real.rpow_nonneg (hlam_pos i).le _)),
                mul_one_div_cancel ha_pos.ne', Real.rpow_one]
            have hr2 : (∑ i : Fin D₀, ((p_wt i * (lam i) ^ u₂) ^ b) ^ (1 / b)) ^ (1 / (1 / b)) =
                (∑ i : Fin D₀, p_wt i * (lam i) ^ u₂) ^ b := by
              simp only [one_div_one_div]
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Real.rpow_mul (mul_nonneg (hp_nn i) (Real.rpow_nonneg (hlam_pos i).le _)),
                mul_one_div_cancel hb_pos.ne', Real.rpow_one]
            rw [hlhs, hr1, hr2] at hle; exact hle
          have hlog := Real.log_le_log (by
            rw [← htr_eq (a * u₁ + b * u₂)]
            exact lt_of_lt_of_le (Real.rpow_pos_of_pos hε0 _) (htr_pos t ht _ (convex_Icc 0 1 hu₁ hu₂ ha hb hab) j)) hholder
          rw [Real.log_mul (Real.rpow_pos_of_pos hS1_pos a).ne' (Real.rpow_pos_of_pos hS2_pos b).ne',
            Real.log_rpow hS1_pos, Real.log_rpow hS2_pos] at hlog
          exact hlog
    refine ⟨convex_Icc 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, Λ_ex]
    have hsum_conv : ∑ j : Fin m, Real.log (trReal (ρ_seq j) (matRpow (ω_curve t) (a * u₁ + b * u₂))) ≤
        a * ∑ j : Fin m, Real.log (trReal (ρ_seq j) (matRpow (ω_curve t) u₁)) +
        b * ∑ j : Fin m, Real.log (trReal (ρ_seq j) (matRpow (ω_curve t) u₂)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => (hlog_conv j).2 hu₁ hu₂ ha hb hab
    have hmn_inv : 0 ≤ 1 / ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_conv hmn_inv
    nlinarith
  -- Strict monotonicity at `t = 0`: `ω_curve 0 = ε • 1`, so `Λ_ex 0 u = u * (log ε) / (n₀ + 1)`!
  have h0_strict : ∀ u ∈ Set.Icc (0 : ℝ) 1, u < 1 → 0 * r - Λ_ex 0 0 < 1 * r - Λ_ex 0 1 ∧
      u * r - Λ_ex 0 u < 1 * r - Λ_ex 0 1 := by
    intro u hu hu1
    have hΛ0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, Λ_ex 0 s = s * (Real.log ε / ((n₀ + 1 : ℕ) : ℝ)) := fun s hs => by
      simp only [Λ_ex, hcurve0]
      have htr : ∀ j : Fin m, trReal (ρ_seq j) (matRpow (((ε : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)) s) = ε ^ s := fun j => by
        have hpow : matRpow (((ε : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)) s = ((ε ^ s : ℝ) : ℂ) • 1 := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · rw [Real.rpow_zero, Complex.ofReal_one, one_smul, matRpow_zero_of_posDef (posDef_smul_one hε0)]
          · rcases eq_or_lt_of_le hs.2 with rfl | hs1
            · rw [Real.rpow_one, matRpow_one (posSemidef_smul_real Matrix.PosSemidef.one hε0.le)]
            · rw [matRpow_smul Matrix.PosSemidef.one hε0 hs0 hs1, matRpow_one_matrix s]
        rw [hpow, trReal_smul_right, trReal_one_right, (hK_sub (hρ_seq j)).2, Complex.one_re, mul_one]
      simp_rw [htr, Real.log_rpow hε0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hm_ne, hn₀_pos.ne']
    rw [hΛ0 0 ⟨le_rfl, zero_le_one⟩, hΛ0 1 ⟨zero_le_one, le_rfl⟩, hΛ0 u hu]
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 (by linarith)
    have hslope : 0 < r - Real.log ε / ((n₀ + 1 : ℕ) : ℝ) := by
      have : Real.log ε / ((n₀ + 1 : ℕ) : ℝ) < 0 := div_neg_of_neg_of_pos hlog_neg hn₀_pos
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨t_star, ht_star, ht_star_max⟩ :=
    exists_diag_maximizer_Ioc (fun t u => u * r - Λ_ex t u) hΛ_cont hΛ_conc (fun u hu hu1 => (h0_strict u hu hu1).2)
  -- Step 6: Approximation quality `eq:eps-approx`: `t_star * r - Λ_ex t_star t_star ≤ blockHoeffding + δ₁`!
  have hdiag_ub : t_star * r - Λ_ex t_star t_star ≤ blockHoeffding (n₀ + 1) K (H n₀).B r + δ₁ := by
    -- Show for EVERY `t ∈ (0, 1)`, `inf_{τ ∈ K} Tr(τ ω_curve(t)^t) ≥ (1 - ε(1 + C_frob)) * exp((n₀+1) blockPhi(t))`!
    have heps_approx : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        blockPhi (n₀ + 1) K (H n₀).B t - δ₁ ≤
          (1 / ((n₀ + 1 : ℕ) : ℝ)) * Real.log (sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K)) := by
      intro t ht
      have hsup_ge1 : 1 ≤ sSup ((fun ω => sInf ((fun τ => trReal τ (matRpow ω t)) '' K)) '' posPolar (H n₀).B) := by
        have hbdd : BddAbove ((fun ω => sInf ((fun τ => trReal τ (matRpow ω t)) '' K)) '' posPolar (H n₀).B) := by
          refine ⟨Real.exp (((n₀ + 1 : ℕ) : ℝ) * c₀), ?_⟩
          rintro _ ⟨ω, hω, rfl⟩
          obtain ⟨τ₀, hτ₀⟩ := hK_ne
          have hbdd_τ : BddBelow ((fun τ => trReal τ (matRpow ω t)) '' K) :=
            ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact trReal_nonneg (hK_sub hτ).1 (matRpow_posSemidef _ _)⟩
          refine le_trans (csInf_le hbdd_τ ⟨τ₀, hτ₀, rfl⟩) ?_
          have hω_le := le_exp_c0_of_mem_posPolar (H n₀) hω
          have hpow := loewner_heinz hω.1 (posSemidef_smul_real Matrix.PosSemidef.one (Real.exp_pos _).le) hω_le ht.1 ht.2
          rw [matRpow_smul Matrix.PosSemidef.one (Real.exp_pos _) ht.1 ht.2, matRpow_one_matrix t, ← Real.exp_mul] at hpow
          have htr := trReal_mono_right (hK_sub hτ₀).1 hpow
          rw [trReal_smul_right, trReal_one_right, (hK_sub hτ₀).2, Complex.one_re, mul_one] at htr
          exact le_trans htr (Real.exp_le_exp.mpr (mul_le_of_le_one_right (mul_nonneg hn₀_pos.le hc₀) ht.2.le))
        have h1_val : sInf ((fun τ => trReal τ (matRpow (1 : Matrix (Fin D₀) (Fin D₀) ℂ) t)) '' K) = 1 := by
          have himg : (fun τ => trReal τ (matRpow (1 : Matrix (Fin D₀) (Fin D₀) ℂ) t)) '' K = {1} := by
            ext x; constructor
            · rintro ⟨τ, hτ, rfl⟩; dsimp only; rw [matRpow_one_matrix t, trReal_one_right, (hK_sub hτ).2]; simp
            · rintro rfl; obtain ⟨τ, hτ⟩ := hK_ne
              exact ⟨τ, hτ, by dsimp only; rw [matRpow_one_matrix t, trReal_one_right, (hK_sub hτ).2]; simp⟩
          rw [himg, csInf_singleton]
        rw [← h1_val]
        exact le_csSup hbdd ⟨1, one_mem_posPolar (H n₀), rfl⟩
      -- For every `ω ∈ posPolar (H n₀).B`, `ω_tilde := (1 - ε) ω + ε • 1 ∈ regPolarSet (H n₀).B ε`!
      have hpoint_ω : ∀ ω ∈ posPolar (H n₀).B,
          (1 - ε) * sInf ((fun τ => trReal τ (matRpow ω t)) '' K) - ε * C_frob ≤
            sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K) := by
        intro ω hω
        set ω_t : Matrix (Fin D₀) (Fin D₀) ℂ := ((1 - ε : ℝ) : ℂ) • ω + ((ε : ℝ) : ℂ) • 1
        have hωt_mem : ω_t ∈ regPolarSet (H n₀).B ε := by
          refine ⟨?_, ?_⟩
          · change (1 - ε) • ω + ε • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) ∈ posPolar (H n₀).B
            exact (posPolar_convex_compact (H n₀)).1 hω (one_mem_posPolar (H n₀)) (by linarith) hε0.le (by ring)
          · rw [Matrix.le_iff]
            have hsub : ω_t - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) = ((1 - ε : ℝ) : ℂ) • ω := by
              ext i k; simp [ω_t]
            rw [hsub]; exact posSemidef_smul_real hω.1 (by linarith)
        have hqg := (hcurve_prop t ⟨ht.1.le, ht.2.le⟩).2 ω_t hωt_mem
        unfold regPolarObj at hqg
        -- `frobNormSq ω_t ≤ C_frob` (since `0 ≤ ω_t ≤ exp((n₀+1)c₀) • 1`, every eigenvalue `≤ exp((n₀+1)c₀)`, so `‖ω_t‖_F² ≤ D₀ exp(2(n₀+1)c₀) = C_frob`!)
        have hfrob_le : frobNormSq ω_t ≤ C_frob := by
          have hhi := le_exp_c0_of_mem_posPolar (H n₀) hωt_mem.1
          rw [frobNormSq_eq_trReal, hωt_mem.1.1.isHermitian.eq]
          have h1 := trReal_mono_right hωt_mem.1.1 hhi
          rw [trReal_smul_right] at h1
          have h2 := trReal_mono_left Matrix.PosSemidef.one hhi
          rw [trReal_smul_left, trReal_one_right, trReal_one_right, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, ← trReal_one_right] at h2
          calc trReal ω_t ω_t ≤ Real.exp (((n₀ + 1 : ℕ) : ℝ) * c₀) * trReal ω_t 1 := h1
            _ ≤ Real.exp (((n₀ + 1 : ℕ) : ℝ) * c₀) * (Real.exp (((n₀ + 1 : ℕ) : ℝ) * c₀) * (D₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
            _ = C_frob := by
                simp only [C_frob, D₀]; rw [show 2 * ((n₀ + 1 : ℕ) : ℝ) * c₀ =
                  ((n₀ + 1 : ℕ) : ℝ) * c₀ + ((n₀ + 1 : ℕ) : ℝ) * c₀ by ring, Real.exp_add]; ring
        -- `(1 - ε) * matRpow ω t ≤ ((1 - ε)^t) * matRpow ω t = matRpow ((1 - ε) ω) t ≤ matRpow ω_t t`!
        have hpow_ge : ((1 - ε : ℝ) : ℂ) • matRpow ω t ≤ matRpow ω_t t := by
          have h1 : ((1 - ε : ℝ) : ℂ) • ω ≤ ω_t := by
            rw [Matrix.le_iff]
            have hsub : ω_t - ((1 - ε : ℝ) : ℂ) • ω = ((ε : ℝ) : ℂ) • 1 := by ext i k; simp [ω_t]
            rw [hsub]; exact posSemidef_smul_real Matrix.PosSemidef.one hε0.le
          have hlh := loewner_heinz (posSemidef_smul_real hω.1 (by linarith)) hωt_mem.1.1 h1 ht.1 ht.2
          rw [matRpow_smul hω.1 (by linarith : 0 < 1 - ε) ht.1 ht.2] at hlh
          refine le_trans ?_ hlh
          rw [Matrix.le_iff]
          have hsub : (((1 - ε) ^ t : ℝ) : ℂ) • matRpow ω t - ((1 - ε : ℝ) : ℂ) • matRpow ω t =
              ((((1 - ε) ^ t - (1 - ε) : ℝ) : ℂ)) • matRpow ω t := by
            rw [← sub_smul, ← Complex.ofReal_sub]
          rw [hsub]
          have hpow_le1 : 1 - ε ≤ (1 - ε) ^ t := by
            calc 1 - ε = (1 - ε) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (1 - ε) ^ t := Real.rpow_le_rpow_of_exponent_ge (by linarith [hε_lt_half]) (by linarith [hε0]) ht.2.le
          exact posSemidef_smul_real (matRpow_posSemidef ω t) (by linarith)
        have hg_ge : (1 - ε) * sInf ((fun τ => trReal τ (matRpow ω t)) '' K) ≤
            sInf ((fun τ => trReal τ (matRpow ω_t t)) '' K) := by
          refine le_csInf (hK_ne.image _) ?_; rintro _ ⟨τ, hτ, rfl⟩
          have hbdd_τ : BddBelow ((fun τ => trReal τ (matRpow ω t)) '' K) :=
            ⟨0, by rintro _ ⟨τ', hτ', rfl⟩; exact trReal_nonneg (hK_sub hτ').1 (matRpow_posSemidef _ _)⟩
          have htr := trReal_mono_right (hK_sub hτ).1 hpow_ge
          rw [trReal_smul_right] at htr
          exact le_trans (mul_le_mul_of_nonneg_left (csInf_le hbdd_τ ⟨τ, hτ, rfl⟩) (by linarith)) htr
        nlinarith [frobNormSq_nonneg (ω_t - ω_curve t), frobNormSq_nonneg (ω_curve t)]
      -- Take `sSup` over `ω ∈ posPolar (H n₀).B`!
      set S_sup := sSup ((fun ω => sInf ((fun τ => trReal τ (matRpow ω t)) '' K)) '' posPolar (H n₀).B)
      have hS_le : (1 - ε) * S_sup - ε * C_frob ≤ sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K) := by
        have h1 : S_sup ≤ (sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K) + ε * C_frob) / (1 - ε) := by
          refine csSup_le ⟨_, 1, one_mem_posPolar (H n₀), rfl⟩ ?_
          rintro _ ⟨ω, hω, rfl⟩
          rw [le_div_iff₀ (by linarith : 0 < 1 - ε)]; linarith [hpoint_ω ω hω]
        have := (le_div_iff₀ (by linarith : 0 < 1 - ε)).mp h1; linarith
      have hprod_le : (1 - ε * (1 + C_frob)) * S_sup ≤ sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K) := by
        have hS1 : 1 ≤ S_sup := hsup_ge1
        have hεC : 0 ≤ ε * C_frob := mul_nonneg hε0.le hC_nn
        have hmul : ε * C_frob ≤ ε * C_frob * S_sup := le_mul_of_one_le_right hεC hS1
        linarith [show (1 - ε * (1 + C_frob)) * S_sup = (1 - ε) * S_sup - ε * C_frob * S_sup by ring]
      have hS_pos : 0 < S_sup := lt_of_lt_of_le zero_lt_one hsup_ge1
      have hlog := Real.log_le_log (mul_pos h1_sub_pos hS_pos) hprod_le
      rw [Real.log_mul h1_sub_pos.ne' hS_pos.ne'] at hlog
      simp only [blockPhi, δ₁]
      have hdiv := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hn₀_pos.le)
      linarith
    -- Now bound `t_star * r - Λ_ex t_star t_star` for `t_star ∈ (0, 1]` (if `t_star = 1`, take `t ↑ 1` by continuity)!
    have hfor_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * r - Λ_ex t t ≤ blockHoeffding (n₀ + 1) K (H n₀).B r + δ₁ := by
      intro t ht
      have hΛ_ge : blockPhi (n₀ + 1) K (H n₀).B t - δ₁ ≤ Λ_ex t t := by
        refine le_trans (heps_approx t ht) ?_
        simp only [Λ_ex]
        have hbdd_τ : BddBelow ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K) :=
          ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact trReal_nonneg (hK_sub hτ).1 (matRpow_posSemidef _ _)⟩
        have hinf_pos : 0 < sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K) := by
          have : ε ^ t ≤ sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K) := by
            refine le_csInf (hK_ne.image _) ?_; rintro _ ⟨τ, hτ, rfl⟩
            have hlo := (hcurve_prop t ⟨ht.1.le, ht.2.le⟩).1.2
            have hlh := loewner_heinz (posSemidef_smul_real Matrix.PosSemidef.one hε0.le)
              (hcurve_prop t ⟨ht.1.le, ht.2.le⟩).1.1.1 hlo ht.1 ht.2
            rw [matRpow_smul Matrix.PosSemidef.one hε0 ht.1 ht.2, matRpow_one_matrix t] at hlh
            have htr := trReal_mono_right (hK_sub hτ).1 hlh
            rwa [trReal_smul_right, trReal_one_right, (hK_sub hτ).2, Complex.one_re, mul_one] at htr
          exact lt_of_lt_of_le (Real.rpow_pos_of_pos hε0 t) this
        have hsum_ge : (m : ℝ) * Real.log (sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K)) ≤
            ∑ j : Fin m, Real.log (trReal (ρ_seq j) (matRpow (ω_curve t) t)) := by
          calc (m : ℝ) * Real.log (sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K))
              = ∑ _j : Fin m, Real.log (sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ j : Fin m, Real.log (trReal (ρ_seq j) (matRpow (ω_curve t) t)) :=
                Finset.sum_le_sum fun j _ => Real.log_le_log hinf_pos (csInf_le hbdd_τ ⟨ρ_seq j, hρ_seq j, rfl⟩)
        have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)))
        have hlhs : 1 / ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) *
            ((m : ℝ) * Real.log (sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K))) =
            1 / ((n₀ + 1 : ℕ) : ℝ) * Real.log (sInf ((fun τ => trReal τ (matRpow (ω_curve t) t)) '' K)) := by
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          field_simp [hm_ne, hn₀_pos.ne']
        linarith
      have hbdd_H : BddAbove ((fun s => s * r - blockPhi (n₀ + 1) K (H n₀).B s) '' Set.Ioo (0 : ℝ) 1) := by
        refine ⟨r, ?_⟩; rintro _ ⟨s, hs, rfl⟩
        have hsup_ge1 : 1 ≤ sSup ((fun ω => sInf ((fun τ => trReal τ (matRpow ω s)) '' K)) '' posPolar (H n₀).B) := by
          have hbdd : BddAbove ((fun ω => sInf ((fun τ => trReal τ (matRpow ω s)) '' K)) '' posPolar (H n₀).B) := by
            refine ⟨Real.exp (((n₀ + 1 : ℕ) : ℝ) * c₀), ?_⟩
            rintro _ ⟨ω, hω, rfl⟩; obtain ⟨τ₀, hτ₀⟩ := hK_ne
            have hbdd_τ : BddBelow ((fun τ => trReal τ (matRpow ω s)) '' K) :=
              ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact trReal_nonneg (hK_sub hτ).1 (matRpow_posSemidef _ _)⟩
            refine le_trans (csInf_le hbdd_τ ⟨τ₀, hτ₀, rfl⟩) ?_
            have hpow := loewner_heinz hω.1 (posSemidef_smul_real Matrix.PosSemidef.one (Real.exp_pos _).le)
              (le_exp_c0_of_mem_posPolar (H n₀) hω) hs.1 hs.2
            rw [matRpow_smul Matrix.PosSemidef.one (Real.exp_pos _) hs.1 hs.2, matRpow_one_matrix s, ← Real.exp_mul] at hpow
            have htr := trReal_mono_right (hK_sub hτ₀).1 hpow
            rw [trReal_smul_right, trReal_one_right, (hK_sub hτ₀).2, Complex.one_re, mul_one] at htr
            exact le_trans htr (Real.exp_le_exp.mpr (mul_le_of_le_one_right (mul_nonneg hn₀_pos.le hc₀) hs.2.le))
          have h1_val : sInf ((fun τ => trReal τ (matRpow (1 : Matrix (Fin D₀) (Fin D₀) ℂ) s)) '' K) = 1 := by
            have himg : (fun τ => trReal τ (matRpow (1 : Matrix (Fin D₀) (Fin D₀) ℂ) s)) '' K = {1} := by
              ext x; constructor
              · rintro ⟨τ, hτ, rfl⟩; dsimp only; rw [matRpow_one_matrix s, trReal_one_right, (hK_sub hτ).2]; simp
              · rintro rfl; obtain ⟨τ, hτ⟩ := hK_ne
                exact ⟨τ, hτ, by dsimp only; rw [matRpow_one_matrix s, trReal_one_right, (hK_sub hτ).2]; simp⟩
            rw [himg, csInf_singleton]
          rw [← h1_val]; exact le_csSup hbdd ⟨1, one_mem_posPolar (H n₀), rfl⟩
        have hphi_nn : 0 ≤ blockPhi (n₀ + 1) K (H n₀).B s :=
          mul_nonneg (one_div_nonneg.mpr hn₀_pos.le) (Real.log_nonneg hsup_ge1)
        nlinarith [hs.2, hr]
      have hH_ge : t * r - blockPhi (n₀ + 1) K (H n₀).B t ≤ blockHoeffding (n₀ + 1) K (H n₀).B r :=
        le_csSup hbdd_H ⟨t, ht, rfl⟩
      linarith
    rcases eq_or_lt_of_le ht_star.2 with ht1 | ht_lt1
    · -- `t_star = 1`: take `t_k = 1 - 1 / (k + 2) ∈ (0, 1)` and pass to limit using `hΛ_cont`!
      rw [ht1]
      have hseq_tend : Filter.Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2), 1 - 1 / ((k : ℝ) + 2)))
          Filter.atTop (nhdsWithin ((1 : ℝ), (1 : ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
        have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          have h2 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
            h1.congr fun k => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          simpa using tendsto_const_nhds.sub h2
        refine tendsto_nhdsWithin_iff.mpr ⟨h0.prodMk_nhds h0, Eventually.of_forall fun k => ?_⟩
        have hk : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hk0 : 0 ≤ 1 / ((k : ℝ) + 2) := by positivity
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have htend := (hΛ_cont (1, 1) ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩).tendsto.comp hseq_tend
      refine le_of_tendsto htend (Eventually.of_forall fun k => hfor_Ioo _ ?_)
      have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    · exact hfor_Ioo t_star ⟨ht_star.1, ht_lt1⟩
  -- Step 7: Snap `t_star` to nearest grid point `t_grid ℓ` with `|t_grid ℓ - t_star| ≤ 1 / J`!
  let ℓ_idx : ℕ := min J (Nat.floor (t_star * (J : ℝ)))
  let ℓ : Fin (J + 1) := ⟨ℓ_idx, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hgrid_close : |t_grid ℓ - t_star| ≤ 1 / (J : ℝ) := by
    have hJ_pos' : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
    have hfl_le : (Nat.floor (t_star * (J : ℝ)) : ℝ) ≤ t_star * (J : ℝ) :=
      Nat.floor_le (mul_nonneg ht_star.1.le hJ_pos'.le)
    have hfl_lt : t_star * (J : ℝ) < (Nat.floor (t_star * (J : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle_J : Nat.floor (t_star * (J : ℝ)) ≤ J := by
      exact Nat.floor_le_of_le (by nlinarith [ht_star.2])
    have hℓ_eq : (ℓ.val : ℝ) = (Nat.floor (t_star * (J : ℝ)) : ℝ) := by
      simp only [ℓ, ℓ_idx, min_eq_right hle_J]
    rw [abs_le]; simp only [t_grid, hℓ_eq]
    constructor
    · refine le_of_mul_le_mul_right ?_ hJ_pos'
      rw [sub_mul, div_mul_cancel₀ _ hJ_pos'.ne', neg_mul, one_div_mul_cancel hJ_pos'.ne']; linarith
    · refine le_of_mul_le_mul_right ?_ hJ_pos'
      rw [sub_mul, div_mul_cancel₀ _ hJ_pos'.ne', one_div_mul_cancel hJ_pos'.ne']; linarith
  -- By `1/2`-Hölder + `J` choice: `exp(-η) • ω_curve t_star ≤ ω_curve (t_grid ℓ)`!
  have hgrid_loewner : ((Real.exp (-η) : ℝ) : ℂ) • ω_curve t_star ≤ ω_curve (t_grid ℓ) := by
    have hfrob_bd : Real.sqrt (frobNormSq (ω_curve t_star - ω_curve (t_grid ℓ))) ≤ ε * (1 - Real.exp (-η)) := by
      refine le_trans (hcurve_hol t_star ⟨ht_star.1.le, ht_star.2⟩ (t_grid ℓ) (ht_grid_Icc ℓ)) ?_
      rw [abs_sub_comm]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hJ_ge : holderL (n₀ + 1) c₀ ε / (ε ^ 3 * (1 - Real.exp (-η)) ^ 2) ≤ (J : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
      have hJ_pos' : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
      have h1 : holderL (n₀ + 1) c₀ ε / ε * |t_grid ℓ - t_star| ≤
          holderL (n₀ + 1) c₀ ε / ε * (1 / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left hgrid_close (div_nonneg (by
          have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
          exact mul_nonneg (Real.exp_pos _).le (le_trans hlogε (le_max_right _ _))) hε0.le)
      have h2 : holderL (n₀ + 1) c₀ ε / ε * (1 / (J : ℝ)) ≤ (ε * (1 - Real.exp (-η))) ^ 2 := by
        have h3 := (div_le_iff₀ (by positivity : 0 < ε ^ 3 * (1 - Real.exp (-η)) ^ 2)).mp hJ_ge
        rw [div_mul_div_comm, mul_one, div_le_iff₀ (mul_pos hε0 hJ_pos')]
        linarith [show (ε * (1 - Real.exp (-η))) ^ 2 * (ε * (J : ℝ)) =
          (J : ℝ) * (ε ^ 3 * (1 - Real.exp (-η)) ^ 2) by ring]
      exact le_trans h1 h2
    rw [Matrix.le_iff]
    have ha := Matrix.le_iff.mp (hermitian_le_sqrt_frobNormSq ((hcurve_prop t_star ⟨ht_star.1.le, ht_star.2⟩).1.1.1.isHermitian.sub (hcurve_prop (t_grid ℓ) (ht_grid_Icc ℓ)).1.1.1.isHermitian))
    have hb : (((ε * (1 - Real.exp (-η)) : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) -
        (ω_curve t_star - ω_curve (t_grid ℓ))).PosSemidef := by
      have hdiff : ((ε * (1 - Real.exp (-η)) : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) -
          (ω_curve t_star - ω_curve (t_grid ℓ)) =
          (((ε * (1 - Real.exp (-η)) - Real.sqrt (frobNormSq (ω_curve t_star - ω_curve (t_grid ℓ))) : ℝ) : ℂ) • 1) +
          (((Real.sqrt (frobNormSq (ω_curve t_star - ω_curve (t_grid ℓ))) : ℝ) : ℂ) • 1 -
            (ω_curve t_star - ω_curve (t_grid ℓ))) := by ext i k; simp; ring
      rw [hdiff]; exact (posSemidef_smul_real Matrix.PosSemidef.one (by linarith)).add ha
    have hc : (((1 - Real.exp (-η) : ℝ) : ℂ) • ω_curve t_star -
        ((ε * (1 - Real.exp (-η)) : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ)).PosSemidef := by
      have hEq : ((1 - Real.exp (-η) : ℝ) : ℂ) • ω_curve t_star -
          ((ε * (1 - Real.exp (-η)) : ℝ) : ℂ) • (1 : Matrix (Fin D₀) (Fin D₀) ℂ) =
          ((1 - Real.exp (-η) : ℝ) : ℂ) • (ω_curve t_star - ((ε : ℝ) : ℂ) • 1) := by ext i k; simp; ring
      rw [hEq]; exact posSemidef_smul_real (Matrix.le_iff.mp (hcurve_prop t_star ⟨ht_star.1.le, ht_star.2⟩).1.2) h1_eη.le
    have hsum : ω_curve (t_grid ℓ) - ((Real.exp (-η) : ℝ) : ℂ) • ω_curve t_star =
        (((1 - Real.exp (-η) : ℝ) : ℂ) • ω_curve t_star - ((ε * (1 - Real.exp (-η)) : ℝ) : ℂ) • 1) +
        (((ε * (1 - Real.exp (-η)) : ℝ) : ℂ) • 1 - (ω_curve t_star - ω_curve (t_grid ℓ))) := by
      ext i k; simp; ring
    rw [hsum]; exact hc.add hb
  -- Step 8: Apply `chebyshev_tilting_lower_bound` to `p j k := trReal (P_bin ℓ k) (ρ_seq j)` and `y k := log (w k)`!
  let p_prob : Fin m → Fin L → ℝ := fun j k => trReal (P_bin ℓ k) (ρ_seq j)
  have hp_nn : ∀ j k, 0 ≤ p_prob j k := fun j k => trReal_nonneg (hP_psd ℓ k) (hK_sub (hρ_seq j)).1
  have hp_sum : ∀ j, ∑ k : Fin L, p_prob j k = 1 := fun j => by
    have h1 : ∑ k : Fin L, trReal (P_bin ℓ k) (ρ_seq j) = trReal (∑ k : Fin L, P_bin ℓ k) (ρ_seq j) := by
      simp only [trReal, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rw [h1, hP_sum ℓ, trReal_one_left, (hK_sub (hρ_seq j)).2, Complex.one_re]
  let y_val : Fin L → ℝ := fun k => Real.log (w k)
  have hy_bd : ∀ k : Fin L, Real.log ε ≤ y_val k ∧
      y_val k ≤ ((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 + δ) := fun k => by
    simp only [y_val, w]
    rw [Real.log_mul hε0.ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    constructor
    · have : 0 ≤ ((k.val + 1 : ℕ) : ℝ) * Real.log (1 + δ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
      linarith
    · -- `k.val ≤ L - 1`: wait, `L = max 1 ⌈...⌉`, so `L - 1 < ((n₀+1)c₀ + log(1/ε)) / log(1+δ)` if `L > 1`!
      -- Wait: if `k.val ≤ L - 1`, `k.val * log(1+δ) ≤ (L - 1) * log(1+δ) ≤ ((n₀+1)c₀ + log(1/ε))` (since `⌈x⌉ - 1 < x` when `x > 0`!)
      have hk_le : (k.val : ℝ) * Real.log (1 + δ) ≤ ((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 / ε) := by
        have hpos_num : 0 < (((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 / ε)) / Real.log (1 + δ) := by
          have hlogε : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
          exact div_pos (by positivity) (Real.log_pos (by linarith))
        have hL_eq : L = Nat.ceil ((((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 / ε)) / Real.log (1 + δ)) :=
          max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos_num).ne')
        have hk_lt : (k.val : ℝ) < (((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 / ε)) / Real.log (1 + δ) := by
          have hk_lt_L : k.val < Nat.ceil ((((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 / ε)) / Real.log (1 + δ)) :=
            hL_eq ▸ k.isLt
          exact Nat.lt_ceil.mp hk_lt_L
        exact ((le_div_iff₀ (Real.log_pos (by linarith))).mp hk_lt.le)
      have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
      have hcast : ((k.val + 1 : ℕ) : ℝ) * Real.log (1 + δ) = (k.val : ℝ) * Real.log (1 + δ) + Real.log (1 + δ) := by
        push_cast; ring
      linarith
  -- Compare `Λ_m(u)` with `Λ_ex t_star u - η / (n₀ + 1)`!
  let Λ_m : ℝ → ℝ := fun u => (1 / ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ))) *
    ∑ j : Fin m, Real.log (∑ k : Fin L, p_prob j k * Real.exp (u * y_val k))
  have hΛ_m_ge : ∀ u ∈ Set.Icc (0 : ℝ) 1, Λ_ex t_star u - η / ((n₀ + 1 : ℕ) : ℝ) ≤ Λ_m u := by
    intro u hu
    have hpow_ge : ((Real.exp (-η) : ℝ) : ℂ) • matRpow (ω_curve t_star) u ≤
        ∑ k : Fin L, (((w k) ^ u : ℝ) : ℂ) • P_bin ℓ k := by
      refine le_trans ?_ (hP_pow ℓ u hu)
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 (hcurve_prop t_star ⟨ht_star.1.le, ht_star.2⟩).1.2),
          matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 (hcurve_prop (t_grid ℓ) (ht_grid_Icc ℓ)).1.2)]
        rw [Matrix.le_iff]
        have hsub : (1 : Matrix (Fin D₀) (Fin D₀) ℂ) - ((Real.exp (-η) : ℝ) : ℂ) • 1 =
            ((1 - Real.exp (-η) : ℝ) : ℂ) • 1 := by ext i k; simp; ring
        rw [hsub]; exact posSemidef_smul_real Matrix.PosSemidef.one h1_eη.le
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · rw [matRpow_one (hcurve_prop t_star ⟨ht_star.1.le, ht_star.2⟩).1.1.1,
            matRpow_one (hcurve_prop (t_grid ℓ) (ht_grid_Icc ℓ)).1.1.1]
          exact hgrid_loewner
        · have hlh := loewner_heinz (posSemidef_smul_real (hcurve_prop t_star ⟨ht_star.1.le, ht_star.2⟩).1.1.1 (Real.exp_pos _).le)
            (hcurve_prop (t_grid ℓ) (ht_grid_Icc ℓ)).1.1.1 hgrid_loewner hu0 hu1
          rw [matRpow_smul (hcurve_prop t_star ⟨ht_star.1.le, ht_star.2⟩).1.1.1 (Real.exp_pos _) hu0 hu1,
            ← Real.exp_mul] at hlh
          refine le_trans ?_ hlh
          rw [Matrix.le_iff]
          have hsub : ((Real.exp (-η * u) : ℝ) : ℂ) • matRpow (ω_curve t_star) u -
              ((Real.exp (-η) : ℝ) : ℂ) • matRpow (ω_curve t_star) u =
              ((Real.exp (-η * u) - Real.exp (-η) : ℝ) : ℂ) • matRpow (ω_curve t_star) u := by
            rw [Complex.ofReal_sub, sub_smul]
          rw [hsub]
          exact posSemidef_smul_real (matRpow_posSemidef _ _)
            (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hu.2, hη0])))
    have hterm : ∀ j : Fin m, Real.log (trReal (ρ_seq j) (matRpow (ω_curve t_star) u)) - η ≤
        Real.log (∑ k : Fin L, p_prob j k * Real.exp (u * y_val k)) := fun j => by
      have htr := trReal_mono_right (hK_sub (hρ_seq j)).1 hpow_ge
      rw [trReal_smul_right] at htr
      have hrhs : trReal (ρ_seq j) (∑ k : Fin L, (((w k) ^ u : ℝ) : ℂ) • P_bin ℓ k) =
          ∑ k : Fin L, p_prob j k * Real.exp (u * y_val k) := by
        simp only [trReal, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have htr_k : trReal (ρ_seq j) (((w k ^ u : ℝ) : ℂ) • P_bin ℓ k) = p_prob j k * Real.exp (u * y_val k) := by
          rw [trReal_smul_right, trReal_comm, mul_comm]
          congr 1
          simp only [y_val, Real.rpow_def_of_pos (hw_pos k), mul_comm]
        exact htr_k
      rw [hrhs] at htr
      have hlhs_pos : 0 < Real.exp (-η) * trReal (ρ_seq j) (matRpow (ω_curve t_star) u) :=
        mul_pos (Real.exp_pos _) (lt_of_lt_of_le (Real.rpow_pos_of_pos hε0 u) (htr_pos t_star ⟨ht_star.1.le, ht_star.2⟩ u hu j))
      have hlog := Real.log_le_log hlhs_pos htr
      rw [Real.log_mul (Real.exp_pos _).ne' (lt_of_lt_of_le (Real.rpow_pos_of_pos hε0 u) (htr_pos t_star ⟨ht_star.1.le, ht_star.2⟩ u hu j)).ne',
        Real.log_exp] at hlog
      linarith
    simp only [Λ_ex, Λ_m]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)))
    have hsimp : 1 / ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * ((m : ℝ) * η) = η / ((n₀ + 1 : ℕ) : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hm_ne, hn₀_pos.ne']
    linarith
  have hsup_Λ_m : sSup ((fun u => u * r - Λ_m u) '' Set.Icc (0 : ℝ) 1) ≤
      blockHoeffding (n₀ + 1) K (H n₀).B r + δ₁ + η / ((n₀ + 1 : ℕ) : ℝ) := by
    refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 := hΛ_m_ge u hu
    have h2 := ht_star_max u hu
    linarith
  -- Step 9: Lower bound `trReal T_univ (reindexMat e_tot (kronListMat m ρ_seq))` via grid point `ℓ` + Chebyshev!
  have htr_grid_ge : ((J + 1 : ℕ) : ℝ)⁻¹ * trReal (T_grid ℓ) (reindexMat e_tot (kronListMat m ρ_seq)) ≤
      trReal T_univ (reindexMat e_tot (kronListMat m ρ_seq)) := by
    simp only [T_univ, trReal_smul_left]
    have hsum : trReal (∑ ℓ' : Fin (J + 1), T_grid ℓ') (reindexMat e_tot (kronListMat m ρ_seq)) =
        ∑ ℓ' : Fin (J + 1), trReal (T_grid ℓ') (reindexMat e_tot (kronListMat m ρ_seq)) := by
      simp only [trReal, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rw [hsum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.single_le_sum (fun ℓ' _ => trReal_nonneg (hT_grid_eff ℓ').1
      (reindexMat_posSemidef e_tot (kronListMat_posSemidef m _ fun j => (hK_sub (hρ_seq j)).1))) (Finset.mem_univ ℓ)
  have htr_sum_f : ((typeSet m L).card : ℝ)⁻¹ *
      (∑ f : Fin m → Fin L, (∏ j : Fin m, p_prob j (f j)) *
        min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * r + ∑ j : Fin m, y_val (f j)))) ≤
      trReal (T_grid ℓ) (reindexMat e_tot (kronListMat m ρ_seq)) := by
    simp only [T_grid, trReal_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hts_pos.le)
    have htr_sum : trReal (∑ c ∈ typeSet m L, ((coeff ℓ c : ℝ) : ℂ) • proj_c ℓ c)
        (reindexMat e_tot (kronListMat m ρ_seq)) =
        ∑ c ∈ typeSet m L, coeff ℓ c * trReal (proj_c ℓ c) (reindexMat e_tot (kronListMat m ρ_seq)) := by
      simp only [trReal, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [Matrix.smul_mul]
    rw [htr_sum]
    have hpart_sum : ∑ f : Fin m → Fin L, (∏ j : Fin m, p_prob j (f j)) *
          min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * r + ∑ j : Fin m, y_val (f j))) =
        ∑ c ∈ typeSet m L, ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
          (∏ j : Fin m, p_prob j (f j)) *
            min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * r + ∑ j : Fin m, y_val (f j))) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext f; simp [typeSet]
      · intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro f hf₁ hf₂
        exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
    rw [hpart_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have htr_Proj : trReal (proj_c ℓ c) (reindexMat e_tot (kronListMat m ρ_seq)) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c), ∏ j : Fin m, p_prob j (f j) := by
      simp only [proj_c, reindexMat_trReal]
      have h1 : trReal (∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
          kronListMat m (fun j => P_bin ℓ (f j))) (kronListMat m ρ_seq) =
          ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L => typeOf f = c),
            trReal (kronListMat m (fun j => P_bin ℓ (f j))) (kronListMat m ρ_seq) := by
        simp only [trReal, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rw [h1]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact kronListMat_trReal m _ _ (fun j => (hP_psd ℓ (f j)).isHermitian)
        (fun j => (hK_sub (hρ_seq j)).1.isHermitian)
    rw [htr_Proj, Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    rw [mul_comm (coeff ℓ c)]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => hp_nn j (f j))
    have hW_eq : Real.exp (∑ j : Fin m, y_val (f j)) = W_type c := by
      rw [Real.exp_sum]
      have h1 : ∏ j : Fin m, Real.exp (y_val (f j)) = ∏ j : Fin m, w (f j) :=
        Finset.prod_congr rfl fun j _ => Real.exp_log (hw_pos (f j))
      rw [h1, typeOf_prod_eq w f, (Finset.mem_filter.mp hf).2]
    have hcoeff_ge : min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * r +
        ∑ j : Fin m, y_val (f j))) ≤ coeff ℓ c := by
      simp only [coeff]; split_ifs with h0
      · exact min_le_left _ _
      · push Not at h0
        refine min_le_min_left 1 ?_
        rw [Real.exp_add, hW_eq, zpow_neg, zpow_natCast]
        have hmu := hProj_mu ℓ c hc
        have h1 : Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * r) / ((1 + δ) ^ m / W_type c) ≤
            Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) / supportFunc (H (m * (n₀ + 1) - 1)).B (proj_c ℓ c) := by
          rw [Nat.cast_mul]
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le h0 hmu
        have h2 : ((1 + δ) ^ m)⁻¹ * (Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * r) * W_type c) =
            Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * r) / ((1 + δ) ^ m / W_type c) := by
          field_simp [(pow_pos (by linarith : 0 < 1 + δ) m).ne', (hW_pos c).ne']
        linarith
    exact hcoeff_ge
  -- Step 10: Combine Chebyshev lower bound with `hsup_Λ_m`, `hbudget1`, and `hm₀_bd`!
  have hcheb := chebyshev_tilting_lower_bound (r := r) hm_pos (Nat.succ_pos n₀) p_prob hp_nn hp_sum y_val hy_bd hδ0
  have hM_eq : (((n₀ + 1 : ℕ) : ℝ) * c₀ + Real.log (1 + δ)) - Real.log ε = M_val := by
    simp only [M_val, one_div, Real.log_inv]; ring
  rw [hM_eq] at hcheb
  have hts_le : ((typeSet m L).card : ℝ) ≤ ((m : ℝ) + 1) ^ L := by
    exact_mod_cast typeSet_card_le m L
  have hcomb : (2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L))⁻¹ * (1 + δ) ^ (-(m : ℤ)) *
      Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * sSup ((fun u => u * r - Λ_m u) '' Set.Icc (0 : ℝ) 1) -
        2 * Real.sqrt (2 * (m : ℝ)) * M_val) ≤
      trReal T_univ (reindexMat e_tot (kronListMat m ρ_seq)) := by
    have hinv_le : (2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L))⁻¹ ≤
        ((J + 1 : ℕ) : ℝ)⁻¹ * ((typeSet m L).card : ℝ)⁻¹ * (1 / 2) := by
      have h1 : 2 * ((J : ℝ) + 1) * ((typeSet m L).card : ℝ) ≤ 2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L) :=
        mul_le_mul_of_nonneg_left hts_le (by positivity)
      have h2 := inv_anti₀ (by positivity) h1
      have h3 : (2 * ((J : ℝ) + 1) * ((typeSet m L).card : ℝ))⁻¹ =
          ((J + 1 : ℕ) : ℝ)⁻¹ * ((typeSet m L).card : ℝ)⁻¹ * (1 / 2) := by
        push_cast; field_simp [(by positivity : (J : ℝ) + 1 ≠ 0), hts_pos.ne']
      linarith
    calc (2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L))⁻¹ * (1 + δ) ^ (-(m : ℤ)) *
          Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * sSup ((fun u => u * r - Λ_m u) '' Set.Icc (0 : ℝ) 1) -
            2 * Real.sqrt (2 * (m : ℝ)) * M_val)
        ≤ (((J + 1 : ℕ) : ℝ)⁻¹ * ((typeSet m L).card : ℝ)⁻¹ * (1 / 2)) * (1 + δ) ^ (-(m : ℤ)) *
          Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * sSup ((fun u => u * r - Λ_m u) '' Set.Icc (0 : ℝ) 1) -
            2 * Real.sqrt (2 * (m : ℝ)) * M_val) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le (zpow_nonneg (by linarith) _)) (Real.exp_pos _).le
      _ = ((J + 1 : ℕ) : ℝ)⁻¹ * (((typeSet m L).card : ℝ)⁻¹ *
          ((1 / 2) * (1 + δ) ^ (-(m : ℤ)) *
            Real.exp (-((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * sSup ((fun u => u * r - Λ_m u) '' Set.Icc (0 : ℝ) 1) -
              2 * Real.sqrt (2 * (m : ℝ)) * M_val))) := by ring
      _ ≤ ((J + 1 : ℕ) : ℝ)⁻¹ * trReal (T_grid ℓ) (reindexMat e_tot (kronListMat m ρ_seq)) :=
          mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hcheb (inv_nonneg.mpr hts_pos.le)) htr_sum_f) (by positivity)
      _ ≤ trReal T_univ (reindexMat e_tot (kronListMat m ρ_seq)) := htr_grid_ge
  refine le_trans ?_ hcomb
  -- Rewrite the LHS of `hcomb` as a single `Real.exp` and compare exponents!
  have hfactor1 : (2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L))⁻¹ =
      Real.exp (-Real.log (2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L))) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hfactor2 : (1 + δ) ^ (-(m : ℤ)) = Real.exp (-(m : ℝ) * Real.log (1 + δ)) := by
    rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg]
    congr 1
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < 1 + δ), mul_comm]
  rw [hfactor1, hfactor2, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htail := hm₀_bd m hm
  have hmn_pos' : (0 : ℝ) < (m : ℝ) * ((n₀ + 1 : ℕ) : ℝ) := by positivity
  have htail' : 2 * Real.sqrt (2 * (m : ℝ)) * M_val +
      Real.log (2 * ((J : ℝ) + 1) * (((m : ℝ) + 1) ^ L)) ≤
      ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * (ε_tol / 2) := by
    have := (div_le_iff₀ hmn_pos').mp htail; linarith
  have hbud' : ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * (δ₁ + (η + Real.log (1 + δ)) / ((n₀ + 1 : ℕ) : ℝ)) ≤
      ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * (ε_tol / 2) := mul_le_mul_of_nonneg_left hbudget1 hmn_pos'.le
  have hsimp_bud : ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * (δ₁ + (η + Real.log (1 + δ)) / ((n₀ + 1 : ℕ) : ℝ)) =
      ((m : ℝ) * ((n₀ + 1 : ℕ) : ℝ)) * (δ₁ + η / ((n₀ + 1 : ℕ) : ℝ)) + (m : ℝ) * Real.log (1 + δ) := by
    field_simp [hn₀_pos.ne']; ring
  have hsup' := mul_le_mul_of_nonneg_left hsup_Λ_m hmn_pos'.le
  push_cast at htail' hbud' hsimp_bud hsup' ⊢
  linarith

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
